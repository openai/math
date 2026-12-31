module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudgetScalable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ReserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Burst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Kit.KitLive

/-!
# Accessing a capped reading

A full final request whose signal is a polynomial in live inputs with parameters.
At fixed oscillator caps, prefix stock usage, final power-request step and size,
we can recover the corresponding reading under a uniform license.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}

open scoped NNRat

variable [Process] [Helpers] {K : Kit c.s p N L}

lemma accessible {X H : Type} [Finite X] (cash : Probe c.D.data L)
    (hK : K.Good) {x : X → Signal p L} (hx : ∀ j, K.Live 0 (x j))
    {grade : X → ℝ} (hs : ∀ j, Supply c 1 K (0,0) (x j) (grade j))
    (P : Poly p (X ⊕ H)) (b : ℝ) (u : H → QpBar p)
    {w} (hw : UsesStock K.stock w) (q : ℚ≥0) (n : ℕ) (caps : Caps) :
    (reserve c).Accessible (fun j v y => y = v j)
      (fun v : H → QpBar p => total c cash (K.add (full c.frame (0,0) (run x P v) b)) .one)
      u
      (cash * c.frame.cap c.reader K.osc noPenalty caps
        ((roll w .one).pair ((Offer.step c.frame (0,0) (run x P u) b q).powers n))) := by
  have sc := localBudget_scalable c.frame p
  obtain ⟨A,⟨src⟩⟩ := Helpers.gauge_exists sc (c.frame.lhs K.osc noPenalty caps)
  obtain ⟨B,⟨dst⟩⟩ := Helpers.gauge_exists sc (c.frame.rhs K.osc noPenalty caps)
  let T := roll w .one
  let env := fun l => MvPolynomial.bind₁ (fun j => x j l)
  let d : Cap c.s p N L := {
    X := X
    Y := Unit
    wX := grade
    wY := fun _ => b
    input := A
    output := B
    tag := T.tag
    get := fun l t i y z =>
      (dst.factor i y * src.factor i z) •
      (c.frame.kernel K.osc caps l i (dst.row i y) (src.row i z) ∘ₗ
        LinearMap.mulLeft _ (T.val l t i) ∘ₗ (env l).toLinearMap) }
  let recipe : d.Program H := fun _ => P
  let e : (H → QpBar p) → Backing c d := fun v => {
    K := K.add (full c.frame (0,0) (run x P v) b)
    stampVal := T.val
    caps := caps
    src := src
    dst := dst
    actual := Sum.elim x (fun _ => run x P v) }
  have st (v) : (e v).stamp = T :=
    congrArg (Stamp.mk T.tag T.val) (rack_roll w Stamp.one).symm
  have cert (v : H → QpBar p) :
      (e v).Cert (d.run recipe v) cash (total c cash (e v).K .one) := by
    have hv := run_live x P v hx
    have hg : (e v).K.Good := hK.add hv.isOpen.legal_full
    have hsub : K.Sub (e v).K := Kit.sub_add ..
    have hw' := hw.mono hsub.stock
    refine ⟨hg, by rw [st]; exact hw'.roll_legal hg.legal Stamp.legal_one, ?_, ?_, ?_,
      by rw [st]; exact total_roll_le hw'⟩
    · rintro (i|_)
      · exact (hx i).extend hsub hK hg
      · exact hv.extend hsub hK hg
    · rintro (i|_)
      · exact (hs i).extend hsub hg
      · exact Supply.of_full hg Set.subset_union_right
    · intro l t i y z Q
      have heq : (e v).subst l = (env l).comp (d.plug (d.run recipe v)) := by
        ext (j|j) : 1
        · simp [env,e,Backing.subst,Cap.plug]
        · simp only [Backing.subst,MvPolynomial.bind₁_X_right,AlgHom.comp_apply,Cap.plug,
            MvPolynomial.aeval_X]
          exact run_eq x P v l
      rw [heq]
      rfl
  let j : d.Var := .inr ()
  refine ⟨d, recipe, cash, _, ?_, burst_legal c.frame j d.weight q n, ?_⟩
  · intro v a ha
    obtain rfl : a = v := funext ha
    exact ⟨_,le_rfl,e a, cert a⟩
  · rw [(cert u).burst_price, st]
    rfl

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
