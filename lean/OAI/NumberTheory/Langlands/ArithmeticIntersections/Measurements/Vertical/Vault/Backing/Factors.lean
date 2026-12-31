module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Backing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Pair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
# Factorization criterion for paired backing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}
variable {d d' : Cap c.s p N L} {z : d.Signal} {z' : d'.Signal}
variable {cash cash' fund fund' : Probe c.D.data L}

namespace Backing

variable {e : Backing c d} {e' : Backing c d'} {r : Backing c (d.pair d')}

omit [Finite L] in
lemma kernel_add (e : Backing c d) (l i b a) (P Q : Poly p Var) :
    e.kernel l i b a (P+Q) = e.kernel l i b a P + e.kernel l i b a Q := by
  rw [kernel, map_add, mul_add]

lemma Cert.uses (h : e.Cert z cash fund) (l t i P) :
    Uses (e.stampVal l t i * e.subst l P) e.K.osc.dom :=
  ((h.legal.2 l t).dom h.good.toValid i).mul
    (uses_univ.bind (fun j _ => (h.live j).isOpen.dom h.good l))

lemma agrees_pair
    (h : e.Cert z cash fund) (h' : e'.Cert z' cash' fund')
    (hk : ∀ l i b a P Q, Uses P e.K.osc.dom → Uses Q e'.K.osc.dom →
      r.kernel l i b a (P * Q) = e.kernel l i b.1 a.1 P * e'.kernel l i b.2 a.2 Q)
    (ht : ∀ l t i, r.stampVal l t i = e.stampVal l t.1 i * e'.stampVal l t.2 i)
    (hl : ∀ j, r.actual (d.inl d' j) = e.actual j)
    (hr : ∀ j, r.actual (d.inr d' j) = e'.actual j) :
    r.Agrees (d.pairSignal d' z z') := by
  intro l t i b a P
  let g : d.Var ⊕ d'.Var ≃ (d.pair d').Var := Equiv.sumSumSumComm ..
  obtain ⟨P,rfl⟩ := MvPolynomial.rename_surjective g g.surjective P
  induction P using sum_poly_induction with
  | add A B ha hb =>
    rw [map_add, map_add, map_add, map_add, mul_add, kernel_add, ha, hb]
  | pair A B =>
    have h1 : g ∘ Sum.inl = d.inl d' := by funext j; cases j <;> rfl
    have h2 : g ∘ Sum.inr = d.inr d' := by funext j; cases j <;> rfl
    have h3 : (r.subst l).comp (MvPolynomial.rename (d.inl d')) = e.subst l := by
      ext; simp [subst, hl]
    have h4 : (r.subst l).comp (MvPolynomial.rename (d.inr d')) = e'.subst l := by
      ext; simp [subst, hr]
    rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename, h1,h2,
      map_mul, Cap.plug_inl, Cap.plug_inr, ht, map_mul (r.subst l),
      ← AlgHom.comp_apply (r.subst l), h3,
      ← AlgHom.comp_apply (r.subst l), h4, mul_mul_mul_comm (e.stampVal ..),
      hk _ _ _ _ _ _ (h.uses _ _ _ _) (h'.uses _ _ _ _), ← h.agrees, ← h'.agrees]
    exact pairLinear_apply _ _ _ _

end Backing

end Vault

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
