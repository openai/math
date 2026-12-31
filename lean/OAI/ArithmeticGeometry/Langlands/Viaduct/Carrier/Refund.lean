module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut

/-!
# Refund via EC
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}

section
variable {ι : Type} {u : UFrame ι} {S : Arith} {W : S.Bundle}
variable {x : ι → V.Cut} {c : ℝ} (hp : ∀ᶠ i in u.f, Paid (x i))
  (hc : Hood u.f (fun i => fee (x i)) c)
include hp hc

private lemma low (r : ℝ) (hr : r < -c) : ∀ᶠ i in u.f, r ≤ V.d (x i) := by
  obtain ⟨f,hf,he⟩ := hc
  filter_upwards [hp, he, hf.neg.eventually (le_mem_nhds hr)] with i hi he hi'
  rw [hi.eq, EReal.coe_le_coe_iff]
  exact le_trans hi' (neg_le_neg he)

private lemma tight : Tight u (fun _ => V) x :=
  tight_of_bdd _ _ (low hp hc (-c - 1) (by linarith))

private lemma high {p : Passage u (fun _ => R) S}
    {b : Bridge p (fun _ => V) W} {y} (h : b.Cut x y) :
    ↑(-c) ≤ W.d y := by
  by_contra! hgt
  obtain ⟨r,h₁,h₂⟩ := EReal.exists_between_coe_real hgt
  exact h₁.not_ge (h.le_d (low hp hc r (EReal.coe_lt_coe_iff.mp h₂)))

end

lemma refund [LimitsAPI] [DiagonalAPI] {Λ} [R.Coherent] (ec : R.EC Λ) : Refund R where
  back {V ι} _ _ u _ hv {b} h c hgap {κ} _ x r hp hr := by
    obtain ⟨S,L,i,l,m,d,F,hS,-⟩ := ec.exists_loop u
    have h0 : Hood u.f (fun i => fee (b i)) 0 := ⟨_, h.fee_lim, Eventually.of_forall (fun _ => le_rfl)⟩
    obtain ⟨z,hz⟩ := (d.bridge V).exists_Cut_of_tight (tight h.paid h0)
    have join : m.g.sub c ⊔ z = ⊤ := by
      apply top_le_iff.mp
      apply ((d.bridge V).Cut_top.le_iff ((d.cut V c).sup hz)).mpr
      simpa only [slack, gap, top_inf_eq, rank_top] using hgap
    obtain ⟨R', ⟨f, -, he⟩, hd, ht, hc, hx⟩ := ((F.backCutHom V).and
      ((F.backCut_d V).and ((F.backCut_top V).and ((F.backCut_sub V c).and
        (eventually_all.mpr (fun k => F.backCut_sub V (x k))))))).exists
    have cl : V.Clear (R'.backCut V z) := by
      refine (hv.nonpos _).antisymm ?_
      rw [hd]
      simpa using high h.paid h0 hz
    refine ⟨_, cl, ?_, fun k => ?_⟩
    · rw [← hc, ← R'.backCut_sup, join, ht]
    · have e := high (h.paid.mono fun _ hi => (hp k).inf hi) (hr k)
        ((d.cut V (x k)).inf hz)
      rw [← hd] at e
      have hf a b : R'.backCut V (a ⊓ b) = R'.backCut V a ⊓ R'.backCut V b := by
        rw [← he]
        exact f.map_inf' a b
      rw [hf, hx, ((hp k).inf (Paid.clear cl)).eq,
        EReal.coe_le_coe_iff, neg_le_neg_iff] at e
      exact e

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
