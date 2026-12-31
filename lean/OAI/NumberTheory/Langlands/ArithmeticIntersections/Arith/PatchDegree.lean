module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational.SatUniversal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMoveDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import Mathlib.Tactic.Linarith

/-!
# Degrees of a patch

On a cube of forms with edges supported on pairwise coprime places,
degree is affine: on the total object, reduce to a positive diamond
by shifts and use modularity on forms; on cuts, observe the restrictions
form another such cube.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Classical

variable {R : Arith} {P : R.G} {v w : R.Place} {A B C D : Form P}

namespace Place.Coprime

private theorem source (h : v.Near A B) (ha : A ≤ C) :
    ∃ a, B.shift v a ≤ C :=
  let ⟨a, _, ha', _⟩ := h.symm
  ⟨a, ha'.trans ha⟩

private theorem target (h : v.Near A B) (ha : C ≤ A) :
    ∃ a, C.shift v a ≤ B :=
  let ⟨a, _, ha', _⟩ := h
  ⟨a, (Form.shift_mono v ha le_rfl).trans ha'⟩

theorem diamond_mono (hc : v.Coprime w)
    (hac : w.Near A C) (hbd : w.Near B D) (hcd : v.Near C D)
    (hab : A ≤ B) :
    C ≤ D := by
  rw [Form.le_iff] at hab ⊢
  refine .of_coprime hc ?_ (hab.after_shift hac hbd)
  simp_rw [← Form.le_iff]
  exact target hcd le_rfl


private theorem positive (hc : v.Coprime w)
    (hab : v.Near A B) (hac : w.Near A C) (hcd : v.Near C D) (hbd : w.Near B D)
    (hb : A ≤ B) (hc' : A ≤ C) :
    D.deg + A.deg = B.deg + C.deg := by
  have lcd := hc.diamond_mono hac hbd hcd hb
  have lbd := hc.symm.diamond_mono hab hcd hbd hc'
  apply Form.deg_lub_add_deg_glb
  · refine ⟨by simpa using And.intro lbd lcd, fun M h => ?_⟩
    exact hc.le_of_shift (source hcd (h (by simp))) (source hbd (h (by simp)))
  · refine ⟨by simpa using And.intro hb hc', fun M h => ?_⟩
    exact hc.le_of_shift (target hab.symm (h (by simp))) (target hac.symm (h (by simp)))

theorem diamond_deg (hc : v.Coprime w)
    (hab : v.Near A B) (hac : w.Near A C) (hcd : v.Near C D) (hbd : w.Near B D) :
    D.deg + A.deg = B.deg + C.deg := by
  obtain ⟨_, b, _, hb⟩ := hab.symm
  obtain ⟨_, c, _, hc'⟩ := hac.symm
  have h : ((D.shift v b).shift w c).deg + A.deg = _ :=
    positive hc (hab.trans (.shiftRight ..)) (hac.trans (.shiftRight ..))
      ((hcd.trans (.shiftRight ..)).vadd _)
      ((hbd.vadd _).trans (.shiftRight ..)) hb hc'
  simp only [Form.deg_shift] at h
  linarith only [h]

end Place.Coprime

variable {ι : Type*} {p : ι → R.Place}

namespace PatchEdges

variable {Y : Finset ι → Form P} {S : Finset ι}

theorem deg_insert [DecidableEq ι] (h : PatchEdges p Y) {i : ι}
    (hc : ∀ j ∈ S, (p i).Coprime (p j)) :
    (Y (insert i S)).deg - (Y S).deg = (Y {i}).deg - (Y ∅).deg := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S _ ih =>
    have eq := (hc j (by simp)).diamond_deg (h.edge S i) (h.edge S j) (h.edge _ i)
      (by rw [Finset.insert_comm]; exact h.edge _ j)
    rw [← ih (fun k hk => hc k (by simp [hk]))]
    linarith only [eq]

theorem deg (h : PatchEdges p Y)
    (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j)) :
    (Y S).deg = (Y ∅).deg + ∑ i ∈ S, ((Y {i}).deg - (Y ∅).deg) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs := Finset.subset_insert i S
    have hi' (j) (hj : j ∈ S) : (p i).Coprime (p j) :=
      hc (Finset.mem_insert_self ..) (hs hj) (ne_of_mem_of_not_mem hj hi).symm
    rw [sub_eq_iff_eq_add.mp (h.deg_insert hi'), Finset.sum_insert hi,
      ih (hc.mono hs), add_left_comm]

end PatchEdges




namespace Place.Near

private theorem rational_of_le (h : A ≤ B) (u : Sb P) :
    A.rep.Rational u ↔ B.rep.Rational u := by
  obtain ⟨f, hf⟩ := (A.le_iff B).mp h
  constructor
  · intro hu
    have h' := hu.push _ f
    rw [hf] at h'
    change B.rep.Rational ((aid P).push u) at h'
    simpa using h'
  · intro hu
    have h' := hu.pull _ f
    rw [hf] at h'
    change A.rep.Rational ((aid P).pull u) at h'
    simpa using h'

theorem rational_iff (h : v.Near A B) (u : Sb P) :
    A.rep.Rational u ↔ B.rep.Rational u := by
  obtain ⟨a, _, ha, _⟩ := h
  have hA : A.shift v (min a 0) ≤ A := by
    simpa using Form.shift_mono v (le_refl A) (min_le_right a 0)
  exact (rational_of_le hA _).symm.trans
    (rational_of_le ((Form.shift_mono v le_rfl (min_le_left ..)).trans ha) u)

variable {u : Sb P}

private theorem below (h : v.Near A B) (ha : A.rep.Rational u) (hb : B.rep.Rational u) :
    ∃ a, ha.subbundle.form.shift v a ≤ hb.subbundle.form := by
  obtain ⟨a, _, hle, _⟩ := h
  refine ⟨a, (hb.le_subbundle_iff _).mpr ?_⟩
  have hi := (ha.le_subbundle_iff _).mp le_rfl
  rw [Form.form_rep] at hi ⊢
  rw [Form.le_iff] at hle
  have k := (hi.shift v (le_refl a)).seq hle
  change (ha.subbundle.form.shift v a).Integral B (u.incl ≫ₐ aid P) at k
  simpa using k


theorem subbundle (h : v.Near A B) (ha : A.rep.Rational u) (hb : B.rep.Rational u) :
    v.Near ha.subbundle.form hb.subbundle.form := by
  obtain ⟨a, h₁⟩ := h.below ha hb
  obtain ⟨b, h₂⟩ := h.symm.below hb ha
  exact ⟨a, -b, h₁, by simpa using Form.shift_mono v h₂ (le_refl (-b))⟩

end Place.Near

namespace PatchEdges

variable {Y : Finset ι → Form P} {S : Finset ι}

theorem rational_iff (h : PatchEdges p Y) (S : Finset ι) (u : Sb P) :
    (Y S).rep.Rational u ↔ (Y ∅).rep.Rational u := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S _ ih => exact ((h S i).rational_iff u).symm.trans ih

theorem dReal (h : PatchEdges p Y)
    (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))
    (u : Sb P) :
    ((Y S).d u).toReal = ((Y ∅).d u).toReal +
      ∑ i ∈ S, (((Y {i}).d u).toReal - ((Y ∅).d u).toReal) := by
  by_cases h₀ : (Y ∅).rep.Rational u
  · have r T := (h.rational_iff T u).mpr h₀
    let Z T : Form u.obj := (r T).subbundle.form
    have hz : PatchEdges p Z := fun T i => (h T i).subbundle ..
    have e T : ((Y T).d u).toReal = (Z T).deg := by
      rw [Form.d, (r T).d_eq, EReal.toReal_coe]
      dsimp only [Z]
      rw [Bundle.deg_form]
      rfl
    simp_rw [e]
    exact hz.deg hc
  · have e T : (Y T).d u = ⊥ :=
      Bundle.d_eq_bot.mpr ((h.rational_iff T u).not.mpr h₀)
    simp [e]

/-- Additive change formula for degrees on the same cut. -/
theorem d (h : PatchEdges p Y)
    (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))
    (u : Sb P) (Δ : ι → ℝ)
    (hd : ∀ i ∈ S, (Y {i}).d u = (Y ∅).d u + (Δ i : EReal)) :
    (Y S).d u = (Y ∅).d u + ((∑ i ∈ S, Δ i : ℝ) : EReal) := by
  by_cases h₀ : (Y ∅).rep.Rational u
  · have q T : (((Y T).d u).toReal : EReal) = (Y T).d u :=
      EReal.coe_toReal (Bundle.d_ne_top (Y T).rep u)
        (Bundle.d_ne_bot.mpr ((h.rational_iff T u).mpr h₀))
    rw [← q S, ← q ∅, ← EReal.coe_add, h.dReal hc]
    congr 2
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [sub_eq_iff_eq_add', ← EReal.coe_eq_coe_iff, EReal.coe_add, q, q]
    exact hd i hi
  · have e T : (Y T).d u = ⊥ :=
      Bundle.d_eq_bot.mpr ((h.rational_iff T u).not.mpr h₀)
    rw [e, e, EReal.bot_add]

end PatchEdges


namespace Bundle

variable (X : R.Bundle) (x : ∀ i, (p i).Lat X) {S : Finset ι}
  (hc : (S : Set ι).Pairwise fun i j => (p i).Coprime (p j))

include hc

theorem deg_patch :
    (X.patch p x S).deg = X.deg + ∑ i ∈ S, ((x i).form.deg - X.deg) := by
  simpa only [patch_empty, patch_singleton, deg_form] using (X.patch_edges p x).deg hc

theorem d_patch (u : X.Cut) (Δ : ι → ℝ)
    (hd : ∀ i ∈ S, (x i).form.d u = X.form.d u + (Δ i : EReal)) :
    (X.patch p x S).d u = X.form.d u + ((∑ i ∈ S, Δ i : ℝ) : EReal) := by
  rw [← X.patch_empty p x]
  apply (X.patch_edges p x).d hc
  simpa only [patch_singleton, patch_empty] using hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
