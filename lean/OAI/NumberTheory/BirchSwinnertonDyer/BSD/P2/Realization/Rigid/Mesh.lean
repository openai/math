module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Rims
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Orbit

/-!
# Approximation on the lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)

open Real P3.Support
local notation "B" => R.W.arch.ball
local notation "L" => R.W.incl

private theorem snap (T) (hT : R.grid.Good T) {r : ℝ} (hr : 0 ≤ r) (hb : T ≤ B r) :
    ∃ S, R.grid.a.Exact S ∧ S.image L ≤ B (r+1) ∧
      T ≤ S.image L + B 1 ∧ S.image L ≤ T + B 1 := by
  let S := (T + B 1).preimage L
  have h : R.grid.a.Trace S := by
    simpa using! hT.close (n := 1) one_pos 1
  have hl : S ≤ (B (r+1)).preimage L :=
    Part.preimage_mono _ ((add_le_add hb le_rfl).trans (R.W.arch.gauge.add_ball hr zero_le_one))
  refine ⟨S, ?_, Part.image_le_iff_le_preimage.mpr hl, ?_,
    Part.image_le_iff_le_preimage.mpr le_rfl⟩
  · rw [← inf_eq_right.mpr hl]
    exact (R.grid.exact_ball (r+1)).inf h
  · simpa using! R.grid.round_mesh (n := 1) one_pos T

private theorem finite (S) {r : ℝ} (hb : Part.image S L ≤ B r) : h S ⊥ ≠ ∞ := by
  have d := R.V_discrete .base (show (1:ℝ)/2 < 1 by norm_num)
  rw [← d, ← h_image]
  exact ne_top_of_le_ne_top (shrink_fee R r) (h_mono_left hb _)

private theorem trim {P} (p : Test R P) {a} (ha : 0 < a) :
    ∃ A ≤ R.W.arch.dilate a P,
      CutBounded R A ∧ A ≤ B (a*2) ∧
      h (R.W.arch.dilate a P) (B 8) ≤ h A (B 8) + 1 := by
  obtain ⟨X,e,c⟩ := p.exhaust
  have b := R.W.arch.dilate_mono a p.1
  rw [Ban.dilate_ball _ ha.le] at b
  have f : h (R.W.arch.dilate a P) (B 8) ≠ ∞ :=
    ne_top_of_le_ne_top (shrink_fee R (a*2))
      (h_mono b (R.W.arch.gauge.ball_mono (by norm_num)))
  have : h (R.W.arch.dilate a P) (B 8) <
      ⨆ r, h (R.W.arch.dilate a (X r)) (B 8) + 1 := by
    refine lt_of_lt_of_eq (ENNReal.lt_add_right f one_ne_zero) ?_
    rw [e, Ban.dilate, Part.image_iSup, h_iSup, ENNReal.iSup_add]
    rfl
  obtain ⟨r,l⟩ := lt_iSup_iff.mp this
  have sub := R.W.arch.dilate_mono a ((le_iSup X r).trans_eq e.symm)
  exact ⟨_,sub,(c r).dilate ha, sub.trans b,l.le⟩

private theorem boundS (S) (Z : R.W.arch.Space) (hz : PathStable Z) :
    h (Part.image S L) Z.part ≤
      h (Part.image S L) (Z.part + B 10) + h (B 10) (B (1/2)) := by
  rw [h_image, ← round_eq hz (show (1:ℝ)/2<1 by norm_num), ← h_image]
  refine (h_triangle ..).trans (add_le_add le_rfl ?_)
  simpa using h_add_add_le Z.part (B 10) Z.part (B (1/2))

private theorem near {A} (c : CutBounded R A) {r : ℝ} (hr : 0 ≤ r) (b : A ≤ B r) :
    ∃ S, R.grid.a.Exact S ∧ S.image L ≤ B (r+1+1) ∧
      R.W.arch.gauge.Prec A (S.image L) 2 ∧ R.W.arch.gauge.Prec (S.image L) A 2 := by
  obtain ⟨T,hT,bT,y,z⟩ := c.table hr b one_pos
  obtain ⟨S,hS,bS,l,r⟩ := snap R _ hT (by linarith : 0 ≤ r+1) bT
  refine ⟨S,hS,bS,?_,?_⟩
  · rw [← one_add_one_eq_two]
    exact y.trans (.of_le_ball zero_le_one l)
  · rw [← one_add_one_eq_two]
    exact (Balls.Prec.of_le_ball zero_le_one r).trans z

private theorem forward {A C} (p : R.W.arch.gauge.Prec A C 2) :
    h A (B 8) ≤ 2 + h C ⊥ := by
  refine (h_triangle _ (C + B 2) _).trans (add_le_add (by simpa using p.le) ?_)
  have : h (B 2) (B 8) = 0 :=
    h_eq_zero.mpr (R.W.arch.gauge.ball_mono (by norm_num))
  simpa [this] using h_add_add_le C (B 2) ⊥ (B 8)

private theorem reverse {A C} (p : R.W.arch.gauge.Prec C A 2) (Z : R.W.arch.Space) :
    h C (Z.part + B 10) ≤ 2 + h A (Z.part + B 8) := by
  refine (h_triangle _ (A + B 2) _).trans (add_le_add (by simpa using p.le) ?_)
  have le : Z.part + B 8 + B 2 ≤ Z.part + B 10 := by
    rw [add_assoc, show (10:ℝ)=8+2 by norm_num]
    exact add_le_add le_rfl (R.W.arch.gauge.add_ball (by norm_num) (by norm_num))
  apply (h_anti_right _ le).trans
  simpa using h_add_add_le A (B 2) (Z.part + B 8) (B 2)

variable [R.World]

theorem mesh :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {t : ℝ}, 0 ≤ t → ∀ {P}, Test R P →
      ∃ S, Fragment R t S ∧
        h P (R.W.arch.ball (Real.exp (-t))) ≤ h S ⊥ + C ∧
        ∀ Z : R.W.arch.Space, PathStable Z →
          h S Z.part ≤ h P (Z.part + R.W.arch.ball (Real.exp (-t))) + C := by
  let fee := h (B 10) (B (1/2))
  refine ⟨2 + 1 + 1 + fee, ENNReal.add_ne_top.mpr ⟨by norm_num, shrink_fee _ _⟩, ?_⟩
  intro t ht P p
  let a := 8*exp t
  have ha : 0 < a := by unfold a; positivity
  have eq : a*exp (-t) = 8 := by unfold a; rw [mul_assoc, ← exp_add]; simp
  obtain ⟨A,sub,c,b,l⟩ := trim R p ha
  obtain ⟨S,hS,bS,y,z⟩ := near R c (by positivity : 0 ≤ a*2) b
  obtain ⟨T,le,hT,cost,orbit⟩ := sub_orbit R S hS (finite R S bS)
  have le' := Part.image_mono L le
  refine ⟨_,⟨⟨_,hT,rfl⟩, le'.trans (bS.trans (R.W.arch.gauge.ball_mono ?_)), orbit⟩,?_,?_⟩
  · unfold a
    linarith [add_one_le_exp t]
  · rw [← R.W.arch.h_dilate P _ ha.ne', Ban.dilate_ball _ ha.le, eq, h_image_bot]
    have k := forward R y
    rw [h_image_bot] at k
    refine l.trans ((add_le_add (k.trans (add_le_add le_rfl cost)) le_rfl).trans ?_)
    rw [← add_assoc _ _ fee]
    apply le_add_right
    exact le_of_eq (by ac_rfl)
  · intro Z hz
    rw [← R.W.arch.h_dilate P _ ha.ne', Ban.dilate_add,
      Z.dilate_part ha.ne', Ban.dilate_ball _ ha.le, eq]
    refine (h_mono_left le' _).trans ((boundS R _ Z hz).trans
      ((add_le_add (reverse R z Z) le_rfl).trans ?_))
    rw [← add_assoc _ _ fee, add_comm 2]
    exact add_le_add (add_le_add (h_mono_left sub _) (le_add_right (le_add_right le_rfl))) le_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
