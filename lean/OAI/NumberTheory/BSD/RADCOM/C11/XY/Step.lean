module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.PathRow
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Reading
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pic

/-! Cube comparison along a path. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]
variable (P : GaugeOp W I) (a : I → Γ) (w : I → ℤ)

local notation "Y" => mp I
local notation "X" => M.prod (mp I)

def increment : Line X :=
  family (path a w) theta - theta.pull (fst _ _ + (snd _ _ ≫ row 0 w)) -
  (leg a w 0).pull (snd _ _)

lemma increment_pic [CubeLaw] : (increment a w).pic = 0 := by
  rw [increment, family, leg, Line.pull_sub, pull_torLine, ← Line.pull_comp]
  rw [path_eq a, Hom.comp_add, comp_tors]
  simp only [map_add,map_sub,pic_Psum_add_left,pic_Psum_path,C11EC.P]
  abel

def restriction (r : Γ) : Y ⟶ X := Hom.pair (tor r) (𝟙 _)

lemma increment_at (r : Γ) :
    (increment a w).pull (restriction r) = leg (pathT a w r) w r - leg a w 0 := by
  rw [increment, restriction, Line.pull_sub, Line.pull_sub,
    family_path_at _ _ isTwist_theta, ← Line.pull_comp, Hom.comp_add]
  unfold leg
  rw [row_eq r]
  rfl

omit [Fintype I] in
lemma path_zero : pathT a w 0 = a := by simp

lemma exists_link [CubeLaw] :
    ∃ g, (increment a w).Frame g ∧ (restriction 0).comap g = 1 := by
  obtain ⟨g,hg,hu⟩ := Line.pic_eq_zero.mp (increment_pic a w)
  have h : (increment a w).Frame g := ⟨hg,hu⟩
  have k := h.pull (restriction 0)
  rw [increment_at,path_zero,sub_self] at k
  have m := h.mul (k.inv.pull (snd _ _))
  rw [neg_zero,Line.pull_zero,add_zero] at m
  refine ⟨_,m,?_⟩
  rw [map_mul]
  exact Ring.mul_inverse_cancel _ k.unit

abbrev walk := P.y ≫ row 0 w

lemma walk_add (r : Γ) : tor r + walk P w = P.y ≫ row r w := by
  rw [row_eq r,Hom.comp_add,comp_tor]

def liftLink (g : (X).Fn) (b : P.aff.Fn) :=
  (param P).comap g * (snd M _).comap b

lemma liftLink_at (g : (X).Fn) (b : P.aff.Fn) (r : Γ) :
    (atPoint (tor r)).comap (liftLink P g b) =
      P.y.comap ((restriction r).comap g) * b := by
  rw [liftLink, map_mul]; rfl

lemma liftLink_frame {g} (h : (increment a w).Frame g) {b} (k : P.LFrame (leg a w 0) b)
    (d : ℕ) :
    (actual P a w (d • theta) - canon (walk P w) d).Frame (liftLink P g b) := by
  have z := (h.pull (param P)).mul (k.pull (snd M _))
  rw [increment, Line.pull_sub, Line.pull_sub, ←Line.pull_comp, ←Line.pull_comp,
      ←Line.pull_comp] at z
  change ((actual P a w theta - theta.pull (shifted (walk P w))) - _ + _).Frame _ at z
  rw [show param P ≫ snd _ _ = snd _ _ ≫ P.y from rfl, sub_add_cancel] at z
  have e : actual P a w (d • theta) - canon (walk P w) d =
      actual P a w theta - theta.pull (shifted (walk P w)) := by
    simp only [actual,canon,family,Line.pull_add,← Line.pull_comp]
    rw [show param P ≫ fst _ _ = fst M P.aff from rfl]
    abel
  rw [e]
  exact z

lemma bridge [CubeLaw] :
    ∃ s, ∀ d : ℕ, (actual P a w (d • theta) - canon (walk P w) d).Frame s := by
  obtain ⟨_,h,_⟩ := exists_link a w
  exact ⟨_, liftLink_frame P a w h (P.lframe_spec _)⟩

lemma gen_walk [PathFacts] [CubeLaw] {d : ℕ} (hd : 1 ≤ d) :
    Generated (canon (walk P w) d) d := by
  obtain ⟨_,h⟩ := bridge P 0 w
  simpa only [Int.toNat_natCast] using
    (actual_generated P 0 w (twist_theta d) (by omega)).twist (h d)

end OAI.NumberTheory.BSD.RADCOM.C11.XY
