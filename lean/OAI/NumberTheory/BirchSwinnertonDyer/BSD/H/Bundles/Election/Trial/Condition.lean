module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Conditioning a trial
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Trial

variable {P : Setup} (t : Trial P) {X Y Z : P.R}

/-! ## Adjustments by trial cuts -/

def bump (x : P.Mark X) (p : Tilt (t.Cut X)) (r : ℝ) : Angle P (t.J ⊗ X) :=
  (t.g.times x).bump (p.via t.lift) r

theorem bump_push (x : P.Mark X) (p : Tilt (t.Cut X)) (r : ℝ) (y : P.Mark Y) (a) :
    (t.bump (P.mul x y) (p.via (t.c.left Y)) r).d (a.push (P.F.map (α_ t.J X Y).hom)) =
      ((t.bump x p r).times y).d a := by
  refine Angle.invariant (g := (t.bump x p r).times y)
    (h := t.bump (P.mul x y) (p.via (t.c.left Y)) r)
    (P.D.alpha t.g.mark x y) ?_ rfl a
  simp only [bump, Angle.bump, Angle.times, Tilt.via_append, Tilt.via_via,
    Function.comp_def, Cyl.left_assoc, t.lift_left]

theorem bump_rat (x : P.Mark X) (p : Tilt (t.Cut X)) (r : ℝ) (a) :
    (t.bump x p r).d.Rat (t.lift a) ↔ (((t.d x).tilt p).tax r).Rat a := by
  simp only [bump, Angle.bump_d, Degree.tax_rat, Degree.tilt_rat, t.rat]

private theorem score_lift (p : Tilt (t.Cut X)) (a) :
    (p.via t.lift).score (t.lift a) =
      p.score a + p.weight * (size t.l * P.m X) := by
  induction p with
  | nil => simp
  | cons i p ih =>
    simp only [Tilt.via_cons,Tilt.score_cons,ih,Tilt.weight_cons,← lift_inf,size_lift]
    ring

private theorem bump_val (x : P.Mark X) (p : Tilt (t.Cut X)) (r : ℝ)
    {a} (ha : (((t.d x).tilt p).tax r).Rat a) :
    (t.bump x p r).d.val (t.lift a) =
      (((t.d x).tilt p).tax r).val a +
      ((t.g.times x).d.val (t.lift ⊥) + (p.weight - r) * (size t.l * P.m X)) := by
  rw [Degree.tax_rat, Degree.tilt_rat] at ha
  have h := (t.rat _ _).mp ha
  rw [bump, Angle.bump_d, Degree.tax_val _ _ (h.tilt _), Degree.tax_val _ _ (ha.tilt _),
    Degree.tilt_val _ _ h, Degree.tilt_val _ _ ha, val _ _ ha, size_lift, score_lift]
  ring

theorem bump_diff (x : P.Mark X) (p : Tilt (t.Cut X)) (r : ℝ)
    {a b} (ha : (((t.d x).tilt p).tax r).Rat a) (hb : (((t.d x).tilt p).tax r).Rat b) :
    (t.bump x p r).d.val (t.lift a) - (t.bump x p r).d.val (t.lift b) =
      (((t.d x).tilt p).tax r).val a - (((t.d x).tilt p).tax r).val b := by
  rw [bump_val _ _ _ _ ha, bump_val _ _ _ _ hb, add_sub_add_right_eq_sub]

theorem bump_band (x : P.Mark X) (p : Tilt (t.Cut X)) (r : ℝ) {a b e}
    (h : (((t.d x).tilt p).tax r).Band a b e) :
    (t.bump x p r).d.Band (t.lift a) (t.lift b) e where
  le := t.lift_le_iff.mpr h.le
  low := (t.bump_rat ..).mpr h.low
  high := (t.bump_rat ..).mpr h.high
  center := by rw [← sub_eq_zero, t.bump_diff x p r h.low h.high, h.center, sub_self]
  bound z h₁ h₂ hz := by
    obtain ⟨z,rfl⟩ := t.lift_onto ((t.lo _).trans h₁) (h₂.trans (t.hi _))
    rw [lift_le_iff] at h₁ h₂
    rw [bump_rat] at hz
    rw [size_lift, size_lift, size_lift, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
      t.bump_diff x p r h.high hz, t.bump_diff x p r hz h.low]
    exact h.bound z h₁ h₂ hz

def axis {B : P.R} (b : P.Mark B) (p : Tilt (t.Cut B)) (x : P.Mark X) :
    Degree (t.Cut (B ⊗ X)) :=
  (t.d (P.mul b x)).tilt (p.via (t.c.left X))

/-- One possible conditioning step, on axis `B` with extra tilt `p`. -/
structure Step {B : P.R} (b : P.Mark B) (p : Tilt (t.Cut B)) where
  low : t.Cut B
  high : t.Cut B
  lt : low < high
  r : ℝ
  band : (((t.d b).tilt p).tax r).Band low high t.err

namespace Step

variable {t} {B : P.R} {b : P.Mark B} {p : Tilt (t.Cut B)} (k : Step t b p)

abbrev new : Trial P where
  J := t.J ⊗ B
  g := t.bump b p k.r
  l := t.lift k.low
  u := t.lift k.high
  lt := lt_of_le_not_ge (t.lift_le_iff.mpr k.lt.le)
    (fun h ↦ k.lt.not_ge (t.lift_le_iff.mp h))
  err := t.err
  err_pos := t.err_pos
  err_le := t.err_le
  band := t.bump_band b p k.r k.band

theorem mass : k.new.m = size k.high - size k.low := by
  change size (t.lift _) - size (t.lift _) = _
  rw [size_lift, size_lift, add_sub_add_right_eq_sub]

abbrev L (X : P.R) := t.c.left X k.low
abbrev U (X : P.R) := t.c.left X k.high

theorem le (X : P.R) : k.L X ≤ k.U X := t.c.left_mono X k.lt.le

def rot (a : k.new.Cut X) : P.Cut (t.J ⊗ B ⊗ X) :=
  (k.new.lift a).push (P.F.map (α_ t.J B X).hom)

theorem rot_le {a b' : k.new.Cut X} :
    k.rot a ≤ k.rot b' ↔ a ≤ b' := by
  rw [rot, rot, Subobject.push_le_push_iff, lift_le_iff]

theorem rot_inj : Function.Injective (k.rot (X := X)) :=
  fun _ _ h ↦ le_antisymm (k.rot_le.mp h.le) (k.rot_le.mp h.ge)

theorem rot_bot (X : P.R) : k.rot (⊥ : k.new.Cut X) = t.lift (k.L X) := by
  rw [rot, lift_bot]
  exact t.lift_left k.low X

theorem rot_top (X : P.R) : k.rot (⊤ : k.new.Cut X) = t.lift (k.U X) := by
  rw [rot, lift_top]
  exact t.lift_left k.high X

theorem rot_onto {z : t.Cut (B ⊗ X)} (h : k.L X ≤ z) (h' : z ≤ k.U X) :
    ∃ a, k.rot a = t.lift z := by
  rw [← t.lift_le_iff, ← k.rot_bot, rot, Subobject.push_le_iff_le_pull, lift_bot] at h
  rw [← t.lift_le_iff, ← k.rot_top, rot,
    ← Subobject.pull_le_pull_iff (P.F.map (α_ t.J B X).hom),
    Subobject.pull_push_of_mono, lift_top] at h'
  obtain ⟨a,ha⟩ := k.new.lift_onto h h'
  exact ⟨a, by rw [rot, ha, Subobject.push_pull_of_epi]⟩

theorem rot_maps (a : k.new.Cut X) (b' : k.new.Cut Y) (f : X ⟶ Y) :
    Subobject.MapsTo (P.F.map (t.J ◁ B ◁ f)) (k.rot a) (k.rot b') ↔
      Subobject.MapsTo (k.new.M.map f) a b' := by
  rw [rot, rot, Subobject.MapsTo, ← Subobject.push_comp, ← P.F.map_comp,
    ← associator_naturality_right, P.F.map_comp, Subobject.push_comp,
    Subobject.push_le_push_iff]
  exact k.new.lift_maps a b' f

def turn (z : t.Cut (B ⊗ X)) (Y : P.R) : t.Cut (B ⊗ X ⊗ Y) :=
  (t.c.left Y z).push (t.M.map (α_ B X Y).hom)

theorem rot_left {a : k.new.Cut X} {z} (h : k.rot a = t.lift z) (Y : P.R) :
    k.rot (k.new.c.left Y a) = t.lift (turn z Y) := by
  rw [turn, ← t.lift_push, ← t.lift_left, ← h, rot, rot, ← k.new.lift_left,
    Cyl.left_push]
  simp only [← Subobject.push_comp, ← P.F.map_comp, Category.assoc]
  rw [pentagon]

def bar (z : t.Cut (B ⊗ X)) : t.Cut (B ⊗ X) := k.L X ⊔ (k.U X ⊓ z)

theorem bar_lo (z : t.Cut (B ⊗ X)) : k.L X ≤ k.bar z := le_sup_left

theorem bar_hi (z : t.Cut (B ⊗ X)) : k.bar z ≤ k.U X :=
  sup_le (k.le X) inf_le_left

private theorem absorb {Λ : Type*} [Lattice Λ] [IsModularLattice Λ]
    {l L U u : Λ} (h : l ≤ L) (i : L ≤ U) (j : U ≤ u) (w : Λ) :
    L ⊔ U ⊓ w = L ⊔ U ⊓ (l ⊔ u ⊓ w) := by
  rw [inf_comm U (l ⊔ _), sup_inf_assoc_of_le _ (h.trans i), ← sup_assoc,
    sup_of_le_left h, inf_comm _ U, ← inf_assoc, inf_of_le_left j]

theorem rot_old (a : P.Cut X) :
    k.rot (k.new.old a) = t.lift (k.bar (t.c.right B (t.old a))) := by
  rw [rot, lift_old, Subobject.push_sup, Cyl.rect, Subobject.push_inf]
  have h := t.lift_left k.low X
  have i := t.lift_left k.high X
  rw [h, i, Cyl.right_assoc, right_old, bar, lift_sup, lift_inf, lift_old, Cyl.rect]
  exact absorb (t.lo _) (t.lift_le_iff.mpr (k.le X)) (t.hi _) _

/-! ## Grading -/

/-- Grade of a cut on the product by the conditioning step. -/
def grade (z : t.Cut (B ⊗ X)) : k.new.Cut X :=
  (k.rot_onto (k.bar_lo z) (k.bar_hi z)).choose

theorem rot_grade (z : t.Cut (B ⊗ X)) :
    k.rot (k.grade z) = t.lift (k.bar z) :=
  (k.rot_onto (k.bar_lo z) (k.bar_hi z)).choose_spec

theorem grade_mono : Monotone (k.grade (X := X)) := by
  intro z z' h
  rw [← k.rot_le, rot_grade, rot_grade, lift_le_iff]
  exact sup_le_sup le_rfl (inf_le_inf le_rfl h)

private theorem size_change {a a' : k.new.Cut X} {z z'}
    (h : k.rot a = t.lift z) (h' : k.rot a' = t.lift z') :
    size a - size a' = size z - size z' := by
  have e := congrArg₂ (· - ·) (congrArg size h) (congrArg size h')
  simpa only [rot, size_push_of_mono, k.new.size_lift a, k.new.size_lift a',
    t.size_lift, add_sub_add_right_eq_sub] using e

theorem size_grade_bar (z : t.Cut (B ⊗ X)) :
    size (k.grade z) = size (k.bar z) - size (k.L X) := by
  simpa only [size_bot, sub_zero] using k.size_change (k.rot_grade z) (k.rot_bot X)

theorem size_grade (z : t.Cut (B ⊗ X)) :
    size (k.grade z) = size (k.U X ⊓ z) - size (k.L X ⊓ z) := by
  rw [size_grade_bar, bar]
  have h := size_inf_add_size_sup (k.L X) (k.U X ⊓ z)
  rw [← inf_assoc, inf_of_le_left (k.le X)] at h
  linarith only [h]

private theorem left_maps (z : t.Cut B) (f : X ⟶ Y) :
    Subobject.MapsTo (t.M.map (B ◁ f)) (t.c.left X z) (t.c.left Y z) := by
  simpa only [id_tensorHom] using t.c.left_maps f (f := 𝟙 B) (a := z) (b := z)
    (by rw [t.M.map_id]; exact .id z)

theorem grade_maps {z : t.Cut (B ⊗ X)} {z' : t.Cut (B ⊗ Y)} {f : X ⟶ Y}
    (h : Subobject.MapsTo (t.M.map (B ◁ f)) z z') :
    Subobject.MapsTo (k.new.M.map f) (k.grade z) (k.grade z') := by
  rw [← rot_maps, rot_grade, rot_grade, lift_maps]
  exact (left_maps k.low f).sup ((left_maps k.high f).inf h)

theorem turn_bar (z : t.Cut (B ⊗ X)) (Y : P.R) :
    turn (k.bar z) Y = k.bar (turn z Y) := by
  simp only [turn, bar, L, U, Cyl.left_sup, Cyl.left_inf, Subobject.push_sup,
    Subobject.push_inf, Cyl.left_assoc]

theorem grade_turn (z : t.Cut (B ⊗ X)) (Y : P.R) :
    k.grade (turn z Y) = k.new.c.left Y (k.grade z) := by
  apply k.rot_inj
  rw [rot_grade, rot_left k (k.rot_grade z), turn_bar]

/-- Grade of a cylinder. -/
def dot (a : t.Cut X) : k.new.Cut X :=
  k.grade (t.c.right B a)

theorem dot_mono : Monotone (k.dot (X := X)) :=
  k.grade_mono.comp (t.c.right_mono B)

theorem dot_old (a : P.Cut X) : k.dot (t.old a) = k.new.old a := by
  apply k.rot_inj
  rw [dot, rot_grade, rot_old]

theorem dot_pull (f : X ⟶ Y) (a : t.Cut Y) :
    k.dot (a.pull (t.M.map f)) ≤ (k.dot a).pull (k.new.M.map f) := by
  rw [dot, dot, Cyl.right_pull, ← Subobject.push_le_iff_le_pull]
  exact k.grade_maps (.pull _ _)

theorem dot_left (Y : P.R) (a : t.Cut X) :
    k.dot (t.c.left Y a) = k.new.c.left Y (k.dot a) := by
  rw [dot, dot, ← grade_turn, turn, Cyl.middle_assoc]

/-! ## Degree increments -/

theorem low_rat : (t.d b).Rat k.low := by simpa using k.band.low

theorem high_rat : (t.d b).Rat k.high := by simpa using k.band.high

theorem L_rat (x : P.Mark X) : (t.axis b p x).Rat (k.L X) :=
  (t.rat_left b x k.low_rat).tilt _

theorem U_rat (x : P.Mark X) : (t.axis b p x).Rat (k.U X) :=
  (t.rat_left b x k.high_rat).tilt _

private theorem deg_rot (x : P.Mark X) (a) :
    (k.new.g.times x).d (k.new.lift a) =
      (t.bump (P.mul b x) (p.via (t.c.left X)) k.r).d (k.rot a) :=
  (t.bump_push b p k.r x (k.new.lift a)).symm

theorem grade_rat_iff (x : P.Mark X) (z : t.Cut (B ⊗ X)) :
    (k.new.d x).Rat (k.grade z) ↔ (t.axis b p x).Rat (k.bar z) := by
  rw [rat, Degree.Rat, k.deg_rot, k.rot_grade, ← Degree.Rat, bump_rat, Degree.tax_rat]
  rfl

theorem bar_rat (x : P.Mark X) {z} (h : (t.axis b p x).Rat z) :
    (t.axis b p x).Rat (k.bar z) :=
  (k.L_rat x).sup ((k.U_rat x).inf h)

theorem grade_rat (x : P.Mark X) {z} (h : (t.axis b p x).Rat z) :
    (k.new.d x).Rat (k.grade z) :=
  (k.grade_rat_iff x z).mpr (k.bar_rat x h)

private theorem deg_val_rot (x : P.Mark X) (a) :
    (k.new.g.times x).d.val (k.new.lift a) =
      (t.bump (P.mul b x) (p.via (t.c.left X)) k.r).d.val (k.rot a) := by
  rw [Degree.val, Degree.val, k.deg_rot]

theorem val_grade (x : P.Mark X) {z} (h : (t.axis b p x).Rat z) :
    (t.axis b p x).val (k.bar z) - (t.axis b p x).val (k.L X) =
      (k.new.d x).val (k.grade z) + k.r * size (k.grade z) := by
  rw [k.new.val x (k.grade_rat x h), k.deg_val_rot, k.deg_val_rot, rot_grade, rot_bot,
    t.bump_diff (P.mul b x) (p.via (t.c.left X)) k.r
      ((k.bar_rat x h).tax k.r) ((k.L_rat x).tax k.r), ← axis,
    Degree.tax_val _ _ (k.bar_rat x h), Degree.tax_val _ _ (k.L_rat x), size_grade_bar]
  ring

theorem increment (x : P.Mark X) {z} (h : (t.axis b p x).Rat z) :
    (t.axis b p x).val (k.U X ⊓ z) - (t.axis b p x).val (k.L X ⊓ z) ≤
      (k.new.d x).val (k.grade z) + k.r * size (k.grade z) := by
  have g := Degree.val_super (k.L_rat x) ((k.U_rat x).inf h)
  rw [← inf_assoc, inf_of_le_left (k.le X)] at g
  rw [← k.val_grade x h, bar]
  linarith only [g]

end Step
end Trial
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
