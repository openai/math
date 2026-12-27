module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Zones
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

/-!
# Baseline geometry of a mixed zone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Axes are named in a fixed zone, twists are controlled by row parameter. -/
abbrev NT {I : Type} (u : I → ℝ) (s : Finset ℝ) := Twist ↥s (Ctrl u Pole) (Ctrl u Seam)

variable {I J : Type}

namespace Dock

variable (R : Realization) (p : Dock)

lemma ref_nonneg : 0 ≤ R.ref := smul_nonneg R.b_pos.le Pole.H_nonneg

lemma F_nonneg : 0 ≤ F R := smul_nonneg R.b_pos.le (Pole.atBase_nonneg _)

lemma pole_le : p.pole R ≤ R.ref := by
  rw [pole_eq]
  exact (sub_le_self _ (smul_nonneg p.nonneg (F_nonneg R))).trans
    (smul_le_of_le_one_left (ref_nonneg R) p.right_le)

lemma width_ref : R.ref.width = R.b := by simp [Realization.ref]

@[simp] lemma width_F : (F R).width = R.b := by simp [F]

@[simp] lemma width_offset : (p.offset R).width = 0 := by
  simp [offset]

@[simp] lemma width_pole : (p.pole R).width = p.len * R.b := by
  simp [pole]

variable (u : I → ℝ) (k : I → Dock)

lemma len_expLin : ExpLin u (fun i => (k i).len) :=
  (ExpLin.const u 1).of_le' fun i => (abs_of_pos (k i).len_pos).le.trans (k i).len_le

lemma left_expLin : ExpLin u (fun i => (k i).left) :=
  (ExpLin.const u 1).of_le' fun i => (abs_of_nonneg (k i).nonneg).le.trans (k i).left_lt.le

lemma offset_controlled : Controlled u (fun i => (k i).offset R) :=
  (Controlled.const u _).smul (left_expLin u k)

lemma pole_controlled : Controlled u (fun i => (k i).pole R) :=
  ((Controlled.const u _).smul (len_expLin u k)).add (offset_controlled R u k)

/-- Bundled controlled families. -/
def lenC : Ctrl u ℝ := ⟨_, len_expLin u k⟩
def offsetC : Ctrl u Pole := ⟨_, offset_controlled R u k⟩
def poleC : Ctrl u Pole := ⟨_, pole_controlled R u k⟩

@[simp] lemma lenC_apply (i) : lenC u k i = (k i).len := rfl
@[simp] lemma offsetC_apply (i) : offsetC R u k i = (k i).offset R := rfl
@[simp] lemma poleC_apply (i) : poleC R u k i = (k i).pole R := rfl

end Dock

variable (R : Realization) (u : I → ℝ) (s : Finset ℝ)

/-- Empty word baseline twist. -/
def baseline (k : I → ℝ → Dock) : NT u s :=
  Twist.rectangle (fun a => Dock.poleC R u (fun i => k i a))

/-- Full-scale baseline. -/
abbrev reference : NT u s := Twist.base (Ctrl.const u R.ref)

variable (k : I → ℝ → Dock)

@[simp] lemma pole_baseline (a) :
    (baseline R u s k).pole a = Dock.poleC R u (fun i => k i a) := rfl

@[simp] lemma seam_baseline : (baseline R u s k).seam = 0 := rfl

lemma null_baseline : (baseline R u s k).Null := by simp [Twist.Null]

lemma baseline_le : baseline R u s k ≤ reference R u s :=
  ⟨fun a i => Dock.pole_le R (k i a), le_rfl⟩

lemma width_baseline (a : ↥s) : (baseline R u s k).width a =
    Dock.lenC u (fun i => k i a) * Ctrl.const u R.b := by
  ext i
  simp [baseline]

@[simp] lemma width_baseline_apply (a : ↥s) (i : I) :
    (baseline R u s k).width a i = (k i a).len * R.b := by
  simp [width_baseline]

lemma wide_baseline : (baseline R u s k).Wide :=
  .of_null (fun a _ b _ => null_baseline R u s k a b) (fun a _ i => by
    change 0 ≤ (baseline R u s k).width a i
    simpa using mul_nonneg (k i a).len_pos.le R.b_pos.le)

lemma baseline_congr (k' : I → ℝ → Dock) (h : ∀ i, ∀ a ∈ s, k i a = k' i a) :
    baseline R u s k = baseline R u s k' := by
  refine Twist.ext ?_ rfl
  funext a
  apply Ctrl.ext
  funext i
  simp [h i a a.property]

@[simp] lemma baseline_full :
    baseline R u s (fun _ _ => Dock.full) = reference R u s := by
  refine Twist.ext ?_ rfl
  funext a
  apply Ctrl.ext
  funext i
  exact Dock.full_pole R

lemma reindex_baseline {v : J → ℝ} (r : J → I) (hr : Lin v (u ∘ r)) :
    (baseline R u s k).reindex r hr = baseline R v s (k ∘ r) := by
  simp only [baseline, Twist.reindex_rectangle]
  rfl

lemma reindex_reference {v : J → ℝ} (r : J → I) (hr : Lin v (u ∘ r)) :
    (reference R u s).reindex r hr = reference R v s := by
  rw [← baseline_full, reindex_baseline, ← baseline_full]
  rfl

end BSD.P6.Motion

namespace BSD.P6.SplitZone

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Motion

variable {I J : Type} {u : I → ℝ} {s t w : Finset ℝ}
variable (h : SplitZone s t w)

section

variable {P S : Type} [AddCommGroup P] [PartialOrder P] [AddCommGroup S]
  [PartialOrder S] [SeamFlip S]

/-- Sum of twists in disjoint zones, with zero cross seams. -/
def glue (x : Twist ↥s P S) (y : Twist ↥t P S) : Twist ↥w P S :=
  x.extend (incZone h.sub_left) + y.extend (incZone h.sub_right)

variable (x x' : Twist ↥s P S) (y y' : Twist ↥t P S)

omit [PartialOrder P] in
lemma glue_comm : h.glue x y = h.symm.glue y x := add_comm ..

@[simp] lemma glue_zero :
    h.glue (P := P) (S := S) 0 0 = 0 := by simp [glue]

@[simp] lemma glue_add : h.glue (x+x') (y+y') = h.glue x y + h.glue x' y' := by
  simp only [glue, Twist.extend_add]
  abel

@[simp] lemma glue_neg : h.glue (-x) (-y) = -(h.glue x y) := by
  simp [glue, add_comm]

@[simp] lemma glue_sub : h.glue (x-x') (y-y') = h.glue x y - h.glue x' y' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, glue_add, glue_neg, ← sub_eq_add_neg]

lemma glue_mono [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] {x x' : Twist ↥s P S}
    {y y' : Twist ↥t P S} (hx : x ≤ x') (hy : y ≤ y') : h.glue x y ≤ h.glue x' y' :=
  add_le_add (Twist.extend_mono _ hx) (Twist.extend_mono _ hy)

@[simp] lemma pole_glue_left (a : ↥s) : (h.glue x y).pole (incZone h.sub_left a) = x.pole a := by
  have ha := Set.disjoint_left.mp h.range_disjoint (Set.mem_range_self a)
  rw [glue, Twist.pole_add, Pi.add_apply, Twist.pole_extend, Twist.pole_extend_outside _ _ ha,
    add_zero]

@[simp] lemma pole_glue_right (a : ↥t) : (h.glue x y).pole (incZone h.sub_right a) = y.pole a := by
  rw [h.glue_comm]; exact h.symm.pole_glue_left ..

lemma rectangle_glue (p : ↥w → P) :
    h.glue (S := S)
      (.rectangle (p ∘ incZone h.sub_left))
      (.rectangle (p ∘ incZone h.sub_right)) = .rectangle p := by
  refine Twist.ext ?_ ?_
  · funext a
    refine h.casesOnAxis a ?_ ?_
    · intro x; rw [pole_glue_left]; rfl
    · intro y; rw [pole_glue_right]; rfl
  · simp [glue]

@[simp] lemma glue_base (r : P) :
    h.glue (S := S) (.base r) (.base r) = .base r := h.rectangle_glue (fun _ => r)

lemma glue_boxplus (r : P) :
    h.glue x y = (x.inflate r (incZone h.sub_left)).boxplus r
      (y.inflate r (incZone h.sub_right)) := by
  have hg := h.glue_sub x (.base r) y (.base r)
  rw [glue_base] at hg
  rw [Twist.boxplus, Twist.inflate, Twist.inflate, ← sub_add_cancel (h.glue x y) (.base r), ← hg,
    glue]
  abel

lemma glue_ref (r : P) : h.glue x (.base r) = x.inflate r (incZone h.sub_left) := by
  rw [h.glue_boxplus x _ r]
  simp

@[simp] lemma restrict_glue_left :
    (h.glue x y).restrict (incZone h.sub_left) = x := by
  rw [h.glue_boxplus x y 0]
  exact Twist.boxplus_restrict_inflate _ _ _ _ _ h.range_disjoint

@[simp] lemma restrict_glue_right :
    (h.glue x y).restrict (incZone h.sub_right) = y := by
  rw [h.glue_comm]; exact h.symm.restrict_glue_left ..

lemma glue_assoc {s' t' : Finset ℝ} (hs : SplitZone s' t' s) {v}
    (h' : SplitZone s' v w) (hv : SplitZone t' t v)
    (x : Twist ↥s' P S) (y : Twist ↥t' P S) (z : Twist ↥t P S) :
    h.glue (hs.glue x y) z = h'.glue x (hv.glue y z) := by
  simp [glue, add_assoc]

end

lemma glue_reindex {v : J → ℝ} (x : NT u s) (y : NT u t) (r : J → I)
    (hr : Lin v (u ∘ r)) :
    (h.glue x y).reindex r hr = h.glue (x.reindex r hr) (y.reindex r hr) := by
  simp [glue]

lemma glue_eval (x : NT u s) (y : NT u t) (i : I) :
    (h.glue x y).eval i = h.glue (x.eval i) (y.eval i) := by
  simp [glue]

variable (u) (R : Realization)

lemma glue_baseline (k : I → ℝ → Dock) :
    h.glue (baseline R u s k) (baseline R u t k) = baseline R u w k :=
  h.rectangle_glue (fun a => Dock.poleC R u (fun i => k i a))

lemma glue_reference :
    h.glue (reference R u s) (reference R u t) = reference R u w :=
  h.glue_base _

end BSD.P6.SplitZone

end OAI.NumberTheory.BirchSwinnertonDyer
