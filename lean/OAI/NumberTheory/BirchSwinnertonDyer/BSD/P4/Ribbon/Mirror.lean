module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ghost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize

/-!
# Geometry of mirror rectangles, and control of reset fees

`r.mirror v` gives the canonical rectangle for computing the band
at v: all active leaves reset to critical (at a spare place), then
forgotten. Dummy windows and scale standardized. Ribbons sharing
this mirror will have **literal equality** of bands at v.

As a separate lemma on controls, reset places are automatically
bounded unless reset is vacuous; so with controlled geometry we
get all reset fees controlled.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 P3.Stars

section

variable (X Y : Ribbon)

/-- Coordinates retained for rectangle comparison. -/
@[instance_reducible]
def pane : Ribbon :=
  { star := ⟨{X.star.root}, X.star.root, by simp, fun _ _ => 0⟩
    base := X.base
    coeff := X.coeff
    scale := 1 }



@[simp] lemma root_pane : X.pane.star.root = X.star.root := rfl
@[simp] lemma face_pane : X.pane.star.face = {X.star.root} := rfl
@[simp] lemma leaves_pane : X.pane.leaves = ∅ := by simp [leaves]
@[simp] lemma coeff_pane : X.pane.coeff = X.coeff := rfl
@[simp] lemma base_pane : X.pane.base = X.base := rfl
@[simp] lemma scale_pane : X.pane.scale = 1 := rfl
@[simp] lemma width_pane : X.pane.width = X.width := rfl
@[simp] lemma pane_pane : X.pane.pane = X.pane := rfl

lemma pane_iff : X.pane = Y.pane ↔ X.star.root = Y.star.root ∧ X.base = Y.base ∧ X.coeff = Y.coeff :=
  ⟨by
      intro e
      change X.pane.star.root = Y.pane.star.root ∧ X.pane.base = Y.pane.base ∧ X.pane.coeff = Y.pane.coeff
      rw [e]
      simp,
    fun ⟨a,b,c⟩ => by simp [pane,a,b,c]⟩

lemma live_pane (d) : X.pane.live d ⊆ X.live d :=
  fun _ h => h.imp_left (fun hi => Finset.singleton_subset_iff.mpr X.star.root_mem hi)

lemma no_leaf_pane (i) : ¬ X.pane.star.Leaf i := by simp [Aster.Leaf]

lemma critical_pane : X.pane.Critical := by
  intro i hi
  rw [leaves_pane] at hi
  simp at hi

lemma Restrict.pane : Restrict X.pane X :=
  ⟨Aster.le_root (Finset.singleton_subset_iff.mpr X.star.root_mem) rfl
    (fun i h => (X.no_leaf_pane i h).elim), rfl, rfl, le_rfl⟩


lemma Restrict.rectangle_pane : Restrict X.rectangle X.pane :=
  ⟨Aster.le_root (X.face_rectangle.subset) rfl
    (fun i h => by simp at h), rfl, rfl, le_rfl⟩

lemma Good.pane {X : Ribbon} {d s} (h : X.Good d s) (p : X.Passive) :
    X.pane.Good d s :=
  h.of (X.live_pane _) (fun i hi => (X.no_leaf_pane i hi).elim)
    (fun i hi => p i (by simpa using hi)) one_pos

variable (v : Place ℚ)

/-- Canonical rectangle for the band at v. -/
@[instance_reducible] def mirror : Ribbon := (X.adjust v.spare).pane

@[simp] lemma root_mirror : (X.mirror v).star.root = X.star.root := rfl
@[simp] lemma face_mirror : (X.mirror v).star.face = {X.star.root} := rfl
@[simp] lemma leaves_mirror : (X.mirror v).leaves = ∅ := leaves_pane _
@[simp] lemma coeff_mirror : (X.mirror v).coeff = X.coeff := rfl
lemma base_mirror (i : ℝ) : (X.mirror v).base i =
    X.base i + (X.target i - X.width i) • Pole.atBase v.spare := rfl
@[simp] lemma scale_mirror : (X.mirror v).scale = 1 := rfl
@[simp] lemma width_mirror : (X.mirror v).width = X.target := width_reset ..
@[simp] lemma pane_mirror : (X.mirror v).pane = X.mirror v := rfl

lemma mirror_iff : X.mirror v = Y.mirror v ↔ X.star.root = Y.star.root ∧
    (X.adjust v.spare).base = (Y.adjust v.spare).base ∧ X.coeff = Y.coeff :=
  pane_iff ..


lemma live_mirror (d) : (X.mirror v).live d ⊆ X.live d :=
  (live_pane ..).trans (live_reset _ _ _ X.target_outside).subset

@[simp] lemma mirror_pane : X.pane.mirror v = X.pane := by
  rw [mirror,X.critical_pane.adjust,pane_pane]

@[simp] lemma mirror_mirror (w) : (X.mirror v).mirror w = X.mirror v := mirror_pane ..

lemma mirror_ghost (s) :
    (X.ghost v s).mirror v = X.mirror v :=
  by have e := congrArg pane (X.rectangle_adjust_ghost v s); exact e

lemma mirror_keep (s : Set ℝ)
    (h : ∀ i ∈ X.leaves, i ∉ s → X.width i = (X.star.spoke i).mass) :
    (X.keep s).mirror v = X.mirror v := by
  simpa only [ghost,X.patch_self _ h] using X.mirror_ghost v s

variable {X Y}

lemma Good.mirror {d s} (h : X.Good d s) : (X.mirror v).Good d s :=
  (h.adjust _).pane ((X.critical_adjust _).passive (h.adjust _))


lemma mirror_of_target (hr : X.star.root = Y.star.root)
    (hb : X.base = Y.base) (ht : X.target = Y.target) (hc : X.coeff = Y.coeff) :
    X.mirror v = Y.mirror v := by
  refine (mirror_iff ..).mpr ⟨hr,funext fun i => ?_,hc⟩
  simp [base_reset,hb,width,ht]

lemma Restrict.mirror (h : Restrict X Y) (hb : X.base = Y.base)
    (old : ∀ i ∈ X.leaves, X.star.spoke i = Y.star.spoke i)
    (fresh : ∀ i ∈ Y.leaves, i ∉ X.leaves → Y.width i = (Y.star.spoke i).mass) :
    X.mirror v = Y.mirror v := by
  refine mirror_of_target v h.root hb (funext fun i => ?_) h.coeff
  by_cases hi : i ∈ X.leaves
  · rw [X.target_leaf hi,Y.target_leaf (h.leaves hi),old i hi]
  have w : X.width i = Y.width i := by simp [width,hb]
  rw [X.target_off hi, w]
  by_cases hi' : i ∈ Y.leaves
  · rw [Y.target_leaf hi',fresh i hi' hi]
  rw [Y.target_off hi']

lemma Reset.target {p} (h : Reset X Y p) : X.target = Y.target := by
  funext i
  by_cases hi : i ∈ X.leaves
  · rw [X.target_leaf hi,Y.target_leaf (h.leaves ▸ hi),h.star]
  · rw [X.target_off hi, Y.target_off (h.leaves ▸ hi)]
    simp [width,h.fixed i hi]

lemma Reset.mirror (h : Reset X Y v.spare) : X.mirror v = Y.mirror v := by
  refine (mirror_iff ..).mpr ⟨by rw [h.star],funext fun i => ?_,h.coeff⟩
  simp only [base_reset,h.shift,h.target,add_assoc,← add_smul]
  congr 2
  abel


variable (X)

lemma target_le_raised (hp : 0 ≤ X.scale) : X.target ≤ X.raised := by
  intro i
  by_cases hi : i ∈ X.leaves
  · rw [X.target_leaf hi,X.raised_leaf hi]
    exact le_max_of_le_right (le_add_of_nonneg_right hp)
  · rw [X.target_off hi,X.raised_off hi]

lemma Restrict.adjust_raise (hp : 0 ≤ X.scale) :
    Restrict (X.adjust v) (X.raise v) := by
  refine ⟨le_rfl,rfl,rfl,?_⟩
  simpa using (X.adjust v).le_reset v (b := X.raised) (by simpa using X.target_le_raised hp)

lemma Restrict.mirror_raise (hp : 0 ≤ X.scale) :
    Restrict (X.mirror v) (X.raise v.spare) :=
  (Restrict.pane _).trans (Restrict.adjust_raise _ _ hp)

lemma raise_pane : X.pane.raise v = X.pane := by
  have e : X.pane.raised = X.pane.width := funext fun i => X.pane.raised_off (by rw [leaves_pane]; simp)
  rw [raise,e,reset_width]

lemma raise_mirror (w) : (X.mirror v).raise w = X.mirror v := raise_pane ..

end

variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon}

lemma spare_ctrl (u : I → ℝ) (v : I → Place ℚ) :
    ExpLin u (fun i => (v i).spare.sizeR) :=
  (ExpLin.const _ 3).of_le' fun i => by
    simpa [Place.sizeR] using (Nat.cast_le (α := ℝ)).mpr (Place.size_spare (v i))


lemma Geo.pane (h : Geo u X) : Geo u (fun i => (X i).pane) := by
  refine ⟨h.bases,(Spoke.Ctrl.zero _).congr ?_, h.coeff, .const .., .const _ (1⁻¹)⟩
  rintro ⟨i,j⟩
  exact (edge_of_notMem _ (by rw [leaves_pane]; simp)).symm

lemma Geo.mirror (h : Geo u X) (v : I → Place ℚ) :
    Geo u (fun i => (X i).mirror (v i)) :=
  (h.adjust (spare_ctrl _ v)).pane

lemma Ctrl.pane (h : Ctrl C u X) (p : ∀ i, (X i).Passive) :
    Ctrl C u (fun i => (X i).pane) :=
  h.of_axes h.toGeo.pane (fun i => (h.valid i).pane (p i)) (fun _ => live_pane ..)

lemma Ctrl.mirror (h : Ctrl C u X) (v : I → Place ℚ) :
    Ctrl C u (fun i => (X i).mirror (v i)) :=
  h.of_axes (h.toGeo.mirror v) (fun i => (h.valid i).mirror _) (fun _ => live_mirror ..)

/-! ### Reset places -/

lemma Reset.mono {X Y : Ribbon} {v} (h : Reset X Y v) (w) (e : v = w ∨ X.width = Y.width) :
    Reset X Y w := by
  rcases e with rfl|e
  · exact h
  refine ⟨h.star,h.coeff,h.fixed,fun i => ?_⟩
  rw [h.shift,e]; simp

variable {v : I → Place ℚ}


lemma Geo.cap (hx : Geo u X) (hy : Geo u Y) (h : ∀ i, Reset (X i) (Y i) (v i)) :
    ∃ w : I → Place ℚ, ExpLin u (fun i => (w i).sizeR) ∧
      (∀ i, v i = w i ∨ (X i).width = (Y i).width) ∧
      (∀ i, Reset (X i) (Y i) (w i)) := by
  classical
  have f (i : I) : ∃ j, (Y i).width j = (X i).width j → (X i).width = (Y i).width := by
    by_contra! z
    exact (z 0).2 (funext fun j => (z j).1.symm)
  choose j hj using f
  let P i := Finsupp.single (v i) ((Y i).width (j i) - (X i).width (j i))
  have p : Wide.PoleCtrl u P := by
    apply Wide.PoleCtrl.of_uniform
    refine ((hy.base j).sub (hx.base j)).congr ?_
    intro i
    rw [(h i).shift]
    simp [P,sub_smul]
  let w i := if P i (v i) = 0 then Place.two else v i
  have e i : v i = w i ∨ (X i).width = (Y i).width := by
    unfold w; split
    · right
      refine hj i (sub_eq_zero.mp ?_)
      simpa [P] using ‹P i (v i) = 0›
    · exact Or.inl rfl
  refine ⟨w,?_,e,fun i => (h i).mono _ (e i)⟩
  refine (p.expLin.max (.const _ Place.two.sizeR)).of_le' fun i => ?_
  unfold w
  split
  · apply le_max_of_le_right
    simp [Place.sizeR]
  · apply le_max_of_le_left
    simpa [Place.sizeR] using Wide.size_le_height ‹P i (v i) ≠ 0›


lemma Ctrl.resetCost (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, Reset (X i) (Y i) (v i)) :
    ExpLin u (fun i => (X i).resetFee (v i) (Y i).width) ∧
    Wide.PoleCtrl u (fun i => Finsupp.single (v i) ((X i).resetFee (v i) (Y i).width)) := by
  obtain ⟨w,s,e,_⟩ := hx.toGeo.cap hy.toGeo h
  have a := hx.toGeo.resetFee (b := fun i => (Y i).width) hx.leaves_card.expLin s hy.toGeo.widths
  refine ⟨a.congr ?_,(Wide.PoleCtrl.single s a).congr ?_⟩ <;> intro i
  · rcases e i with r|r
    · rw [r]
    · simp [resetFee_zero _ _ r.le]
  · rcases e i with r|r
    · rw [r]
    · simp [resetFee_zero _ _ r.le]

lemma Ctrl.resetFee (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, Reset (X i) (Y i) (v i)) :
    ExpLin u (fun i => (X i).resetFee (v i) (Y i).width) :=
  (hx.resetCost hy h).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
