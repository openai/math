module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Specs

/-!
# Plain spectators on ribbons

Formalizing how a ribbon is obtained from another by adjoining
plain spectators. This operation fixes the star (including all
wind data) and thresholds. We give the geometry of restriction
to a set of axes and the complementary rectangle. Also, to describe
rectangular band gauges we define a characteristic rectangle by
adjusting just the root; this operation respects plain spectators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open P2

variable {X Y Z : Ribbon} (C : Context)

/-- `Y` is `X` with plain spectators `D` adjoined. -/
structure More (X : Ribbon) (D : C.R.Rect) (Y : Ribbon) : Prop where
  src : X.Valid C
  plain : C.Plain D
  disjoint : Disjoint (X.axes C) D.live
  star : Y.star = X.star
  coeff : Y.coeff = X.coeff
  scale : Y.scale = X.scale
  base (i : ℝ) : Y.base i = X.base i + (D i - C.R.ref)

variable {C} {D E F : C.R.Rect} {i : ℝ} {s : Set ℝ}

theorem base_off {d : Pole} (hi : i ∉ X.live d) : X.base i = d :=
  not_ne_iff.mp fun e => hi (.inr e)

theorem Valid.more_base (hx : X.Valid C) : More C X Box.base X :=
  ⟨hx, .base, by simp, rfl, rfl, rfl, by simp⟩

namespace More

theorem d_off (h : More C X D Y) (hi : i ∈ X.axes C) : D i = C.R.ref :=
  not_ne_iff.mp (Set.disjoint_left.mp h.disjoint hi)

theorem of_mem (h : More C X D Y) (hi : i ∈ X.axes C) :
    Y.base i = X.base i := by
  simp [h.base,h.d_off hi]

theorem of_notMem (h : More C X D Y) (hi : i ∉ X.axes C) : Y.base i = D i := by
  rw [h.base,base_off hi]
  abel

theorem axes (h : More C X D Y) : Y.axes C = X.axes C ∪ D.live := by
  ext i
  by_cases hi : i ∈ X.axes C
  · simp only [Set.mem_union,hi,true_or,iff_true]
    rw [mem_live,h.of_mem hi,h.star]
    exact hi
  · simp [hi,mem_live,h.of_notMem hi,h.star,show i ∉ X.star.face from (hi <| .inl ·)]

theorem left (h : More C X D Y) : X.axes C ⊆ Y.axes C :=
  Set.subset_union_left.trans h.axes.ge

theorem right (h : More C X D Y) : D.live ⊆ Y.axes C :=
  Set.subset_union_right.trans h.axes.ge

theorem tgt (h : More C X D Y) : Y.Valid C where
  finite := (h.src.finite.union D.finite_live).subset h.axes.le
  subset := h.axes.le.trans (Set.union_subset h.src.subset h.plain.live)
  arithmetic := h.star.symm ▸ h.src.arithmetic
  spectator i hi := by
    by_cases hi' : i ∈ X.axes C
    · rw [Ribbon.width,h.of_mem hi']
      exact h.src.spectator i (h.star ▸ hi)
    · rw [Ribbon.width,h.of_notMem hi']; exact h.plain.width i
  pos := h.scale.symm ▸ h.src.pos

theorem trans (h : More C X D Y) (g : More C Y E Z) (m : D.Glue E F) :
    More C X F Z := by
  refine ⟨h.src,h.plain.glue g.plain m,?_,g.star.trans h.star,g.coeff.trans h.coeff,
    g.scale.trans h.scale,fun i => ?_⟩
  · rw [m.live]
    exact h.disjoint.union_right (g.disjoint.mono_left h.left)
  · rw [g.base,h.base]
    rcases m i with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

theorem root (h : More C X D Y) : Y.star.root = X.star.root := by rw [h.star]

theorem word (h : More C X D Y) : Y.word = X.word := by
  simp [Ribbon.word,h.coeff,h.root]

theorem leaves (h : More C X D Y) : Y.leaves = X.leaves := by simp [Ribbon.leaves,h.star]

theorem width (h : More C X D Y) (hi : i ∈ X.axes C) : Y.width i = X.width i := by
  simp [Ribbon.width,h.of_mem hi]

theorem width_root (h : More C X D Y) : Y.width Y.star.root = X.width X.star.root := by
  rw [h.root,h.width (X.root_live _)]

theorem width_leaf (h : More C X D Y) (hi : i ∈ X.leaves) : Y.width i = X.width i :=
  h.width (.inl (X.mem_leaves.mp hi).1)

theorem buffer (h : More C X D Y) : Y.buffer = X.buffer := by
  rw [Ribbon.buffer,h.leaves,h.star,h.scale]
  exact Finset.sum_congr rfl fun i hi => by rw [h.width_leaf hi]

theorem bonus (h : More C X D Y) : Y.bonus = X.bonus := by
  rw [Ribbon.bonus,h.leaves,h.star]
  exact Finset.sum_congr rfl fun i hi => by rw [h.width_leaf hi]

theorem margin (h : More C X D Y) : Y.margin C = X.margin C := by
  simp [Ribbon.margin,h.coeff]

theorem ceil (h : More C X D Y) : Y.ceil C = X.ceil C := by
  simp [Ribbon.ceil,h.margin,h.buffer,h.width_root]

theorem floor (h : More C X D Y) : Y.floor C = X.floor C := by
  simp [Ribbon.floor,h.margin,h.buffer,h.width_root]

end More

variable (X)

@[instance_reducible] def addMore (C : Context) (D : C.R.Rect) : Ribbon :=
  { X with base i := X.base i + (D i - C.R.ref) }

variable (C)

open Classical in
/-- Keep bases on `s`. Usually taking `s` containing the star face. -/
@[instance_reducible] def crop (s : Set ℝ) : Ribbon :=
  { X with base i := if i ∈ s then X.base i else C.R.ref }

open Classical in
/-- Base rectangle. -/
def baseRect : C.R.Rect :=
  if h : (X.axes C).Finite then ⟨X.base,h.subset (fun _ => Or.inr)⟩ else Box.base

/-- Complementary rectangle to crop. -/
def fringe (s : Set ℝ) : C.R.Rect :=
  Box.paste s Box.base (X.baseRect C)

@[simp] theorem star_crop (s) : (X.crop C s).star = X.star := rfl

@[simp] theorem coeff_crop (s) : (X.crop C s).coeff = X.coeff := rfl

@[simp] theorem scale_crop (s) : (X.crop C s).scale = X.scale := rfl

@[simp] theorem leaves_crop (s) : (X.crop C s).leaves = X.leaves := rfl

@[simp] theorem word_crop (s) : (X.crop C s).word = X.word := rfl

theorem base_crop [Decidable (i ∈ s)] :
    (X.crop C s).base i = if i ∈ s then X.base i else C.R.ref := by
  by_cases hi : i ∈ s <;> simp [crop,hi]

@[simp] theorem base_crop_mem (hi : i ∈ s) : (X.crop C s).base i = X.base i := by
  classical
  rw [base_crop,ite_eq_left hi]

@[simp] theorem base_crop_notMem (hi : i ∉ s) : (X.crop C s).base i = C.R.ref := by
  classical
  rw [base_crop,ite_eq_right hi]

theorem axes_crop_sub (s) : (X.crop C s).axes C ⊆ X.axes C := by
  intro i
  rw [mem_live,star_crop]
  by_cases hi : i ∈ s
  · rw [base_crop_mem _ _ hi]; exact id
  · rw [base_crop_notMem _ _ hi]; exact Or.imp_right (fun e => (e rfl).elim)

theorem axes_crop (hs : (X.star.face : Set ℝ) ⊆ s) :
    (X.crop C s).axes C = X.axes C ∩ s := by
  ext i
  rw [mem_live,star_crop]
  by_cases hi : i ∈ s
  · rw [base_crop_mem _ _ hi]
    simp only [Set.mem_inter_iff,hi,and_true]; exact Iff.rfl
  · simp [hi,show i ∉ X.star.face from (hi <| hs ·)]

@[simp] theorem fringe_mem (hi : i ∈ s) : X.fringe C s i = C.R.ref := by
  simp [fringe,hi]

theorem live_fringe (s) : (X.fringe C s).live ⊆ sᶜ :=
  fun _ hi his => hi (X.fringe_mem _ his)

variable {X C}

theorem Valid.addMore (hx : X.Valid C) (hd : C.Plain D)
    (h : Disjoint (X.axes C) D.live) : More C X D (X.addMore C D) :=
  ⟨hx,hd,h,rfl,rfl,rfl,fun _ => rfl⟩

theorem More.addMore (h : More C X D Y) : Y = X.addMore C D :=
  Ribbon.ext h.star (funext h.base) h.coeff h.scale

theorem Valid.baseRect (hx : X.Valid C) : (X.baseRect C).pole = X.base := by
  simp [Ribbon.baseRect,show (X.axes C).Finite from hx.finite]

theorem Valid.crop (hx : X.Valid C) (s : Set ℝ) : (X.crop C s).Valid C := by
  refine hx.of (X.axes_crop_sub ..) hx.arithmetic ?_ hx.pos
  intro i hi
  by_cases e : i ∈ s
  · rw [width,base_crop_mem _ _ e]
    exact hx.spectator _ hi
  · rw [width,base_crop_notMem _ _ e]
    exact (Box.ref_pos C.R.ref).le

theorem Valid.fringe_notMem (hx : X.Valid C) (hi : i ∉ s) : X.fringe C s i = X.base i := by
  rw [fringe,Box.paste_notMem _ _ hi,hx.baseRect]

theorem Valid.fringe (hx : X.Valid C) (hs : (X.star.face : Set ℝ) ⊆ s) :
    C.Plain (X.fringe C s) where
  live i hi := by
    have his := X.live_fringe _ _ hi
    rw [Box.mem_live,hx.fringe_notMem his] at hi
    exact hx.subset (.inr hi)
  width i := by
    by_cases hi : i ∈ s
    · rw [fringe_mem _ _ hi]; exact (Box.ref_pos C.R.ref).le
    · rw [hx.fringe_notMem hi]; exact hx.spectator i (hi <| hs ·)

theorem Valid.more (hx : X.Valid C) (hs : (X.star.face : Set ℝ) ⊆ s) :
    More C (X.crop C s) (X.fringe C s) X := by
  refine ⟨hx.crop s,hx.fringe hs,?_,rfl,rfl,rfl,fun i => ?_⟩
  · rw [X.axes_crop _ hs]
    exact Set.disjoint_left.mpr fun _ hi hj => X.live_fringe _ _ hj hi.2
  · by_cases hi : i ∈ s
    · simp [hi]
    · rw [hx.fringe_notMem hi,base_crop_notMem _ _ hi]; abel

theorem More.crop (h : More C X D Y) (hs : X.axes C ⊆ s) (hd : Disjoint s D.live) :
    Y.crop C s = X := by
  refine Ribbon.ext h.star (funext fun i => ?_) h.coeff h.scale
  by_cases hi : i ∈ s
  · rw [base_crop_mem _ _ hi,h.base]
    simp [show D i = C.R.ref from not_ne_iff.mp (Set.disjoint_left.mp hd hi)]
  · rw [base_crop_notMem _ _ hi]; exact (base_off (hi <| hs ·)).symm

theorem More.fringe (h : More C X D Y) (hs : X.axes C ⊆ s) (hd : Disjoint s D.live) :
    Y.fringe C s = D := by
  refine Box.ext fun i => ?_
  by_cases hi : i ∈ s
  · rw [fringe_mem _ _ hi]
    exact (not_ne_iff.mp (Set.disjoint_left.mp hd hi)).symm
  · rw [h.tgt.fringe_notMem hi,h.of_notMem (hi <| hs ·)]

/-! ## Characteristic rectangle for a band -/

variable (X C)

/-- Root pole for reading a scalar rectangle band as sections. -/
def frameRoot (v : Place ℚ) (k l : ℝ) : Pole :=
  X.base X.star.root + (-k) • Pole.atBase v +
    (max (l-k) 0 + k - X.width X.star.root) • Pole.atBase v.spare

/-- Characteristic rectangle for a scalar rectangle band. -/
def frameRect (v : Place ℚ) (k l : ℝ) : C.R.Rect :=
  (X.baseRect C).update X.star.root (X.frameRoot v k l)

@[simp] theorem width_frameRoot (v k l) : (X.frameRoot v k l).width = max (l-k) 0 := by
  simp only [frameRoot,width,Pole.width_add,Pole.width_smul,Pole.width_atBase,mul_one]
  abel

@[simp] theorem frameRect_root (v k l) :
    X.frameRect C v k l X.star.root = X.frameRoot v k l := Box.update_self ..

variable {X C}

namespace Valid

theorem width_frameRect (hx : X.Valid C) (v k l i) :
    (X.frameRect C v k l i).width = if i = X.star.root then max (l-k) 0 else X.width i := by
  by_cases hi : i = X.star.root <;> simp [hi,frameRect,hx.baseRect,width]

theorem frameRect_ne (hx : X.Valid C) (v k l) (hi : i ≠ X.star.root) :
    X.frameRect C v k l i = X.base i := by
  simp [frameRect,hi,hx.baseRect]

theorem live_frameRect (hx : X.Valid C) (v k l) :
    (X.frameRect C v k l).live ⊆ X.axes C := by
  intro i hi
  by_cases e : i = X.star.root
  · rw [e]; exact X.root_live _
  · rw [Box.mem_live,hx.frameRect_ne _ _ _ e] at hi
    exact .inr hi

theorem frameRect (hx : X.Valid C) (he : X.leaves = ∅) (v k l) :
    C.Plain (X.frameRect C v k l) := by
  refine ⟨(hx.live_frameRect ..).trans hx.subset,fun i => ?_⟩
  rw [hx.width_frameRect]
  split
  · exact le_max_right ..
  · exact hx.passive (by simp [he]) i (by assumption)

end Valid

theorem More.frameRoot (h : More C X D Y) (v k l) : Y.frameRoot v k l = X.frameRoot v k l := by
  rw [Ribbon.frameRoot,Ribbon.frameRoot,h.width_root,h.root,h.of_mem (X.root_live _)]

theorem More.frameRect (h : More C X D Y) (v k l) :
    (X.frameRect C v k l).Glue D (Y.frameRect C v k l) := by
  intro i
  by_cases e : i = Y.star.root
  · simp [e,h.frameRoot]
    simp [h.root,h.d_off (X.root_live _)]
  · rw [h.tgt.frameRect_ne _ _ _ e,h.src.frameRect_ne _ _ _ (h.root ▸ e)]
    by_cases hi : i ∈ X.axes C
    · exact .inl ⟨h.of_mem hi,h.d_off hi⟩
    · exact .inr ⟨h.of_notMem hi,base_off hi⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
