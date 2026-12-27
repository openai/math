module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Node
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

/-!
# Named sheets

Rectangles of positive widths on the test axes in a model, interpreted
physically via `P4.realAxis`. We write `D i` for the (named) pole at i.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Box

variable {I J P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable (e : I ↪ J)

lemma Split.onAxes {i : I} {D E F : Box I r} (h : Split i D E F) :
    Split (e i) (D.onAxes e) (E.onAxes e) (F.onAxes e) := by
  have aux (B : Box I r) (w : ∀ k, k ≠ i → B k = D k)
      (j : J) (hj : j ≠ e i) : B.onAxes e j = D.onAxes e j := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      simpa using w k (ne_of_apply_ne e hj)
    rw [onAxes_off _ _ h, onAxes_off _ _ h]
  exact ⟨by simpa using h.unary, aux _ h.left_off, aux _ h.right_off⟩

@[simp] lemma volume_onAxes [Positive r] (D : Box I r) :
    (D.onAxes e).volume = D.volume := by
  let s := D.finite_live.toFinset
  have hs : D.live ⊆ (s:Set I) := fun _ hx => D.finite_live.mem_toFinset.mpr hx
  rw [volume_eq _ (s.map e), volume_eq _ s hs]
  · simp
  · rw [live_onAxes,Finset.coe_map]
    exact Set.image_mono hs

end BSD.P2.Box

namespace BSD.P3.Raw

open BSD.P2 BSD.P4

structure Sheet (C : Context) where
  box : C.R.Rect
  live : box.live ⊆ C.model.axes
  pos : ∀ i, 0 < (box i).width

variable {C : Context}

/-- Validity with no palette or horizon restriction. -/
structure Valid (C : Context) (a : Spokes) : Prop where
  live : ↑a.face ⊆ C.model.axes
  lc : ∀ i, IsLocallyConstant (a.wind i)

/-- Star admissible at a node. -/
abbrev Wheel (C : Context) (n : Node) :=
  Subtype (n.Ok C.model.axes)

variable {n n' : Node} {a : Spokes}

lemma Node.Ok.sound (h : n.Ok C.model.axes a) : Valid C a :=
  ⟨h.valid.1, fun i => (h.hue i).lc⟩

lemma Wheel.valid (a : Wheel C n) : Valid C a.val := a.property.sound

lemma Valid.ok (h : Valid C a) (v) : (Node.laur v).Ok C.model.axes a :=
  ⟨h.live, fun i => Node.Hue.laur (h.lc i)⟩

abbrev Wheel.up (a : Wheel C n) (e : n ≤ n') : Wheel C n' :=
  ⟨a.val,a.property.mono e⟩

namespace Sheet

instance : CoeFun (Sheet C) (fun _ => ℝ → Pole) := ⟨fun D => D.box⟩

lemma box_injective : Function.Injective (box (C := C)) := by
  rintro ⟨d,_⟩ ⟨e,_⟩ h
  cases h; rfl

variable (D : Sheet C)

@[ext] lemma ext {D E : Sheet C} (h : ∀ i, D i = E i) : D = E :=
  box_injective (Box.ext h)

def width (i : ℝ) := (D i).width

lemma width_pos (i : ℝ) : 0 < D.width i := D.pos i

lemma off {i} (h : i ∉ C.model.axes) : D i = C.R.ref :=
  of_not_not (fun e => h (D.live e))

def rect : C.R.Rect := D.box.physical

instance : PartialOrder (Sheet C) := .lift box box_injective

lemma le_def {D E : Sheet C} : D ≤ E ↔ ∀ i, D i ≤ E i := .rfl

lemma rect_mono : Monotone (rect (C := C)) :=
  fun _ _ h => Box.physical_mono h

@[simp] lemma rect_apply (i) : D.rect (realAxis i) = D i := Box.onAxes_apply ..

lemma width_mono {D E : Sheet C} (h : D ≤ E) (i : ℝ) :
    D.width i ≤ E.width i :=
  Pole.strictMono_width.monotone (h i)

private lemma width_ref (R : Realization) : R.ref.width = R.b := by
  rw [Realization.ref, Pole.width_smul, Pole.width_H, mul_one]

local instance (R : Realization) : Box.Positive R.ref :=
  ⟨by rw [Pole.mass_eq_width, width_ref]; exact R.b_pos⟩

def volume : ℝ := D.box.volume

lemma volume_pos : 0 < D.volume := D.box.volume_pos.mpr D.pos

lemma volume_mono : Monotone (volume (C := C)) :=
  fun _ _ h => Box.volume_mono h

@[simp] lemma rect_volume : D.rect.volume = D.volume :=
  Box.volume_onAxes ..

lemma volume_eq (s : Finset ℝ) (hs : D.box.live ⊆ (s : Set ℝ)) :
    D.volume = ∏ i ∈ s, (D.width i / C.R.b) := by
  rw [volume, D.box.volume_eq s hs]
  apply Finset.prod_congr rfl
  intro i _
  rw [Box.ratio, Pole.mass_eq_width, max_eq_left (D.pos i).le,
      Pole.mass_eq_width, width_ref, width]

def base (C : Context) : Sheet C where
  box := .base
  live := by simp
  pos _ := by rw [Box.base_apply,width_ref]; exact C.R.b_pos

instance : Inhabited (Sheet C) := ⟨.base C⟩

@[simp] lemma base_box : (base C).box = Box.base := rfl

@[simp] lemma base_rect : (base C).rect = Box.base := Box.onAxes_base _

@[simp] lemma base_width (i) : (base C).width i = C.R.b := width_ref _

@[simp] lemma base_volume : (base C).volume = 1 := Box.volume_base

variable {i : ℝ} {p q : Pole}

def update (hi : i ∈ C.model.axes) (hp : 0 < p.width) : Sheet C where
  box := D.box.update i p
  live := by
    intro j hj
    obtain rfl|h := eq_or_ne j i
    · exact hi
    · apply D.live; simpa [h] using hj
  pos j := by
    obtain rfl|h := eq_or_ne j i
    · simpa
    · simpa [h] using D.pos j

@[simp] lemma update_box (hi) (hp : 0 < p.width) :
    (D.update (i := i) hi hp).box = D.box.update i p := rfl

lemma update_rect (hi) (hp : 0 < p.width) :
    (D.update (i := i) hi hp).rect = D.rect.update (realAxis i) p :=
  Box.onAxes_update ..

@[simp] lemma update_width (hi) (hp : 0 < p.width) :
    (D.update (i := i) hi hp).width i = p.width := by
  simp [width]

@[simp] lemma update_width_ne (hi) (hp : 0 < p.width) {j} (h : j ≠ i) :
    (D.update (i := i) hi hp).width j = D.width j := by
  simp [width,h]

@[simp] lemma update_self (hi) : D.update (i := i) hi (D.pos i) = D :=
  box_injective (D.box.update_eq_self i)

@[simp] lemma le_update (hi) (hp : 0 < p.width) :
    D ≤ D.update (i := i) hi hp ↔ D i ≤ p := Box.le_update_self

@[simp] lemma update_le (hi) (hp : 0 < p.width) :
    D.update (i := i) hi hp ≤ D ↔ p ≤ D i := Box.update_le_self

lemma update_mono {D E : Sheet C} (h : D ≤ E) (hpq : p ≤ q) (hi hp hq) :
    D.update (i := i) (p := p) hi hp ≤ E.update (p := q) hi hq :=
  Box.update_le_update h i hpq

def Split (i : ℝ) (D E F : Sheet C) := Box.Split i D.box E.box F.box

lemma update_split {z} (h : Box.UnarySplit p q z) (hi hp hq hz) :
    Split i (D.update (i := i) (p := p) hi hp) (D.update (p := q) hi hq)
      (D.update (p := z) hi hz) :=
  h.update D.box i

namespace Split
variable {D E F : Sheet C}

lemma box (h : Split i D E F) : Box.Split i D.box E.box F.box := h

lemma symm (h : Split i D E F) : Split i D F E := h.box.symm

lemma left (h : Split i D E F) : E ≤ D := h.box.left

lemma right (h : Split i D E F) : F ≤ D := h.box.right

lemma live (h : Split i D E F) : i ∈ C.model.axes := by
  by_contra k
  have e := h.box.unary.zero
  rw [E.off k, F.off k, inf_idem, Pole.mass_eq_width, width_ref] at e
  exact C.R.b_pos.ne' e

lemma volume (h : Split i D E F) :
    D.volume = E.volume + F.volume :=
  h.box.volume

lemma rect (h : Split i D E F) :
    Box.Split (realAxis i) D.rect E.rect F.rect :=
  h.box.onAxes _

end Split
end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
