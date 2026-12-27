module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Certificate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tidy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Supported unary wires

The presented rectangles on one varying axis, supported and
strictly tidy (including when other frozen axes vary in a fast
family). In particular, `R.sWire x` on physical axis x alone.
-/

namespace BSD.P2.Realization

open Box Log P3

variable (R : Realization)


/-- A unary slice under support `s`. -/
structure Slice (s : Set ℝ) where
  axis : ℝ
  mem : axis ∈ s
  box : Pole → R.Rect
  vary : Vary axis id box
  onBox : ∀ t, On s (box t)

@[instance_reducible]
def slice {s : Set ℝ} (x : ℝ) (hx : x ∈ s) {D : R.Rect} (d : On s D) : R.Slice s where
  axis := x
  mem := hx
  box := D.update x
  vary := ⟨fun _ => update_self .., fun _ _ _ e => by simp [e]⟩
  onBox t j hj := by
    by_cases e : j = x
    · exact e.symm ▸ hx
    · exact d (fun h => hj (by rw [update_of_ne _ e, h]))

@[instance_reducible]
def singleSlice (x : ℝ) : R.Slice {x} where
  axis := x
  mem := Set.mem_singleton x
  box := single x
  vary := (R.slice x (Set.mem_singleton x) (on_base _)).vary
  onBox := (R.slice x (Set.mem_singleton x) (on_base _)).onBox

namespace Slice

variable {R} {s : Set ℝ} (r : R.Slice s) {p q : Pole}

lemma mono : Monotone r.box := r.vary.mono monotone_id

lemma box_eq (p q : Pole) : r.box p = (r.box q).update r.axis p := by
  ext1 j
  by_cases e : j = r.axis
  · simp [e,r.vary.hit]
  · rw [update_of_ne _ e]; exact r.vary.off p q j e

lemma split {S : Lens Pole} (h : S.Fits q) (g : S.top ≤ q) :
    Split r.axis (r.box q) (r.box S.top) (r.box (q-S.depth)) :=
  let t := h.tile g
  r.vary.split ⟨t.sup_eq, by simp [t.inf_eq]⟩

lemma readSplit {S : Lens Pole} (h : S.Fits p) :
    Split r.axis (r.box (p ⊔ S.top)) (r.box S.top) (r.box ((p ⊔ S.top)-S.depth)) :=
  r.split (h.sup S.fits_top) le_sup_right

variable [R.World]

/-- Supported unary wire. -/
@[instance_reducible]
def wire : Pole ⥤ RawOver (R.palette s) where
  obj p := R.supported.here (r.onBox p)
  map f := R.supported.move _ _ (r.mono f.le)
  map_id _ := R.supported.move_id _
  map_comp f g := (R.supported.move_move _ _ _ (r.mono f.le) (r.mono g.le)).symm

lemma wire_obj (p) : (r.wire.obj p).raw = R.rectW.obj (r.box p) := rfl

lemma wire_go (h : p ≤ q) : (r.wire.go h).raw = inc R.rectW (r.mono h) := rfl

lemma binary : P2.Rect.Binary (0:ℝ) r.wire := by
  constructor
  · intro p hp
    exact R.supported.vanishes (r.onBox p) r.axis (by simpa [r.vary.hit] using hp)
  · intro _ p q z t hm
    exact R.supported.split _ _ _ (r.vary.split ⟨t.sup_eq, by simpa [t.inf_eq] using hm⟩) r.mem
  · intro p q e hm
    exact R.supported.iso_move _ _ (r.mono e) (iso_vary R.rectW r.vary e (by simpa using hm))

lemma project {S : Lens Pole} (h : S.Fits q) (g : S.top ≤ q) :
    (S.project r.wire q).raw = (r.split h g).proj R.rectW := by
  obtain ⟨a,b⟩ := Lens.project_spec r.binary h g
  refine (r.split h g).ext R.rectW ?_ ?_
  · rw [Split.left_proj]
    exact congrArg Proj.Hom.raw a
  · rw [Split.right_proj]
    exact congrArg Proj.Hom.raw b

lemma read {S : Lens Pole} (h : S.Fits p) :
    (S.read r.wire p).raw =
      inc R.rectW (r.mono le_sup_left) ≫ (r.readSplit h).proj R.rectW := by
  change _ ≫ (S.project r.wire (p ⊔ S.top)).raw = _
  rw [r.project (h.sup S.fits_top) le_sup_right]; rfl

variable {ι : Type} {b : Budget ι} {Ω : ι → Set ℝ} {z : ∀ i, R.Slice (Ω i)}
variable {P Q : ι → Pole}

omit [R.World] in
lemma fast_box (hz : Fast b (fun i => (z i).box (Q i))) (h : WidthOK b P) :
    Fast b (fun i => (z i).box (P i)) := by
  conv => arg 2; ext i; rw [(z i).box_eq (P i) (Q i)]
  exact hz.update _ h

lemma tidy (hz : Fast b (fun i => (z i).box (Q i))) :
    Tidy R.plot b (fun i => (z i).wire) where
  binary i := (z i).binary
  go' := by
    intro J k b' e p q hq h
    have hz' := (hz.comp k).mono e
    exact R.quick.map (fast_box hz' (hq.of_le h)) (fast_box hz' hq)
      (fun j => (z (k j)).mono (h j))
  read' := by
    intro J k b' e p S hp hq h
    have hz' := (hz.comp k).mono e
    refine (R.quick.cross (fast_box hz' hp) (fast_box hz' hq)
      (fun j => (z (k j)).mono le_sup_left)
      (fun j => (z (k j)).readSplit (h j))).congr ?_
    exact fun j => congrArg Proj.Hom.matrix ((z (k j)).read (h j)).symm

end Slice

variable [R.World]

/-- The supported unary wire. -/
abbrev sWire (x : ℝ) : Pole ⥤ RawOver (R.palette {x}) := (R.singleSlice x).wire

lemma sWire_obj (x : ℝ) (p : Pole) : ((R.sWire x).obj p).raw = R.rectW.obj (single x p) := rfl

lemma sWire_go (x : ℝ) {p q : Pole} (h : p ≤ q) :
    ((R.sWire x).go h).raw = inc R.rectW (R.single_mono x h) := rfl

lemma sWire_forget (x : ℝ) :
    R.sWire x ⋙ RawOver.forget _ = R.unary x := rfl

lemma binary_sWire (x : ℝ) : P2.Rect.Binary (0:ℝ) (R.sWire x) := (R.singleSlice x).binary

lemma tidy_sWire {ι : Type} (b : Budget ι) (x : ι → ℝ) :
    Tidy R.plot b (fun i => R.sWire (x i)) := by
  refine Slice.tidy (Q := fun _ => R.ref) ?_
  change Fast b (fun i => single (r := R.ref) (x i) R.ref)
  simpa using Fast.base (I := ℝ) (r := R.ref) b

lemma sWire_read (x : ℝ) {S : Lens Pole} {p : Pole} (h : S.Fits p) :
    (S.read (R.sWire x) p).raw =
      inc R.rectW (R.single_mono x le_sup_left) ≫
        ((R.singleSlice x).readSplit h).proj R.rectW :=
  (R.singleSlice x).read h

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
