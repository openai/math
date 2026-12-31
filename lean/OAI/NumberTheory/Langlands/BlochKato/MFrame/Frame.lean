module

public import OAI.NumberTheory.Langlands.MarkerBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass
public import OAI.NumberTheory.Langlands.CohNat
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Marker frames

An exact finite context of marker wires. Its alphabet product is a
label with a natural placement; the corresponding register is canonically
isomorphic to the bundle for this context. This is natural under
context isomorphisms, with coherence gates matching the readings.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Mark ArithmeticIntersections Packet
open scoped Ac SG Pointwise

structure MFrame (X : Ctx Tag) where
  copy : X.pos → Copy
  injective : Function.Injective (fun i => Wire.mk (X.lab i) (copy i))
  marker : ∀ i, IsMarker (X.lab i)

namespace MFrame

variable {X Y : Ctx Tag}

@[ext] theorem ext {w w' : MFrame X} (h : ∀ i, w.copy i = w'.copy i) : w = w' := by
  cases w; cases w'; congr
  exact funext h

@[expose] def wire (w : MFrame X) (i : X.pos) : Wire := ⟨X.lab i, w.copy i⟩

@[expose] def wires (w : MFrame X) := Set.range w.wire

private theorem wire_lab (w : MFrame Y) (e : Ctx.Emb X Y) (i : X.pos) :
    Wire.mk (X.lab i) (w.copy (e i)) = w.wire (e i) :=
  Wire.ext (e.lab i).symm rfl

@[expose] def pull (w : MFrame Y) (e : Ctx.Emb X Y) : MFrame X where
  copy i := w.copy (e i)
  injective := by
    intro i j h
    apply e.injective
    exact w.injective ((wire_lab w e i).symm.trans (h.trans (wire_lab w e j)))
  marker i := e.lab i ▸ w.marker (e i)

theorem wire_pull (w : MFrame Y) (e : Ctx.Emb X Y) (i) :
    (w.pull e).wire i = w.wire (e i) := wire_lab ..

theorem wires_pull (w : MFrame Y) (e : Ctx.Iso X Y) :
    (w.pull e.emb).wires = w.wires := by
  simp_rw [wires, show _ = w.wire ∘ e.equiv from funext (wire_pull w e.emb)]
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

section
variable (w : MFrame (X.pair Y))

@[expose] def fst : MFrame X := w.pull (.inl ..)
@[expose] def snd : MFrame Y := w.pull (.inr ..)

theorem wires_split : w.wires = w.fst.wires ∪ w.snd.wires := by
  ext
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩

theorem disjoint : Disjoint w.fst.wires w.snd.wires := Set.disjoint_left.mpr (by
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  cases (show Sum.inr j = Sum.inl i from w.injective h))

end

section
variable (u : MFrame X) (v : MFrame Y) (d : Disjoint u.wires v.wires)

include d in
@[expose] def pair : MFrame (X.pair Y) where
  copy := Sum.elim u.copy v.copy
  injective := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (u.injective h)
    · exact (Set.disjoint_left.mp d ⟨i,rfl⟩ ⟨j,h.symm⟩).elim
    · exact (Set.disjoint_left.mp d ⟨j,rfl⟩ ⟨i,h⟩).elim
    · exact congrArg _ (v.injective h)
  marker := by rintro (i|i); exact u.marker i; exact v.marker i

@[simp] theorem wires_pair : (u.pair v d).wires = u.wires ∪ v.wires := wires_split _

end

instance : MulAction Sym (MFrame X) where
  smul g w :=
    { copy := fun i => g (X.lab i) (w.copy i)
      injective := (MulAction.injective g).comp w.injective
      marker := w.marker }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem wire_smul (g : Sym) (w : MFrame X) (i) : (g • w).wire i = g • w.wire i := rfl
@[simp] theorem wires_smul (g : Sym) (w : MFrame X) : (g • w).wires = g • w.wires :=
  Set.range_comp (g • ·) w.wire

theorem exists_exact {s : Set Wire} (fin : s.Finite) (markers : ∀ w ∈ s, IsMarker w.tag) :
    ∃ (X : Ctx Tag) (u : MFrame X), u.wires = s := by
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨.one, ⟨Empty.elim, fun i => Empty.elim i, fun i => Empty.elim i⟩, ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨i,_⟩; cases i)
  | @insert w s hw _ ih =>
    obtain ⟨Y,v,rfl⟩ := ih fun w' h => markers w' (.inr h)
    let u : MFrame (.leaf w.tag) :=
      ⟨fun _ => w.copy, fun _ _ _ => rfl, fun _ => markers w (.inl rfl)⟩
    have eu : u.wires = {w} := show Set.range (fun _ : Unit => w) = _ from Set.range_const
    refine ⟨_, u.pair v (by simpa [eu]), ?_⟩
    rw [wires_pair, eu, Set.singleton_union]

theorem exists_iso (u : MFrame X) (v : MFrame Y) (h : u.wires = v.wires) :
    ∃ e : Ctx.Iso X Y, ∀ i, v.wire (e i) = u.wire i := by
  have : ∀ i, ∃ j, v.wire j = u.wire i := fun i => h.le ⟨i,rfl⟩
  choose g hg using this
  have bij : Function.Bijective g := by
    refine ⟨fun i j e => u.injective ((hg i).symm.trans ((congrArg _ e).trans (hg j))), ?_⟩
    intro j
    obtain ⟨i,hi⟩ := h.ge ⟨j,rfl⟩
    exact ⟨i,v.injective ((hg i).trans hi)⟩
  exact ⟨⟨.ofBijective g bij,fun i => congrArg Wire.tag (hg i)⟩,hg⟩

/-! ## Reading -/

@[expose] def label (X : Ctx Tag) : Lab finiteKit :=
  X.geval (G := finiteKit.groupoid) Mark.lab

@[expose] def read (w : MFrame X) (x : Config) : label X :=
  Shape.rec (motive := fun s =>
    ∀ L : s.pos → Tag, (s.pos → Copy) → label ⟨s,L⟩)
    (fun _ _ => ())
    (fun L c => x ⟨L (), c ()⟩)
    (fun _ _ l r L c => (l (fun i => L (.inl i)) (fun i => c (.inl i)),
      r (fun i => L (.inr i)) (fun i => c (.inr i))))
    X.shape X.lab w.copy

private theorem read_pair (w : MFrame (X.pair Y)) (x) :
    w.read x = (w.fst.read x, w.snd.read x) := rfl

theorem read_eq_iff (w : MFrame X) (x y : Config) :
    w.read x = w.read y ↔ Agree w.wires x y := by
  induction X using Ctx.induction with
  | one => exact ⟨by rintro _ _ ⟨i,_⟩; exact Empty.elim i, fun _ => rfl⟩
  | leaf =>
    exact ⟨by rintro h _ ⟨_,rfl⟩; exact h, fun h => h _ ⟨(),rfl⟩⟩
  | pair X Y ih jh =>
    change (w.fst.read x, w.snd.read x) = (w.fst.read y, w.snd.read y) ↔ _
    rw [Prod.mk.injEq, ih, jh, wires_split]
    exact ⟨fun h w hw => hw.elim (h.1 w) (h.2 w),
      fun h => ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩⟩

theorem surj (w : MFrame X) : Function.Surjective w.read := by
  induction X using Ctx.induction with
  | one => exact fun _ => ⟨default,rfl⟩
  | leaf =>
    classical
    intro a
    let i := w.wire ()
    let x := Function.update (default : Config).val i a
    refine ⟨⟨x⟩,?_⟩
    change x i = (show Alpha i.tag from a)
    exact Function.update_self ..
  | pair X Y ih jh =>
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := ih w.fst a
    obtain ⟨y,rfl⟩ := jh w.snd b
    obtain ⟨z,hz,kz⟩ := exists_agree w.fst.wires x y
    exact ⟨z, Prod.ext ((read_eq_iff ..).mpr hz) ((read_eq_iff ..).mpr
      (kz.mono (Set.subset_compl_iff_disjoint_right.mpr w.disjoint.symm)))⟩

@[expose] def place (w : MFrame X) : Place (label X) where
  wires := w.wires
  finite := Set.finite_range _
  marker := by rintro _ ⟨i,rfl⟩; exact w.marker i
  read := w.read
  eq_iff := w.read_eq_iff _ _
  surj := w.surj

theorem read_smul (g : Sym) (w : MFrame X) (x) : (g • w).read (g • x) = w.read x := by
  induction X using Ctx.induction with
  | one => rfl
  | leaf t =>
    change x ⟨t, (g t).symm (g t (w.copy ()))⟩ = x ⟨t, w.copy ()⟩
    exact congrArg (fun c => show Alpha t from x ⟨t,c⟩) ((g t).symm_apply_apply _)
  | pair X Y ih jh =>
    rw [read_pair, read_pair]
    exact congrArg₂ Prod.mk (ih w.fst) (jh w.snd)

@[expose] def coherence (e : Ctx.Iso X Y) : (label X).Gate (label Y) :=
  e.gcoh (G := finiteKit.groupoid) Mark.lab

open Ctx.Iso in
theorem coherence_pull (e : Ctx.Iso X Y) (v : MFrame Y) (x) :
    coherence e ((v.pull e.emb).read x) = v.read x := by
  induction e using Ctx.Iso.induction with
  | refl => rw [coherence, gcoh_refl]; rfl
  | trans e f h k =>
    rw [coherence, gcoh_trans]
    exact (congrArg (coherence f) (h (v.pull f.emb))).trans (k v)
  | symm e h =>
    rw [coherence, gcoh_symm]
    let u := v.pull e.symm.emb
    change (coherence e).symm (u.read x) = _
    have r : u.pull e.emb = v := ext fun i => congrArg v.copy (e.equiv.symm_apply_apply i)
    rw [← h u, Lab.Gate.symm_apply_apply, r]
  | pair e f h k =>
    rw [coherence, gcoh_pair]
    exact congrArg₂ Prod.mk (h v.fst) (k v.snd)
  | assoc => rw [coherence, gcoh_assoc]; rfl
  | braid => rw [coherence, gcoh_braid]; rfl
  | lunit => rw [coherence, gcoh_lunit]; rfl
  | runit => rw [coherence, gcoh_runit]; rfl

theorem coherence_read {e : Ctx.Iso X Y} {u : MFrame X} {v : MFrame Y}
    (h : ∀ i, v.wire (e i) = u.wire i) (x) : coherence e (u.read x) = v.read x := by
  have : v.pull e.emb = u := ext fun i => congrArg Wire.copy (h i)
  rw [← this, coherence_pull]

/-! ## Comparison -/

variable {R : Arith} {W : Wires R} {r : Regs finiteKit.groupoid R} (m : Mooring r W)

variable (r) in
@[expose] def leaf (t : Tag) : R.B := (r.bundle (Mark.lab t)).inB

variable (r) in
@[expose] def fit (X : Ctx Tag) :
    IsoA (X.eval (leaf r)) (r.bundle (label X)).inB :=
  r.bus.fit X Mark.lab

@[expose] def link (u : MFrame X) : IsoA (X.eval (leaf r)) (X.eval W.label) :=
  X.shape.gmap (G := R.B.core)
    (x := fun i => leaf r (X.lab i)) (y := fun i => W.label (X.lab i))
    (fun i => m.iso _ (u.marker i))

@[expose] def compare (u : MFrame X) : IsoA (r.bundle (label X)).inB (X.eval W.label) :=
  (fit r X).symm.trans (link m u)

/-- Comparison depends only on the context (not wire names). -/
theorem compare_same (u v : MFrame X) : compare m u = compare m v := rfl

private theorem fit_compare (u : MFrame X) :
    (fit r X).trans (compare m u) = link m u := by
  rw [compare, ← IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.refl_trans]

private theorem compare_cancel {C : Ac} {X Y Z : C} (e : IsoA X Y) {f g : IsoA Y Z}
    (h : e.trans f = e.trans g) : f = g := by
  simpa only [← IsoA.trans_assoc, IsoA.symm_trans_self, IsoA.refl_trans] using
    congrArg (e.symm.trans ·) h

theorem compare_pair (u : MFrame X) (v : MFrame Y) (d) :
    (r.bMul (label X) (label Y)).trans (compare m (u.pair v d)) =
      (compare m u).tensor (compare m v) := by
  apply compare_cancel ((fit r X).tensor (fit r Y))
  erw [← IsoA.trans_assoc, ← IsoA.tensor_trans, fit_compare, fit_compare]
  exact fit_compare m (u.pair v d)

theorem compare_coherence (u : MFrame X) (v : MFrame Y) (e : Ctx.Iso X Y) :
    (r.bGate (coherence e)).trans (compare m v) =
      (compare m u).trans (e.coh W.label) := by
  have h : (fit r X).trans (r.bGate (coherence e)) =
      (e.coh (leaf r)).trans (fit r Y) := r.bus.fit_gcoh Mark.lab e
  apply compare_cancel (fit r X)
  rw [← IsoA.trans_assoc, ← IsoA.trans_assoc _ (compare m u), h, IsoA.trans_assoc,
    fit_compare, fit_compare]
  have t {a b} (h : a = b) (ha hb) : HEq (m.iso a ha) (m.iso b hb) := by cases h; rfl
  exact (e.gcoh_nat_pos (G := R.B.core) (L := leaf r) (M := W.label)
    (fun i => m.iso _ (u.marker i)) (fun i => m.iso _ (v.marker i))
    (fun i => t (e.lab i) _ _)).symm

end MFrame
end OAI.NumberTheory.Langlands.BlochKato
