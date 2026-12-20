module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Wide
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Calls
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Reset

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {I : Obj} {a b : I → z.sig.Wire}

namespace Stamp

variable (ha : Framed a) {s : ∀ i, Stamp (a i)} (hs : Boxed s)
include ha hs

theorem box_batch : Boxed (fun i => (s i).batch) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hs.sections
  unfold Boxed; is_internal

end Stamp

namespace Batch
variable (ha : Framed a) {x : ∀ i, Batch (a i)} (hx : Boxed x)
include ha hx

theorem box_pair (hb : Framed b) {y : ∀ i, Batch (b i)} (hy : Boxed y) :
    Boxed (fun i => (x i).pair (y i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hb.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,_,rfl⟩ := hy.sections
  unfold Boxed; is_internal

theorem box_chart (hb : Framed b) {f : ∀ i, z.sig.Arr (a i) (b i)} (hf : Boxed f) :
    Boxed (fun i => (x i).chart (f i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hb.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,_,rfl⟩ := hf.sections
  unfold Boxed; is_internal

omit hx in
theorem box_sides (hb : Framed b) {y : ∀ i, Batch (prod (a i) (b i))} (hy : Boxed y) :
    Boxed (fun i => (y i).high) ∧ Boxed (fun i => (y i).low) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hb.pack
  obtain ⟨_,_,rfl⟩ := hy.sections
  unfold Boxed
  constructor <;> is_internal

theorem box_press : Boxed (fun i => (x i).press) := by
  refine (box_sides ha ha (box_chart ha hx ha (f := fun _ => HX.Knobs.id _) ?_)).1
  obtain ⟨_,_,rfl⟩ := ha.pack
  unfold Boxed; is_internal

theorem wide_plan (h : ∀ i, (x i).Ready) : Wide (fun i => (x i).plan (h i)) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  constructor <;> dsimp only [plan,rawPlan]
  · is_internal
  · unfold Boxed; is_internal

theorem wide_pan (h : ∀ i, (x i).Ready) {p : I → z.P} (hp : IsInternal p) :
    Wide (fun i => (x i).pan (p i) (h i)) := by
  refine ⟨?_,(wide_plan ha hx h).x⟩
  simp only [pan,smelt,glazed_g]
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  obtain ⟨_,rfl⟩ := hp
  is_internal

theorem box_wallet : IsInternal (fun i => (x i).wallet) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  is_internal

theorem box_wrap : Boxed (fun i => (x i).wrap) := by
  obtain ⟨_,_,rfl⟩ := ha.pack
  obtain ⟨_,_,rfl⟩ := hx.sections
  unfold Boxed; is_internal

end Batch

namespace Stamp

variable (ha : Framed a) (hb : Framed b) {s : ∀ i, Stamp (a i)} (hs : Boxed s)
include ha hb hs

theorem box_pair {t : ∀ i, Stamp (b i)} (ht : Boxed t) :
    Boxed (fun i => (s i).pair (t i)) :=
  Batch.box_press (ha.prod hb)
    (Batch.box_pair ha (box_batch ha hs) hb (box_batch hb ht))

theorem box_rows {f : ∀ i, z.sig.Arr (a i) (b i)} (hf : Boxed f) :
    Boxed (fun i => (s i).map (f i)) ∧ Boxed (fun i => (s i).ker (f i)) :=
  Batch.box_sides ha hb (Batch.box_chart ha (box_batch ha hs) hb hf)
