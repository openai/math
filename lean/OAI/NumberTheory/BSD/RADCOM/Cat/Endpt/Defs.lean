module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
open Filter
open scoped Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {F : (UP U C).Map D}

/-- Close intervals. -/
structure Near (U : Ultrafilter ι) (s t : ∀ i, (C i).Slice) : Prop where
  src : ∀ᶠ i in (U : Filter ι), (s i).Valid
  tgt : ∀ᶠ i in (U : Filter ι), (t i).Valid
  host : ∀ᶠ i in (U : Filter ι), (s i).host = (t i).host
  lo : Tendsto (fun i => dist (s i).lo (t i).lo) (U : Filter ι) (𝓝 0)
  hi : Tendsto (fun i => dist (s i).hi (t i).hi) (U : Filter ι) (𝓝 0)

/-- A basic comparison along nested upper and lower endpoints. -/
structure Lane (U : Ultrafilter ι) (s t : ∀ i, (C i).Slice) : Prop where
  near : Near U s t
  lo : ∀ᶠ i in (U : Filter ι), (s i).lo ≤ (t i).lo
  hi : ∀ᶠ i in (U : Filter ι), (s i).hi ≤ (t i).hi

/-- Termwise arrow of a basic comparison. -/
def via (s t : ∀ i, (C i).Slice) (i : ι) : (C i).Arr :=
  (s i).act (t i) (s i).host.id

/-- A link for the family of intervals. -/
structure Compat (l : F.UPLink) (s : ∀ i, (C i).Slice) : Prop where
  valid : ∀ᶠ i in (U : Filter ι), (s i).Valid
  eq : ∀ᶠ i in (U : Filter ι), l.src i = (s i).obj

/-- Linked intervals identified along a lane. -/
structure Under (l : F.UPLink) (s : ∀ i, (C i).Slice)
    (m : F.UPLink) (t : ∀ i, (C i).Slice) : Prop where
  src : Compat l s
  tgt : Compat m t
  lane : Lane U s t
  eq : l.tgt = m.tgt
  arr : l.Arr m (via s t) l.tgt.id

/-- Identified via common predecessor. -/
def Align (l : F.UPLink) (s : ∀ i, (C i).Slice)
    (m : F.UPLink) (t : ∀ i, (C i).Slice) : Prop :=
  ∃ (n : F.UPLink) (u : ∀ i, (C i).Slice),
    Under n u l s ∧ Under n u m t

end OAI.NumberTheory.BSD.RADCOM.Sheet.Endpt
