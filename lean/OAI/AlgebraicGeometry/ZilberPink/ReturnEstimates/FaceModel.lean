module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AlignedModel
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.OpenChart
import OAI.AlgebraicGeometry.ZilberPink.Period.Retract
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.AnalyticLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# RootModel alignments for root faces

ReturnBounds's lifting technology; marking as in ReturnBounds.Tag.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Period Set _root_.Topology

variable {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}
variable {π : i → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ}

def display (Y : Hall) (cc : ι → Y.A) (p : Y.Pt) : ι → ℂ :=
  p ∘ cc

omit [Fintype ι] in
lemma continuous_display (Y : Hall) (cc : ι → Y.A) :
    Continuous (display Y cc) :=
  continuous_pi (fun _ => Sol.continuous_apply _)

def Faced (Y : Hall) (cc : ι → Y.A) (r : Root ι) : Prop :=
  r.e.Face Y.E cc

namespace Faced

variable {Y : Hall} {cc : ι → Y.A} (F : Faced Y cc r)
include F

theorem face : r.e.Face Y.E cc := F

theorem base (p : Y.Pt) : display Y cc p ∈ r.base :=
  F.face.solves.map p.toRingHom

theorem inj : Function.Injective (display Y cc) :=
  fun _ _ h => Sol.equivAlgHom.injective (F.face.ext h)

theorem lands (hx : x ∈ range (display Y cc)) :
    range (display Y cc) ⊆ r.hull x :=
  ((isPreconnected_range (continuous_display ..)).subset_connectedComponentIn hx
    (range_subset_iff.mpr F.base)).trans subset_closure

theorem open_preimage (h : InArea X π j r x) (good : X.Good) :
    IsOpen (display Y cc ⁻¹' area X π j r x) :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_display Y cc).continuousAt, Filter.Eventually.of_forall F.base⟩)
      (h.germ_of_mem good hp)

theorem travels (h : InArea X π j r x) (good : X.Good)
    (hx : x ∈ range (display Y cc)) :
    area X π j r x ⊆ range (display Y cc) ∧
      IsPathConnected (display Y cc ⁻¹' area X π j r x) := by
  have := isConnected_iff_connectedSpace.mp h.connected
  obtain ⟨p,hp⟩ := hx
  obtain ⟨z,e,c⟩ := F.face.lift_continuous
    (continuous_subtype_val (p := (· ∈ area X π j r x)))
    (fun t => area_mem t.prop) ⟨x,h.self⟩ (Sol.equivAlgHom p) hp
  let y : area X π j r x → Y.Pt := Sol.equivAlgHom.symm ∘ z
  have eq t : display Y cc (y t) = t := e t
  refine ⟨fun a ha => ⟨_,eq ⟨a,ha⟩⟩, (F.open_preimage h good).isConnected_iff_isPathConnected.mp ?_⟩
  convert isConnected_range ((Sol.continuous_iff y).mpr c) using 1
  exact Subset.antisymm
    (fun p hp => ⟨_, F.inj (eq ⟨_,hp⟩)⟩)
    (range_subset_iff.mpr fun t => by rw [mem_preimage,eq]; exact t.prop)

end Faced

namespace RootModel

variable {D : RootModel ι X}
variable (coords : D.f.ψ ∘ X.coord = D.cc ∘ π) (good : X.Good)
include coords good

theorem together {s : Set D.Y.Mark} (hs : IsPreconnected s)
    (maps : MapsTo D.place s (area X π j r x))
    {m} (ms : m ∈ s) (hit : m ∈ D.region π j r x) :
    s ⊆ D.region π j r x := by
  let u := fun n => D.place n ∘ π
  have c : Continuous u := continuous_pi fun _ =>
    (continuous_apply _).comp D.continuous_place
  have lifts : MapsTo u s (X.U j) := fun _ hn => area_sector (maps hn)
  have e : EqOn D.f.lift (X.lift j ∘ u) s := by
    refine X.H.covering.eqOn_of_comp_eqOn hs D.f.lift.continuous.continuousOn
      ((good.continuousOn j).comp c.continuousOn lifts) ?_ ms hit.2
    intro n hn
    apply good.isEmbedding_coords.injective
    rw [Function.comp_apply,D.f.loc_lift]
    change D.Y.loc n ∘ (D.f.ψ ∘ X.coord) = X.place _
    rw [coords, Function.comp_apply, good.section_lift _ _ (lifts hn)]
    rfl
  exact fun n hn => ⟨maps hn,e hn⟩

theorem aligned (F : Faced D.Y D.cc r) (h : InArea X π j r x)
    (m : D.Y.Mark) (hit : m ∈ D.region π j r x) (eq : D.place m = x) :
    D.Aligned π j r x := by
  have hx : x ∈ range (display D.Y D.cc) := ⟨_,eq⟩
  refine ⟨coords,fun s => F.lands hx ⟨_,rfl⟩,?_,?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have o : IsOpen (D.place ⁻¹' area X π j r x) :=
      (F.open_preimage h good).preimage D.Y.loc.continuous
    have a : p ∈ connectedComponentIn (D.place ⁻¹' area X π j r x) p :=
      mem_connectedComponentIn hp.1
    exact Filter.mem_of_superset (o.connectedComponentIn.mem_nhds a)
      (together coords good isPreconnected_connectedComponentIn
        (mapsTo_iff_subset_preimage.mpr (connectedComponentIn_subset ..)) a hp)
  · obtain ⟨s,c⟩ := F.travels h good hx
    intro y hy
    obtain ⟨q,rfl⟩ := s hy
    obtain ⟨p,hp⟩ := c.joinedIn _ hit.1 q hy
    obtain ⟨g,e,g0⟩ := D.Y.covering.exists_path_lifts p.toContinuousMap m p.source
    have gg t : D.place (g t) = display D.Y D.cc (p t) :=
      congrArg (display D.Y D.cc) (congrFun e t)
    refine ⟨g 1, together coords good (isPreconnected_range g.continuous) ?_
      ⟨_,g0⟩ hit ⟨_,rfl⟩, by rw [gg,p.target]⟩
    rintro _ ⟨t,rfl⟩; rw [gg]; exact hp t

end RootModel
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
