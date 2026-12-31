module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Bandwidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Glass.Core

/-!
# Optical certificates for pen packets

Each pen contributes a few angular factors to the Ether. The
eligibility check for these factors is via the angular checklist
(`Deserves`) for its range of snapshots. This is independent
of freeing movement guards at insertion time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Avg Counter Lucid Pen ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {β ρ : Type}

namespace Terrain

variable (e : Terrain p β ρ) (m : Mileage) (t : Toll)

abbrev glass (i : p.Leaf) (c : Panel β ρ) :=
  (e.stage c i).lobby.glass i.cell

def Deserves : Prop :=
  ∀ i b, Glass.Deserves (e.gear m t i) ((e.leaflet i).tau i.cell)
    ((e.soil i).bases b) ((e.soil i).staves b) (Function.curry (e.glass i) b)

/-- Primitive angular factors: cutoffs. -/
abbrev χ (i : p.Leaf) (j : Glass.Ix) : Panel β ρ → OH :=
  fun c z => (e.glass i c).χ j z

/-- Primitive angular factors: reciprocals. -/
abbrev recip (i : p.Leaf) (j : Glass.Ix) : Panel β ρ → OH :=
  fun c z => (e.glass i c).I j z

def offers : Factors β ρ :=
  Set.range (Function.uncurry e.χ) ∪ Set.range (Function.uncurry e.recip)

theorem offers_χ (i : p.Leaf) (j : Glass.Ix) : e.χ i j ∈ e.offers :=
  Or.inl ⟨(i,j), rfl⟩

theorem offers_recip (i : p.Leaf) (j : Glass.Ix) : e.recip i j ∈ e.offers :=
  Or.inr ⟨(i,j), rfl⟩

variable {e m t}

private theorem qualified_coated {Ω : Panel β ρ → Port} {w : ℝ}
    (hp : Ports Ω t.charge w) (hw : 1000 * t.charge ≤ w)
    (f : p.Leaf → Glass.Ix → Panel β ρ → K4 × K4 → K)
    (hf : ∀ i j b, Glass.Coated (e.gear m t i) (Function.curry (f i j) b)) :
    Qualified Ω w (Set.range (fun z : p.Leaf × Glass.Ix => fun c x => (f z.1 z.2 c x : KC))) := by
  refine .range _ (fun i => ⟨1000 * (e.gear m t i.1).pitch,
    fun b => ⟨(hf i.1 i.2 b).uniform.lifts.ofK, fun z _ ha ht =>
      ((hf i.1 i.2 b).uniform.hol z ha ht).ofK⟩⟩) ?_
  rintro ⟨i,j⟩ ⟨b,v⟩ ⟨x,k⟩ hz _ ha ht
  exact ((hf i j b).hol v x k (hp.low _ _ hz) ha fun _ h => disc_anti hw (ht h)).ofK

theorem Deserves.qualified {Ω : Panel β ρ → Port} {w : ℝ} (h : e.Deserves m t)
    (hp : Ports Ω t.charge w) (hw : 1000 * t.charge ≤ w) :
    Qualified Ω w e.offers :=
  .union
    (qualified_coated (m := m) (e := e) hp hw
      (fun i j c => (e.glass i c).χ j) (fun i j b => (h i b).χ j))
    (qualified_coated (m := m) (e := e) hp hw
      (fun i j c => (e.glass i c).I j) (fun i j b => (h i b).I j))

theorem offers_relax (e : Terrain p β ρ) (r : Bool) : (e.relax r).offers = e.offers :=
  rfl

omit [Request] [Design] [Forecast] in
theorem test_relax {g τ m s f} (h : Glass.Test g τ m s f) (r : Bool) :
    Glass.Test g τ m (relaxStave r s) f where
  cutoff := h.cutoff
  paid := h.paid
  reciprocal i := by cases i <;> exact h.reciprocal _
  low i := by cases i <;> exact h.low _
  conic := h.conic

theorem Deserves.relax (h : e.Deserves m t) (r : Bool) : (e.relax r).Deserves m t :=
  fun i b => ⟨fun v => test_relax ((h i b).test v) _, (h i b).χ, (h i b).I⟩

end Terrain

/-- The pen optical aperture, with credentials for using it for a
given meter. Usually other packet types require their own checks at
the same aperture. -/
structure Aperture (e : Terrain p β ρ) (meter : Counter.Meter)
    (Ω : Panel β ρ → Port) (w : ℝ) (ether : Ether β ρ) : Prop where
  deserves : e.Deserves meter.m meter.t
  charge : 1000 * meter.t.charge ≤ w
  budget : w ≤ meter.w
  entry (i : p.Leaf) : w ≤ (i.key meter.m).w 0
  ports : Ports Ω meter.t.charge w
  bandwidth : Bandwidth Ω w ether
  takes : ∀ f ∈ e.offers, ether (joint f)

namespace Aperture

variable {e : Terrain p β ρ} {meter : Counter.Meter}
  {Ω : Panel β ρ → Port} {w : ℝ} {ether : Ether β ρ}

theorem χ (h : Aperture e meter Ω w ether) (i : p.Leaf) (j : Glass.Ix) :
    ether (joint (e.χ i j)) :=
  h.takes _ (e.offers_χ ..)

theorem recip (h : Aperture e meter Ω w ether) (i : p.Leaf) (j : Glass.Ix) :
    ether (joint (e.recip i j)) :=
  h.takes _ (e.offers_recip ..)

theorem relax (h : Aperture e meter Ω w ether) (r : Bool) :
    Aperture (e.relax r) meter Ω w ether :=
  { h with deserves := h.deserves.relax _, takes := h.takes }

end Aperture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
