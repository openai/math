module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.ROutcome
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RJoinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBuildSailing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasChart

-- internal

/-!
# From early data (or AF construction) to physical Cauchy horizon

This is the interface for V R2.1–R2.4 and the geometric part of V R7.

Both results give an embedded early patch, then more after generating
its emitters and tip geometry (`Echoes`). The key for this sequencing
is that we can place the one-sided development using just the
classification toward the past, i.e., before proving visibility or
studying exits.

* `closed_slab`: for each early construction in a closed universe we
  get a patch with bridge to the early CH. No dependence on closedness
  here! A local isometric placement of the early initial data suffices.
* `af_slab`: AF construction. This time a bridge with much more
  geometry covers the entire future. We place using a global
  identification of the data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global

set_option autoImplicit false
public section
noncomputable section

open Set
open EarlySlab (disc)

variable {M : Atlas 3} {D : Dev M} {d : CData M} {J : ℕ}

/-- Assemble in MG from a local identification of the initial data.
Gives the collapse patch; with its `Echoes`, further horizon geometry. -/
theorem closed_slab (hM : M.Good ⊤) (ho : M.Open) (hne : M.pts.Nonempty)
    {Λ : ℝ} (hD : D.MG Λ d) (hJ : 100 ≤ J)
    {E : EarlySlab} (he : E.Sound Λ J)
    {f : X 3 → M} (hf : (Atlas.euclid disc).Embedding M ⊤ f)
    (data : EqOn E.data.eval ((Atlas.euclid disc).pullData M f d).eval disc) :
    ∃ P, ClosedSlab D f P Λ J ∧ P.early = E := /-impl-/ by
  have k := strip_harbor he hJ
  have o := EarlySlab.isOpen_disc
  obtain ⟨i, w, e⟩ := k.place (Atlas.good_euclid (thick_of_isOpen o))
    (Atlas.open_euclid o) (strip_realizes he.toRegular) rfl hM ho hne hD hf data
  let P : CollapsePatch D.toST := ⟨E, i⟩
  have m : Mounted D.base Λ J P.bridge E id :=
    ⟨w, k.toRampart, he.toRegular, hD.reg, hD.open_manifold, hD.sc, hD.cauchy⟩
  refine ⟨P, ⟨m.embedded, m.rooted, w, e, ?_, fun c h =>
    ⟨m.portal h c, m.reaches h c, m.boundary h c, m.escape h c⟩⟩, rfl⟩
  intro x hx r
  rw [← P.bridge_region] at r
  obtain ⟨p, hp, eq⟩ := r
  obtain ⟨z, mz, rfl⟩ := (w.initial p hp).mp ⟨x, hx, eq.symm⟩
  exact ⟨z, mz, hD.emb.inj (hf.maps mz) hx ((e mz).symm.trans eq)⟩

/-- For two disjoint placements of initial data: separation of the
corresponding patch regions in the same development. -/
theorem ClosedSlab.unrelated {Λ : ℝ} {f g : X 3 → M} {P Q : CollapsePatch D.toST}
    (hP : ClosedSlab D f P Λ J) (hQ : ClosedSlab D g Q Λ J)
    (disjoint : Disjoint (f '' disc) (g '' disc)) :
    ∀ p ∈ P.region, ∀ q ∈ Q.region, ¬ D.Le p q := /-impl-/ by
  rw [← P.bridge_region, ← Q.bridge_region]
  intro p hp q hq hpq
  obtain ⟨_, ⟨x, hx, rfl⟩, hxp⟩ := hP.window.above hp
  have hxb : D.mark x ∈ D.J D.base :=
    ⟨_, ⟨x, hx, rfl⟩, ST.LeIn.refl hxp.left hxp.left⟩
  refine Set.disjoint_left.mp disjoint (hP.footprint x hx ?_) (hQ.footprint x hx ?_)
  · rw [← P.bridge_region]
    exact hP.window.down hxb hxp hp
  · rw [← Q.bridge_region]
    exact hQ.window.down hxb (hxp.trans hpq) hq

theorem ClosedSlab.disjoint {Λ : ℝ} {f g : X 3 → M} {P Q : CollapsePatch D.toST}
    (hP : ClosedSlab D f P Λ J) (hQ : ClosedSlab D g Q Λ J)
    (disjoint : Disjoint (f '' disc) (g '' disc)) :
    Disjoint P.region Q.region := /-impl-/ by
  refine Set.disjoint_left.mpr fun p hp hq => hP.unrelated hQ disjoint p hp p hq ?_
  rw [← P.bridge_region] at hp
  have hm := ST.J_subset (hP.window.above hp)
  exact ST.LeIn.refl hm hm

/-- Assemble all three AF pieces in MG. Again gives the patch;
with its `Echoes`, a bridge exhausting the future, and more. -/
theorem af_slab (hM : M.Good ⊤) (ho : M.Open) (hne : M.pts.Nonempty)
    (hD : D.MG 0 d) (hJ : 100 ≤ J)
    {C : Pieces} (hc : C.Sound J) {v : CData (X 3)} (fits : C.FitsInitial v)
    {f : X 3 → M} (hf : (Atlas.euclid univ).Embedding M ⊤ f)
    (onto : SurjOn f univ M.pts)
    (data : EqOn v.eval ((Atlas.euclid univ).pullData M f d).eval univ) :
    ∃ P, AFSlab D C P J := /-impl-/ by
  obtain ⟨G, joined⟩ := hc.join fits
  have k : Corridor C J G v := ⟨joined, hc⟩
  obtain ⟨i, w, e⟩ := (k.harbor hJ).place
    (Atlas.good_euclid (thick_of_isOpen isOpen_univ))
    (Atlas.open_euclid isOpen_univ) k.realizes rfl hM ho hne hD hf data
  let B : Bridge D.toST := G.bay i
  have m : Mounted D.base 0 J B C.early G.early :=
    ⟨w, k.rampart, k.e, hD.reg, hD.open_manifold, hD.sc, hD.cauchy⟩
  have base : D.base ⊆ B.region := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := onto hx
    exact ⟨_, m.foot_inside ⟨z, hz, rfl⟩, e hz⟩
  refine ⟨inlet B C.early G.early, rfl, m.embedded, m.rooted, ?_⟩
  intro es c κlo κstar pos echoes
  have h : Fleet (S := D.toST) D.base J G i v es c κlo κstar :=
    ⟨m, k, base, pos, echoes⟩
  exact ⟨m.boundary echoes pos, ⟨B, _, h.sea hJ⟩, fun _ p _ => h.timelike p,
    fun _ _ _ _ => h.singular⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global
