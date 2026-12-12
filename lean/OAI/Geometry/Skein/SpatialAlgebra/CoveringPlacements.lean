import OAI.Geometry.Skein.SpatialAlgebra.Envelope
import OAI.Geometry.Skein.SpatialAlgebra.OpenImageFactorization

/-!
Covering placements induce Dwyer–Kan equivalences on suitable local diagrams.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology Manifold.Gluing Manifold.Cutting
open TangleCategory EnhancedSewing FramedFamily
namespace PhasedTangle.Insertion

variable {h : PhaseMode} {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable {b : ∀ i, Background h (M i)} {c : Background h N} {z : Insertion b c}

def Exhaustive (z : Insertion b c) : Prop :=
  ∀ y : N.inside.X, ∃ i, y ∈ range (z.placements i).f

lemma Exhaustive.closed (t : z.Exhaustive) (i : ι) :
    IsClosedEmbedding (z.placements i).f := by
  have opn (j : ι) : IsOpenEmbedding (z.placements j).f :=
    .of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.mpr fun x => (place_here (z.placements j) x).continuous)
      (z.placements j).inj
      (IsOpenMap.of_nhds_le (fun x => (place_here (z.placements j) x).map.symm.le))
  refine ⟨(opn i).isEmbedding, isOpen_compl_iff.mp ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨j, hj⟩ := t y
  have ne : j ≠ i := by rintro rfl; exact hy hj
  exact mem_of_superset ((opn j).isOpen_range.mem_nhds hj)
    (fun _ h => disjoint_left.mp (z.disjoint_ranges ne) h)

def Exhaustive.inverseInsert (t : z.Exhaustive) (fills : ∀ i, DecoratedTangle (b i))
    (m : DecoratedTangle c) (i : ι) : DecoratedTangle (b i) :=
  realizeNear (a := gaugePull _ (z.placements i).f (z.gauges i) m.field) (fun x =>
    (m.compatible _).pull (place_here (z.placements i) x).smoothAt (.of_forall fun _ => trivial)
      ((z.gaugeOn i).loc trivial)
      (fun e => ((m.compatible _).regularFrame.surjective e).comp (place_here (z.placements i) x).bij.2))
    (fills i) (by
      rw [← z.pull_insert]
      exact ((t.closed i).tendsto_cocompact.eventually
        (m.agree (z.insert fills))).mono fun _ hx => gaugePull_mono hx)

lemma Exhaustive.inverseInsert_insert (t : z.Exhaustive) (fills : ∀ i, DecoratedTangle (b i))
    (m : DecoratedTangle c) :
    z.insert (t.inverseInsert fills m) = m := by
  refine DecoratedTangle.ext (funext fun y => ?_)
  obtain ⟨i, x, rfl⟩ := t y
  exact (gaugePull_cancel (place_here (z.placements i) x).bij.2).mp
    (congrFun (z.pull_insert (t.inverseInsert fills m) i) x)

lemma Exhaustive.inverseInsert_familyOn (t : z.Exhaustive) (fills : ∀ i, DecoratedTangle (b i))
    {k : ℕ} {P : OpenManifold k} {s : Set P.X} {m : P.X → DecoratedTangle c}
    (hm : DecoratedTangleFamilyOn P s m) (i : ι) :
    DecoratedTangleFamilyOn P s (fun x => t.inverseInsert fills (m x) i) := by
  refine DecoratedTangleFamilyOn.of_near (.const (fills i)) ?_ ?_
  · rw [← z.pull_insert]
    exact ((t.closed i).tendsto_cocompact.eventually
      (hm.agree (.const (z.insert fills)))).mono fun _ hx _ hp => gaugePull_mono (hx _ hp)
  · intro x hx
    exact FamilyCompatibleAt.pull (F := (z.placements i).f ∘ Prod.snd) (G := z.gauges i ∘ Prod.snd)
      (hm.compatible _ hx) (area hx) ((place_here (z.placements i) x.2).smoothAt.comp smoothAt_snd).smoothGermWithin
      self_mem_nhdsWithin
      (((z.gaugeOn i).comp continuous_snd.continuousOn (mapsTo_univ ..)).loc hx)
      (fun e => ((hm.compatible (x.1, (z.placements i).f x.2) hx).regularFrame.surjective hx e).comp (place_here (z.placements i) x.2).bij.2)

lemma Exhaustive.inverseInsert_plot (t : z.Exhaustive) (fills : ∀ i, DecoratedTangle (b i))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {m : s → DecoratedTangle c} (hm : DecoratedTanglePlot m) (i : ι) :
    DecoratedTanglePlot (fun x => t.inverseInsert fills (m x) i) :=
  Eventually.mono hm fun _ q ρ hr => t.inverseInsert_familyOn fills (q ρ hr) i

end PhasedTangle.Insertion

namespace SpatialAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG PhasedTangle
variable {h : PhaseMode} {P Q : Topology.Prism}

namespace CoverMaps
open Index Envelope
variable {X Y : Envelope (allSignatures h)}

/-- Vertical constant specialization at p over P. -/
abbrev focusAt (f : X ⟶ Y) (p : Y.underlying.cell) (P : Topology.Prism) :=
  across f (Topology.Prism.const P (f.underlying.base.unop p)) (Topology.Prism.const P p) (𝟙 P) rfl

lemma focusAt_lifts (f : X ⟶ Y) {p : Y.underlying.cell} (c : Covers f.underlying p)
    (P : Topology.Prism) :
    Surjective (actOnObjects (focusAt f p P).underlying) := by
  intro m
  choose σ H using (active_iff _).mp f.active
  let ff i := (operations f.underlying i).op p
  have t (i) : (ff i).Exhaustive := c.total i
  let fills (i) (j : (operations f.underlying i).used) := (c.occupied j).some
  let n (i) (j : (operations f.underlying i).used) :
      ObjectFamily ((X.underlying.colors j).pull (Topology.Prism.const P (f.underlying.base.unop p))) :=
    ⟨fun q => (t i).inverseInsert (fills i) ((m i).get q) j, (t i).inverseInsert_plot (fills i) (m i).pp j⟩
  let names j := n (σ j) ⟨j, H j⟩
  have e (i) (j) (h : j ∈ (operations f.underlying i).used) : names j = n i ⟨j, h⟩ := by
    cases disjointUses f.underlying (H j) h
    rfl
  refine ⟨names, funext fun i => ObjectFamily.ext fun q => ?_⟩
  change (ff i).insert (fun j => (names j).get q) = _
  exact (congrArg (ff i).insert (funext fun j => congrArg (·.get q) (e i j j.prop))).trans
    ((t i).inverseInsert_insert (fills i) _)

lemma connected_diskCylinder : ConnectedSpace diskCylinder.inside.X := by
  have : ConnectedSpace Manifold.Collars.DiskPoint :=
    isConnected_iff_connectedSpace.mp ((convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  have : ConnectedSpace Band :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
  exact inferInstanceAs (ConnectedSpace (Manifold.Collars.DiskPoint × Band))

lemma diskHom_bijective (f : X ⟶ Y) {p : Y.underlying.cell} (c : Covers f.underlying p)
    (P : Topology.Prism)
    (a : DiskTest h) :
    Bijective (fun g => g ≫ focusAt f p P : (a.testObject ⟶ _) → (a.testObject ⟶ _)) := by
  have C : ∀ j, ConnectedSpace (a.testObject.underlying.colors j).chamber.inside.X :=
    fun _ => connected_diskCylinder
  have : IsIso (focusAt f p P).underlying.base := IsIso.id _
  refine ⟨fun _ _ => ReflectedTrace.cancel a.objectTuple (fun _ => inferInstance) _, fun g => ?_⟩
  refine (ReflectedTrace.factors_iff a.objectTuple C (focusAt f p P) g).mpr
    ⟨?_, focusAt_lifts f c P _⟩
  intro i q y _
  obtain ⟨j, hj⟩ := c.total i y
  exact (operations f.underlying i).supportRegion_range j.prop p hj

lemma focusAt_dk {F : GlobalDiagram h} (r : RespectsDiskTests F) (s : IsLocal F)
    (f : X ⟶ Y) {p : Y.underlying.cell} (c : Covers f.underlying p) (P : Topology.Prism) :
    DGCat.DKEquivalence (F.activeCat.map (focusAt f p P)) :=
  r.dk s (focusAt f p P) fun a =>
    resolvesRepresentable_bijective a.testObject _ fun _ => diskHom_bijective f c _ a

attribute [local instance] DGCat.relativeDK

lemma dk {F : GlobalDiagram h} (r : RespectsDiskTests F) (s : IsLocal F)
    (f : X ⟶ Y) {p : Y.underlying.cell} (c : Covers f.underlying p) :
    DGCat.DKEquivalence (F.activeCat.map f) := by
  let w : WeakEq (F.activeCat.map (Y.step (Topology.Prism.const Topology.Prism.unit p))) :=
    s.prismLocal _ _
  have d := step_across f (Topology.Prism.const Topology.Prism.unit (f.underlying.base.unop p))
    (Topology.Prism.const Topology.Prism.unit p) (𝟙 _) rfl
  rw [← DGCat.weakEq_dk, ← w.left, ← F.activeCat.map_comp, ← d, F.activeCat.map_comp]
  exact WeakEq.comp (s.prismLocal _ _) (focusAt_dk r s f c _)

end CoverMaps

lemma RespectsDiskTests.coverGeneratedLocal {F : GlobalDiagram h} (r : RespectsDiskTests F)
    (s : IsLocal F) :
    CoverGeneratedLocal F :=
  fun {x y _} hf {_} c => CoverMaps.dk (X := ⟨x⟩) (Y := ⟨y⟩) r s ⟨_, hf⟩ c

lemma PhasePair.DiskGenerated.covered {S : PhasePair} (e : S.DiskGenerated) :
    S.Covered :=
  fun h => RespectsDiskTests.coverGeneratedLocal (e.full h).respectsDiskTests (S.isLocal h)

end SpatialAlgebra

end

end OAI.Geometry.Skein
