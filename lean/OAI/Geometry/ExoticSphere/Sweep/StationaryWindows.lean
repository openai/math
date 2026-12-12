import OAI.Geometry.ExoticSphere.Sweep.MountedBoxes

/-!
Choose stationary spatial windows and separate their contents from the varying exterior of a graph.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

variable {X : Type} {M N T : Manifold.Collars.CollaredPiece 2} {k l : ℕ} {A : OpenManifold k}
  {B : OpenManifold l}
    {s : Set A.X} {s' : Set B.X} {r : B.X → A.X}

/-- A monochrome site with normalized total-color field. -/
structure UnitWeightSite (N : Manifold.Collars.CollaredPiece 2) where
  base : WeightedTangle.Site N
  mono : SingleWeight 1 base

abbrev UnitWeightSite.site (t : UnitWeightSite N) : WeightedTangle.Site N :=
  { t.base with
    boundary := t.base.fiber 1
    mergesWeights := SupportedAt.mergesWeights t.mono }

lemma UnitWeightSite.mono_site (t : UnitWeightSite N) : SingleWeight 1 t.site := t.mono

abbrev resetPorts (s : WeightedTangle.Site N) (f : ℝ → WeightedTangle.Boundary N)
    (e : s.fiber = f) :
    WeightedTangle.Site N :=
  { s with
    fiber := f
    mergesWeights := e ▸ s.mergesWeights
    marked := e ▸ s.marked
    covers := e ▸ s.covers
    realizable := e ▸ s.realizable }

def UnitWeightSite.empty (N : Manifold.Collars.CollaredPiece 2) : UnitWeightSite N :=
  let f := vac N
  have e : f.fiber = (fun _ => emptyBoundary N) := funext (vac_cl N)
  { base := resetPorts f _ e
    mono := fun _ _ => emptyTangle_boundaryFrame N }

private lemma site_ext_heq {s t : WeightedTangle.Site N} (es : s.boundary = t.boundary)
    (ec : s.fiber = t.fiber) (en : s.count = t.count) (ep : HEq s.port t.port) :
    s = t := by
  cases s
  cases t
  cases es
  cases ec
  cases en
  cases ep
  rfl

lemma UnitWeightSite.empty_site (N : Manifold.Collars.CollaredPiece 2) :
    (UnitWeightSite.empty N).site = vac N :=
  site_ext_heq rfl (funext (vac_cl N)).symm rfl .rfl

abbrev UnaryFan (a : WeightedTangle.Site N) (b : WeightedTangle.Site M) :=
  AdmissibleOp (L := unary N) (fun _ => a) b

abbrev SlotOp (a : WeightedTangle.Boundary N) (b : WeightedTangle.Boundary M) :=
  Insertion (M := unary N) (fun _ => a) b

def UniqueWeight (s : Set X) (w : X → Profile M) (d : X → Embedding N M) : Prop :=
  ∀ p ∈ s, SupportedAt 1 (pullColoredFrame d w p)

structure GuardedWindow (A : OpenManifold k) (s : Set A.X) (w : A.X → Profile M)
    (t : UnitWeightSite N)
    (b : WeightedTangle.Site M) (d : A.X → Embedding N M) : Prop where
  guarded : ExtendibleAtPorts A s (fun _ => t.site) b (sole ∘ d) w
  unitWeight : UniqueWeight s w d

/-- Captured spatial wire exterior with pointed panel. -/
structure CapturesExterior (w : Profile M) (d : Embedding N M) {a : WeightedTangle.Site N}
    {b : WeightedTangle.Site M}
    (F : UnaryFan a b) : Prop where
  panel : F.placements = sole d
  ext : ∀ c, EqOn (F.profile c) (w c) (Exterior (sole d))

structure ExteriorFamily (A : OpenManifold k) (s : Set A.X) (w : A.X → Profile M)
    (t : UnitWeightSite N)
    {b : WeightedTangle.Site M} (d : A.X → Embedding N M) (F : A.X → UnaryFan t.site b) : Prop where
  interior_nonempty : Nonempty N.inside.X
  unitWeight : UniqueWeight s w d
  stationary p : p ∈ s → CapturesExterior (w p) (d p) (F p)
  nest c : PullbackAgreesAtInfinity s (t.site.fiber c) d (fun p => w p c)
  wide c : InsertionFamilyOn A s (fun p => (F p).fiber c)
  plot {P : Topology.Prism} {f : P.E → A.X} :
    SmoothChangeOn (vec P.E) A P.s s f → AdmissibleOpPlot (fun q : P => F (f q.val))

variable {b : WeightedTangle.Site M} {t : UnitWeightSite N} {w : A.X → Profile M}
  {d : A.X → Embedding N M}
    {F : A.X → UnaryFan t.site b}

section ExteriorCapture
variable {a : WeightedTangle.Site N} {w : Profile M} {d : Embedding N M} {F : UnaryFan a b}

lemma CapturesExterior.aim (h : CapturesExterior w d F) (c) : (F.fiber c).placements = sole d :=
  (F.placements_eq c).trans h.panel

lemma CapturesExterior.img (h : CapturesExterior w d F) (c) :
    F.profile c = (Exterior (sole d)).indicator (w c) := by
  rw [← F.out c (fun _ => a.realizable.choose c), h.panel]
  refine indicator_congr ?_
  intro x hx
  have e := congrFun (F.out c (fun _ => a.realizable.choose c)) x
  rw [h.panel, indicator_of_mem hx] at e
  exact e.trans (h.ext c hx)

lemma CapturesExterior.capture (h : CapturesExterior w d F) (c) :
    ExtendsExterior (w c) (sole d) (F.fiber c) where
  exact_e := h.aim c
  out x y hx := by
    have e := congrFun (F.out c x) y
    rw [h.panel, indicator_of_mem hx] at e
    exact e.trans (h.ext c hx)

lemma CapturesExterior.disjointColors (h : CapturesExterior w d F) (hm : DisjointWeights w) :
    DisjointWeights F.profile := by
  intro i j x hi hj
  rw [h.img] at hi hj
  by_cases hx : x ∈ Exterior (sole d)
  · rw [indicator_of_mem hx] at hi hj
    exact hm i j x hi hj
  · exact (hi (indicator_of_notMem hx _)).elim

lemma CapturesExterior.unique {G : UnaryFan a b} (h : CapturesExterior w d F)
    (k : CapturesExterior w d G) :
    F = G :=
  AdmissibleOp.ext (ColoredOp.ext (fun i => by rw [h.panel, k.panel])
    (funext (fun _ => by rw [h.img,k.img])))

end ExteriorCapture

lemma ExteriorFamily.juvenile (h : ExteriorFamily A s w t d F) :
    SmoothEmbeddingFamily A s d :=
  (show SmoothEmbeddingFamily A s (fun p => ((F p).fiber 1).placements ()) from (h.wide 1).smooth
      ()).congr
    (fun p hp => congrFun ((h.stationary p hp).aim 1) ())

lemma UniqueWeight.reindex (h : UniqueWeight s w d) (hr : MapsTo r s' s) :
    UniqueWeight s' (w ∘ r) (d ∘ r) :=
  fun _ hp => h _ (hr hp)

lemma ExteriorFamily.reparam (h : ExteriorFamily A s w t d F) (hr : SmoothChangeOn B A s' s r) :
    ExteriorFamily B s' (w ∘ r) t (d ∘ r) (F ∘ r) where
  interior_nonempty := h.interior_nonempty
  unitWeight := h.unitWeight.reindex hr.maps
  stationary _ hp := h.stationary _ (hr.maps hp)
  nest c := (h.nest c).reindex hr.maps
  wide c := (h.wide c).reparam hr
  plot m := h.plot (hr.comp m)

section

variable [T2Space A.X]

/-- Close a `GuardedWindow` by a persistent cleared `AdmissibleOp`. -/
lemma GuardedWindow.exteriorFamily (h : GuardedWindow A s w t b d) (cs : IsCompact s)
    (ns : s.Nonempty) :
    ∃ F : A.X → UnaryFan t.site b, ExteriorFamily A s w t d F := by
  obtain ⟨D, e⟩ := h.guarded.realizesExtension cs ns
  have plot {P : Topology.Prism} {f : P.E → A.X} (g : SmoothChangeOn (vec P.E) A P.s s f) :
      ColoredOpPlot (fun q : P => D (f q.val)) :=
    let hg : RealizesExtension (vec P.E) P.s ((sole ∘ d) ∘ f) (w ∘ f) (D ∘ f) :=
      ⟨fun c => (e.smoothFamily c).reparam g,
       fun _ hp => e.placed _ (g.maps hp),
       fun _ hp => e.exterior _ (g.maps hp)⟩
    hg.pp (h.guarded.reparam g P.cell.compact)
  let A₀ (p : s) : UnaryFan t.site b :=
    ⟨D p.val, (plot (P := Topology.Prism.unit) (.const p.val p.prop)).clear _⟩
  obtain ⟨ρ, k⟩ := exists_retract ns
  refine ⟨A₀ ∘ ρ, h.guarded.inside (), h.unitWeight, ?_,
    fun c => (h.guarded.extension c).nest (), fun c => (e.smoothFamily c).reparam k.change,
    fun g => plot (k.change.comp g)⟩
  intro p hp
  refine ⟨?_, ?_⟩
  · change (D (ρ p).val).placements = _
    rw [k.fix hp]; exact e.placed p hp
  · intro c x hx
    change (D (ρ p).val).profile _ _ = _
    rw [k.fix hp]; exact e.eq hp hx c

abbrev FactorsThrough (s : Set X) (e : X → Embedding T M) (d : X → Embedding N M)
    (q : X → Embedding T N) :=
  Factors s (sole ∘ e) d (sole ∘ q)

theorem ExteriorFamily.nestGuardedWindow (h : ExteriorFamily A s w t d F)
    {u : UnitWeightSite T} {e : A.X → Embedding T M}
    (k : GuardedWindow A s w u b e)
    (lt : LiesIn s (sole ∘ e) d)
    (ns : s.Nonempty) :
    ∃ q, GuardedWindow A s (pullColoredFrame d w) u t.site q ∧ FactorsThrough s e d q := by
  obtain ⟨q, hq⟩ := lt.factors ns
  have := h.interior_nonempty
  refine ⟨slotFamily q (), ⟨hq.extendibleAtPorts h.juvenile lt k.guarded h.nest, ?_⟩, hq⟩
  intro p hp c ne
  exact (hq.pullFrame_pullFrame hp () (w p c)).trans (k.unitWeight p hp c ne)

end

/-- Plane witness, in raw coordinates. -/
def PlanarFrame (r : ℝ) {σ : WeightedTangle.Boundary Manifold.Collars.planeCylinder}
    (x : DecoratedTangle σ) :=
  ∃ z : Frame PortSpace, core z = frame x ∧ GraphFamily.PlanarNormal z r

def PlanarPair {a : WeightedTangle.Boundary N} (x y : DecoratedTangle a) :=
  ∃ (I : Type) (_ : Nonempty I) (_ : Finite I)
    (g : Manifold.Collars.CollaredDecomposition (Boxes I) N) (σ : I →
        WeightedTangle.Boundary Manifold.Collars.planeCylinder)
    (F : Insertion (M := Boxes I) σ a) (_ : ComponentIdentification g F)
    (x' y' : ∀ i, DecoratedTangle (σ i)),
    F.insert x' = x ∧ F.insert y' = y ∧
    ∀ i, ∃ v, v ≠ 0 ∧ PlanarFrame v (x' i) ∧ PlanarFrame v (y' i)

def LocalPlanarPairs (s : Set X) (w : X → Profile M)
    (t : UnitWeightSite N) (d : X → Embedding N M) :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ (x y : DecoratedTangle t.site.boundary),
    frame x = pullColoredFrame d w p 1 → frame y = pullColoredFrame d w q 1 →
      PlanarPair x y

lemma LocalPlanarPairs.reindex (h : LocalPlanarPairs s w t d) (hr : MapsTo r s' s) :
    LocalPlanarPairs s' (w ∘ r) t (d ∘ r) :=
  fun _ hp _ hq => h _ (hr hp) _ (hr hq)

structure StationaryWindow (A : OpenManifold k) (s : Set A.X) (w : A.X → Profile M)
    (t : UnitWeightSite N)
    (b : WeightedTangle.Site M) (d : A.X → Embedding N M) : Prop where
  guardedWindow : GuardedWindow A s w t b d
  still : LocalPlanarPairs s w t d

variable {I : Type} {f : I → CylinderMap A.X M}

structure LocalBoxes (A : OpenManifold k) (s : Set A.X) (w : A.X → Profile M)
    (b : WeightedTangle.Site M)
    (f : I → CylinderMap A.X M) : Prop where
  mounts : DisjointCylinders A s f
  planarFrame (i) : ∃ v, v ≠ 0 ∧ ∀ p ∈ s,
    GraphFamily.PlanarNormal (copy (f i) (fun p => w p 1) p) v
  unitWeightLabels : ∃ τ : I → WeightedTangle.Site Manifold.Collars.planeCylinder,
    (∀ i, SingleWeight 1 (τ i)) ∧ agreesOnCylinders s f w τ
  otherWeightsVanish (i) : ∀ p ∈ s, ∀ c : ℝ, c ≠ 1 →
    ∀ z ∈ block (f i) p, w p c z = 0
  finiteWeights : DiskCylinders.FiniteColors s w
  regularAtEnds c : AgreesAtInfinity s (b.fiber c) (fun p => w p c)
  regularOnExterior c : ∀ p ∈ s, ∀ x ∈ exterior f p,
    RegularFamilyAt A (Inner M) s (fun p => w p c) (p, x)

theorem LocalBoxes.stationaryWindow_of_assembledMaps [Finite I] [Nonempty I] [T2Space A.X]
    (h : LocalBoxes A s w b f) (cs : IsCompact s)
    {e} (anc : RealizesSlots s f e)
    {g : Manifold.Collars.CollaredDecomposition (Boxes I) N} (k : AssemblesMaps g s e d) :
    ∃ t, StationaryWindow A s w t b d := by
  obtain ⟨τ, hue, ears⟩ := h.unitWeightLabels
  obtain ⟨a, m⟩ := AssemblesPorts.fuse g τ
  have hh :=
    k.extendibleAtPorts m (h.mounts.extendibleAtPorts anc cs ears h.finiteWeights h.regularAtEnds
        h.regularOnExterior)
  let t : UnitWeightSite N := ⟨a, m.monochrome hue⟩
  refine ⟨t, ⟨⟨⟨⟨hh.portConditions.hasPortChart, hh.portConditions.clear⟩, hh.extension,
          hh.compactlyContained, hh.finiteColors, hh.inside⟩, ?_⟩, ?_⟩⟩
  · intro p hp c cn
    funext y
    apply blank_pullFrame
    obtain ⟨i, x, rfl⟩ := g.core.cover y
    change w p c ((d p).f (g.componentInteriorMap i x)) = _
    rw [k _ hp]
    exact h.otherWeightsVanish i p hp c cn _ (anc.inside hp i ⟨x, rfl⟩)
  · intro p hp q hq x y hx hy
    obtain ⟨P, bp⟩ := m.cl 1
    let v := fun i => (τ i).realizable.choose 1
    obtain ⟨x', rfl⟩ := (bp.joint g).surjective v x
    obtain ⟨y', rfl⟩ := (bp.joint g).surjective v y
    refine ⟨I, inferInstance, inferInstance, g, _, P, bp, x', y', rfl, rfl, fun i => ?_⟩
    obtain ⟨r, n, z⟩ := h.planarFrame i

    have whit (l) (hl : l ∈ s) u (hu : frame (P.insert u) = pullColoredFrame d w l 1) :
        PlanarFrame r (u i) := by
      refine ⟨_, ?_, z l hl⟩
      rw [(h.mounts.slot i).core (anc i) hl]
      change pullFrame _ (e l i).f (w l 1) = _
      rw [← k.scan hl, show pullFrame _ (d l).f (w l 1) = _ from hu.symm, ← bp.bulk i]
      exact congrArg Field.frame (P.pull_insert u i)
    exact ⟨r, n, whit p hp _ hx, whit q hq _ hy⟩

theorem LocalBoxes.stationaryWindow [Finite I] [Nonempty I] [T2Space A.X]
    (h : LocalBoxes A s w b f) (cs : IsCompact s) (ns : s.Nonempty)
    {U : Set (A.X × M.inside.X)}
    (sub : ∀ p ∈ s, ∀ i, ∀ z ∈ K, (p, f i p z) ∈ U) :
    ∃ (N : Manifold.Collars.CollaredPiece 2) (t : UnitWeightSite N) (d : A.X → Embedding N M),
      StationaryWindow A s w t b d ∧ CompactlyContained s (sole ∘ d) U := by
  obtain ⟨e, anc⟩ := h.mounts.realizesSlots ns
  obtain ⟨d, k⟩ :=
    AssemblesMaps.gather (Manifold.Collars.DisjointUnion.collaredDecomposition (Boxes I))
      (h.mounts.disjointFamily anc) ns
  obtain ⟨t, nt⟩ := h.stationaryWindow_of_assembledMaps cs anc k
  exact ⟨_, _, _, nt, k.compactlyContained (h.mounts.compactlyContained anc cs sub)⟩

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
