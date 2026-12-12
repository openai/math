import OAI.Geometry.ExoticSphere.VertexCharge.RibbonNormalForm
import OAI.Geometry.Skein.FramedCurve.RibbonIsotopy
import OAI.Geometry.Skein.FramedFamily.IsotopyStability

/-!
Product isotopies move the vertex ribbons into the prescribed collar regions.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

namespace ExoticSphere.VertexCharge

lemma disk_torusBand (x y : orientedOpenDisk.X) :
    ∃ p : CompactIsotopy orientedOpenDisk.toOpenManifold, p.f 1 x = y := by
  have c : IsPreconnected (disk : Set ℂ) := by
    convert (convex_ball (0 : ℂ) 1).isPreconnected
    ext z
    rw [Metric.mem_ball, dist_zero_right]; rfl
  obtain ⟨p, w, e⟩ := AffineGerms.move
    (by erw [smoothPlane.atlas.dim]; decide)
    disk.isOpen c (fun _ : Unit => x.val) (fun _ => y.val)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => x.property) (fun _ => y.property) (fun _ => .id ℝ ℂ)
    (by
      intro
      change 0 < LinearMap.det (LinearMap.id (R := ℝ) (M := ℂ))
      simp)
  let r := CompactIsotopy.restrict (p := p) (U := disk) w
  exact ⟨⟨r.f, r.start, r.smooth, r.support⟩, Subtype.ext (e ()).1⟩

variable {Y : Manifold.Collars.OrientedManifold 3}
attribute [local instance] Manifold.Collars.OrientedManifold.secondCountable
  Manifold.Collars.OrientedManifold.hausdorff

lemma off_axis (f : Manifold.Collars.OrientedEmbedding diskBundle Y) (a : Ribbon Y.toOpenManifold) :
    ∃ b, Ribbon.Isotopic a b ∧ ∀ z : Circle, f.f (z, diskCenter) ∉ b.s := by
  have : Nonempty diskBundle.X := ⟨(1, diskCenter)⟩
  let g := invFun f.f
  let π (y : Y.X) := (g y).2.val
  have l : LeftInverse g f.f := leftInverse_invFun f.inj
  have h (x) : SmoothAt Y.toOpenManifold smoothPlane π (f.f x) :=
    (localDiffeoAt_val (A := smoothPlane) disk _).smoothAt.comp
      ((placeHere f x).of_left (g := g) (Eventually.of_forall l)).smoothAt.snd
  obtain ⟨w, m, d⟩ := ((haarAE_frequently (a.usual_miss π) diskCenter.val).and_eventually
    (disk.isOpen.eventually_mem diskCenter.property)).exists
  let v : orientedOpenDisk.X := ⟨w, d⟩
  obtain ⟨p, e⟩ := disk_torusBand v diskCenter
  have : CompactSpace smoothCircle.X := inferInstanceAs (CompactSpace Circle)
  let q : CompactIsotopy diskBundle.toOpenManifold := p.prodRight smoothCircle
  obtain ⟨b, t, s⟩ := a.exists_isotopic_image (q.embed (placeHere f) f.inj)
  refine ⟨b, t, fun z => ?_⟩
  rw [s, show (z, diskCenter) = q.f 1 (z, v) from Prod.ext rfl e.symm,
    ← CompactIsotopy.embed_inside (l := placeHere f) (hi := f.inj)]
  rintro ⟨y, hy, ey⟩
  obtain rfl := ((q.embed (placeHere f) f.inj).f 1).injective ey
  exact m _ ⟨hy, h _⟩ (by unfold π; rw [l])

lemma VertexModel.from_pantsBundle {c : Bool} (T : VertexModel Y c) (a : Ribbon Y.toOpenManifold) :
    ∃ b : Ribbon pantsBundle.toOpenManifold, Ribbon.Isotopic a (b.place T.base) := by
  obtain ⟨z, m, h⟩ : ∃ z, Ribbon.Isotopic a z ∧ z.s ⊆ range T.base.f := by
    cases c
    · exact ⟨_, .refl _, fun y _ => T.prod_surj rfl y⟩
    obtain ⟨z, m, h⟩ := off_axis (T.tube rfl) a
    refine ⟨_, m, fun y hy => ?_⟩
    rcases T.cover y with e|⟨_,p,rfl⟩
    · exact e
    exact (h p hy).elim
  obtain ⟨b, rfl⟩ := z.place_range T.base h
  exact ⟨b, m⟩

end ExoticSphere.VertexCharge

namespace ExoticSphere.VertexCharge.VertexModel
variable {Y : Manifold.Collars.OrientedManifold 3} {c : Bool} (T : VertexModel Y c)

def core : Set Y.X := ⋃ h, range (T.tube h).f

def portions : Option (Free c) → Set Y.X
  | none => T.core
  | some i => range (T.collarPlacement i).f

def CoreRibbons : Set (Ribbon Y.toOpenManifold) :=
  {z | z = Ribbon.empty _ ∨ ∃ h y, z = Ribbon.place y (T.tube h)}

lemma coreRibbons_central {z} (h : z ∈ T.CoreRibbons) : T.Central z := by
  rcases h with rfl | ⟨_,y,rfl⟩
  · exact central_empty
  · exact central_tube _

lemma coreRibbons {z : Ribbon Y.toOpenManifold} (h : z.s ⊆ T.core) : z ∈ T.CoreRibbons := by
  cases c
  · refine Or.inl (Ribbon.ext ?_ ?_)
    · exact eq_empty_iff_forall_notMem.mpr fun _ hx => by simpa [core] using h hx
    · exact fun _ hx => by simpa [core] using h hx
  · obtain ⟨a, rfl⟩ := z.place_range (T.tube rfl) (fun _ hx => by simpa [core] using h hx)
    exact Or.inr ⟨_, _, rfl⟩

lemma assemble_from_portions (z : Ribbon Y.toOpenManifold) (h : z.s ⊆ ⋃ i, T.portions i) :
    ∃ (f : Free c → SlotRibbon) (x : Ribbon Y.toOpenManifold) (hx : x ∈ T.CoreRibbons),
      z = T.assemble f x (T.coreRibbons_central hx) := by
  have o (i) : IsOpen (T.portions i) := by
    cases i
    · exact isOpen_iUnion (fun h => (T.tube h).embedding.isOpen_range)
    · exact (T.collarPlacement _).embedding.isOpen_range

  have d : Pairwise (fun i j => Disjoint (T.portions i) (T.portions j)) := by
    have a (i : Free c) : Disjoint (T.portions (some i)) T.core :=
      disjoint_iUnion_right.mpr fun h => T.collarPlacement_tube i h
    rintro (_ | i) (_ | j) n
    · exact (n rfl).elim
    · exact (a j).symm
    · exact a i
    · exact T.collarPlacement_disjoint (fun e => n (congrArg _ e))
  obtain ⟨b, s, e⟩ := z.partition _ o d h
  choose f m using fun i => (b (some i)).place_range (T.collarPlacement i) (s (some i))
  refine ⟨f, _, T.coreRibbons (s none), Ribbon.graph_inj ?_⟩
  simp only [e, assemble_graph, peripheralRibbon_graph, m]
  ext y
  rw [mem_iUnion, Option.exists, mem_union, mem_iUnion]

def Low (a : Ribbon pantsBundle.toOpenManifold) : Prop :=
  ∀ p ∈ a.s, ∃ i, Pages.PlanarCurves.depth (n := 2) i p.2.val < 1/4

lemma depth_portion (p : pantsBundle.X) {i}
    (h : Pages.PlanarCurves.depth (n := 2) i p.2.val < 1/4) :
    T.base.f p ∈ ⋃ j, T.portions j := by
  by_cases e : i = none → c = false
  · exact mem_iUnion.mpr ⟨some ⟨i, e⟩, (T.mem_collarPlacement ⟨i, e⟩ p).mpr
      (h.trans (by norm_num))⟩

  push Not at e
  obtain ⟨rfl, w⟩ := e
  have tc : c = true := by simpa using w
  exact mem_iUnion.mpr ⟨none, mem_iUnion.mpr ⟨tc, (T.submerged tc p).mpr h⟩⟩

lemma assemble_from_low (a : Ribbon pantsBundle.toOpenManifold) (h : Low a) :
    ∃ (f : Free c → SlotRibbon) (x : Ribbon Y.toOpenManifold) (hx : x ∈ T.CoreRibbons),
      a.place T.base = T.assemble f x (T.coreRibbons_central hx) :=
  T.assemble_from_portions _ (by
    rintro _ ⟨p, m, rfl⟩
    obtain ⟨_, d⟩ := h p m
    exact T.depth_portion p d)

lemma exists_isotopic_in_collars (a : Ribbon pantsBundle.toOpenManifold) {s t : Set ℂ}
    (h : ∀ p ∈ a.s, p.2.val ∈ s)
    (d : Manifold.PlanarIsotopy.IsotopicWithin smoothPlane (Pages.PlanarCurves.puncturedPlane 2) s
        t)
    (shallow : ∀ x ∈ t, ∃ i, Pages.PlanarCurves.depth (n := 2) i x < 1/4) :
    ∃ a', Ribbon.Isotopic a a' ∧ Low a' := by
  obtain ⟨p, w, rfl⟩ := d
  have : CompactSpace smoothCircle.X := inferInstanceAs (CompactSpace Circle)
  have : T2Space pantsBundle.X := pantsBundle.hausdorff
  let q : CompactIsotopy pantsBundle.toOpenManifold :=
    (CompactIsotopy.restrict (p := p) (U := Pages.PlanarCurves.patch 2) w).prodRight smoothCircle
  obtain ⟨a', m, e⟩ := a.exists_isotopic_image q
  refine ⟨_, m, ?_⟩
  rw [Low, e]
  rintro _ ⟨x, hx, rfl⟩
  exact shallow _ ⟨_, h x hx, rfl⟩

end ExoticSphere.VertexCharge.VertexModel

end

end OAI.Geometry
