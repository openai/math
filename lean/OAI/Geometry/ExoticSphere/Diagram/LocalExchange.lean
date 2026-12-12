import OAI.Geometry.Skein.FramedCurve.Arcs

/-!
A framed exchange of links is specified by a common exterior and a crossing triple inside an
embedded cube.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev Base := ℝ × ℝ

abbrev Solid := Base × ℝ

abbrev floorPlane : OpenManifold 2 := R.prod R

abbrev ambientSpace : OpenManifold 3 := floorPlane.prod R

def planeOrientation : Orientation.Field floorPlane :=
  (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation).neg

def spaceOrientation : Orientation.Field ambientSpace :=
  Manifold.Orientation.rightFirst planeOrientation Manifold.Orientation.realOrientation

/-- Height vector. -/
def vertical : Solid := ((0, 0), 1)

def det (p q : Base) := p.1*q.2 - p.2*q.1

def shadow (a : ℝ → Solid) : ℝ → Base := Prod.fst ∘ a

def vel (a : ℝ → Solid) : ℝ → Base := deriv (shadow a)

structure Interval where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

abbrev Interval.cl (a : Interval) := Icc a.lo a.hi

abbrev Interval.op (a : Interval) := Ioo a.lo a.hi

structure Prism where
  x : Interval
  y : Interval
  z : Interval

namespace Prism
variable (k : Prism)

abbrev base : Set Base := k.x.cl ×ˢ k.y.cl

abbrev floor : Set Base := k.x.op ×ˢ k.y.op

abbrev block : Set Solid := k.base ×ˢ k.z.cl

abbrev center : Set Solid := k.floor ×ˢ k.z.op

structure Elbow (a : ℝ → Solid) : Prop where
  smooth : ∀ t ∈ seg, SmoothAt R ambientSpace a t
  flat : EmbeddedArc floorPlane .edge (shadow a)
  maps : MapsTo (shadow a) seg k.base
  inner : MapsTo (shadow a) (Ioo 0 1) k.floor
  left : shadow a 0 ∉ k.floor
  right : shadow a 1 ∉ k.floor
  height : ∀ t ∈ seg, (a t).2 ∈ k.z.op

end Prism

structure CrossingArcs where
  prism : Prism
  a : Fin 3 → ℝ → Solid
  b : Fin 3 → ℝ → Solid

def CrossingArcs.trace (w : CrossingArcs) (i : Fin 3) : Set Solid :=
  (w.a i '' seg) ∪ (w.b i '' seg)

structure CrossingArcs.Proper (w : CrossingArcs) : Prop where
  «over» (i) : w.prism.Elbow (w.a i)
  under (i) : w.prism.Elbow (w.b i)
  separate : ∀ i, i ≠ 1 →
    Disjoint (shadow (w.a i) '' seg) (shadow (w.b i) '' seg)
  cross :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1,
      (∀ r ∈ seg, ∀ s ∈ seg, shadow (w.a 1) r = shadow (w.b 1) s ↔ r = t ∧ s = u) ∧
      (w.b 1 u).2 < (w.a 1 t).2 ∧ 0 < det (vel (w.a 1) t) (vel (w.b 1) u)
  later :
    w.a 0 0 = w.a 1 0 ∧ w.a 0 1 = w.b 1 1 ∧
    w.b 0 0 = w.b 1 0 ∧ w.b 0 1 = w.a 1 1
  earlier :
    w.a 2 0 = w.a 1 0 ∧ w.a 2 1 = w.b 1 0 ∧
    w.b 2 0 = w.b 1 1 ∧ w.b 2 1 = w.a 1 1

variable {M N : OpenManifold 3} {o : Orientation.Field M} {e : Orientation.Field N}

/-- Stage placement in a 3-manifold M. -/
structure RepresentsCrossing (o : Orientation.Field M) (s : Fin 3 → Set M.X)
    (v : Fin 3 → M.X → ModelSpace M)
    (w : CrossingArcs) (f : Solid → M.X) : Prop where
  proper : w.Proper
  positive : ∀ x ∈ w.prism.block, Manifold.Orientation.PreservesOrientationAt spaceOrientation o f x
  inj : InjOn f w.prism.block
  screen : ∀ i, ∀ x ∈ w.prism.block, f x ∈ s i ↔ x ∈ w.trace i
  up : ∀ i, ∀ x ∈ w.trace i, ∃ r : ℝ,
    0 < r ∧ v i (f x) = r • derivAt ambientSpace M f x vertical
  outside (i) : ∀ᶠ x in 𝓝ˢ (f '' w.prism.center)ᶜ,
    (x ∈ s i ↔ x ∈ s 1) ∧ (x ∈ s 1 → v i x = v 1 x)

/-- An oriented prism exhibits the triple. -/
def RealizesTriple (o : Orientation.Field M) (s : Fin 3 → Set M.X)
    (v : Fin 3 → M.X → ModelSpace M) :
    Prop :=
  ∃ w f, RepresentsCrossing o s v w f

/-- Standard-span interval. -/
def sides : Interval := ⟨-1, 1, by norm_num⟩

def cube : Prism := ⟨sides, sides, sides⟩

def rescaleUnit (u : ℝ) : ℝ := 2*u-1

lemma Interval.sub (a : Interval) : a.op ⊆ a.cl := Ioo_subset_Icc_self

namespace Prism

lemma floor_open (k : Prism) : IsOpen k.floor := isOpen_Ioo.prod isOpen_Ioo

lemma floor_sub (k : Prism) : k.floor ⊆ k.base :=
  fun _ h => ⟨k.x.sub h.1, k.y.sub h.2⟩

lemma compact (k : Prism) : IsCompact k.block :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

lemma sub (k : Prism) : k.center ⊆ k.block :=
  fun _ h => ⟨k.floor_sub h.1, k.z.sub h.2⟩

lemma core_open (k : Prism) : IsOpen k.center := k.floor_open.prod isOpen_Ioo

lemma Elbow.within {k a} (h : Elbow k a) : MapsTo a seg k.block :=
  fun _ m => ⟨h.maps m, k.z.sub (h.height _ m)⟩

end Prism

lemma CrossingArcs.Proper.within {w : CrossingArcs} (h : w.Proper) (i) :
    w.trace i ⊆ w.prism.block :=
  union_subset (h.over i).within.image_subset (h.under i).within.image_subset

lemma CrossingArcs.Proper.trace_compact {w : CrossingArcs} (h : w.Proper) (i) :
    IsCompact (w.trace i) :=
  (isCompact_Icc.image_of_continuousOn (f := w.a i)
    (fun _ m => ((h.over i).smooth _ m).continuous.continuousWithinAt)).union
    (isCompact_Icc.image_of_continuousOn
        (fun _ m => ((h.under i).smooth _ m).continuous.continuousWithinAt))

namespace RepresentsCrossing

variable {s : Fin 3 → Set M.X} {v : Fin 3 → M.X → ModelSpace M} {w : CrossingArcs} {f : Solid → M.X}

lemma stroke (h : RepresentsCrossing o s v w f) : RealizesTriple o s v :=
  ⟨w, f, h⟩

lemma smoothAt (h : RepresentsCrossing o s v w f) {x} (m : x ∈ w.prism.block) :
    SmoothAt ambientSpace M f x :=
  LocalDiffeoAt.smoothAt (h.positive x m).regular

lemma maps (h : RepresentsCrossing o s v w f) {i x} (m : x ∈ w.trace i) : f x ∈ s i :=
  (h.screen i _ (h.proper.within _ m)).mpr m

lemma extent (h : RepresentsCrossing o s v w f) (i) :
    ∃ d : Set M.X, IsCompact d ∧ d ⊆ f '' w.prism.center ∧
      ∀ x ∉ d, (x ∈ s i ↔ x ∈ s 1) ∧ (x ∈ s 1 → v i x = v 1 x) := by
  obtain ⟨u, op, cu, au⟩ := mem_nhdsSet_iff_exists.mp (h.outside i)
  have l : uᶜ ⊆ f '' w.prism.center := compl_subset_comm.mpr cu
  have cp := w.prism.compact.image_of_continuousOn (f := f)
    (fun _ m => (h.smoothAt m).continuous.continuousWithinAt)
  exact ⟨_, cp.of_isClosed_subset op.isClosed_compl (l.trans (image_mono w.prism.sub)), l,
    fun _ n => au (not_not.mp n)⟩

/-- Partial placement carrying the prism. `t,y` extend the images through g inside u, and are
the same from stage to stage off the image of u. -/
lemma place [T2Space N.X] (h : RepresentsCrossing o s v w f)
    {g : M.X → N.X} {u : Set M.X} (inside : f '' w.prism.block ⊆ u)
    (hg : ∀ x ∈ u, Manifold.Orientation.PreservesOrientationAt o e g x) (inj : InjOn g u)
    {t : Fin 3 → Set N.X} {y : Fin 3 → N.X → ModelSpace N}
    (matchOn : ∀ i, ∀ x ∈ u,
      (g x ∈ t i ↔ x ∈ s i) ∧ (x ∈ s i → y i (g x) = derivAt M N g x (v i x)))
    (off : ∀ i, ∀ x ∉ g '' u,
      (x ∈ t i ↔ x ∈ t 1) ∧ (x ∈ t 1 → y i x = y 1 x)) :
    RepresentsCrossing e t y w (g ∘ f) where
  proper := h.proper
  positive x m := (h.positive x m).comp (hg _ (inside ⟨_, m, rfl⟩))
  inj := inj.comp h.inj (fun _ m => inside ⟨_, m, rfl⟩)
  screen i x m := (matchOn i _ (inside ⟨_, m, rfl⟩)).1.trans (h.screen i x m)
  up i x m := by
    obtain ⟨r, p, a⟩ := h.up i _ m
    refine ⟨r, p, ?_⟩
    have b := h.proper.within _ m
    have l := inside ⟨_, b, rfl⟩
    rw [Function.comp_apply, (matchOn i _ l).2 (h.maps m), a, map_smul,
      (LocalDiffeoAt.smoothAt (hg _ l).regular).d_comp (h.smoothAt b)]
    rfl

  outside i := by
    obtain ⟨c, cp, sub, eq⟩ := h.extent i
    have d := cp.image_of_continuousOn (f := g) (fun _ m => (LocalDiffeoAt.smoothAt
      (hg _ (inside (image_mono w.prism.sub (sub m)))).regular).continuous.continuousWithinAt)
    have le : g '' c ⊆ (g ∘ f) '' w.prism.center := by
      rw [image_comp]
      exact image_mono sub
    refine eventually_of_mem (d.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (compl_subset_compl.mpr le)) ?_
    intro z n
    by_cases m : z ∈ g '' u
    · obtain ⟨x, l, rfl⟩ := m
      have in1 := matchOn i _ l
      have in2 := matchOn 1 _ l
      have a := eq x (fun m => n ⟨_, m, rfl⟩)
      refine ⟨in1.1.trans (a.1.trans in2.1.symm), fun hz => ?_⟩
      have h1 := in2.1.mp hz
      rw [in2.2 h1, in1.2 (a.1.mpr h1), a.2 h1]
    exact off i _ m

end RepresentsCrossing
end Diagram

end

end OAI.Geometry.ExoticSphere

/-! Suppose drawing an exchange of links in a 3-manifold. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve

private local instance : T2Space ambientSpace.X := inferInstanceAs (T2Space Solid)
private lemma near_left {s t : Set Solid}
    (d : Disjoint s t) (h : IsCompact t) {x} (hx : x ∈ s) :
    s =ᶠ[𝓝 x] (s ∪ t : Set Solid) := by
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds (Set.disjoint_left.mp d hx)]
    with y hy
  exact propext ⟨Or.inl, fun g => g.resolve_right hy⟩

lemma along_vertical {s : Set Solid} {p} :
    VelocityAlong ambientSpace ambientSpace id (fun _ => vertical) s p :=
  (VelocityAlong.zero smoothAt_fst.smoothGermWithin).pair
    (velocityAlong_vec smoothAt_snd.smoothGermWithin
    (smoothAt_const (B := R) (1 : ℝ)).smoothGermWithin)

namespace Prism.Elbow
variable {k : Prism} {a : ℝ → Solid}

lemma vertical_chunk (h : k.Elbow a) : EmbeddedArc ambientSpace .edge a where
  reg t ht := (h.flat.reg t ht).of_comp (h.smooth t ht) smoothAt_fst
  inj _ ht _ hu e := h.flat.inj ht hu (congrArg Prod.fst e)

lemma vertical_bare (h : k.Elbow a) :
    TransverseField ambientSpace (a '' seg) (fun _ => vertical) := by
  refine ⟨h.vertical_chunk.curveSet, fun _ _ => along_vertical, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ v
  obtain ⟨u, e⟩ := tangent_within (h.vertical_chunk.immersedArc t ht)
    ((h.vertical_chunk.map_span ht).ge.trans (map_mono nhdsWithin_le_nhds)) v
  have : u = 0 := by
    apply (h.flat.immersedArc t ht).inj
    rw [map_zero]
    unfold shadow
    erw [smoothAt_fst.d_comp (h.smooth t ht), ContinuousLinearMap.comp_apply, e, d_fst]
    rfl
  rw [this, map_zero] at e
  exact zero_ne_one (congrArg (Prod.snd : Solid → ℝ) e)

lemma vertical_mid (h : k.Elbow a) {p} (hp : p ∈ a '' seg) (hc : p ∈ k.center) :
    InteriorPoint ambientSpace (a '' seg) p := by
  obtain ⟨t, ht, rfl⟩ := hp
  apply h.vertical_chunk.interiorPoint ht
  rintro (rfl|rfl)
  · exact h.left hc.1
  · exact h.right hc.1

end Prism.Elbow

namespace CrossingArcs.Proper
variable {w : CrossingArcs}

lemma vertical_disjoint (h : w.Proper) (i) :
    Disjoint (w.a i '' seg) (w.b i '' seg) := by
  rw [Set.disjoint_right]
  rintro _ ⟨s, hs, rfl⟩ ⟨r, hr, e⟩
  have q : shadow (w.a i) r = shadow (w.b i) s := congrArg Prod.fst e
  by_cases hi : i = 1
  · subst i
    obtain ⟨t, _, u, _, c, l, _⟩ := h.cross
    obtain ⟨rfl, rfl⟩ := (c r hr s hs).mp q
    exact l.ne (congrArg Prod.snd e.symm)
  exact Set.disjoint_right.mp (h.separate i hi) ⟨s, hs, rfl⟩ ⟨r, hr, q⟩

lemma vertical_bare (h : w.Proper) (i) :
    TransverseField ambientSpace (w.trace i) (fun _ => vertical) := by
  have a := (h.over i).vertical_bare
  have b := (h.under i).vertical_bare
  apply TransverseField.glue (h.trace_compact i)
  rintro p (l|r)
  · exact ⟨_, _, a, near_left (h.vertical_disjoint i) b.compact l, .rfl⟩
  · refine ⟨_, _, b, ?_, .rfl⟩
    rw [CrossingArcs.trace, union_comm]
    exact near_left (h.vertical_disjoint i).symm a.compact r

lemma vertical_mid (h : w.Proper) {i p} (hp : p ∈ w.trace i) (hc : p ∈ w.prism.center) :
    InteriorPoint ambientSpace (w.trace i) p := by
  rcases hp with l|r
  · exact ((h.over i).vertical_mid l hc).congr
      (near_left (h.vertical_disjoint i) (h.under i).vertical_bare.compact l)
  rw [CrossingArcs.trace, union_comm]
  exact ((h.under i).vertical_mid r hc).congr
    (near_left (h.vertical_disjoint i).symm (h.over i).vertical_bare.compact r)

end CrossingArcs.Proper

variable {M N : OpenManifold 3} {o : Orientation.Field M} {e : Orientation.Field N}

structure ExactFraming (o : Orientation.Field M) (s : Fin 3 → Set M.X)
    (v : Fin 3 → M.X → ModelSpace M)
    (w : CrossingArcs) (f : Solid → M.X) : Prop extends RepresentsCrossing o s v w f where
  vertical_eq : ∀ i, ∀ x ∈ w.trace i, v i (f x) = derivAt ambientSpace M f x vertical

def RealizesFrame (o : Orientation.Field M) (s : Fin 3 → Set M.X) (v : Fin 3 → M.X → ModelSpace M) :
    Prop :=
  ∃ w f, ExactFraming o s v w f

variable {s : Fin 3 → Set M.X} {v : Fin 3 → M.X → ModelSpace M} {w : CrossingArcs} {f : Solid → M.X}

lemma RealizesFrame.stroke (h : RealizesFrame o s v) : RealizesTriple o s v :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h.toRepresentsCrossing⟩

lemma ExactFraming.place [T2Space N.X] (h : ExactFraming o s v w f)
    {g : M.X → N.X} {u : Set M.X} (inside : f '' w.prism.block ⊆ u)
    (hg : ∀ x ∈ u, Manifold.Orientation.PreservesOrientationAt o e g x) (inj : InjOn g u)
    {t : Fin 3 → Set N.X} {y : Fin 3 → N.X → ModelSpace N}
    (matchOn : ∀ i, ∀ x ∈ u,
      (g x ∈ t i ↔ x ∈ s i) ∧ (x ∈ s i → y i (g x) = derivAt M N g x (v i x)))
    (off : ∀ i, ∀ x ∉ g '' u,
      (x ∈ t i ↔ x ∈ t 1) ∧ (x ∈ t 1 → y i x = y 1 x)) :
    ExactFraming e t y w (g ∘ f) where
  toRepresentsCrossing := h.toRepresentsCrossing.place inside hg inj matchOn off
  vertical_eq i p hp := by
    have m := h.proper.within _ hp
    have k : f p ∈ u := inside ⟨_, m, rfl⟩
    rw [comp_apply, (matchOn i _ k).2 (h.maps hp), h.vertical_eq _ _ hp,
      (LocalDiffeoAt.smoothAt (hg _ k).regular).d_comp (h.smoothAt m)]
    rfl

lemma ExactFraming.congr (h : ExactFraming o s v w f)
    {t : Fin 3 → Set M.X} {y : Fin 3 → M.X → ModelSpace M}
    (e : ∀ i, s i = t i)
    (d : ∀ i, EqOn (v i) (y i) (s i)) :
    ExactFraming o t y w f := by
  obtain rfl := funext e
  exact {
    h with
    vertical_eq := fun i p hp => (d _ (h.maps hp)).symm.trans (h.vertical_eq i p hp)
    up := fun i p hp => d _ (h.maps hp) ▸ h.up i p hp
    outside := fun i => (h.outside i).mono fun x ⟨p, k⟩ => ⟨p, fun hx =>
      (d _ (p.mpr hx)).symm.trans ((k hx).trans (d _ hx))⟩
  }

structure FrameOnSupport (M : OpenManifold 3) (s : Set M.X) (v : M.X → ModelSpace M) : Prop where
  bare : TransverseField M s v
  mid : ∀ p ∈ s, InteriorPoint M s p

namespace FrameOnSupport
variable {S : Set M.X} {Vv : M.X → ModelSpace M}

def framedDiagram (h : FrameOnSupport M S Vv) : Ribbon M :=
  Ribbon.ofTransverseField S Vv h.bare h.mid

lemma framedDiagram_v (h : FrameOnSupport M S Vv) : EqOn h.framedDiagram.v Vv S :=
  fun _ hp => Ribbon.ofTransverseField_v hp

lemma of_framedDiagram (a : Ribbon M) : FrameOnSupport M a.s a.v :=
  ⟨a.transverseField, a.interiorPoint⟩

lemma congr {T y} (h : FrameOnSupport M S Vv) (e : S = T) (d : EqOn Vv y S) :
    FrameOnSupport M T y := by
  subst T
  exact ⟨h.bare.congr d, h.mid⟩

end FrameOnSupport

lemma ExactFraming.frameOnSupport [T2Space M.X] (h : ExactFraming o s v w f)
    {j : Fin 3} (k : FrameOnSupport M (s j) (v j)) (i : Fin 3) :
    FrameOnSupport M (s i) (v i) := by
  let U := f '' w.prism.center
  have u : IsOpen U := LocalDiffeoAt.isOpen_image _ w.prism.core_open
    fun _ hp => (h.positive _ (w.prism.sub hp)).regular
  have out : ∀ᶠ y in 𝓝ˢ Uᶜ, (y ∈ s j ↔ y ∈ s i) ∧ (y ∈ s i → v j y = v i y) := by
    filter_upwards [h.outside i, h.outside j] with y a b
    exact ⟨b.1.trans a.1.symm, fun hy =>
      (b.2 (a.1.mp hy)).trans (a.2 (a.1.mp hy)).symm⟩
  let t := f '' w.trace i
  have sub : t ⊆ s i := image_subset_iff.mpr fun _ hp => h.maps hp
  have mem {x} (hx : x ∈ U) : x ∈ t ↔ x ∈ s i := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨fun z => sub z, fun z => ⟨p, (h.screen i _ (w.prism.sub hp)).mp z, rfl⟩⟩
  have E : s i = s j \ U ∪ t := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx, mem hx]
    have e := ((out.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds).1
    exact ⟨fun z => Or.inl ⟨e.mpr z, hx⟩, fun z => z.elim (fun l => e.mp l.1) (fun r => sub r)⟩
  have imm : ∀ p ∈ w.trace i, ImmersionAt ambientSpace M f p :=
    fun _ hp => LocalDiffeoAt.immersionAt (h.positive _ (h.proper.within i hp)).regular
  have inj := h.inj.mono (h.proper.within i)
  have a : TransverseField M t (v i) :=
    (h.proper.vertical_bare i).image imm inj (h.vertical_eq i)
  have compact : IsCompact (s i) := E.symm ▸ (k.bare.compact.diff u).union a.compact

  have inner {x} (hx : x ∈ U) : t =ᶠ[𝓝 x] s i :=
    eventually_of_mem (u.mem_nhds hx) fun _ hy => propext (mem hy)
  have outer {x} (hx : x ∉ U) : s j =ᶠ[𝓝 x] s i :=
    (out.filter_mono (nhds_le_nhdsSet hx)).mono fun _ z => propext z.1
  refine ⟨TransverseField.glue compact ?_, ?_⟩
  · intro x hx
    by_cases g : x ∈ U
    · exact ⟨_, _, a, inner g, .rfl⟩
    refine ⟨_, _, k.bare, outer g, eventually_nhdsWithin_iff.mpr ?_⟩
    exact (out.filter_mono (nhds_le_nhdsSet g)).mono fun _ z => z.2
  · intro x hx
    by_cases g : x ∈ U
    · refine InteriorPoint.congr ?_ (inner g)
      obtain ⟨p, hp, rfl⟩ := g
      have m := (h.screen i _ (w.prism.sub hp)).mp hx
      exact (h.proper.vertical_mid m hp).map (imm _ m)
        (compact_map (h.proper.trace_compact i)
          (fun _ hy => (imm _ hy).continuous.continuousWithinAt) inj m)
    exact (k.mid x (Eq.mpr (outer g).eq_of_nhds hx)).congr (outer g)

lemma RealizesFrame.frameOnSupport [T2Space M.X] (h : RealizesFrame o s v)
    {j : Fin 3} (k : FrameOnSupport M (s j) (v j)) (i : Fin 3) :
    FrameOnSupport M (s i) (v i) :=
  let ⟨_, _, h⟩ := h
  h.frameOnSupport k i

lemma RealizesFrame.realizes_framing (h : RealizesFrame o s v)
    (k : ∀ i, FrameOnSupport M (s i) (v i)) :
    RealizesFrame o (fun i => (k i).framedDiagram.s) (fun i => (k i).framedDiagram.v) :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h.congr (fun _ => rfl) (fun i => (k i).framedDiagram_v.symm)⟩

open Classical in
lemma frameOnSupport_cube [T2Space M.X]
    {ι : Type*} [Finite ι] [DecidableEq ι]
    {S : (ι → Fin 3) → Set M.X} {Vv : (ι → Fin 3) → M.X → ModelSpace M}
    (h : ∀ p j, RealizesFrame o (fun i => S (update p j i)) (fun i => Vv (update p j i)))
    {base} (k : FrameOnSupport M (S base) (Vv base))
    (p : ι → Fin 3) : FrameOnSupport M (S p) (Vv p) := by
  suffices ∀ u : Finset ι, ∀ q : ι → Fin 3, (∀ j ∉ u, q j = base j) →
      FrameOnSupport M (S q) (Vv q) by
    let fint := Fintype.ofFinite ι
    exact this Finset.univ p (by simp)
  intro u
  induction u using Finset.induction with
  | empty =>
    intro q e
    obtain rfl := funext (fun j => e j (by simp))
    exact k
  | @insert j u _ ih =>
    intro q e
    have k' := ih (update q j (base j)) (fun l hl => by
      by_cases e' : l = j
      · rw [e', update_self]
      rw [update_of_ne e',e l (by simp [e',hl])])
    simpa using (h q j).frameOnSupport k' (q j)

end Diagram

end

end OAI.Geometry.ExoticSphere
