import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil

/-!
An immersed projection of a link to the page admits a vertical framing. Local patches record
crossings and their resolutions.
-/

/-! ## Projected links -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

def Reads (A : OpenManifold 2) (Z : OpenManifold 1) (s : Set (A.X × Z.X)) (x : A.X × Z.X) : Prop :=
  ∃ (f : ℝ → A.X × Z.X) (t : ℝ), f t = x ∧
    SmoothAt R (A.prod Z) f t ∧ ImmersionAt R A (Prod.fst ∘ f) t ∧ _root_.Filter.map f (𝓝 t) =
      𝓝[s] x

structure CompactDiagram (A : OpenManifold 2) (Z : OpenManifold 1) (s : Set (A.X × Z.X)) :
    Prop where
  compact : IsCompact s
  reads : ∀ x ∈ s, Reads A Z s x

/-- Smooth vertical velocity. -/
structure VerticalVelocity (Z : OpenManifold 1) where
  vec : Z.X → ModelSpace Z
  along : ∀ z, VelocityAlong Z Z id vec univ z
  ne : ∀ z, vec z ≠ 0

variable {A : OpenManifold 2} {Z : OpenManifold 1}
variable {s : Set (A.X × Z.X)} {x : A.X × Z.X}

lemma Reads.mid (h : Reads A Z s x) : InteriorPoint (A.prod Z) s x := by
  obtain ⟨_, _, rfl, a, b, m⟩ := h
  exact ⟨_, _, rfl, b.of_comp a smoothAt_fst, m⟩

lemma Reads.congr (h : Reads A Z s x) {t} (e : s =ᶠ[𝓝 x] t) : Reads A Z t x := by
  unfold Reads
  rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr e]
  exact h

lemma Reads.map {B : OpenManifold 2} {W : OpenManifold 1} {t : Set (B.X × W.X)}
    (h : Reads A Z s x) {f g}
    (f' : ImmersionAt A B f x.1) (g' : SmoothAt Z W g x.2)
    (mt : _root_.Filter.map (Prod.map f g) (𝓝[s] x) = 𝓝[t] (Prod.map f g x)) :
    Reads B W t (Prod.map f g x) := by
  obtain ⟨p, r, rfl, a, b, m⟩ := h
  refine ⟨Prod.map f g ∘ p, r, rfl, ?_, ?_, by rw [← map_map, m, mt]⟩
  · exact (a.fst.comp_smoothMap f'.smoothAt).pair (a.snd.comp_smoothMap g')
  · change ImmersionAt R B (f ∘ Prod.fst ∘ p) r
    exact f'.comp b

def VerticalVelocity.up (b : VerticalVelocity Z) (A : OpenManifold 2) (x : A.X × Z.X) :
    ModelSpace (A.prod Z) :=
  (0, b.vec x.2)

lemma Reads.out (h : Reads A Z s x) (b : VerticalVelocity Z) :
    b.up A x ∉ tangent (A.prod Z) s x := by
  obtain ⟨f, t, rfl, a, i, m⟩ := h
  rw [tangent_imm (i.of_comp a smoothAt_fst) m]
  rintro ⟨w, e⟩
  change derivAt _ _ _ _ _ = _ at e
  have z : derivAt R A (Prod.fst ∘ f) t w = 0 := by
    rw [smoothAt_fst.d_comp a, d_fst, ContinuousLinearMap.comp_apply, e]
    rfl
  obtain rfl := i.inj (z.trans (map_zero _).symm)
  rw [map_zero] at e
  exact b.ne _ (congrArg Prod.snd e.symm)

namespace CompactDiagram

lemma loop (h : CompactDiagram A Z s) : ClosedCurve (A.prod Z) s :=
  ⟨h.compact, fun _ m => (h.reads _ m).mid⟩

def framedDiagram (h : CompactDiagram A Z s) (b : VerticalVelocity Z) : Ribbon (A.prod Z) :=
  Ribbon.ofTransverseField s (b.up A)
    ⟨h.loop.curveSet,
     fun _ m => (VelocityAlong.zero smoothAt_fst.smoothGermWithin).pair
       ((b.along _).pre smoothAt_snd.smoothGermWithin m (Eventually.of_forall fun _ => mem_univ _)),
     fun _ m => (h.reads _ m).out b⟩
    h.loop.interiorPoint

lemma framedDiagram_v (h : CompactDiagram A Z s) (b : VerticalVelocity Z) (m : x ∈ s) :
    (h.framedDiagram b).v x = b.up A x :=
  Ribbon.ofTransverseField_v m

lemma base [T2Space A.X] (h : CompactDiagram A Z s) (inj : InjOn Prod.fst s) :
    ClosedCurve A (Prod.fst '' s) := by
  refine ⟨h.compact.image continuous_fst, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨_, _, rfl, a, i, e⟩ := h.reads _ m
  exact ⟨_, _, rfl, i, by rw [← map_map, e]; exact compact_map h.compact continuous_fst.continuousOn inj m⟩

lemma graph [T2Space A.X] [Nonempty Z.X]
    (h : CompactDiagram A Z s) (inj : InjOn Prod.fst s) :
    ∃ g, (∀ x ∈ Prod.fst '' s, SmoothGermWithin A Z g (Prod.fst '' s) x) ∧
      s = (fun x => (x, g x)) '' (Prod.fst '' s) := by
  classical
  let g : A.X → Z.X := fun y =>
    if m : y ∈ Prod.fst '' s then m.choose.2 else Classical.ofNonempty
  have q {x} (m : x ∈ s) : g x.1 = x.2 := by
    have a := mem_image_of_mem Prod.fst m
    rw [show g x.1 = a.choose.2 from dite_eq_left a]
    exact congrArg Prod.snd (inj a.choose_spec.1 m a.choose_spec.2)
  refine ⟨g, ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨f, t, rfl, a, i, e⟩ := h.reads _ m
    obtain ⟨r, b, l⟩ := i.ret
    have rt : r (f t).1 = t := l.eq_of_nhds
    refine ⟨(Prod.snd ∘ f) ∘ r, b.comp_smoothMap (by rw [Function.comp_apply, rt]; exact a.snd), ?_⟩
    rw [← compact_map h.compact continuous_fst.continuousOn inj m, ← e]
    have fs : ∀ᶠ u in 𝓝 t, f u ∈ s :=
      (show s ∈ _root_.Filter.map f (𝓝 t) by rw [e]; exact self_mem_nhdsWithin)

    change ∀ᶠ u in 𝓝 t, (f (r (f u).1)).2 = g (f u).1
    filter_upwards [l, fs] with u eq n
    change r (f u).1 = u at eq
    rw [q n, eq]
  · exact fun x m => ⟨x.1, mem_image_of_mem _ m, Prod.ext rfl (q m)⟩
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    beta_reduce; rw [q m]; exact m

end CompactDiagram

def normalizedCrossingVerticalVelocity : VerticalVelocity R where
  vec _ := (1 : ℝ)
  along _ := velocityAlong_vec smoothAt_id.smoothGermWithin (smoothAt_const (B := R) (1 : ℝ)).smoothGermWithin
  ne _ := one_ne_zero (α := ℝ)

lemma compactDiagram_of_vertical {a : Ribbon (A.prod R)} (h : a.Vertical) :
    CompactDiagram A R a.s := by
  refine ⟨a.compact, fun x m => ?_⟩
  obtain ⟨f, t, rfl, i, e⟩ := a.interiorPoint x m
  exact ⟨_, _, rfl, i.smoothAt, imm_fst i ((tangent_imm i e) ▸ h.verticalProjection.out _ m), e⟩

lemma motionIn_flow {M : OpenManifold 3} {u : Set M.X} {U v} {a b : Ribbon M}
    (h : RibbonFamily R M seg U v) (m : ∀ t, t ∈ seg → U t ⊆ u)
    (a0 : a.s = U 0) (av : ∀ x ∈ a.s, a.v x = v (0, x))
    (b1 : b.s = U (1 : ℝ)) (bv : ∀ x ∈ b.s, b.v x = v ((1 : ℝ), x)) :
    MotionIn u a b := by
  obtain ⟨r, k, p⟩ := h.exists_smoothFamily
  refine ⟨r, (Ribbon.ext (a0.trans (p _ seg_zero).1.symm) ?_).symm,
    (Ribbon.ext (b1.trans (p _ seg_one).1.symm) ?_).symm, k,
    fun t n => ((p _ n).1).subset.trans (m t n)⟩
  · exact fun _ n => (av _ n).trans ((p _ seg_zero).2 _ (a0 ▸ n)).symm
  · exact fun _ n => (bv _ n).trans ((p _ seg_one).2 _ (b1 ▸ n)).symm

lemma flat_motionIn [T2Space A.X] {u : Set A.X} {v : Set ℝ}
    {a : Ribbon (A.prod R)} (h : a.Vertical) (s : a.s ⊆ u ×ˢ v) (inj : InjOn Prod.fst a.s)
    (conv : OrdConnected v) {z} (vz : z ∈ v) :
    MotionIn (u ×ˢ v) a ((h.loop_fst inj).layer z) := by
  let g := fun p : ℝ × A.X × ℝ => mix p.1 p.2.2 z
  have r := (h.ribbonFamily_const (P := R) compact_seg).height (g := g)
    (fun _ _ => (mix_smoothAt smoothAt_fst smoothAt_snd.snd (smoothAt_const z)).smoothGermWithin)
    (fun _ _ _ m _ n e => inj m n (by exact (Prod.mk.inj e).1))
  refine motionIn_flow r ?_ ?_ h ?_ (fun _ m => ClosedCurve.layer_v _ z m)
  · rintro t w _ ⟨x, m, rfl⟩
    exact ⟨(s m).1, mix_convex conv.convex w (s m).2 vz⟩
  · simp [g, mix]
  · simp only [ClosedCurve.layer_s, g, mix, sub_self, zero_mul, one_mul, zero_add]
    apply Subset.antisymm
    · rintro ⟨x, y⟩ ⟨⟨w, m, e⟩, rfl⟩
      exact ⟨_, m, Prod.ext e rfl⟩
    · rintro _ ⟨y, m, rfl⟩
      exact ⟨⟨y, m, rfl⟩, rfl⟩

namespace Prism.Elbow
variable {k : Prism} {a : ℝ → Solid}

lemma cont (h : k.Elbow a) : ContinuousOn a seg :=
  fun _ m => (h.smooth _ m).continuous.continuousWithinAt

lemma compact (h : k.Elbow a) : IsCompact (a '' seg) :=
  compact_seg.image_of_continuousOn h.cont

lemma inj (h : k.Elbow a) : InjOn a seg :=
  fun _ m _ n e => h.flat.inj m n (congrArg Prod.fst e)

lemma thin (h : k.Elbow a) : InjOn Prod.fst (a '' seg) := by
  rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ e
  exact congrArg a (h.flat.inj m n e)

lemma reads (h : k.Elbow a) {x} (m : x ∈ a '' seg) (n : x.1 ∈ k.floor) :
    Reads floorPlane R (a '' seg) x := by
  obtain ⟨t, m, rfl⟩ := m
  have z : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨m.1.lt_of_ne (by rintro rfl; exact h.left n),
     m.2.lt_of_ne (by rintro rfl; exact h.right n)⟩
  refine ⟨a, t, rfl, h.smooth _ m, h.flat.reg _ m, ?_⟩
  rw [← compact_map compact_seg h.cont h.inj m,
      nhdsWithin_eq_nhds.mpr (show seg ∈ 𝓝 t from Icc_mem_nhds z.1 z.2)]

end Prism.Elbow

namespace CrossingArcs.Proper
variable {w : CrossingArcs}

private lemma projections_ne (h : w.Proper) {i} (ne : i ≠ 1) {x y}
    (m : x ∈ w.a i '' seg) (n : y ∈ w.b i '' seg) :
    x.1 ≠ y.1 := by
  obtain ⟨t, m, rfl⟩ := m
  obtain ⟨s, n, rfl⟩ := n
  exact fun e => disjoint_left.mp (h.separate _ ne)
    (mem_image_of_mem _ m) ⟨_, n, e.symm⟩

lemma thin (h : w.Proper) {i} (ne : i ≠ 1) :
    InjOn Prod.fst (w.trace i) := by
  rintro x (m|m) y (n|n) e
  · exact (h.over i).thin m n e
  · exact (h.projections_ne ne m n e).elim
  · exact (h.projections_ne ne n m e.symm).elim
  · exact (h.under i).thin m n e

lemma disjoint (h : w.Proper) (i) : Disjoint (w.a i '' seg) (w.b i '' seg) := by
  by_cases ne : i ≠ 1
  · exact disjoint_left.mpr (fun _ m n => h.projections_ne ne m n rfl)
  obtain rfl : i = 1 := not_ne_iff.mp ne
  obtain ⟨_, _, _, _, p, q, _⟩ := h.cross
  refine disjoint_left.mpr ?_
  rintro _ ⟨t, m, rfl⟩ ⟨s, n, e⟩
  obtain ⟨rfl, rfl⟩ := (p _ m _ n).mp (congrArg Prod.fst e.symm)
  exact q.ne (congrArg Prod.snd e)

lemma reads (h : w.Proper) {i x} (m : x ∈ w.trace i) (n : x.1 ∈ w.prism.floor) :
    Reads floorPlane R (w.trace i) x := by
  rcases m with m|m
  · apply ((h.over i).reads m n).congr
    have e := (h.under i).compact.isClosed.isOpen_compl.mem_nhds
      (show x ∈ _ from disjoint_left.mp (h.disjoint i) m)
    filter_upwards [e] with y k using propext (or_iff_left k).symm
  · apply ((h.under i).reads m n).congr
    have e := (h.over i).compact.isClosed.isOpen_compl.mem_nhds
      (show x ∈ _ from disjoint_left.mp (h.disjoint i).symm m)
    filter_upwards [e] with y k using propext (or_iff_right k).symm

lemma center (h : w.Proper) {i x} (m : x ∈ w.trace i) (n : x.1 ∈ w.prism.floor) :
    x ∈ w.prism.center := by
  rcases m with ⟨_,p,rfl⟩|⟨_,p,rfl⟩
  · exact ⟨n, (h.over i).height _ p⟩
  · exact ⟨n, (h.under i).height _ p⟩

end CrossingArcs.Proper

variable {o : Orientation.Field A} {e : Orientation.Field Z} {b : VerticalVelocity Z}
  {u : Set A.X} {v : Set Z.X} {r : ℝ} {q : ℝ → ℝ}

structure SquareChart (o : Orientation.Field A) (u : Set A.X) (r : ℝ) (g : Base → A.X) : Prop where
  positive : ∀ x ∈ square (2*r), Manifold.Orientation.PreservesOrientationAt planeOrientation o g x
  inj : InjOn g (square (2*r))
  maps : MapsTo g (square (2*r)) u

structure HeightCoordinate (e : Orientation.Field Z) (b : VerticalVelocity Z) (v : Set Z.X)
    (L : Interval) (f : ℝ → Z.X) :
    Prop where
  positive : ∀ t ∈ L.cl, Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation e f t
  inj : InjOn f L.cl
  maps : MapsTo f L.cl v
  up : ∀ t ∈ L.cl, derivAt R Z f t (1 : ℝ) = b.vec (f t)

structure CrossingPatch (o : Orientation.Field A) (e : Orientation.Field Z) (b : VerticalVelocity Z)
    (u : Set A.X) (v : Set Z.X) (s : Set (A.X × Z.X)) (r : ℝ) (q : ℝ → ℝ) where
  baseChart : Base → A.X
  heightChart : ℝ → Z.X
  arcs : CrossingArcs
  squareChart : SquareChart o u r baseChart
  heightCoordinate : HeightCoordinate e b v arcs.prism.z heightChart
  size : 0 < r
  matchesStencil : MatchesStencil r q arcs
  old : ∀ x ∈ square (2*r), ∀ z, (baseChart x, z) ∈ s ↔ ∃ y, (x, y) ∈ arcs.trace 1 ∧ heightChart y = z

namespace CrossingPatch
variable (p : CrossingPatch o e b u v s r q)

def area := p.baseChart '' square (2*r)

def inner := p.baseChart '' window (2*r)

def openCore := p.baseChart '' window r

def core := p.baseChart '' square r

lemma inner_sub : p.inner ⊆ p.area := image_mono (window_sub _)

lemma core_sub : p.core ⊆ p.inner := image_mono (square_lt (by linarith [p.size]))

lemma openCore_sub : p.openCore ⊆ p.core := image_mono (window_sub _)

lemma openCore_inner : p.openCore ⊆ p.inner := p.openCore_sub.trans p.core_sub

lemma core_compact : IsCompact p.core :=
  (square_compact _).image_of_continuousOn
    (fun _ m => (LocalDiffeoAt.continuous (p.squareChart.positive _
            (square_mono (by linarith [p.size]) m)).regular).continuousWithinAt)

lemma inner_open : IsOpen p.inner :=
  LocalDiffeoAt.isOpen_image _ (window_open _) (fun _ m => (p.squareChart.positive _
        (window_sub _ m)).regular)

abbrev chart : Solid → A.X × Z.X := Prod.map p.baseChart p.heightChart

lemma base_mem {x} (m : x ∈ p.arcs.prism.block) : x.1 ∈ square (2*r) :=
  p.matchesStencil.base ▸ m.1

lemma positive {x} (m : x ∈ p.arcs.prism.block) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation
      (Manifold.Orientation.rightFirst o e) p.chart x :=
  (p.squareChart.positive _ (p.base_mem m)).prod (p.heightCoordinate.positive _ m.2)

lemma inj : InjOn p.chart p.arcs.prism.block := by
  intro x m y n h
  exact Prod.ext
    (p.squareChart.inj (p.base_mem m) (p.base_mem n) (Prod.mk.inj h).1)
    (p.heightCoordinate.inj m.2 n.2 (Prod.mk.inj h).2)

lemma maps : MapsTo p.chart p.arcs.prism.block (u ×ˢ v) :=
  fun _ m => ⟨p.squareChart.maps (p.base_mem m), p.heightCoordinate.maps m.2⟩

lemma d_vertical {x} (m : x ∈ p.arcs.prism.block) :
    derivAt ambientSpace (A.prod Z) p.chart x Diagram.vertical = b.up A (p.chart x) := by
  have g := LocalDiffeoAt.smoothAt (p.squareChart.positive _ (p.base_mem m)).regular
  have h := LocalDiffeoAt.smoothAt (p.heightCoordinate.positive _ m.2).regular
  change derivAt ambientSpace (A.prod Z) (fun y => ((p.baseChart ∘ Prod.fst) y,
        (p.heightChart ∘ Prod.snd) y)) _ _ = _
  have F : SmoothAt ambientSpace floorPlane Prod.fst x := smoothAt_fst
  have G : SmoothAt ambientSpace R Prod.snd x := smoothAt_snd
  erw [(F.comp_smoothMap g).d_pair (G.comp_smoothMap h), g.d_comp F, h.d_comp G, d_fst, d_snd]
  change (derivAt floorPlane A _ _ 0, derivAt R Z _ _ (1 : ℝ)) = _
  rw [map_zero, p.heightCoordinate.up _ m.2]
  rfl

lemma proper : p.arcs.Proper := p.matchesStencil.toProper

lemma cont (i) : ContinuousOn p.chart (p.arcs.trace i) :=
  fun _ m => (LocalDiffeoAt.continuous (p.positive
        (p.proper.within i m)).regular).continuousWithinAt

def shape (i : Fin 3) : Set (A.X × Z.X) := p.chart '' p.arcs.trace i

lemma compact (i) : IsCompact (p.shape i) :=
  (p.proper.trace_compact i).image_of_continuousOn (p.cont i)

lemma loc {i} (m : x ∈ p.shape i) : x.1 ∈ p.area := by
  obtain ⟨_, a, rfl⟩ := m
  exact ⟨_, p.base_mem (p.proper.within i a), rfl⟩

lemma screen {i x} (m : x ∈ p.arcs.prism.block) :
    p.chart x ∈ p.shape i ↔ x ∈ p.arcs.trace i := by
  refine ⟨?_, fun n => ⟨_, n, rfl⟩⟩
  rintro ⟨y, n, e⟩
  exact p.inj (p.proper.within i n) m e ▸ n

lemma render {x} (m : x ∈ square (2*r)) (i z) :
    (p.baseChart x, z) ∈ p.shape i ↔ ∃ y, (x, y) ∈ p.arcs.trace i ∧ p.heightChart y = z := by
  constructor
  · rintro ⟨⟨_, _⟩, n, h⟩
    obtain rfl := p.squareChart.inj (p.base_mem (p.proper.within i n)) m (Prod.mk.inj h).1
    exact ⟨_, n, (Prod.mk.inj h).2⟩
  · rintro ⟨_, n, rfl⟩
    exact ⟨_, n, rfl⟩

lemma start (m : x.1 ∈ p.area) :
    x ∈ p.shape 1 ↔ x ∈ s := by
  rcases x with ⟨x, z⟩
  change x ∈ _ at m
  obtain ⟨_, n, rfl⟩ := m
  exact (p.render n 1 z).trans (p.old _ n _).symm

lemma outside (m : x.1 ∈ p.area) (n : x.1 ∉ p.openCore) (i) :
    x ∈ p.shape i ↔ x ∈ s := by
  rcases x with ⟨x, z⟩
  change x ∈ _ at m
  obtain ⟨x, m, rfl⟩ := m
  have a : x ∉ window r := fun l => n ⟨_, l, rfl⟩
  rw [p.render m, p.old _ m]
  exact exists_congr (fun _ => and_congr (p.matchesStencil.outside_window i x a _) Iff.rfl)

lemma floor_of_inner {x : Solid} (m : x ∈ p.arcs.prism.block) (n : p.baseChart x.1 ∈ p.inner) :
    x.1 ∈ p.arcs.prism.floor := by
  obtain ⟨y, n, e⟩ := n
  rw [p.matchesStencil.floor]
  exact p.squareChart.inj (window_sub _ n) (p.base_mem m) e ▸ n

lemma center {i} (m : x ∈ p.shape i) (n : x.1 ∈ p.inner) :
    x ∈ p.chart '' p.arcs.prism.center := by
  obtain ⟨_, m, rfl⟩ := m
  exact ⟨_, p.proper.center m (p.floor_of_inner (p.proper.within i m) n), rfl⟩

lemma thin {i} (ne : i ≠ 1) : InjOn Prod.fst (p.shape i) := by
  rintro _ ⟨_, m, rfl⟩ _ ⟨_, n, rfl⟩ e
  exact congrArg p.chart (p.proper.thin ne m n (p.squareChart.inj
    (p.base_mem (p.proper.within i m)) (p.base_mem (p.proper.within i n)) e))

lemma reads [T2Space A.X] [T2Space Z.X] {i}
    (m : x ∈ p.shape i) (n : x.1 ∈ p.inner) :
    Reads A Z (p.shape i) x := by
  obtain ⟨_, m, rfl⟩ := m
  have k := p.proper.within i m
  exact (p.proper.reads m (p.floor_of_inner k n)).map
    (LocalDiffeoAt.immersionAt (p.squareChart.positive _ (p.base_mem k)).regular)
    (LocalDiffeoAt.smoothAt (p.heightCoordinate.positive _ k.2).regular)
    (compact_map (p.proper.trace_compact i) (p.cont i)
      (p.inj.mono (p.proper.within i)) m)

end CrossingPatch

structure CrossingCover (o : Orientation.Field A) (e : Orientation.Field Z) (b : VerticalVelocity Z)
    (u : Set A.X) (v : Set Z.X) (s : Set (A.X × Z.X)) (r : ℝ) (q : ℝ → ℝ)
    (ι : Type) where
  compactDiagram : CompactDiagram A Z s
  maps : s ⊆ u ×ˢ v
  crossingPatch : ι → CrossingPatch o e b u v s r q
  sep : Pairwise (fun i j => Disjoint (crossingPatch i).area (crossingPatch j).area)
  inj_off_charts : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x.1 ∉ ⋃ i, (crossingPatch i).area → x = y

namespace CrossingCover

variable {ι : Type} (B : CrossingCover o e b u v s r q ι)
variable {i : ι}

def resolvedSupport (j : ι → Fin 3) :=
  (s ∩ Prod.fst ⁻¹' (⋃ i, (B.crossingPatch i).inner)ᶜ) ∪ ⋃ i, (B.crossingPatch i).shape (j i)

lemma sub (j) : B.resolvedSupport j ⊆ u ×ˢ v :=
  union_subset (inter_subset_left.trans B.maps)
    (iUnion_subset (fun i => image_subset_iff.mpr (fun _ m =>
      (B.crossingPatch i).maps ((B.crossingPatch i).proper.within _ m))))

lemma inside (j) (m : x.1 ∈ (B.crossingPatch i).area) :
    x ∈ B.resolvedSupport j ↔ x ∈ (B.crossingPatch i).shape (j i) := by
  refine ⟨?_, fun n => Or.inr (mem_iUnion.mpr ⟨_, n⟩)⟩
  rintro (⟨n,l⟩|l)

  · have d : x.1 ∉ (B.crossingPatch i).openCore := fun a =>
      l (mem_iUnion.mpr ⟨i, (B.crossingPatch i).openCore_inner a⟩)
    exact ((B.crossingPatch i).outside m d _).mpr n
  · obtain ⟨k, n⟩ := mem_iUnion.mp l
    by_cases e : i = k
    · exact e ▸ n
    exact (disjoint_left.mp (B.sep e) m ((B.crossingPatch k).loc n)).elim

lemma far (j) (n : x.1 ∉ ⋃ i, (B.crossingPatch i).area) :
    x ∈ B.resolvedSupport j ↔ x ∈ s := by
  constructor
  · rintro (m|m)
    · exact m.1
    obtain ⟨i, k⟩ := mem_iUnion.mp m
    exact (n (mem_iUnion.mpr ⟨_, (B.crossingPatch i).loc k⟩)).elim
  exact fun m => Or.inl ⟨m,
    (compl_subset_compl.mpr (iUnion_mono fun i => (B.crossingPatch i).inner_sub)) n⟩

lemma out (j) (n : x.1 ∉ ⋃ i, (B.crossingPatch i).openCore) :
    x ∈ B.resolvedSupport j ↔ x ∈ s := by
  by_cases d : x.1 ∈ ⋃ i, (B.crossingPatch i).area
  · obtain ⟨i, m⟩ := mem_iUnion.mp d
    exact (B.inside j m).trans ((B.crossingPatch i).outside m (fun k => n (mem_iUnion.mpr ⟨_, k⟩))
        _)
  exact B.far j d

lemma start : B.resolvedSupport (fun _ => 1) = s := by
  ext x
  by_cases d : x.1 ∈ ⋃ i, (B.crossingPatch i).area
  · obtain ⟨i, m⟩ := mem_iUnion.mp d
    exact (B.inside _ m).trans ((B.crossingPatch i).start m)
  exact B.far _ d

lemma leaf {j} (h : ∀ i, j i ≠ 1) : InjOn Prod.fst (B.resolvedSupport j) := by
  intro x m y n e
  by_cases d : x.1 ∈ ⋃ i, (B.crossingPatch i).area
  · obtain ⟨i, k⟩ := mem_iUnion.mp d
    exact (B.crossingPatch i).thin (h i) ((B.inside _ k).mp m) ((B.inside _ (e ▸ k)).mp n) e
  exact B.inj_off_charts x ((B.far _ d).mp m) y ((B.far _ (e ▸ d)).mp n) e d

variable [Finite ι] [T2Space A.X] [T2Space Z.X]

lemma compactDiagram_tape (j) : CompactDiagram A Z (B.resolvedSupport j) where
  compact :=
    (B.compactDiagram.compact.inter_right
      ((isOpen_iUnion (fun i => (B.crossingPatch i).inner_open)).isClosed_compl.preimage continuous_fst)).union
      (isCompact_iUnion fun i => (B.crossingPatch i).compact _)
  reads x m := by
    by_cases d : x.1 ∈ ⋃ i, (B.crossingPatch i).core
    · obtain ⟨i, k⟩ := mem_iUnion.mp d
      have l := (B.crossingPatch i).core_sub k
      apply ((B.crossingPatch i).reads ((B.inside _ ((B.crossingPatch i).inner_sub l)).mp m)
          l).congr
      exact eventually_of_mem (continuous_fst.continuousAt
          ((B.crossingPatch i).inner_open.mem_nhds l))
        (fun _ n => propext (B.inside _ ((B.crossingPatch i).inner_sub n)).symm)

    have le := compl_subset_compl.mpr (iUnion_mono fun i => (B.crossingPatch i).openCore_sub)
    apply (B.compactDiagram.reads x ((B.out j (le d)).mp m)).congr
    exact eventually_of_mem (continuous_fst.continuousAt
        ((isCompact_iUnion fun i => (B.crossingPatch i).core_compact).isClosed.isOpen_compl.mem_nhds d))
      (fun _ n => propext (B.out j (le n)).symm)

def framedResolution (j : ι → Fin 3) : Ribbon (A.prod Z) :=
  (B.compactDiagram_tape j).framedDiagram b

lemma framedResolution_v {j} (m : x ∈ (B.framedResolution j).s) :
    (B.framedResolution j).v x = b.up A x := (B.compactDiagram_tape j).framedDiagram_v b m

omit [Finite ι] [T2Space Z.X] in
lemma near [DecidableEq ι] (j : ι → Fin 3) (i a c)
    (m : x.1 ∉ (B.crossingPatch i).inner) :
    B.resolvedSupport (update j i a) =ᶠ[𝓝 x] B.resolvedSupport (update j i c) := by
  have o : x.1 ∉ (B.crossingPatch i).core := fun n => m ((B.crossingPatch i).core_sub n)
  filter_upwards [continuous_fst.continuousAt
    ((B.crossingPatch i).core_compact.isClosed.isOpen_compl.mem_nhds o)] with y n
  apply propext

  by_cases d : y.1 ∈ ⋃ k, (B.crossingPatch k).area
  · obtain ⟨k, l⟩ := mem_iUnion.mp d
    rw [B.inside _ l, B.inside _ l]
    by_cases e : k = i
    · subst k
      have u : y.1 ∉ (B.crossingPatch i).openCore := fun m => n ((B.crossingPatch i).openCore_sub m)
      rw [(B.crossingPatch i).outside l u, (B.crossingPatch i).outside l u]
    rw [update_of_ne e, update_of_ne e]
  rw [B.far _ d, B.far _ d]

lemma cut [DecidableEq ι] (j) (i) :
    CrossingIn (Manifold.Orientation.rightFirst o e) (u ×ˢ v) (fun c => B.framedResolution
        (update j i c)) := by
  let p := B.crossingPatch i
  have screen (c x) (m : x ∈ p.arcs.prism.block) :
      p.chart x ∈ B.resolvedSupport (update j i c) ↔ x ∈ p.arcs.trace c := by
    rw [B.inside _ (show (p.chart x).1 ∈ (B.crossingPatch i).area from ⟨_, p.base_mem m, rfl⟩),
      update_self]
    exact p.screen m
  refine ⟨fun _ => B.sub _, p.arcs, p.chart,
    ⟨p.proper, fun _ m => p.positive m, p.inj, screen, ?_, ?_⟩,
    p.maps.image_subset⟩
  · intro c x m
    have l := p.proper.within c m
    exact ⟨1, one_pos, by rw [one_smul, p.d_vertical l]; exact B.framedResolution_v ((screen c x l).mpr m)⟩

  · intro c
    refine mem_nhdsSet_iff_forall.mpr (fun x n => ?_)
    change A.X × Z.X at x
    have near : B.resolvedSupport (update j i c) =ᶠ[𝓝 x] B.resolvedSupport (update j i 1) := by
      by_cases h : x.1 ∈ p.inner
      · have void (k) : (B.resolvedSupport k)ᶜ ∈ 𝓝 x :=
          (B.compactDiagram_tape k).compact.isClosed.isOpen_compl.mem_nhds
            (fun m => n (p.center ((B.inside _ (p.inner_sub h)).mp m) h))
        filter_upwards [void (update j i c), void (update j i 1)] with _ l t
        exact propext (iff_of_false l t)
      exact B.near _ _ _ _ h
    exact near.mono (fun y eq =>
      ⟨iff_of_eq eq, fun m => (B.framedResolution_v (Eq.mpr eq m)).trans (B.framedResolution_v m).symm⟩)

lemma of_crossing_cover (t : Ribbon (A.prod Z)) (ts : t.s = s)
    {P} (H : GenerationRules (Manifold.Orientation.rightFirst o e) (u ×ˢ v) P)
    (done : ∀ j, (∀ i, j i ≠ 1) → P (B.framedResolution j)) :
    P t := by
  classical
  cases nonempty_fintype ι
  have aux (l : Finset ι) : ∀ j, (∀ i ∉ l, j i ≠ 1) → P (B.framedResolution j) := by
    induction l using Finset.induction with
    | empty =>
      intro j h
      exact done j (fun i => h i (Finset.notMem_empty _))
    | @insert i l _ ih =>
      intro j h
      have step (c : Fin 3) (ne : c ≠ 1) : P (B.framedResolution (update j i c)) := by
        refine ih _ (fun k n => ?_)
        by_cases e : k = i
        · simpa [e]
        rw [update_of_ne e]
        exact h k (by simp [n, e])
      have all : ∀ c, P (B.framedResolution (update j i c)) := by
        intro c
        by_cases e : c = 1
        · exact e ▸ H.cut (B.cut j i) (step 0 (by decide)) (step 2 (by decide))
        exact step _ e
      simpa using all (j i)
  refine H.frame (ts ▸ B.maps) ?_ (aux Finset.univ (fun _ => 1)
    (fun i h => (h (Finset.mem_univ i)).elim))
  exact ts.trans B.start.symm

end CrossingCover

def OrientedChartGerm (o : Orientation.Field A) (e : Orientation.Field Z) (b : VerticalVelocity Z)
    (v : Set Z.X) (s : Set (A.X × Z.X)) (g : Base → A.X) : Prop :=
  Manifold.Orientation.PreservesOrientationAt planeOrientation o g (0 : Base) ∧
  ∃ (L : Interval) (f : ℝ → Z.X), HeightCoordinate e b v L f ∧
    ∃ h : Bool → ℝ → ℝ, (∀ i, SmoothAt R R (h i) (0 : ℝ)) ∧
      h false 0 < h true 0 ∧ (∀ i, h i 0 ∈ L.op) ∧
      ∀ᶠ x in 𝓝 (0 : Base), ∀ z, (g x, z) ∈ s ↔ ∃ y, LiftedDiagonals h x y ∧ f y = z

lemma eventually_on_square {P : Base → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ square (2*r), P x := by
  have m : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => 2*r) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_const (y := (2 : ℝ))).mul continuous_id').continuousAt.tendsto
        (x := 0)
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [m.eventually (square_small (u := {x | P x}) h)] with r m using
    fun _ a => m a

lemma squareChart_event {g : Base → A.X} (h : Manifold.Orientation.PreservesOrientationAt
      planeOrientation o g (0 : Base))
    (base : IsOpen u) (m : g 0 ∈ u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), SquareChart o u r g := by
  obtain ⟨d, n, inj⟩ := LocalDiffeoAt.inj h.regular
  have e : ∀ᶠ x in 𝓝 (0 : Base), g x ∈ u :=
    (LocalDiffeoAt.continuous h.regular).eventually (base.mem_nhds m)
  filter_upwards [eventually_on_square h.eventually, eventually_on_square (P := (· ∈ d)) n,
      eventually_on_square e]
    with r a b c using ⟨a, inj.mono fun _ h => b _ h, fun _ h => c _ h⟩

lemma branchHeights_event {h : Bool → ℝ → ℝ} {L : Interval}
    (sm : ∀ i, SmoothAt R R (h i) (0 : ℝ)) (lt : h false 0 < h true 0)
    (m : ∀ i, h i 0 ∈ L.op) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), BranchHeights (2*r) L h := by
  have e : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, SmoothAt R R (h i) x ∧ h i x ∈ L.op :=
    eventually_all.mpr (fun i =>
      (sm i).near.and ((sm i).continuous.eventually (isOpen_Ioo.mem_nhds (m i))))
  have fst : Tendsto Prod.fst (𝓝 (0 : Base)) (𝓝 (0 : ℝ)) := continuous_fst.continuousAt
  filter_upwards [eventually_on_square (fst.eventually e)] with r a
  exact ⟨fun i t l => (a (t, t) (mem_square.mpr ⟨l, l⟩) i).1,
    fun i t l => (a (t, t) (mem_square.mpr ⟨l, l⟩) i).2, lt⟩

lemma OrientedChartGerm.crossingPatch {g} (k : OrientedChartGerm o e b v s g)
    (base : IsOpen u) (m : g 0 ∈ u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q, SmoothedAbs r q →
      ∃ p : CrossingPatch o e b u v s r q, p.baseChart = g := by
  obtain ⟨a, L, f, z, h, d, lt, n, c⟩ := k
  filter_upwards [self_mem_nhdsWithin, squareChart_event a base m, branchHeights_event d lt n,
      eventually_on_square c]
    with r pos patch shades tint
  intro q rd
  obtain ⟨w, t, l, e⟩ := shades.matchesStencil pos rd
  subst L
  refine ⟨⟨g, f, w, patch, z, pos, t, fun x m y => (tint x m y).trans ?_⟩, rfl⟩
  exact exists_congr (fun _ => and_congr (e x m _).symm Iff.rfl)

lemma sep_event {ι : Type} [Finite ι] [T2Space A.X] {g : ι → Base → A.X}
    (p : ∀ i, ContinuousAt (g i) 0) (inj : Injective (fun i => g i 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Pairwise (fun i j =>
      Disjoint (g i '' square (2*r)) (g j '' square (2*r))) := by
  unfold Pairwise
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))

  refine eventually_all.mpr (fun ne => ?_)
  obtain ⟨_, _, a, c, l, m, d⟩ := t2_separation (inj.ne ne)
  filter_upwards [eventually_on_square ((p i).eventually (a.mem_nhds l)),
      eventually_on_square ((p j).eventually (c.mem_nhds m))]
    with r f g using d.mono (image_subset_iff.mpr (fun _ h => f _ h))
      (image_subset_iff.mpr (fun _ h => g _ h))

lemma CompactDiagram.crossingCover {ι : Type} [Finite ι] [T2Space A.X]
    (p : CompactDiagram A Z s) (maps : s ⊆ u ×ˢ v) (base : IsOpen u)
    (g : ι → Base → A.X) (inj : Injective (fun i => g i 0)) (loc : ∀ i, g i 0 ∈ u)
    (bead : ∀ i, OrientedChartGerm o e b v s (g i))
    (cover : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x ≠ y → x.1 ∈ range (fun i => g i 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ q, ∃ (B : CrossingCover o e b u v s r q ι),
      0 < r ∧ SmoothedAbs r q ∧ ∀ i, (B.crossingPatch i).baseChart = g i := by
  filter_upwards [self_mem_nhdsWithin,
    sep_event (fun i => LocalDiffeoAt.continuous (bead i).1.regular) inj,
    eventually_all.mpr (fun i => (bead i).crossingPatch base (loc i))] with r pos sep t

  change 0 < r at pos
  obtain ⟨q, h⟩ := smoothedAbs_exists pos
  choose spot eq using fun i => t i q h
  refine ⟨q, ⟨p, maps, spot, ?_, ?_⟩, pos, h, eq⟩
  · simpa only [CrossingPatch.area, eq] using sep
  intro x m y n e far
  by_contra ne
  obtain ⟨i, l⟩ := cover x m y n e ne
  apply far
  refine mem_iUnion.mpr ⟨i, (show (0 : Base) ∈ square (2*r) → _ from fun z =>
    ⟨0,z,by rw [eq]; exact l⟩) ?_⟩
  simp [mem_square]; positivity

lemma interval_inside {v : Set ℝ} (op : IsOpen v) (interval : OrdConnected v)
    {low high : ℝ} (lt : low ≤ high) (lo : low ∈ v) (hi : high ∈ v) :
    ∃ L : Interval, L.cl ⊆ v ∧ low ∈ L.op ∧ high ∈ L.op := by
  obtain ⟨a, al, av⟩ :=
    ((frequently_lt_nhds low).and_eventually (show ∀ᶠ x in 𝓝 low, x ∈ v from op.mem_nhds lo)).exists
  obtain ⟨b, hb, bv⟩ :=
    ((frequently_gt_nhds high).and_eventually (show ∀ᶠ x in 𝓝 high, x ∈
          v from op.mem_nhds hi)).exists
  exact ⟨⟨a, b, (al.trans_le lt).trans hb⟩, interval.out av bv, ⟨al, lt.trans_lt hb⟩,
      al.trans_le lt, hb⟩

lemma HeightCoordinate.real {v : Set ℝ} {L : Interval} (m : L.cl ⊆ v) :
    HeightCoordinate Manifold.Orientation.realOrientation normalizedCrossingVerticalVelocity v L
      id where
  positive _ _ := (Manifold.Orientation.PreservesOrientation.identity _).pointwise _
  inj := injOn_id _
  maps := m
  up _ _ := by erw [d_id (A := R)]; rfl

namespace CrossingCharts

def quarterTurn (b : Bool) (x : Base) : Base :=
  if b then x else (x.2, -x.1)

lemma alignDiagonals_pos (b : Bool) :
    Manifold.Orientation.PreservesOrientation planeOrientation planeOrientation
      (quarterTurn b) := by
  cases b
  · have flip :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation.neg (fun x : ℝ => (-x : ℝ)) :=
      Manifold.Orientation.negative_real contDiff_id.neg (fun x => by simp)
    have a :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
            Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
          planeOrientation Prod.swap := by
      have s :=
        Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation
      dsimp only at s
      rw [ite_eq_right (by simp)] at s
      exact s
    have c :=
      (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).prod
        flip
    rw [Manifold.Orientation.rightFirst_neg_right] at c
    exact (a.comp c.negL).neg
  · exact Manifold.Orientation.PreservesOrientation.identity planeOrientation

lemma at_zero (b) : quarterTurn b 0 = 0 := by cases b <;> simp [quarterTurn]

lemma alignDiagonals_window (b) : MapsTo (quarterTurn b) (window r) (window r) := by
  intro x h
  rw [mem_window] at h ⊢
  cases b <;> simp [quarterTurn, h]

lemma through (b) {x} (m : x ∈ square r) :
    ∃ y ∈ square r, quarterTurn b y = x := by
  cases b
  · refine ⟨(-x.2, x.1), ?_, Prod.ext rfl (neg_neg _)⟩
    rw [mem_square] at m ⊢; simp [m]
  · exact ⟨_, m, rfl⟩

lemma style_alignDiagonals (h : SmoothedAbs r q) (b j x) :
    planarStencil q b j (quarterTurn b x) ↔ planarStencil q true j x := by
  cases b
  · fin_cases j <;> simp [quarterTurn, planarStencil, smoothingIndex, h.even]
    exact eq_comm
  · rfl

def layers («over» under : Set A.X) (low high : ℝ) : Set (A.X × ℝ) :=
  (under ×ˢ {low}) ∪ («over» ×ˢ {high})

section
variable {ι : Type} {ov un : Set A.X} {pos : ι → Bool} {chart : ι → Base → A.X}
  (h : CrossingCharts o ov un pos chart) {low high : ℝ}

include h

lemma over_zero (i) : chart i 0 ∈ ov :=
  (h.over_germ i).self_of_nhds.mpr (by simp)

lemma cover_layers (x) (m : x ∈ layers ov un low high) (y) (n : y ∈ layers ov un low high)
    (e : x.1 = y.1) (ne : x ≠ y) : x.1 ∈ range (fun i => chart i 0) := by
  apply h.cover
  rcases m with ⟨m,a⟩|⟨m,a⟩ <;> rcases n with ⟨n,b⟩|⟨n,b⟩
  · exact (ne (Prod.ext e ((show x.2 = low from a).trans (Eq.symm b)))).elim
  · exact ⟨e ▸ n, m⟩
  · exact ⟨m, e ▸ n⟩
  · exact (ne (Prod.ext e ((show x.2 = high from a).trans (Eq.symm b)))).elim

lemma crossing_chart_germ {v : Set ℝ} (op : IsOpen v) (interval : OrdConnected v)
    (lt : low < high) (lo : low ∈ v) (hi : high ∈ v) (i) :
    OrientedChartGerm o Manifold.Orientation.realOrientation normalizedCrossingVerticalVelocity v
      (layers ov un low high)
      (chart i ∘ quarterTurn (pos i)) := by
  obtain ⟨L, m, left, right⟩ := interval_inside op interval lt.le lo hi
  have w := (alignDiagonals_pos (pos i)).pointwise (0 : Base)
  refine ⟨w.comp (by rw [at_zero]; exact h.positive i),
    L, id, HeightCoordinate.real m, (fun b _ => if b then high else low),
    (fun b => smoothAt_const (B := R) _), lt, ?_, ?_⟩
  · exact fun b => by cases b; exact left; exact right
  have ct : Tendsto (quarterTurn (pos i)) (𝓝 (0 : Base)) (𝓝 (0 : Base)) :=
    by simpa only [at_zero] using! (LocalDiffeoAt.continuous w.regular).tendsto

  filter_upwards [ct.eventually (h.over_germ i), ct.eventually (h.under_germ i)] with x top bot
  intro z; change ℝ at z
  have aux (p : ℝ → Prop) : (∃ y, p y ∧ y = z) ↔ p z := by simp
  simp only [layers, Set.mem_union, Set.mem_prod, Function.comp_apply, Set.mem_singleton_iff,
    bot, top, id_eq, LiftedDiagonals]
  rw [or_comm, aux]
  cases pos i
  · simp only [quarterTurn, Bool.false_eq_true, ↓reduceIte, neg_inj]
    exact or_congr (and_congr eq_comm Iff.rfl) (and_congr eq_comm Iff.rfl)
  · rfl

end

lemma compactDiagram_layers [T2Space A.X] {ov un : Set A.X} (top : ClosedCurve A ov)
    (bot : ClosedCurve A un)
    {low high} (lt : low < high) : CompactDiagram A R (layers ov un low high) := by
  let : T2Space (A.prod R).X := inferInstanceAs (T2Space (A.X × ℝ))
  have d : Disjoint (bot.layer low).s (top.layer high).s :=
    disjoint_left.mpr (fun _ m n => lt.ne ((Eq.symm m.2).trans n.2))
  refine compactDiagram_of_vertical (a := (bot.layer low).union (top.layer high) d) ?_
  rintro x (m|m)
  · exact (Ribbon.union_left d m).trans (bot.layer_v _ m)
  · exact (Ribbon.union_right d m).trans (top.layer_v _ m)

lemma mem_projectedSupport {a : Ribbon (A.prod R)} {x} :
    x ∈ projectedSupport a ↔ ∃ z, (x, z) ∈ a.s :=
  ⟨by rintro ⟨_, m, rfl⟩; exact ⟨_, m⟩, by rintro ⟨_, m⟩; exact ⟨_, m, rfl⟩⟩

variable {ι : Type} [Finite ι] [T2Space A.X]
    {s : Set (A.X × ℝ)} {v : Set ℝ}

local instance : T2Space Manifold.Orientation.realLine.X := inferInstanceAs (T2Space ℝ)

lemma mem_projectedSupport_iff_planarStencil (B : CrossingCover o Manifold.Orientation.realOrientation
      normalizedCrossingVerticalVelocity u v s r q ι) (j) (i)
    {x} (m : x ∈ square (2*r)) :
    (B.crossingPatch i).baseChart x ∈ projectedSupport (B.framedResolution j) ↔
      planarStencil q true (j i) x := by
  rw [mem_projectedSupport, ← (B.crossingPatch i).matchesStencil.render _ _ m]
  have e (z) :
      ((B.crossingPatch i).baseChart x, z) ∈ (B.framedResolution j).s ↔
      ∃ y, (x, y) ∈ (B.crossingPatch i).arcs.trace (j i) ∧ (B.crossingPatch i).heightChart y = z :=
    (B.inside j (i := i) ⟨_, m, rfl⟩).trans ((B.crossingPatch i).render m _ _)
  constructor
  · rintro ⟨z, n⟩; obtain ⟨_, k, _⟩ := (e z).mp n
    exact ⟨_, k⟩
  · rintro ⟨y, n⟩
    exact ⟨_, (e _).mpr ⟨_, n, rfl⟩⟩

end CrossingCharts

open CrossingCharts in
theorem drawCrossings : DrawCrossings where
  draw := by
    intro A _ _ ι _ _ o u v ov un pos chart low high h top bot base op interval a c lt lo hi
    let g := fun i => chart i ∘ quarterTurn (pos i)
    have gx : (fun i => g i 0) = fun i => chart i 0 := by funext i; simp [g,at_zero]
    have loc (i) := a (h.over_zero i)
    have loc' : ∀ i, g i 0 ∈ u := fun i => (congrFun gx i).symm ▸ loc i
    have sub : layers ov un low high ⊆ u ×ˢ v :=
      union_subset (prod_mono c (singleton_subset_iff.mpr lo))
        (prod_mono a (singleton_subset_iff.mpr hi))
    have go := (compactDiagram_layers top bot lt).crossingCover sub base g
      (by rw [gx]; exact h.unique) loc' (h.crossing_chart_germ op interval lt lo hi)
      (by rw [gx]; exact h.cover_layers)
    filter_upwards [go,
      eventually_all.mpr (fun i => squareChart_event (h.positive i) base (loc i)),
      sep_event (fun i => LocalDiffeoAt.continuous (h.positive i).regular) h.unique,
      eventually_all.mpr (fun i => eventually_on_square (h.over_germ i)),
      eventually_all.mpr (fun i => eventually_on_square (h.under_germ i))] with r t patch sep «over» under
    obtain ⟨q, B, p, rd, eq⟩ := t
    let : T2Space Manifold.Orientation.realLine.X := inferInstanceAs (T2Space ℝ)
    have z (j) : (B.framedResolution j).Vertical := fun _ m => B.framedResolution_v m

    refine ⟨q, B.framedResolution,
      { square_positive := fun i => (patch i).positive
        square_inj := fun i => (patch i).inj
        square_maps := fun i => (patch i).maps
        square_sep := sep
        square_over := «over»
        square_under := under
        pos_radius := p
        smoothedAbs := rd
        outside := ?_
        inside := ?_
        stack := B.start
        vertical := z
        sub := B.sub
        cut := B.cut
        leaf := fun j k => (z j).loop_fst (B.leaf k)
        flat := fun j k _ m => flat_motionIn (z j) (B.sub j) (B.leaf k) interval m }⟩
    · intro j x n
      have o : x ∉ ⋃ i, (B.crossingPatch i).openCore := by
        intro m; obtain ⟨i, y, k, e⟩ := mem_iUnion.mp m
        rw [eq] at e
        exact n (mem_iUnion.mpr ⟨i, _, alignDiagonals_window (pos i) k, e⟩)
      rw [mem_projectedSupport]
      have iff (w) : (x, w) ∈ (B.framedResolution j).s ↔ (x, w) ∈ layers ov un low high :=
        B.out j (x := (x, w)) o
      simp_rw [iff]
      constructor
      · rintro ⟨_,m|m⟩
        · exact Or.inr m.1
        · exact Or.inl m.1
      · rintro (m|m)
        · exact ⟨_, Or.inr ⟨m, rfl⟩⟩
        · exact ⟨_, Or.inl ⟨m, rfl⟩⟩
    · intro j i x m
      obtain ⟨y, l, rfl⟩ := CrossingCharts.through (pos i) m
      rw [style_alignDiagonals rd]
      have k := mem_projectedSupport_iff_planarStencil B j i l
      rw [eq] at k
      exact k

end Diagram

end

end OAI.Geometry.ExoticSphere
