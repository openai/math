import OAI.Geometry.ExoticSphere.Diagram.CrossingSwitch
import OAI.Geometry.Skein.FramedFamily.IsotopyStability

/-!
A square chart around a regular planar zero set has transverse sides and corners disjoint from the
zero set. Collar adjustments straighten the ends.
-/

/-! A square lens in a plane adapted to a regular zero-set. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace Sweep
open ComplexFrame
open Skein Skein.TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.SeparatingCut.Phases (unitDirection inPlane)
open LocalModels

namespace PlanarLevelSet

abbrev outerSquare : Set Base := (Icc (-4 : ℝ) 4) ×ˢ (Icc (-4 : ℝ) 4)

abbrev margin := Icc (-1/4 : ℝ) (1/4)

abbrev innerSquare : Set Base := margin ×ˢ margin

structure LocalEmbedding (f : Base → Base) : Prop where
  localDiffeomorph (x : Base) : LocalDiffeoAt floorPlane floorPlane f x
  inj : Injective f

structure Inset (f : Base → Base) : Prop extends LocalEmbedding f where
  outerSquare : MapsTo f cube.base outerSquare
  innerSquare : innerSquare ⊆ f '' cube.floor

lemma LocalEmbedding.comp {f g} (h : LocalEmbedding f) (k : LocalEmbedding g) :
    LocalEmbedding (f ∘ g) :=
  ⟨fun x => (h.localDiffeomorph _).comp (k.localDiffeomorph x), h.inj.comp k.inj⟩

structure RegularAt (H : Base → ℝ) (x : Base) : Prop where
  smoothAt : SmoothAt floorPlane R H x
  rank : H x = 0 → Surjective (derivAt floorPlane R H x)

lemma RegularAt.comp {f H x} (h : PlanarLevelSet.RegularAt H (f x)) (k : LocalEmbedding f) :
    PlanarLevelSet.RegularAt (H ∘ f) x :=
  ⟨h.smoothAt.comp (k.localDiffeomorph x).smoothAt, fun m => by
    rw [h.smoothAt.d_comp (k.localDiffeomorph x).smoothAt]
    exact (h.rank m).comp (k.localDiffeomorph x).bij.2⟩

variable {H : Base → ℝ}

lemma RegularAt.freq {p} (h : PlanarLevelSet.RegularAt H p) : ∃ᶠ q in 𝓝 p, H q ≠ 0 := by
  by_contra! w
  have e : H =ᶠ[𝓝 p] fun _ => 0 := w
  obtain ⟨v, d⟩ := h.rank e.eq_of_nhds (1 : ℝ)
  erw [d_congr e, d_const] at d
  change (0 : ℝ) = 1 at d
  exact zero_ne_one d

/-- Horizontal narrowing and shift. -/
def rescaleCoordinates (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) (z : Base) : Base :=
  (a + g z.2 * (t + z.1), b + z.2)

lemma rescaleCoordinates_localEmbedding (a b) {g : ℝ → ℝ} (s : ∀ x, SmoothAt R R g x)
    (pos : ∀ x, 0 < g x)
    (t) : LocalEmbedding (rescaleCoordinates a b g t) := by
  have c (y : Base) (k : ℝ) := smoothAt_const (A := floorPlane) (B := R) (x := y) k
  have f (y : Base) : SmoothAt floorPlane floorPlane (rescaleCoordinates a b g t) y :=
    ((c y a).add ((smoothAt_snd.comp_smoothMap (s _)).mul ((c y t).add smoothAt_fst))).pair
      ((c y b).add smoothAt_snd)
  let r (y : Base) : Base := ((g (y.2-b))⁻¹ * (y.1-a) - t, y.2-b)
  have h (y : Base) : SmoothAt floorPlane floorPlane r y := by
    have k := smoothAt_snd.sub (c y b)
    exact ((((k.comp_smoothMap (s _)).inv (pos _).ne').mul (smoothAt_fst.sub (c y a))).sub
        (c y t)).pair k

  have e : LeftInverse r (rescaleCoordinates a b g t) := by
    intro y
    simp [r, rescaleCoordinates, (pos _).ne']
  exact ⟨fun y => here_left (f y) (h _) (Eventually.of_forall e) rfl, e.injective⟩

def heightProfileShift (c : ℝ) (p : Base) : Base := (p.1, p.2+c)

lemma shift_localEmbedding (c) : LocalEmbedding (heightProfileShift c) := by
  have e : heightProfileShift c = rescaleCoordinates 0 c (fun _ => 1) 0 := by
    funext p; simp [rescaleCoordinates, heightProfileShift, add_comm]
  rw [e]
  exact rescaleCoordinates_localEmbedding _ _ (fun _ => smoothAt_const _) (fun _ => zero_lt_one) _

lemma shift_mem {p : Base} (m : p ∈ innerSquare) {c : ℝ} (n : c ∈ Icc (-1 : ℝ) 1) :
    heightProfileShift c p ∈ outerSquare := by
  obtain ⟨⟨a, b⟩, ⟨d, e⟩⟩ := m
  obtain ⟨u, v⟩ := n
  exact ⟨show p.1 ∈ Icc (-4:ℝ) 4 by constructor <;> linarith,
    show p.2+c ∈ Icc (-4:ℝ) 4 by constructor <;> linarith⟩

lemma margin_near : margin ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)

lemma innerSquare_near : innerSquare ∈ 𝓝 0 := prod_mem_nhds margin_near margin_near

lemma centers (h : ∀ p ∈ outerSquare, PlanarLevelSet.RegularAt H p) :
    ∃ p ∈ innerSquare, H (heightProfileShift (-1) p) ≠ 0 ∧ H (heightProfileShift 1 p) ≠ 0 := by

  have a p (m : p ∈ innerSquare) : PlanarLevelSet.RegularAt (H ∘ heightProfileShift (-1)) p :=
    (h _ (shift_mem m (by constructor <;> norm_num))).comp (shift_localEmbedding _)
  have b p (m : p ∈ innerSquare) : PlanarLevelSet.RegularAt (H ∘ heightProfileShift 1) p :=
    (h _ (shift_mem m (by constructor <;> norm_num))).comp (shift_localEmbedding _)
  have n : ∀ᶠ p in 𝓝 0, p ∈ innerSquare := innerSquare_near
  obtain ⟨p, ne, k⟩ := ((a _ n.self_of_nhds).freq.and_eventually
    n.eventually_nhds).exists
  have c : ContinuousAt (H ∘ heightProfileShift (-1)) p := (a p k.self_of_nhds).smoothAt.continuous
  obtain ⟨q, r, m, z⟩ := ((b p k.self_of_nhds).freq.and_eventually
    (k.and (c.eventually (isOpen_ne.mem_nhds ne)))).exists
  exact ⟨q, m, z, r⟩

structure WidthProfile where
  g : ℝ → ℝ
  smoothAt (x : ℝ) : SmoothAt R R g x
  pos (x : ℝ) : 0 < g x
  le (x : ℝ) : g x ≤ 1
  one_near_center : ∀ x ∈ Icc (-1/2 : ℝ) (1/2), g x = 1

lemma widthProfile {d : ℝ} (l : 0 < d) (r : d ≤ 1) :
    ∃ w : WidthProfile, w.g (-1) = d ∧ w.g 1 = d := by
  obtain ⟨b⟩ := ProtectedSurface.CrossingPerturbation.bump
  let g (x) := d + (1 - d) * b.b x

  have edge (x : ℝ) (n : x ∉ sides.op) : g x = d := by
    have z : b.b x = 0 := (b.edge x n).eq_of_nhds
    simp [g, z]
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩, edge _ (fun m => lt_irrefl _ m.1),
    edge _ (fun m => lt_irrefl _ m.2)⟩
  · exact fun x => (smoothAt_const (B := R) _).add ((smoothAt_const (B := R) _).mul (b.smoothAt x))
  · intro x; obtain ⟨a, k⟩ := b.mild x; unfold g; nlinarith
  · intro x; obtain ⟨a, k⟩ := b.mild x; unfold g; nlinarith
  · intro x m
    have e : b.b x = 1 := (b.core x m).eq_of_nhds
    unfold g; rw [e]; ring

lemma rescaleCoordinates_inset (w : WidthProfile) {a b t} (m : (a, b) ∈ innerSquare)
    (n : t ∈ margin) :
    Inset (rescaleCoordinates a b w.g t) := by
  change a ∈ margin ∧ b ∈ margin at m
  obtain ⟨⟨la, ra⟩, ⟨lb, rb⟩⟩ := m
  obtain ⟨lt', rt⟩ := n
  refine ⟨rescaleCoordinates_localEmbedding _ _ w.smoothAt w.pos _, ?_, ?_⟩
  · intro z j
    change z.1 ∈ Icc (-1 : ℝ) 1 ∧ z.2 ∈ Icc (-1 : ℝ) 1 at j
    obtain ⟨⟨x, y⟩, ⟨r, s⟩⟩ := j

    have l : -2 ≤ t + z.1 := by linarith
    have k : t + z.1 ≤ 2 := by linarith
    have u := mul_le_mul_of_nonneg_left l (w.pos z.2).le
    have v := mul_le_mul_of_nonneg_left k (w.pos z.2).le
    exact ⟨show a + w.g z.2 * (t+z.1) ∈ Icc (-4 : ℝ) 4 by
      constructor <;> linarith [w.le z.2],
      show b + z.2 ∈ Icc (-4:ℝ) 4 by constructor <;> linarith⟩
  · rintro z ⟨⟨x, y⟩, ⟨r, s⟩⟩
    refine ⟨(z.1-a-t, z.2-b), ⟨?_, ?_⟩, ?_⟩
    · change z.1-a-t ∈ Ioo (-1 : ℝ) 1
      constructor <;> linarith
    · change z.2-b ∈ Ioo (-1 : ℝ) 1
      constructor <;> linarith
    · have e := w.one_near_center (z.2-b) (by constructor <;> linarith)
      simp [rescaleCoordinates, e]

def AvoidsHorizontalSides (H : Base → ℝ) : Prop :=
  ∀ x ∈ sides.cl, ∀ c : ℝ, c = -1 ∨ c = 1 → H (x, c) ≠ 0

lemma avoids_side_near_zero (h : ∀ z ∈ outerSquare, PlanarLevelSet.RegularAt H z)
    {p : Base} {c} (m : p ∈ innerSquare) (k : c ∈ Icc (-1 : ℝ) 1)
    (n : H (heightProfileShift c p) ≠ 0) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∀ t ∈ margin, ∀ x ∈ sides.cl, H (p.1+d*(t+x), p.2+c) ≠ 0 := by
  have v : ContinuousAt H (heightProfileShift c p) := (h _ (shift_mem m k)).smoothAt.continuous
  let F (z : ℝ × Base) := (p.1 + z.1*(z.2.1+z.2.2), p.2+c)
  have ct : Continuous F := by fun_prop
  have e : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝ˢ (margin ×ˢ sides.cl), H (F (d, y)) ≠ 0 := by
    apply tube (isCompact_Icc.prod isCompact_Icc)
    intro y _
    have l : Tendsto F (𝓝 (0, y)) (𝓝 (heightProfileShift c p)) :=
      (show F (0, y) = heightProfileShift c p by simp [F, heightProfileShift]) ▸ ct.tendsto _
    exact (v.tendsto.comp l).eventually (isOpen_ne.mem_nhds n)
  exact e.mono fun _ u t mt x mx => (u.filter_mono (nhds_le_nhdsSet
    (show (t, x) ∈ margin ×ˢ sides.cl from ⟨mt, mx⟩))).self_of_nhds

lemma avoidsHorizontalSides (h : ∀ z ∈ outerSquare, PlanarLevelSet.RegularAt H z) :
    ∃ p ∈ innerSquare, ∃ w : WidthProfile,
      ∀ t ∈ margin, AvoidsHorizontalSides (H ∘ rescaleCoordinates p.1 p.2 w.g t) := by

  obtain ⟨p, m, n, r⟩ := centers h
  have u := (avoids_side_near_zero h m (by constructor <;> norm_num) n).and
    (avoids_side_near_zero h m (by constructor <;> norm_num) r)
  obtain ⟨d, ⟨l, k⟩, a, b⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (u.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w, x, y⟩ := widthProfile l k
  refine ⟨p, m, w, ?_⟩
  rintro t mt z mz c (rfl|rfl)
  · simpa [rescaleCoordinates, x] using a t mt z mz
  · simpa [rescaleCoordinates, y] using b t mt z mz

/-- Regularity in y on both vertical edges. -/
def CutAt (H : Base → ℝ) (c : ℝ) : Prop :=
  ∀ y ∈ sides.cl, H (c, y) = 0 → LocalDiffeoAt R R (fun z => H (c, z)) y

lemma usual_at (h : ∀ z ∈ outerSquare, PlanarLevelSet.RegularAt H z) {p} (m : p ∈ innerSquare)
    (w : WidthProfile)
    {c} (mc : c ∈ sides.cl) :
    ∀ᶠ t in haarAE ℝ, t ∈ margin → CutAt (H ∘ rescaleCoordinates p.1 p.2 w.g t) c := by

  have : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  let f (z : Base) := rescaleCoordinates p.1 p.2 w.g z.1 (c, z.2)
  have v : LocalEmbedding f := by
    rw [show f = rescaleCoordinates p.1 p.2 w.g c by funext z; simp [f, rescaleCoordinates, add_comm]]
    exact rescaleCoordinates_localEmbedding _ _ w.smoothAt w.pos _
  filter_upwards [haarAE_slice R.atlas.dim R R (H ∘ f) (0 : ℝ)] with t u
  intro mt y my z
  have k := (h _ ((rescaleCoordinates_inset w m mt).outerSquare
    (show (c, y) ∈ cube.base from ⟨mc, my⟩))).comp (x := (t, y)) v
  have r := u y z k.smoothAt (k.rank z)
  have g :=
    (SmoothAt.pair (smoothAt_const (B := R) (A := R) (x := y) t) smoothAt_id).comp_smoothMap
      k.smoothAt
  exact g.localDiffeoAt_inj ((LinearMap.injective_iff_surjective
    (f := (derivAt R R (fun a => (H ∘ f) (t, a)) y).toLinearMap)).mpr r) rfl

lemma west : (-1 : ℝ) ∈ sides.cl := ⟨le_rfl, sides.lt.le⟩

lemma east : (1 : ℝ) ∈ sides.cl := ⟨sides.lt.le, le_rfl⟩

lemma raw (h : ∀ z ∈ outerSquare, PlanarLevelSet.RegularAt H z) :
    ∃ f, Inset f ∧ AvoidsHorizontalSides (H ∘ f) ∧ CutAt (H ∘ f) (-1) ∧ CutAt (H ∘ f) 1 := by
  obtain ⟨p, m, w, k⟩ := avoidsHorizontalSides h
  obtain ⟨t, ⟨a, b⟩, n⟩ := ((haarAE_frequently
    ((usual_at h m w west).and (usual_at h m w east)) 0).and_eventually
    (show ∀ᶠ t in 𝓝 0, t ∈ margin from margin_near)).exists
  exact ⟨_, rescaleCoordinates_inset w m n, k t n, a n, b n⟩

structure VerticalReparametrization (f : Base → Base) : Prop extends LocalEmbedding f where
  onto : Surjective f
  fst (p) : (f p).1 = p.1
  edge : ∀ p, p.2 ∉ sides.op → f p = p

lemma VerticalReparametrization.comp {f g} (h : VerticalReparametrization f)
    (k : VerticalReparametrization g) :
    VerticalReparametrization (f ∘ g) where
  toLocalEmbedding := h.toLocalEmbedding.comp k.toLocalEmbedding
  onto := h.onto.comp k.onto
  fst p := (h.fst _).trans (k.fst p)
  edge p n := by rw [Function.comp_apply,k.edge p n,h.edge p n]

lemma VerticalReparametrization.inner {f} (h : VerticalReparametrization f) (p) :
    (f p).2 ∈ sides.op ↔ p.2 ∈ sides.op := by
  constructor
  · contrapose!
    intro n
    rwa [h.edge p n]
  · contrapose!
    intro n
    exact (h.inj (h.edge _ n)) ▸ n

lemma Inset.comp {f g} (h : Inset f) (k : VerticalReparametrization g) : Inset (f ∘ g) where
  toLocalEmbedding := h.toLocalEmbedding.comp k.toLocalEmbedding
  outerSquare p m := by
    apply h.outerSquare
    by_cases n : p.2 ∈ sides.op
    · exact ⟨by rw [k.fst]; exact m.1, sides.sub ((k.inner p).mpr n)⟩
    rwa [k.edge p n]
  innerSquare := by
    intro p m
    obtain ⟨q, n, rfl⟩ := h.innerSquare m
    obtain ⟨r, rfl⟩ := k.onto q
    exact ⟨r, ⟨by rw [← k.fst]; exact n.1, (k.inner _).mp n.2⟩, rfl⟩

lemma ends_out {c : ℝ} (m : c = -1 ∨ c = 1) : c ∉ sides.op := by
  rcases m with rfl|rfl
  · exact fun k => lt_irrefl _ k.1
  · exact fun k => lt_irrefl _ k.2

lemma ends_of_out {c : ℝ} (m : c ∈ sides.cl) (n : c ∉ sides.op) :
    c = -1 ∨ c = 1 := by
  rcases m.1.eq_or_lt with r|r
  · exact Or.inl r.symm
  exact Or.inr (m.2.eq_or_lt.resolve_right (fun h => n ⟨r, h⟩))

lemma AvoidsHorizontalSides.comp (h : AvoidsHorizontalSides H) {f}
    (k : VerticalReparametrization f) :
    AvoidsHorizontalSides (H ∘ f) := by
  intro x m c n
  rw [Function.comp_apply, k.edge _ (ends_out n)]
  exact h x m c n

structure TransverseBoundary (H : Base → ℝ) (c : ℝ) : Prop where
  atEdge : c ∈ sides.cl
  regularAt : ∀ p ∈ cube.base, PlanarLevelSet.RegularAt H p
  avoidsHorizontalSides : AvoidsHorizontalSides H
  cut : CutAt H c

def ends (H : Base → ℝ) (c : ℝ) :=
  sides.cl ∩ {y | H (c,y) = 0}

variable {c : ℝ}

lemma TransverseBoundary.inner (h : TransverseBoundary H c) : ends H c ⊆ sides.op :=
  fun _ m => by_contra (fun n => h.avoidsHorizontalSides c h.atEdge _ (ends_of_out m.1 n) m.2)

lemma TransverseBoundary.finite (h : TransverseBoundary H c) : (ends H c).Finite := by
  have k : ContinuousOn (fun y => H (c, y)) sides.cl :=
    fun y m => ((h.regularAt (c, y) ⟨h.atEdge, m⟩).smoothAt.continuous.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

  have t : IsCompact (ends H c) :=
    isCompact_Icc.of_isClosed_subset
      (k.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0)))
      inter_subset_left
  apply t.finite
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr (fun y m => ?_)
  obtain ⟨u, n, i⟩ := (h.cut y m.1 m.2).inj
  have p := mem_interior_iff_mem_nhds.mpr n
  refine ⟨interior u, isOpen_interior, Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨p, m⟩)⟩
  rintro z ⟨q, r, w⟩
  exact i (interior_subset q) (interior_subset p) (w.trans m.2.symm)

lemma TransverseBoundary.over_here (h : TransverseBoundary H c) {y} (m : y ∈ ends H c) :
    LocalDiffeoAt floorPlane floorPlane («over» H) (c,y) :=
  (h.regularAt (c, y) ⟨h.atEdge, m.1⟩).smoothAt.localDiffeoAt_over (h.cut y m.1 m.2)

lemma TransverseBoundary.exists_smooth_graph (h : TransverseBoundary H c) {y} (m : y ∈ ends H c) :
    ∃ Y : ℝ → ℝ, SmoothAt R R Y c ∧ Y c = y ∧ ∀ᶠ x in 𝓝 c, H (x, Y x) = 0 := by
  let j := h.over_here m
  let e (x : ℝ) : Base := (x, 0)
  have o : «over» H (c,y) = e c := Prod.ext rfl m.2
  have s : SmoothAt R floorPlane e c := smoothAt_id.pair (smoothAt_const _)

  have si := j.localDiffeoAt_inv.smoothAt
  erw [o] at si
  refine ⟨_, (s.comp_smoothMap si).snd, ?_, ?_⟩
  · rw [Function.comp_apply, ← o, j.at_inv]
  · have t : Tendsto e (𝓝 c) (𝓝 («over» H (c,y))) := o ▸ s.continuous.tendsto
    filter_upwards [t.eventually j.right] with x r
    have w : (x, (j.inv (e x)).2) = j.inv (e x) :=
      Prod.ext (congrArg Prod.fst r).symm rfl
    rw [Function.comp_apply, w]
    exact congrArg Prod.snd r

lemma TransverseBoundary.push (h : TransverseBoundary H c) {s} (k : s.Finite) (l : s ⊆ ends H c) :
    ∃ f : Base → ℝ,
      (∀ᶠ x in 𝓝 c, ∀ y, SmoothAt floorPlane R f (x, y)) ∧
      (∀ y, f (c, y) = y) ∧
      (∀ p, p.2 ∉ sides.op → f p = p.2) ∧
      ∀ y ∈ s, ∀ᶠ x in 𝓝 c, H (x, f (x, y)) = 0 := by
  induction s, k using Set.Finite.induction_on with
  | empty =>
    exact ⟨Prod.snd, Eventually.of_forall (fun _ _ => smoothAt_snd),
      fun _ => rfl, fun _ _ => rfl, fun _ m => m.elim⟩
  | @insert y s n k ih =>
    obtain ⟨g, a, d, e, w⟩ := ih ((subset_insert _ _).trans l)
    have m := l (mem_insert y s)
    obtain ⟨Y, r, t, v⟩ := h.exists_smooth_graph m
    obtain ⟨b, sb, _, oa, ob⟩ := ProtectedSurface.CrossingPerturbation.exists_smooth_cutoff
      (isOpen_Ioo (a := sides.lo) (b := sides.hi) |>.isClosed_compl |>.union k.isClosed)
      (isClosed_singleton (x := y))
      (by simpa using And.intro (h.inner m) n)
    have zero z (p : z ∈ sides.opᶜ ∪ s) : b z = 0 :=
      (oa.filter_mono (nhds_le_nhdsSet p)).eq_of_nhds
    have one : b y = 1 := (ob.filter_mono (nhds_le_nhdsSet rfl)).eq_of_nhds

    refine ⟨fun p => g p + b p.2 * (Y p.1 - g (p.1, y)), ?_, by simp [d, t], ?_, ?_⟩
    · filter_upwards [a, r.near] with x f u
      intro z
      exact (f z).add ((smoothAt_snd.comp_smoothMap (sb z)).mul ((smoothAt_fst.comp_smoothMap u).sub
        ((smoothAt_fst.pair (smoothAt_const (B := R) y)).comp_smoothMap (f y))))
    · intro p m; simp [zero _ (Or.inl m), e _ m]
    · rintro z (e|m)
      · subst z; simpa [one] using v
      · simpa [zero _ (Or.inr m)] using w _ m

lemma exists_smooth_retraction {d : ℝ} (ne : c ≠ d) {P : ℝ → Prop} (p : ∀ᶠ x in 𝓝 c, P x) :
    ∃ r : ℝ → ℝ, (∀ x, SmoothAt R R r x) ∧ r =ᶠ[𝓝 c] id ∧
      (∀ᶠ x in 𝓝 d, r x = c) ∧ ∀ x, P (r x) := by
  obtain ⟨ε, l, k⟩ := Metric.mem_nhds_iff.mp p
  obtain ⟨b, s, v, z, w⟩ := ProtectedSurface.CrossingPerturbation.exists_smooth_cutoff
    (isClosed_singleton.union (Metric.isOpen_ball.isClosed_compl))
    (isClosed_singleton (x := c))
    (show Disjoint ({d} ∪ (Metric.ball c ε)ᶜ) {c} by
      simpa using And.intro ne (Metric.mem_ball_self (x := c) l))

  refine ⟨fun x => b x * x + (1-b x)*c, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ((s x).mul smoothAt_id).add (((smoothAt_const (B := R) (1 : ℝ)).sub (s x)).mul
      (smoothAt_const (B := R) _))
  · filter_upwards [w.filter_mono (nhds_le_nhdsSet rfl)] with x e
    simp [show b x = 1 from e]
  · filter_upwards [z.filter_mono (nhds_le_nhdsSet (Or.inl rfl))] with x e
    simp [show b x = 0 from e]
  · intro x
    by_cases m : x ∈ Metric.ball c ε
    · exact k (convex_ball c ε m (Metric.mem_ball_self l)
        (v x).1 (sub_nonneg.mpr (v x).2) (by ring))
    · have e : b x = 0 := (z.filter_mono (nhds_le_nhdsSet (Or.inr m))).eq_of_nhds
      simpa [e] using p.self_of_nhds

lemma verticalReparametrization {g : Base → ℝ}
    (s : ∀ p, SmoothAt floorPlane R g p)
    (f : ∀ x, ∃ e : Diffeo R R, (e : ℝ → ℝ) = fun y => g (x, y))
    (k : ∀ p, p.2 ∉ sides.op → g p = p.2) :
    VerticalReparametrization («over» g) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => rfl, fun p m => Prod.ext rfl (k _ m)⟩
  · rintro ⟨x, y⟩
    obtain ⟨e, t⟩ := f x
    exact (s _).localDiffeoAt_over (by erw [← t]; exact localDiffeoAt_diffeo e y)

  · rintro ⟨x, y⟩ ⟨u, v⟩ m
    obtain rfl : x = u := congrArg Prod.fst m
    obtain ⟨e, t⟩ := f x
    exact Prod.ext rfl (e.injective (by erw [t]; exact congrArg Prod.snd m))
  · rintro ⟨x, y⟩
    obtain ⟨e, t⟩ := f x
    obtain ⟨z, m⟩ := e.surjective y
    erw [t] at m
    exact ⟨(x, z), Prod.ext rfl m⟩

structure BoundaryFit (H : Base → ℝ) (c : ℝ) (f : Base → Base) : Prop where
  same (y) : f (c, y) = (c, y)
  follow : ∀ y ∈ ends H c, ∀ᶠ x in 𝓝 c, H (f (x, y)) = 0

lemma BoundaryFit.congr {f g} (h : BoundaryFit H c f) (e : ∀ᶠ x in 𝓝 c, ∀ y, g (x, y) = f (x, y)) :
    BoundaryFit H c g :=
  ⟨fun y => (e.self_of_nhds y).trans (h.same y), fun y m => by
    filter_upwards [e, h.follow y m] with x u v
    rwa [u]⟩

lemma TransverseBoundary.comb (h : TransverseBoundary H c) {d} (ne : c ≠ d) :
    ∃ f, VerticalReparametrization f ∧ BoundaryFit H c f ∧ ∀ᶠ x in 𝓝 d, ∀ y, f (x, y) = (x, y) := by
  obtain ⟨g, s, e, k, m⟩ := h.push h.finite Subset.rfl
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)

  have v := stable_id (P := R) (A := R) (mem_univ c)
    (show IsCompact sides.cl from isCompact_Icc)
    (fun y _ => (s.self_of_nhds y).smoothGermWithin)
    (funext e)
    (Eventually.of_forall (fun x y n => k (x, y) (fun z => n (sides.sub z))))
  rw [nhdsWithin_univ] at v
  obtain ⟨r, t, l, w, u⟩ := exists_smooth_retraction ne (s.and v)
  let g' (p : Base) := g (r p.1, p.2)
  have q : BoundaryFit H c («over» g) := ⟨fun y => Prod.ext rfl (e y), m⟩
  refine ⟨«over» g', verticalReparametrization ?_ (fun x => (u x).2) (fun p => k (r p.1, p.2)),
      q.congr ?_, ?_⟩
  · intro p
    exact ((smoothAt_fst.comp_smoothMap (t _)).pair smoothAt_snd).comp_smoothMap ((u _).1 _)
  · filter_upwards [l] with x n
    simp [«over», g', show r x = x from n]
  · filter_upwards [w] with x n
    simp [«over», g', n, e]

lemma pair {d} (ne : c ≠ d) (a : TransverseBoundary H c) (b : TransverseBoundary H d) :
    ∃ f, VerticalReparametrization f ∧ BoundaryFit H c f ∧ BoundaryFit H d f := by
  obtain ⟨f, u, h, e⟩ := a.comb ne
  obtain ⟨g, v, k, n⟩ := b.comb ne.symm
  refine ⟨_, u.comp v, h.congr ?_, k.congr ?_⟩
  · filter_upwards [n] with x r
    exact fun y => congrArg f (r y)

  · filter_upwards [e] with x r
    intro y
    rw [Function.comp_apply,
      show g (x, y) = (x, (g (x, y)).2) from Prod.ext (v.fst _) rfl, r]

lemma BoundaryFit.straight {f} (h : BoundaryFit H c f) (k : VerticalReparametrization f)
    (a : TransverseBoundary H c)
    {y} (m : y ∈ sides.cl) :
    ∀ᶠ p in 𝓝 (c, y), H (f p) = 0 ↔ p.2 ∈ ends H c := by
  have ff : Tendsto f (𝓝 (c, y)) (𝓝 (c, y)) :=
    by simpa only [h.same] using (k.localDiffeomorph (c,y)).continuous.tendsto
  by_cases w : y ∈ ends H c
  · obtain ⟨u, s, i⟩ := (a.over_here w).inj
    have g : Tendsto (fun p : Base => f (p.1, y)) (𝓝 (c, y)) (𝓝 (c, y)) :=
      ff.comp (continuous_fst.prodMk continuous_const).continuousAt
    have n : ∀ᶠ z in 𝓝 y, z ∉ ends H c \ {y} :=
      (a.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (fun d => d.2 rfl)
    filter_upwards [ff s, g s, (continuous_fst.tendsto _).eventually (h.follow y w),
      (continuous_snd.tendsto _).eventually n] with p r t z l

    constructor
    · intro d
      have e : p = (p.1, y) := k.inj (i r t (Prod.ext
        ((k.fst p).trans (k.fst (p.1, y)).symm) (d.trans z.symm)))
      rw [e]; exact w
    · intro d
      have e : p.2 = y := by_contra fun v => l ⟨d, v⟩
      rwa [show p = (p.1, y) from Prod.ext rfl e]
  · have n : H (c, y) ≠ 0 := fun z => w ⟨m, z⟩
    have t : ContinuousAt H (c, y) :=
      (a.regularAt (c, y) ⟨a.atEdge, m⟩).smoothAt.continuous
    filter_upwards [(t.tendsto.comp ff).eventually (isOpen_ne.mem_nhds n),
      (continuous_snd.tendsto (c, y)) (a.finite.isClosed.isOpen_compl.mem_nhds w)]
      with p u v using iff_of_false u v

structure Square (H : Base → ℝ) (l r : Set ℝ) : Prop where
  finl : l.Finite
  finr : r.Finite
  left : l ⊆ sides.op
  right : r ⊆ sides.op
  corridor : ∀ᶠ p in 𝓝ˢ (cube.base \ cube.floor), H p = 0 ↔
    p.2 ∈ if p.1 < 0 then l else r

lemma prepare (a : TransverseBoundary H (-1)) (b : TransverseBoundary H 1) :
    ∃ f, VerticalReparametrization f ∧ Square (H ∘ f) (ends H (-1)) (ends H 1) := by
  obtain ⟨f, k, h, w⟩ := pair (by norm_num) a b
  refine ⟨f, k, a.finite, b.finite, a.inner, b.inner, ?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  rintro ⟨x, y⟩ ⟨⟨u, v⟩, n⟩
  change x ∈ sides.cl at u
  change y ∈ sides.cl at v
  by_cases m : y ∈ sides.op
  · rcases ends_of_out u (fun t => n ⟨t,m⟩) with rfl|rfl
    · filter_upwards [h.straight k a v, (continuous_fst.tendsto ((-1 : ℝ), y))
        (Iio_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with p s d
      change p.1 < 0 at d
      rwa [ite_eq_left d]
    · filter_upwards [w.straight k b v, (continuous_fst.tendsto ((1 : ℝ), y))
        (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p s d
      rwa [ite_eq_right (not_lt_of_ge (le_of_lt d))]

  have j := a.avoidsHorizontalSides.comp k x u y (ends_of_out v m)
  have e := k.edge (x, y) m
  have c : ContinuousAt H (f (x, y)) := by
    rw [e]; exact (a.regularAt (x, y) ⟨u, v⟩).smoothAt.continuous
  filter_upwards [(c.comp (k.localDiffeomorph _).continuous).eventually (isOpen_ne.mem_nhds j),
    (continuous_snd.tendsto (x, y)) (a.finite.isClosed.isOpen_compl.mem_nhds
      (fun v => m (a.inner v))),
    (continuous_snd.tendsto (x, y)) (b.finite.isClosed.isOpen_compl.mem_nhds
      (fun v => m (b.inner v)))] with p r d l
  refine iff_of_false r ?_
  split
  · exact d
  · exact l

theorem draw (h : ∀ z ∈ outerSquare, PlanarLevelSet.RegularAt H z) :
    ∃ f l r, Inset f ∧ Square (H ∘ f) l r := by
  obtain ⟨f, k, d, m, n⟩ := PlanarLevelSet.raw h
  have c : ∀ p ∈ cube.base, PlanarLevelSet.RegularAt (H ∘ f) p :=
    fun _ w => (h _ (k.outerSquare w)).comp k.toLocalEmbedding
  obtain ⟨g, u, v⟩ := prepare ⟨west, c, d, m⟩ ⟨east, c, d, n⟩
  exact ⟨_, _, _, k.comp u, v⟩

end PlanarLevelSet
end Sweep
end Diagram

end

end OAI.Geometry.ExoticSphere
