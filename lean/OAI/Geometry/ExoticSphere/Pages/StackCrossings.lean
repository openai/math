import OAI.Geometry.ExoticSphere.PageResolution.StackResolution
import OAI.Geometry.ExoticSphere.Pages.Checkerboard
import OAI.Geometry.Manifold.PlanarMulticurve.IntersectionNumbers

/-!
Resolving the crossings of a simple closed curve and applying slab duality bounds the stack of two
page diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Pages.StackCrossings
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy PlanarCurves Skein.FramedCurve
open scoped _root_.Topology
open Diagram Manifold.PlanarMulticurve StackResolution

variable {n : ℕ}

def crossingChart (B : AnnularChart n) (y : Circle) (q : ℝ) (x : Base) : ℂ :=
  B (y * Circle.exp (x.1 + x.2), q + (x.1 - x.2))

lemma positive_crossingChart (B : AnnularChart n) (y : Circle) (q : ℝ) :
    Manifold.Orientation.PreservesOrientation planeOrientation
      Manifold.Orientation.complexOrientation (crossingChart B y q) := by
  let v :=
    Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation
  have h :
      Manifold.Orientation.PreservesOrientation v v (fun x : Base => (x.1 - x.2, x.1 + x.2)) := by
    let e := Complex.equivRealProdCLM
    have ne : (1 : ℂ) + Complex.I ≠ 0 := fun z =>
      (by simp : ((1 : ℂ) + Complex.I).re ≠ (0 : ℂ).re) (congrArg _ z)
    have p :=
      (Manifold.Orientation.positive_complex.comp (Manifold.Orientation.positive_complex_mul
            ne)).comp
      (Manifold.Orientation.positive_complex.inverse (g := e) (fun x => e.apply_symm_apply x) e.symm.surjective)
    convert p using 1
    funext x
    simp [e, Complex.equivRealProdCLM_symm_apply, add_comm]
  have z : planeOrientation = v := by norm_num [planeOrientation,v,Manifold.Orientation.leftFirst,Manifold.Orientation.withSign]
  rw [z]
  exact (((h.comp (Manifold.Orientation.positive_swap_head_tail _ _)).comp
    ((Manifold.Orientation.positive_circ.comp (Manifold.Orientation.positive_rotation y)).prod (Manifold.Orientation.positive_real_add q))).comp B.oriented)

lemma crossingChart_zero (B : AnnularChart n) (y) (q) : crossingChart B y q 0 = B (y, q) := by
  simp [crossingChart]

def rows (m : ℕ) : Set ℝ := range (fun i : Fin m => (i.val : ℝ))

lemma rows_finite (m) : (rows m).Finite := finite_range _

lemma rows_ncard (m) : (rows m).ncard = m := by
  rw [rows, ncard_range_of_injective
    (fun i j e => Fin.ext (Nat.cast_injective e))]
  simp

variable {m : ℕ}

lemma row_bounds {q} (hq : q ∈ rows m) : 0 ≤ q ∧ q < m := by
  obtain ⟨i, rfl⟩ := hq
  exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩

lemma row_gap {q s} (hq : q ∈ rows m) (hs : s ∈ rows m)
    (close : |q-s| < 1) : q = s := by
  obtain ⟨i, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := hs
  obtain ⟨x, y⟩ := abs_lt.mp close
  have a : i.val < j.val + 1 := by
    exact_mod_cast (show (i.val : ℝ) < j.val + (1 : ℝ) by linarith)
  have b : j.val < i.val + 1 := by
    exact_mod_cast (show (j.val : ℝ) < i.val + (1 : ℝ) by linarith)
  rw [show i = j by omega]

def band (m : ℕ) := Icc (-1 : ℝ) (m+1)

lemma row_in {q s} (hq : q ∈ rows m) (close : |s-q| < 1) : s ∈ band m := by
  obtain ⟨x, y⟩ := row_bounds hq
  obtain ⟨l, r⟩ := abs_lt.mp close
  constructor <;> linarith

structure Grid (B : AnnularChart n) (F : Set Circle) (m : ℕ) (ov un : Set ℂ) : Prop where
  fin : F.Finite
  straight : B.Straight ov univ F
  under_iff (y) {s} : s ∈ band m → (B (y, s) ∈ un ↔ s ∈ rows m)
  sub : ov ∩ un ⊆ B.circleFamily (rows m)

def charts (B : AnnularChart n) (F : Set Circle) (m : ℕ)
    (i : F × (rows m)) : Base → ℂ := crossingChart B i.1 i.2

lemma foot_local {F : Set Circle} (f : F.Finite) {y} (hy : y ∈ F) :
    ∀ᶠ t : ℝ in 𝓝 0, y * Circle.exp t ∈ F ↔ t = 0 := by
  let g := fun t => y * Circle.exp t
  have e : g 0 = y := by simp [g]
  have h : Skein.FramedFamily.LocalDiffeoAt R Manifold.Surface.smoothCircle g 0 :=
    ((Manifold.Orientation.positive_circ.comp (Manifold.Orientation.positive_rotation y)).pointwise 0).regular
  obtain ⟨u, a, b⟩ := h.inj
  have c : (F \ {y})ᶜ ∈ 𝓝 (g 0) :=
    (f.sdiff.isClosed.isOpen_compl).mem_nhds (by simp [e])
  filter_upwards [h.smoothAt.continuous c, a] with t ht hu
  refine ⟨fun m => b hu (mem_of_mem_nhds a) ?_, ?_⟩
  · rw [e]
    by_contra w; exact ht ⟨m, w⟩
  · rintro rfl; exact @Eq.mpr _ _ (congrArg (· ∈ F) e) hy

variable {B : AnnularChart n} {F : Set Circle} {ov un : Set ℂ}

lemma Grid.crossing_charts (g : Grid B F m ov un) :
    CrossingCharts Manifold.Orientation.complexOrientation ov un (fun _ => true)
      (charts B F m) := by
  refine ⟨?_, ?_, fun i => (positive_crossingChart ..).pointwise _, ?_, ?_⟩
  · intro i j h
    simp only [charts, crossingChart_zero] at h
    have e := B.inj h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · intro x hx
    obtain ⟨q, h⟩ := mem_iUnion.mp (g.sub hx)
    obtain ⟨hq, y, rfl⟩ := mem_iUnion.mp h
    exact ⟨(⟨y, (g.straight _ trivial y).mp hx.1⟩, ⟨q, hq⟩), crossingChart_zero ..⟩
  · rintro ⟨⟨y, hy⟩, ⟨q, hq⟩⟩
    have t : Tendsto (fun x : Base => x.1 + x.2) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_fst.add continuous_snd).tendsto (0 : Base)
    filter_upwards [t.eventually (foot_local g.fin hy)] with x e
    simp only [charts, crossingChart, g.straight _ trivial, e, ↓reduceIte]
    constructor <;> intro <;> linarith
  · rintro ⟨⟨y, hy⟩, ⟨q, hq⟩⟩
    have t : Tendsto (fun x : Base => |x.1 - x.2|) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_fst.sub continuous_snd).abs.tendsto (0 : Base)
    filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with x h
    have a : |q + (x.1-x.2) - q| < 1 := by simpa using h
    simp only [charts, crossingChart, g.under_iff _ (row_in hq a), ↓reduceIte]
    constructor
    · intro w; linarith [row_gap w hq a]
    · intro w; simpa [w] using hq

lemma Grid.straight_away (g : Grid B F m ov un) {r : ℝ} {d j θ}
    (f : Smoothing n ov un (fun _ => true) (charts B F m) r d j θ)
    (hr : r < 1/10) {q} (hq : q ∈ rows m) :
    B.Straight θ {s | 2*r < |s-q| ∧ |s-q| < 6*r} F := by
  rintro s ⟨l, h⟩ y
  have gap {p} (hp : p ∈ rows m) : 2*r < |s-p| := by
    by_contra! w
    have eq := row_gap hq hp (by
      rw [show q-p = (s-p) - (s-q) by ring]
      exact (abs_sub _ _).trans_lt (by linarith))
    subst p; exact l.not_ge w
  have no : B (y, s) ∉ un := fun z => by
    have k := gap ((g.under_iff _ (row_in hq (by linarith))).mp z)
    rw [sub_self, abs_zero] at k
    linarith [f.pos_radius]
  rw [f.outside, mem_union, or_iff_left no, g.straight _ trivial]
  intro w
  obtain ⟨⟨z, ⟨p, hp⟩⟩, x, ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩, e⟩ := mem_iUnion.mp w
  have eq : p + (x.1 - x.2) = s := congrArg Prod.snd (B.inj e)
  exact (gap hp).not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma Grid.intersection_lt (g : Grid B F m ov un) (top : EssentialMulticurve n ov)
    (bot : EssentialMulticurve n un)
    {r : ℝ} {d j θ}
    (f : Smoothing n ov un (fun _ => true) (charts B F m) r d j θ)
    (hr : r < 1/10) (dirty : ¬ EssentialMulticurve n θ) :
    minIntersections n B.curveClass (label n θ) < F.ncard := by
  obtain ⟨c, hc, bad⟩ : ∃ c ∈ components θ, ¬ EssentialCurve n c := by
    by_contra! h
    exact dirty ⟨f.planar, h⟩
  obtain ⟨⟨y, ⟨q, hq⟩⟩, t, ht, w⟩ :=
    f.inessential_component_meets_corner top bot g.crossing_charts hc bad (fun _ => false)
  change B (_, q + (t - -t)) ∈ c at w
  refine (g.straight_away f hr hq).minIntersections_lt_disk f.planar ?_ g.fin hc bad w
  refine (continuous_id'.sub continuous_const).abs.continuousAt
    (show Ioo (2*r) (6*r) ∈ 𝓝 |q+(t - -t)-q| from ?_)
  rw [show q+(t - -t) - q = 2*t by ring, abs_mul, ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Ioo_mem_nhds (by linarith [f.pos_radius]) (by linarith [f.pos_radius])

theorem resolve_stack_crossings [BoundaryClassification] (br : OneToThree n)
    {a b : ClassMultiplicity}
    (ga : CompatibleClasses n a) (gb : CompatibleClasses n b) :
    HasReducingResolution n a b := by
  rcases Nat.eq_zero_or_pos (intersectionNumber n a b) with z|pos
  · obtain ⟨_, _, top, bot, rfl, rfl, sep⟩ :=
      ((intersectionNumber_zero_iff br ga gb).mp z).tandem br
    exact hasReducingResolution_of_disjoint top bot sep
  obtain ⟨k, hk, h, -⟩ := intersectionNumber_active br ga gb pos
  obtain ⟨B, ov, F, rfl, top, rfl, s, f, c⟩ :=
    AnnularChart.attain_any (ga.essentialClass hk) br gb
  let m := a B.curveClass
  obtain ⟨η, p, z, d⟩ := ga.peripheralPart_avoid br
    ((B.compact (R := band m) isCompact_Icc).union top.compact)
    (union_subset ((B.circleFamily_sub _).trans B.range_sub) top.sub)
  have sep : Disjoint (B.circleFamily (rows m)) η := d.symm.mono_left
    ((B.circleFamily_mono (fun _ w => row_in w (by simp))).trans subset_union_left)
  have pulse := B.essentialMulticurve_circleFamily (ga.essentialClass hk) (rows_finite m)
  let un := B.circleFamily (rows m) ∪ η
  have bot : EssentialMulticurve n un := pulse.union p sep
  have e : label n un = a := by
    rw [pulse.toMulticurve.label_union p.toMulticurve sep, z,
      B.label_circleFamily (ga.essentialClass hk) (rows_finite m), rows_ncard,
      ←ga.nonperipheralPart_single hk h, nonperipheralPart_peripheralPart]
  have g : Grid B F m ov un := by
    refine ⟨f, s, ?_, ?_⟩
    · intro y t ht
      exact (or_iff_left (disjoint_left.mp d.symm
        (.inl (B.circleFamily_iff.mpr ht)))).trans B.circleFamily_iff
    · rintro _ ⟨x, y⟩
      exact y.resolve_right (disjoint_left.mp d.symm (.inr x))
  let := f.fintype
  let := (rows_finite m).fintype
  refine ⟨_, _, bot, top, e, rfl, _, inferInstance, _, _, g.crossing_charts, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/10))] with r hr
  intro d j θ face dirty
  rw [e, intersectionNumber_eq br ga (face.planar.compatibleClasses br) hk h,
    intersectionNumber_eq br ga gb hk h, ←c]
  exact Nat.mul_lt_mul_of_pos_left (g.intersection_lt top bot face hr dirty)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))

end Pages.StackCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages
open PageResolution Decomposition Skein.EnhancedSewing PlanarCurves Manifold.PlanarMulticurve

namespace StackCrossings

theorem stack_bound {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
    {F : Skein.TangleOperad.PerfectAction H R}
    (p : DiagramData F) {n : ℕ} (br : OneToThree n)
    {b : CylinderOps} (w : GeometricStacking R b n) (L : PageSummands H R n) :
    L.page.StackLaws b where
  builds i j :=
    (p.pageEvaluations br b).builds L
      (fun i _ k => intersectionNumber_mono_right br i.genuine k.genuine)
      i j (resolve_stack_crossings br (MulticurveLabel.genuine i) (MulticurveLabel.genuine j))
  adjoint := w.adjoint_bound

end StackCrossings

theorem stack_bound :
    ∀ n, (checkerboardPages n).val.StackLaws Excision.bandAdjunctions.cylinderOps := fun n =>
  StackCrossings.stack_bound Annulus.ParallelCores.diagrams (holes_short n).oneToThree
    (Checkerboard.slab_duality (holes_short n).oneToThree) (Annulus.ParallelCores.pageFamily
        (holes_short n))

end Pages

end

end OAI.Geometry.ExoticSphere
