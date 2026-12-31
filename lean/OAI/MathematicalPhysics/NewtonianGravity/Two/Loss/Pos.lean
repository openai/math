module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.MiddleSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.PosSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.TailAPI
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.FP.FinPart
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos.Chart
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos

open Filter Topology
open scoped FastNormed FastBox

section Topo

open Set
open scoped unitInterval

/-! ## Poincaré–Miranda (strict, dimension two)

To see common vanishing for a pair of functions that each change sign
between opposite sides, observe that otherwise they have a continuous
complex square root. Follow this root on the four sides.
-/

lemma root {g : I × I → ℂ} (gc : Continuous g) (gne : ∀ x, g x ≠ 0) :
    ∃ a : I × I → ℂ, Continuous a ∧ ∀ x, (a x) ^ 2 = g x := by
  -- Work on the plane to invoke simple-connectedness and local path-connectedness.
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have pc : Continuous p := continuous_projIcc
  have hp (x : I) : p x = x := projIcc_of_mem _ x.property
  let f : C(ℝ × ℝ, ℂ) := ⟨fun x => g (p x.1, p x.2),
    gc.comp ((pc.comp continuous_fst).prodMk (pc.comp continuous_snd))⟩
  have h2 : ((2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  obtain ⟨r, ⟨-, hr⟩, -⟩ :=
    (isCoveringMapOn_npow 2 h2).existsUnique_continuousMap_lifts f
      (Complex.cpow_nat_inv_pow (f 0) (by decide)) (fun _ => gne _)
  refine ⟨fun x => r (x.1, x.2), r.continuous.comp ?_, fun x => ?_⟩
  · exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  · have hx : (r (x.1, x.2)) ^ 2 = g (p x.1, p x.2) := congrFun hr _
    rw [hx, hp, hp]

lemma keep_neg {f : I → ℝ} (fc : Continuous f) (fne : ∀ z, f z ≠ 0) {a b : I}
    (h : f a < 0) : f b < 0 := by
  refine lt_of_not_ge fun hn => ?_
  obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value
    (mem_univ a) (mem_univ b) fc.continuousOn ⟨h.le, hn⟩
  exact fne z hz

lemma signs {a b : I × I → ℝ} (ac : Continuous a) (bc : Continuous b)
    (l : ∀ y, b (0, y) ≠ 0) (r : ∀ y, a (1, y) ≠ 0)
    (d : ∀ x, a (x, 0) * b (x, 0) < 0) (u : ∀ x, 0 < a (x, 1) * b (x, 1)) : False := by
  -- Follow the sign of a along the right side, of b along the left.
  have h : a (1, 0) * b (0, 0) < 0 :=
    keep_neg ((ac.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
      (fun x => mul_ne_zero (mul_ne_zero_iff.mp (d x).ne).1 (l _)) (d 0)
  have h : a (1, 1) * b (0, 1) < 0 :=
    keep_neg ((ac.comp (continuous_const.prodMk continuous_id)).mul
      (bc.comp (continuous_const.prodMk continuous_id)))
      (fun x => mul_ne_zero (r x) (l x)) h
  exact (u 0).not_gt <| keep_neg
    ((ac.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
    (fun x => mul_ne_zero (mul_ne_zero_iff.mp (u x).ne').1 (l _)) h

lemma miranda {f g : I × I → ℝ} (fc : Continuous f) (gc : Continuous g)
    (l : ∀ y, f (0, y) < 0) (r : ∀ y, 0 < f (1, y))
    (d : ∀ x, g (x, 0) < 0) (u : ∀ x, 0 < g (x, 1)) :
    ∃ z, f z = 0 ∧ g z = 0 := by
  by_contra h
  have hne (z) : Complex.mk (f z) (g z) ≠ 0 := fun e =>
    h ⟨z, congrArg Complex.re e, congrArg Complex.im e⟩
  obtain ⟨a, ac, ha⟩ := root
    (Complex.equivRealProdCLM.symm.continuous.comp (fc.prodMk gc)) hne
  simp only [pow_two] at ha
  have hx z := (Complex.mul_re ..).symm.trans (congrArg Complex.re (ha z))
  have hy z := (Complex.mul_im ..).symm.trans (congrArg Complex.im (ha z))
  change ∀ z, _ = f z at hx
  change ∀ z, _ = g z at hy
  simp only [mul_comm (Complex.im _)] at hy
  apply signs (Complex.continuous_re.comp ac) (Complex.continuous_im.comp ac)
  · exact fun y => (mul_ne_zero_iff.mp
      ((mul_self_nonneg _).trans_lt (sub_neg.mp ((hx _).trans_lt (l y)))).ne').1
  · exact fun y => (mul_ne_zero_iff.mp
      ((mul_self_nonneg _).trans_lt (sub_pos.mp ((r y).trans_eq (hx _).symm))).ne').1
  · exact fun x => add_self_neg_iff.mp ((hy _).trans_lt (d x))
  · exact fun x => lt_of_not_ge fun h => (u x).not_ge ((hy _).symm.trans_le (add_nonpos h h))

/-! ## Crossing -/

lemma oscillates {X Y : Type*} [TopologicalSpace X] {s : Set X}
    (sk : IsCompact s) {g : X → Y} (h : (g '' s).Infinite) :
    ∃ x ∈ s, ∃ᶠ y in 𝓝 x, y ∈ s ∧ g y ≠ g x := by
  by_contra! hn
  refine h (sk.induction_on (p := fun t => (g '' t).Finite)
    (by rw [image_empty]; exact finite_empty)
    (fun _ _ h hs => hs.subset (image_mono h))
    (fun _ _ hs ht => by rw [image_union]; exact hs.union ht)
    (fun x hx => ⟨g ⁻¹' {g x}, ?_, (finite_singleton (g x)).subset (image_subset_iff.mpr .rfl)⟩))
  exact mem_nhdsWithin_iff_eventually.mpr (hn x hx)

open Metric

/-- Extract a frontier point without local constancy of `g`. -/
lemma crossing {X : Type*} [PseudoMetricSpace X] {s : Set X} (hs : IsOpen s)
    {f : I × I → X} (fc : Continuous f)
    (l : ∀ y, f (0, y) ∈ s) (r : ∀ y, f (1, y) ∉ closure s)
    {g : X → ℝ} (gc : Continuous (g ∘ f))
    (gap : ∀ x y, g (f (x, 0)) < g (f (y, 1))) :
    ∃ p ∈ range f, p ∈ frontier s ∧ ∃ᶠ q in 𝓝 p, q ∈ frontier s ∧ g q ≠ g p := by
  let d x := infDist x (closure s) - infDist x sᶜ
  have dc : Continuous d := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have dn {x} (hx : x ∈ s) : d x < 0 :=
    sub_neg.mpr <| (infDist_zero_of_mem (subset_closure hx)).trans_lt <|
      (hs.isClosed_compl.notMem_iff_infDist_pos
        ⟨_, fun h => r 0 (subset_closure h)⟩).mp fun h => h hx
  have dp {x} (hx : x ∉ closure s) : 0 < d x := by
    have hs : x ∈ sᶜ := fun h => hx (subset_closure h)
    exact sub_pos.mpr <| (infDist_zero_of_mem hs).trans_lt <|
      (isClosed_closure.notMem_iff_infDist_pos ⟨_, subset_closure (l 0)⟩).mp hx
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (gc.comp (continuous_id.prodMk (continuous_const (y := (0 : I))))).continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (gc.comp (continuous_id.prodMk (continuous_const (y := (1 : I))))).continuousOn
  have h : (g '' (range f ∩ frontier s)).Infinite := by
    refine Infinite.mono ?_ (Ioo_infinite (gap a b))
    intro z hz
    obtain ⟨x, hx, hx'⟩ := miranda (dc.comp fc) (gc.sub (continuous_const (y := z)))
      (fun _ => dn (l _)) (fun _ => dp (r _))
      (fun x => sub_neg.mpr ((ha (mem_univ x)).trans_lt hz.1))
      (fun x => sub_pos.mpr (hz.2.trans_le (hb (mem_univ x))))
    refine ⟨_, ⟨mem_range_self x, ?_⟩, sub_eq_zero.mp hx'⟩
    rw [hs.frontier_eq]
    exact ⟨by_contradiction fun h => (dp h).ne' hx, fun h => (dn h).ne hx⟩
  obtain ⟨p, hp, hp'⟩ := oscillates ((isCompact_range fc).inter_right isClosed_frontier) h
  exact ⟨p, hp.1, hp.2, hp'.mono fun _ h => ⟨h.1.2, h.2⟩⟩

/-- A local chart straightens the frontier and excludes one side.
Then the favourable set fills the other side locally. Here `p` parametrizes
states by coordinates (τ,f); the other side is `f > 0`. -/
lemma fills {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsOpen s)
    {p : ℝ × ℝ → X} {b : ℝ × ℝ} (hb : p b ∈ closure s)
    (hp : 𝓝 (p b) ≤ map p (𝓝 b))
    (hc : ∀ᶠ z in 𝓝 b, ContinuousAt p z)
    (side : ∀ᶠ z in 𝓝 b, p z ∈ s → 0 ≤ z.2)
    (edge : ∀ᶠ z in 𝓝 b, p z ∈ frontier s → z.2 = 0) :
    ∀ᶠ z in 𝓝 b, 0 < z.2 → p z ∈ s := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hc.and (side.and edge))
  let d := ball b r ∩ {z | 0 < z.2}
  have dcv : Convex ℝ d :=
    (convex_ball ..).inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
  have con := dcv.isPreconnected.image p (fun _ hz => (h hz.1).1.continuousWithinAt)
  have hd : p '' d ⊆ s ∪ (closure s)ᶜ := by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact or_iff_not_imp_left.mpr fun hn hk =>
      hz'.ne' ((h hz).2.2 (hs.frontier_eq.symm ▸ (show p z ∈ closure s \ s from ⟨hk, hn⟩)))
  rcases con.subset_or_subset hs isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hd with ha | ha
  · exact mem_of_superset (ball_mem_nhds b hr)
      fun z hz hz' => ha ⟨z, ⟨hz, hz'⟩, rfl⟩
  · -- Find a point of s on the positive side by openness.
    have hit : ∃ᶠ z in 𝓝 b, p z ∈ s :=
      frequently_map.mp ((mem_closure_iff_frequently.mp hb).filter_mono hp)
    obtain ⟨z, hz, zb⟩ := (hit.and_eventually (eventually_mem_set.mpr (ball_mem_nhds b hr))).exists
    have larger : ∃ᶠ w in 𝓝 z, z.2 < w.2 :=
      frequently_map.mp (by rw [map_snd_nhds]; exact frequently_gt_nhds _)
    obtain ⟨w, hw, wp, wb⟩ := (larger.and_eventually
      (((h zb).1.eventually (hs.eventually_mem hz)).and (isOpen_ball.eventually_mem zb))).exists
    have wd : w ∈ d := ⟨wb, ((h zb).2.1 hz).trans_lt hw⟩
    exact (ha ⟨w, wd, rfl⟩ (subset_closure wp)).elim

lemma frequent_deriv {g : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x)
    (hn : ∃ᶠ x in 𝓝 a, g x ≠ g a) : ∃ᶠ x in 𝓝 a, deriv g x ≠ 0 := by
  by_contra! hc
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (h.and hc)
  obtain ⟨x, hx, xb⟩ := (hn.and_eventually (eventually_mem_set.mpr (ball_mem_nhds a hr))).exists
  exact hx <| isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun _ hy => (hb hy).1.differentiableWithinAt) (fun _ hy => (hb hy).2)
    xb (mem_ball_self hr)

/-- Local transversality from oscillation in a frontier chart. -/
lemma transverse {X : Type*} [TopologicalSpace X] {p : ℝ × ℝ → X} {a : ℝ}
    (hp : 𝓝 (p (a, 0)) ≤ map p (𝓝 (a, 0))) {s : Set X} {g : X → ℝ}
    (edge : ∀ᶠ z in 𝓝 (a, 0), p z ∈ frontier s → z.2 = 0)
    (hn : ∃ᶠ q in 𝓝 (p (a, 0)), q ∈ frontier s ∧ g q ≠ g (p (a, 0)))
    (h : ∀ᶠ z in 𝓝 (a, 0), DifferentiableAt ℝ (g ∘ p) z) :
    ∃ᶠ x in 𝓝 a, fderiv ℝ (g ∘ p) (x, 0) (1, 0) ≠ 0 := by
  let u := ContinuousLinearMap.inl ℝ ℝ ℝ
  let f := (g ∘ p) ∘ u
  have hfd : ∀ᶠ x in 𝓝 a, HasDerivAt f (fderiv ℝ (g ∘ p) (x, 0) (1, 0)) x :=
    (u.continuous.continuousAt.eventually h).mono fun x hx =>
      hx.hasFDerivAt.comp_hasDerivAt x u.hasDerivAt
  have hfn : ∃ᶠ x in 𝓝 a, f x ≠ f a := by
    rw [show 𝓝 a = map Prod.fst (𝓝 (a, (0 : ℝ))) from (map_fst_nhds (a, (0 : ℝ))).symm]
    apply frequently_map.mpr
    refine ((frequently_map.mp (hn.filter_mono hp)).and_eventually edge).mono ?_
    rintro ⟨x, y⟩ ⟨⟨hx, hn'⟩, he⟩
    obtain rfl : y = 0 := he hx
    exact hn'
  have hh := frequent_deriv (hfd.mono fun _ hx => hx.differentiableAt) hfn
  exact (hh.and_eventually hfd).mono fun _ hx => hx.2.deriv ▸ hx.1

lemma invertible_of_nonzero (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  have h' : L.toLinearMap ≠ 0 := fun e => h (DFunLike.congr_fun e 1)
  exact ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero h')).toContinuousLinearEquiv,
    rfl⟩

/-- Take a local arc with fixed first action. -/
lemma arc {n : WithTop ℕ∞} (hn : n ≠ 0) {g : ℝ × ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g (x, 0))
    (dx : fderiv ℝ g (x, 0) (1, 0) ≠ 0) :
    ∃ τ : ℝ → ℝ, ContDiffAt ℝ n τ 0 ∧ τ 0 = x ∧
      ∀ᶠ f in 𝓝 (0 : ℝ), g (τ f, f) = g (x, 0) := by
  let u := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  change ContDiffAt ℝ n g (u (0, x)) at hg
  have h : ContDiffAt ℝ n (g ∘ u) (0, x) := hg.comp _ u.contDiff.contDiffAt
  have i : (fderiv ℝ (g ∘ u) (0, x) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    rw [((hg.differentiableAt hn).hasFDerivAt.comp _ u.hasFDerivAt).fderiv]
    exact invertible_of_nonzero _ dx
  exact ⟨_, h.contDiffAt_implicitFunction hn i, h.implicitFunction_apply_self hn i,
    h.eventually_apply_implicitFunction hn i⟩

end Topo

/-! ## Collinear launches -/

open Hol Gate Euler Mel
open scoped Matrix.Norms.Operator

/-- Launch problem in the wedge at energy 1/2. t is a cutoff time
for "direct" tails (in global regularized time). -/
structure Launch where
  m : Wedge
  D : Wall
  M : Wall
  t : ℝ
  mass : m.Pos
  tail : TailSpec
  phys : PhysicalSpec
  middle : MiddleSpec

namespace Launch

variable (l : Launch)

def mid := l.m.middle l.M (1 / 2)

def K := l.D.split.k l.m

def ρ := rad l.m

def initial := start l.m l.M (1 / 2)

def speed (p : Plane) := l.m.speed l.D (l.ρ p) (l.initial p)

def outHyper (p : Plane) := Hyper l.m l.D l.M (1 / 2) p

def y := action l.m l.D l.M (1 / 2)

def x := l.y ∘ reverse

/-- Direct escape with speed ≥ 1, a closed condition in positive launches. -/
structure Stable (p : Plane) : Prop where
  pos : 0 < p.1
  direct : l.m.Direct l.D (l.initial p) l.t
  bound : 1 ≤ l.speed p

structure Losing (p : Plane) : Prop extends l.Stable p where
  eq : l.speed p = 1

/-- A valid launch for the crossing argument. -/
structure Ready (p : Plane) : Prop where
  inc : l.outHyper (reverse p)
  cut : ¬ l.m.Contact l.D.other (l.m.flow (l.initial p) l.t)

lemma continuous_initial : Continuous l.initial :=
  (continuous_const.mul ((continuous_fst.div_const _).pow _)).prodMk
    (continuous_const.prodMk (continuous_snd.prodMk continuous_const))

lemma continuous_ρ : Continuous l.ρ := continuous_fst.div_const _

lemma q_initial (p : Plane) : (l.initial p).q = 1 / 2 * l.ρ p ^ 2 := rfl

lemma half_double : (2 : ℝ) * (1 / 2) = 1 := by
  rw [one_div, mul_inv_cancel₀ two_ne_zero]

variable {p : Plane}

lemma valid (p) : l.m.Valid (l.initial p) := l.mass.valid_launch ..

lemma ρ_pos (hp : 0 < p.1) : 0 < l.ρ p :=
  div_pos hp (mul_pos zero_lt_two l.mass.bStar_pos)

lemma K_pos : 0 < l.K := l.D.split.k_pos l.mass

lemma energy (hp : 0 < p.1) : (l.initial p).q / l.ρ p ^ 2 = 1 / 2 :=
  mul_div_cancel_right₀ _ (pow_ne_zero _ (l.ρ_pos hp).ne')

lemma lt_sq (hp : l.outHyper p) : 2 * (1 / 2) < l.speed p ^ 2 := by
  rw [← l.energy hp.pos]
  exact (l.m.lt_speed_sq_iff _ _ (l.ρ_pos hp.pos)).mpr hp.hyper.sq

lemma out_ne (hp : l.outHyper p) : l.y p ≠ 0 :=
  (div_pos l.K_pos (Real.sqrt_pos_of_pos (sub_pos.mpr (l.lt_sq hp)))).ne'

lemma speed_gt (hp : l.outHyper p) : 1 < l.speed p := by
  have hv := (l.m.speed_pos_iff _ _ (l.ρ_pos hp.pos)).mpr hp.hyper.pos
  refine lt_of_pow_lt_pow_left₀ 2 hv.le ?_
  rw [one_pow, ← half_double]
  exact l.lt_sq hp

lemma losing (hs : l.Stable p) (hn : ¬ l.outHyper p) : l.Losing p := by
  rcases hs.bound.eq_or_lt with h | h
  · exact ⟨hs, h.symm⟩
  exfalso
  have hr := l.ρ_pos hs.pos
  refine hn ⟨hs.pos, hs.direct.escape, (l.m.speed_pos_iff _ _ hr).mp (zero_lt_one.trans h),
    (l.m.lt_speed_sq_iff _ (l.initial p) hr).mp ?_⟩
  rw [l.energy hs.pos, half_double]
  exact (one_pow 2).symm.trans_lt (pow_lt_pow_left₀ h zero_le_one two_ne_zero)

lemma stable_closed {S : Set Plane} (hS : ∀ q ∈ S, l.Stable q)
    (hp : 0 < p.1) (hc : p ∈ closure S) : l.Stable p := by
  have hf : Tendsto id (𝓝[S] p) (𝓝 p) := tendsto_id'.mpr nhdsWithin_le_nhds
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  obtain ⟨_, hd, hs⟩ := l.tail.limit_direct_ge ((l.continuous_initial.tendsto _).comp hf)
    (l.ρ_pos hp) ((l.continuous_ρ.tendsto _).comp hf) (a := 1) (D := l.D) (t := l.t)
    (mem_of_superset self_mem_nhdsWithin fun q hq =>
      ⟨l.valid q, (hS q hq).direct, (hS q hq).bound⟩)
  exact ⟨hp, hd, hs⟩

variable {l} in
lemma Ready.eventually (hp : l.Ready p) :
    ∀ᶠ q in 𝓝 p, l.Ready q := by
  have hn := (l.valid p).tendsto_flow tendsto_const_nhds (l.continuous_initial.tendsto p)
    (tendsto_const_nhds (x := l.t))
  have hcut := hn.eventually ((l.m.isClosed_contact l.D.other).isOpen_compl.eventually_mem hp.cut)
  have hr : Continuous reverse := continuous_fst.prodMk continuous_snd.neg
  have hi := ((l.continuous_initial.comp hr).tendsto p).eventually
    (l.tail.open_hyper (l.valid (reverse p)) hp.inc.hyper)
  have hn0 : 0 < p.1 := hp.inc.pos
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hn0), hi, hcut]
    with q hq hi hc
  exact ⟨⟨hq, hi (l.valid _)⟩, hc⟩

end Launch

/-! ## The frontier of success -/

/-- A hyperbolic atlas with hinge, ready to play the loss strategy from a given launch. -/
structure Game (l : Launch) where
  A : Atlas
  h₀ : ℝ
  p₀ : Plane
  pre : Plane → Mat
  post : Plane → Mat
  atlas : IsAtlas A
  hinge : Hinge l.m l.D l.M l.mid A h₀ p₀
  frames : Frames l.m l.D l.M l.mid A pre post

namespace Game
open Launch
open scoped unitInterval

variable {l : Launch} {p : Plane}

def Linked (g : Game l) (p : Plane) :=
  (1 / 2, p) ∈ connectedComponentIn g.A.dom (g.h₀, g.p₀)

structure Success (g : Game l) (p : Plane) : Prop where
  ready : l.Ready p
  link : g.Linked p
  direct : l.m.Direct l.D (l.initial p) l.t

def S (g : Game l) : Set Plane := {p | g.Success p}

variable {g : Game l}

lemma Linked.out (h : g.Linked p) : l.outHyper p :=
  ((g.hinge.dom _).mp (connectedComponentIn_subset _ _ h)).2

lemma Linked.eventually (h : g.Linked p) : ∀ᶠ q in 𝓝 p, g.Linked q :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (g.atlas.isOpen.connectedComponentIn.eventually_mem h)

lemma linked (h : p ∈ closure g.S) (hd : (1 / 2, p) ∈ g.A.dom) : g.Linked p := by
  have hc := mem_connectedComponentIn hd
  obtain ⟨q, hq, hqh⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (g.atlas.isOpen.connectedComponentIn.eventually_mem hc))).exists
  change g.Success q at hq
  rw [id_eq] at hqh
  rw [Linked, connectedComponentIn_eq hq.link, ← connectedComponentIn_eq hqh]
  exact hc

lemma Success.stable (h : g.Success p) : l.Stable p :=
  ⟨h.ready.inc.pos, h.direct, (l.speed_gt h.link.out).le⟩

lemma stable (h : p ∈ closure g.S) (hr : l.Ready p) : l.Stable p :=
  l.stable_closed (fun _ => Success.stable) hr.inc.pos h

variable (g)

lemma isOpen : IsOpen g.S := by
  refine isOpen_iff_mem_nhds.mpr (fun p (h : g.Success p) => ?_)
  have hd := l.tail.open_direct (l.valid p) h.link.out.hyper h.direct.clear h.ready.cut
  change ∀ᶠ q in 𝓝 p, g.Success q
  filter_upwards [h.ready.eventually, h.link.eventually,
      (l.continuous_initial.tendsto _).eventually hd]
    with q hq hl hd
  exact ⟨hq, hl, hd (l.valid q)⟩

lemma loss (h : p ∈ frontier g.S) (hr : l.Ready p) : l.Losing p := by
  rw [g.isOpen.frontier_eq] at h
  have hs := stable h.1 hr
  refine l.losing hs (fun ho => h.2 ?_)
  exact ⟨hr, linked h.1 ((g.hinge.dom _).mpr ⟨hr.inc, ho⟩), hs.direct⟩

include g in
lemma smooth_x (hr : l.Ready p) : ContDiffAt ℝ 6 l.x p :=
  (g.frames.incoming hr.inc).1.contDiffAt

lemma crossing_point {f : I × I → Plane}
    (h : Crossing l.m l.D l.M g.A g.h₀ g.p₀ l.t f) :
    ∃ p, l.Ready p ∧ p ∈ frontier g.S ∧
      ∃ᶠ q in 𝓝 p, q ∈ frontier g.S ∧ l.x q ≠ l.x p := by
  have hr u : l.Ready (f u) := ⟨h.incoming u, h.cutoff u⟩
  have left y : f (0, y) ∈ g.S := ⟨hr _, (h.left y).1, (h.left y).2⟩
  have right y : f (1, y) ∉ closure g.S :=
    fun hc => h.right y (stable hc (hr _)).direct.clear
  have hx : Continuous (l.x ∘ f) := continuous_iff_continuousAt.mpr
    fun u => (g.smooth_x (hr u)).continuousAt.comp h.continuous.continuousAt
  obtain ⟨_, ⟨u, rfl⟩, hf, hn⟩ := crossing g.isOpen h.continuous left right hx h.gap
  exact ⟨_, hr u, hf, hn⟩

end Game

section Physical

open Triple Symp
open scoped ContDiff

/-! ## Matching the sections -/

/-- Transfer the symplectic identity from an ordinary section by hopping
to a slice (fixed energy and spin). -/
lemma transfer {d : ℕ} {s : Split} {m : M} {h j : ℝ} {n : ℕ∞ω}
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : Bil X} {β : Bil Y}
    {P : X → Pt d} {A : ℝ × Y → RPt d} {x : X} {y : X → Y} {e : X → Pair}
    (hP : DifferentiableAt ℝ P x) (hmem : P x ∈ s.dom m)
    (hs : Preserves α (form d) (fderiv ℝ P x))
    (hy : DifferentiableAt ℝ y x)
    (he : DifferentiableAt ℝ e x)
    (ha : SliceAt n m h β A (j, y x))
    (hp : ∀ᶠ u in 𝓝 x, Hop m h (s.ord m (P u)) (A (j, y u)) (e u)) :
    Preserves α β (fderiv ℝ y x) := by
  have hj := differentiableAt_const (𝕜 := ℝ) (x := x) j
  have ho := (s.analyticAt_ord ha.pos hmem).differentiableAt
  have hpy := ha.contDiffAt.differentiableAt (one_pos.trans_le ha.one_le).ne'
  have hid := Hop.pull2 ha.pos ha.hd (ho.comp x hP) (hpy.comp x (hj.prodMk hy)) he
    (differentiableAt_const h) (j := fun _ => j)
    ((hj.prodMk hy).continuousAt.eventually ha.eventually_J) hp
  have hw (L : X →L[ℝ] ℝ) : wedge1 L 0 = 0 := by
    ext
    simp [wedge1_apply]
  rw [fderiv_const_apply, fderiv_const_apply, hw, hw] at hid
  erw [add_zero (M := Bil X), add_zero (M := Bil X)] at hid
  refine preserves_iff.mpr ((ha.pull_comp hj hy).symm.trans (hid.trans ?_))
  refine (pull2_comp (regForm d) ho hP).trans ?_
  rw [pull2, s.pull2_ord ha.pos hmem]
  exact preserves_iff.mp hs

lemma middle_collinear (mid : MiddleSpec) {m : Wedge} (hm : m.Pos) {M : Wall} {h : ℝ}
    {p : Plane} (hp : 0 < p.1) {t : ℝ}
    {ι : Type*} {l : Filter ι} {x : ι → RPt 2} {y : ι → Sect} {e : ι → Pair}
    (hy : Tendsto y l (𝓝 (0, p))) (he : Tendsto e l (𝓝 (t, 0)))
    (hx : ∀ᶠ i in l, mapR (flipAxis 2 1) (x i) = x i)
    (pass : ∀ᶠ i in l, Hop m h (x i) (m.middle M h (0, y i)) (e i)) :
    ∀ᶠ i in l, (y i).1 = 0 := by
  have hv := (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hy))).eventually
    (mid.valid hm M h 0 _ hp)
  have hy' : Tendsto (Middle.mirror ∘ y) l (𝓝 (0, p)) := by
    rw [← neg_zero]
    exact hy.fst_nhds.neg.prodMk_nhds hy.snd_nhds
  have he' : Tendsto (fun i => e i - ((e i).1, -(e i).2)) l (𝓝 0) := by
    simpa only [neg_zero, sub_self] using he.sub (he.fst_nhds.prodMk_nhds he.snd_nhds.neg)
  have hsl := mid.slice hm M h 0 hp
  have pass' : ∀ᶠ i in l,
      Hop m h (x i) (m.middle M h (0, Middle.mirror (y i))) ((e i).1, -(e i).2) := by
    filter_upwards [hx, pass, hv] with i hi hp hv
    change Middle.Valid m M h 0 (y i) at hv
    have hh := hp.meridian hm (.inl rfl)
    rw [hi, ← mid.mirror hv, neg_zero] at hh
    exact hh
  filter_upwards [(hsl.unique tendsto_const_nhds hy hy' he' pass pass').1] with i hi
  exact neg_eq_self.mp (congrArg Prod.fst hi.symm)

lemma reflect_col {s : Split} {m : M} {P : Coords → Pt 2} {z : Plane}
    (hm : m.Pos) (h : IsSectionAt s m P (onCol z)) :
    mapR (flipAxis 2 1) (s.ord m (P (onCol z))) = s.ord m (P (onCol z)) := by
  have he : reflectAll (onCol z) = onCol z :=
    Prod.ext (neg_zero (G := ℝ)) (Prod.ext (neg_zero (G := Plane)) rfl)
  rw [s.mapR_ord hm (isOrth_flipAxis 2 1), ← h.reflection, he]

/-- Canonical matching of section germs. -/
lemma matching (mid : MiddleSpec) {m : Wedge} {M : Wall} {s : Split} {P : Coords → Pt 2}
    {z p : Plane} {t : ℝ} (hm : m.Pos) (hp : 0 < p.1)
    (h : ∀ᶠ x in 𝓝 (onCol z), IsSectionAt s m P x)
    (pass : Pass m (1 / 2) (m.middle M (1 / 2) (onCol p)) (s.ord m (P (onCol z))) t) :
    ∃ U e, Canonical (s.k m) U z ∧ footprint U z = p ∧
      Tendsto e (𝓝 (onCol z)) (𝓝 (t, 0)) ∧
      ∀ᶠ x in 𝓝 (onCol z),
        Hop m (1 / 2) (m.middle M (1 / 2) (U x)) (s.ord m (P x)) (e x) := by
  let j (x : Coords) := s.k m * x.1
  let R x := s.ord m (P x)
  have hj : CAt 15 j (onCol z) := CAt.const.mul cAt_fst
  have j0 w : j (onCol w) = 0 := mul_zero _
  have hR : CAt 15 R (onCol z) :=
    h.mono fun _ hx =>
      (s.analyticAt_ord hm hx.mem).contDiffAt.comp _ hx.smooth
  have hg : ∀ᶠ x in 𝓝 (onCol z),
      (sys m 2).Good (1 / 2) (R x) ∧ regJ (R x) = j x • north 2 := by
    filter_upwards [h] with x hx
    refine ⟨(s.good_ord hm).mpr ⟨hx.mem, hx.energy⟩,
      (s.regJ_ord hm hx.mem).trans ((biv_two_eq _).trans ?_)⟩
    rw [hx.spin]
  have hsl := (mid.slice hm M (1 / 2) (j (onCol z)) hp).mono
    (by decide : 1 ≤ (15 : ℕ∞ω)) le_top
  obtain ⟨y, e, hy0, he0, hy, he, hop⟩ := (hsl.aim hj).exists_continuation hR hg
    (δ := (-t, 0)) (by rw [j0]; exact pass.symm.hop)
  let U x := (j x, y x)
  have hu : CAt 15 U (onCol z) := hj.prodMk hy
  have hy' := hy.continuousAt.tendsto
  rw [hy0] at hy'
  have he' := he.continuousAt.tendsto
  rw [he0] at he'
  refine ⟨U, fun x => -e x,
    ⟨(s.k_pos hm).ne', hu.contDiffAt.of_le (by decide), .of_forall fun _ => rfl, ?_, ?_⟩,
    congrArg Prod.snd hy0, ?_, hop.mono fun _ hx => hx.symm hm (.inl rfl)⟩
  · -- Restrict to a spin level.
    rw [← hy0] at hsl
    filter_upwards [h, hy, he, hu.continuousAt.eventually hsl.eventually,
        hop.eventually_nhds] with x hx hy he hs hp
    have hi : DifferentiableAt ℝ (fun w => (x.1, w)) x.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have hn : (15 : ℕ∞ω) ≠ 0 := by decide
    have hf := transfer ((hx.smooth.differentiableAt hn).comp _ hi) hx.mem hx.symplectic
      ((hy.differentiableAt hn).comp _ hi) ((he.differentiableAt hn).comp _ hi)
      hs (hi.continuousAt.eventually hp)
    exact hf
  · have ht := onCol.continuous.tendsto z
    have hc := middle_collinear mid hm (M := M) (h := 1 / 2) (x := R ∘ onCol)
      hp (hy'.comp ht) (he'.comp ht)
      ((ht.eventually h).mono fun _ hx => reflect_col hm hx)
      ((ht.eventually hop).mono fun a hx => by rw [j0] at hx; exact hx)
    exact hc.mono fun a hx => Prod.ext (j0 a) hx
  · simpa only [Prod.neg_mk, neg_neg, neg_zero] using he'.neg

/-! ## Consistency of the speed test -/

section
variable {s : Split} {m : M} {h : ℝ} {x : RPt 2} {p : Pt 2} {e : Pair}
  (hm : m.Pos) (hop : Hop m h x (s.ord m p) e)
include hm hop

lemma after {t q} (hp : s.Pass m t p q) :
    ∃ w, Pass m h x (s.ord m w) (e.1 + t) ∧ ‖w.2.1‖ = ‖q.2.1‖ := by
  have he := (s.good_ord hm).mp (hop.good_right hm (.inl rfl))
  have hh := ((s.pass_ord_iff hm).mpr ⟨hp, he.2⟩).hop
  have hw := (hop.trans hh hm (.inl rfl)).pass
  have hn := (isRot_azimuth (.inl rfl) (e + (t, 0)).2).norm_map
  rw [s.mapR_ord hm hn] at hw
  exact ⟨_, hw, hn _⟩

lemma align {a v : ℝ}
    (ha : Tendsto (fun q => ‖q.2.1‖ ^ 2) (tailFilter s m h x .future) (𝓝 (1 + a)))
    (hv : Detect s m p v) : a = v := by
  obtain ⟨t, q, hp, ht, hv⟩ := hv
  refine add_left_cancel (tendsto_nhds_unique ?_ hv)
  intro U hU
  have hU := eventually_tailFilter.mp (ha.eventually (p := (· ∈ U)) hU)
  refine ((tendsto_atTop_add_const_left _ e.1 ht).eventually hU).mono fun n hn => ?_
  obtain ⟨w, hw, he⟩ := after hm hop (hp n)
  change ‖(q n).2.1‖ ^ 2 ∈ U
  exact he ▸ hn w ((s.good_ord hm).mp hw.good_right).1 hw
end

namespace Launch

variable (l : Launch)

def ord := l.D.split.ord (d := 2) l.m
def clock (p) := l.m.clock (l.ρ p) (l.initial p)

section
variable (p : Plane)

def X := l.m.X l.D (l.ρ p) (l.initial p)
def Y := l.m.Y l.D (l.ρ p) (l.initial p)
def X' := l.m.X' l.D (l.ρ p) (l.initial p)
def Y' := l.m.Y' l.D (l.ρ p) (l.initial p)

def endpoint (s : ℝ) :=
  Mel.line (l.X p s) (l.Y p s) (l.X' p s) (l.Y' p s)

lemma norm_endpoint (s : ℝ) : ‖(l.endpoint p s).2.1‖ = |l.X' p s| := by
  change ‖l.X' p s • axis 2 0‖ = _
  rw [norm_smul, Real.norm_eq_abs, norm_axis (by decide), mul_one]

end

/-! ### The loss chart near a losing trajectory -/

/-- Local matching conditions at z. -/
structure Patch (r : ℝ)
    (P : ℝ → Coords → Triple.Pt 2) (c : ℝ) (U : JSect → JSect) (z : Plane) : Prop where
  canonical : Canonical l.K U z
  good : Good r c (onCol z)
  side : l.Stable (footprint U z) → 0 ≤ z.2
  edge : l.Losing (footprint U z) → z.2 = 0
  align : ∀ᶠ x in 𝓝 (onCol z), ∀ a v,
    Tendsto (fun q => ‖q.2.1‖ ^ 2) (tailFilter l.D.split l.m (1 / 2) (l.mid (U x)) .future)
      (𝓝 (1 + a)) →
    Detect l.D.split l.m (P c x) v → a = v

variable {p : Plane}

lemma continuous_clock (s : ℝ) : Continuous (fun p => l.clock p s) :=
  continuous_iff_continuousAt.mpr fun p => ((l.continuous_ρ.tendsto p).pow 3).mul
    ((l.valid p).tendsto_T tendsto_const_nhds (l.continuous_initial.tendsto p)
      tendsto_const_nhds)

lemma strictMono (hp : 0 < p.1) : StrictMono (l.clock p) :=
  (l.valid p).strictMono_clock (l.ρ_pos hp)

lemma axis (hp : 0 < p.1) :
    l.mid (onCol p) = l.m.toPhys (l.ρ p) (l.initial p) := by
  have he : 2 * l.m.bStar * l.ρ p = p.1 :=
    mul_div_cancel₀ _ (div_ne_zero_iff.mp (l.ρ_pos hp).ne').2
  have ha := l.middle.axis l.mass l.M (1 / 2) _ p.2 (l.ρ_pos hp)
  rw [he] at ha
  exact ha

lemma ord_good {x y a}
    (hp : Pass l.m (1 / 2) x (l.ord y) a) :
    y ∈ l.D.split.dom l.m ∧ l.D.split.H l.m y = 1 / 2 :=
  (l.D.split.good_ord l.mass).mp hp.good_right

lemma pass (hp : 0 < p.1) {y a} :
    Pass l.m (1 / 2) (l.mid (onCol p)) (l.ord y) a ↔
      ∃ s, l.m.Interior (l.m.flow (l.initial p) s) ∧
        y = l.endpoint p s ∧ a = l.clock p s := by
  rw [l.axis hp]
  have he := l.phys.pass_ord l.D (l.valid p) (l.ρ_pos hp) (q_initial ..)
    (y := y) (t := a)
  exact ⟨fun h => he.mp ⟨(l.ord_good h).1, h⟩, fun h => (he.mpr h).2⟩

lemma tendsto_X' (hp : l.Losing p) :
    Tendsto (l.X' p) atTop (𝓝 1) := by
  rw [← hp.eq]
  exact (l.tail.limits (l.valid p) hp.direct.escape (l.ρ_pos hp.pos)).tendsto_X'

lemma losing_tendsto (hp : l.Losing p) :
    Tendsto (fun q => ‖q.2.1‖ ^ 2)
      (tailFilter l.D.split l.m (1 / 2) (l.mid (onCol p)) .future) (𝓝 (1 + 0)) := by
  have he := (l.tendsto_X' hp).abs.pow 2
  rw [abs_one, one_pow] at he
  rw [add_zero, tendsto_iff_eventually]
  intro S hS
  rw [eventually_tailFilter]
  obtain ⟨b, hb⟩ := eventually_atTop.mp (he.eventually hS)
  filter_upwards [eventually_ge_atTop (l.clock p b)] with a ha y _ hp'
  obtain ⟨s, _, rfl, hs⟩ := (l.pass hp.pos).mp hp'
  rw [norm_endpoint]
  exact hb s ((l.strictMono hp.pos).le_iff_le.mp (ha.trans_eq hs))

lemma not_slow (hp : l.Stable p)
    {q e} (hop : Hop l.m (1 / 2) (l.mid (onCol p)) (l.ord q) e)
    (ht : l.clock p l.t < e.1) :
    ¬ Slow l.D.split l.m q := by
  rintro ⟨a, y, ha, hy, hlt⟩
  obtain ⟨w, hw, he⟩ := after l.mass hop hy
  obtain ⟨s, _, rfl, hs⟩ := (l.pass hp.pos).mp hw
  have hst := (l.strictMono hp.pos).lt_iff_lt.mp
    ((ht.trans_le (le_add_of_nonneg_right ha)).trans_eq hs)
  rw [← he, norm_endpoint] at hlt
  have hs := l.tail.speed_lt (l.valid p) hp.direct (l.ρ_pos hp.pos) hst
  exact hlt.not_ge ((hp.bound.trans hs.le).trans (le_abs_self _))

lemma patch {r P c U z} {e : Coords → Pair} (hc : Chart l.D.split l.m r P)
    (hg : Good r c (onCol z))
    (hu : Canonical l.K U z)
    (ht : l.clock (footprint U z) l.t < (e (onCol z)).1)
    (hop : ∀ᶠ x in 𝓝 (onCol z),
      Hop l.m (1 / 2) (l.mid (U x)) (l.ord (P c x)) (e x)) :
    l.Patch r P c U z := by
  have h0 := hop.self_of_nhds
  rw [hu.apply_col] at h0
  have side : l.Stable (footprint U z) → 0 ≤ z.2 :=
    fun hp => le_of_not_gt fun hn => l.not_slow hp h0 ht (hc.slow hg hn)
  refine ⟨hu, hg, side, ?_, hop.mono fun x hx _ _ => align l.mass hx⟩
  intro hp
  refine le_antisymm (le_of_not_gt fun hn => ?_) (side hp.toStable)
  obtain ⟨_, hv, hd⟩ := hc.detect hg hn
  exact hv.ne (align l.mass h0 (l.losing_tendsto hp) hd)

end Launch

/-! ## The late-section scale

On a losing trajectory, apply inner-parabolic asymptotics to find
a late state covered by the loss chart. The section is defined by an
equation on X; solve for the scale c to get an exact fit.
-/

lemma late_scale {x y u v μ : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K) (hm : Tendsto μ atTop (𝓝[>] 0)) (hu : Tendsto u atTop (𝓝 1))
    (hx : Tendsto (fun t => μ t ^ 3 * x t) atTop (𝓝 (K / 6)))
    (hy : Tendsto (fun t => μ t ^ 2 * y t) atTop (𝓝 (K / 2)))
    (hv : Tendsto (fun t => v t / μ t) atTop (𝓝 2)) :
    ∃ c : ℝ → ℝ,
      Tendsto (fun t => (c t, u t, c t ^ 2 * y t, v t / c t)) atTop (𝓝 (0, 1, K / 2, 2)) ∧
      ∀ᶠ t in atTop, 0 < c t ∧ u t * K / (6 * c t ^ 3) = x t := by
  let X t := 6 * (μ t ^ 3 * x t)
  let a t := u t * K / X t
  let d t := a t ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  have hX : Tendsto X atTop (𝓝 K) :=
    FP.tendstoEnd (hx.const_mul _) (mul_div_cancel₀ _ h6)
  have ha : Tendsto a atTop (𝓝 1) :=
    FP.tendstoEnd ((hu.mul_const K).div hX hK.ne') (mul_div_cancel_right₀ _ hK.ne')
  have hd : Tendsto d atTop (𝓝 1) :=
    FP.tendstoEnd (ha.rpow_const (.inl one_ne_zero)) (Real.one_rpow _)
  have hc := FP.tendstoEnd (hd.mul (hm.mono_right nhdsWithin_le_nhds)) (mul_zero _)
  refine ⟨fun t => d t * μ t, hc.prodMk_nhds (hu.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)), ?_⟩
  · simpa only [mul_pow, mul_assoc, one_pow, one_mul] using (hd.pow 2).mul hy
  · refine (FP.tendstoEnd (hv.div hd one_ne_zero) (div_one _)).congr fun t => ?_
    change v t / μ t / d t = _; rw [div_div, mul_comm]
  · filter_upwards [hm.eventually (p := fun x => 0 < x) self_mem_nhdsWithin,
        ha.eventually (lt_mem_nhds zero_lt_one), hX.eventually (lt_mem_nhds hK)]
      with t hμ ha hX
    have hd3 : d t ^ 3 = a t := Real.rpow_inv_natCast_pow ha.le (by decide)
    have hc : 0 < d t * μ t := mul_pos (Real.rpow_pos_of_pos ha _) hμ
    refine ⟨hc, (div_eq_iff (mul_ne_zero h6 (pow_ne_zero _ hc.ne'))).mpr ?_⟩
    calc
      _ = a t * X t := (div_mul_cancel₀ _ hX.ne').symm
      _ = _ := by rw [← hd3, mul_pow]; unfold X; ac_rfl

lemma K0_eq (D : Wall) (m : Wedge) : m.K0 D = D.split.k m := by
  rw [Split.k, Split.yMode_red]
  cases D
  · rfl
  · rw [mul_comm (m _) (m _), add_comm (m _) (m _)]
    rfl

namespace Launch

lemma late (l : Launch) {p : Plane} (hp : l.Losing p)
    {r P} (hc : Chart l.D.split l.m r P) :
    ∃ c z a, Good r c (onCol z) ∧
      Pass l.m (1 / 2) (l.mid (onCol p)) (l.ord (P c (onCol z))) a ∧
      l.clock p l.t < a := by
  have ht := l.tail.threshold (l.valid p) hp.direct.escape
    (l.ρ_pos hp.pos) (l.energy hp.pos) hp.eq
  obtain ⟨μ, hm, hx, hy, hv⟩ := ht.asymptotic
  rw [K0_eq] at hx hy
  obtain ⟨c, hc', he⟩ := late_scale (x := l.X p) (y := l.Y p) (v := l.Y' p)
    l.K_pos hm (l.tendsto_X' hp) hx hy hv
  obtain ⟨s, hs, hi, ⟨hpos, he⟩, hcov⟩ := ((eventually_gt_atTop l.t).and
    (ht.interior.and (he.and (hc'.eventually (hc.covers _ hc.pos))))).exists
  have pass : Pass l.m (1 / 2) (l.mid (onCol p)) (l.ord (l.endpoint p s)) (l.clock p s) :=
    (l.pass hp.pos).mpr ⟨s, hi, rfl, rfl⟩
  have hcov := hcov hpos
  dsimp only at hcov
  unfold K at he
  rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hpos.ne'), mul_div_cancel₀ _ hpos.ne'] at hcov
  obtain ⟨τ, f, hg, he⟩ := hcov (l.ord_good pass).2
  change P (c s) (onCol (τ, f)) = l.endpoint p s at he
  rw [← he] at pass
  exact ⟨_, (τ, f), _, hg, pass, l.strictMono hp.pos hs⟩

/-- Patch at a losing state, valid on a neighborhood in the loss chart. -/
lemma hasPatch (l : Launch) {p r P} (hp : l.Losing p) (hc : Chart l.D.split l.m r P) :
    ∃ c U z, footprint U z = p ∧ ∀ᶠ y in 𝓝 z, l.Patch r P c U y := by
  obtain ⟨c, z, t, hg, pass, ht⟩ := l.late hp hc
  have good := good_eventually hg
  obtain ⟨U, e, hu, rfl, he, hop⟩ := matching l.middle l.mass hp.pos
    (good.mono fun _ => hc.sectionAt) pass
  refine ⟨c, _, _, rfl, ?_⟩
  have hcol := onCol.continuous.tendsto z
  have hclock := ((l.continuous_clock l.t).tendsto _).comp
    hu.smooth_footprint.continuousAt.tendsto
  filter_upwards [hcol.eventually good, hu.eventually,
      hclock.eventually_lt ((he.comp hcol).fst_nhds) ht, hcol.eventually hop.eventually_nhds]
    with y hg hu ht hop
  exact l.patch hc hg hu ht hop

end Launch

end Physical

/-! ## Following the arc -/

namespace Game
open Launch

variable {l : Launch} (g : Game l)
variable {r c : ℝ} {P : ℝ → Coords → Triple.Pt 2} {U : JSect → JSect}
    (hc : Chart l.D.split l.m r P)
include hc

/-- Complete the proof given an arc of successes from the frontier, with fixed
incoming action. We combine the two inputs in `Pos.Chart` (Hamiltonian identity
and critical terms) along the arc and apply the criterion `vertical`. -/
lemma on_arc {z : ℝ → Plane} (hz : ContDiffAt ℝ 6 z 0) (hi : ∀ f, (z f).2 = f)
    (hr : l.Ready (footprint U (z 0))) (hd : dx (l.x ∘ footprint U) (z 0) ≠ 0)
    {X} (hx : ∀ᶠ f in 𝓝 0, (l.x ∘ footprint U) (z f) = X)
    (hp : ∀ᶠ f in 𝓝 0, l.Patch r P c U (z f))
    (hs : ∀ᶠ f in 𝓝[>] 0, g.Success (footprint U (z f))) :
    Witness g.A g.h₀ g.p₀ := by
  -- Choose a germ of outgoing coordinates for each arc point.
  let R f := Terminal l.m l.D l.M l.mid g.post (footprint U (z f))
  let W f := Classical.epsilon (R f)
  let F f := binding l.K (keepSpin (W f) ∘ U)
  have hw : ∀ᶠ f in 𝓝[>] 0, R f (W f) := by
    filter_upwards [hs] with f hs
    exact Classical.epsilon_spec (g.frames.terminal hs.link.out)
  have hpr := hp.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hf : ∀ᶠ f in 𝓝[>] 0, ∀ᶠ a in 𝓝 (onCol (z f)),
      ∀ v, Detect l.D.split l.m (P c a) v → F f a = v := by
    filter_upwards [hw, hpr] with f hw hp
    have ht := hp.canonical.smooth.continuousAt.tendsto
    rw [hp.canonical.apply_col] at ht
    filter_upwards [hp.align, ht.eventually hw.speed] with a ha hs
    exact fun v => ha (F f a) v hs
  have hp0 := hp.self_of_nhds
  obtain ⟨hT, ht⟩ := hc.lead hz.continuousAt hi hp0.good hf
  have hv : Tendsto (fun f => drift (F f) (z f)) (𝓝[>] 0) (𝓝 (-2, 0)) :=
    (FP.tendstoEnd (ht.const_mul _) (mul_one _)).prodMk_nhds
      (FP.tendstoEnd ((hT.tends_zero _).const_mul _) (mul_zero _))
  obtain ⟨-, ha, ha'⟩ := g.frames.incoming hr.inc
  obtain ⟨hP, hu, hk⟩ := hp0.canonical.incoming ha ha'
  have hpp := hp0.canonical.smooth_footprint
  refine vertical (x := l.x ∘ footprint U) (y := l.y ∘ footprint U)
    g.atlas hpp (fun _ => g.hinge.vert _) ((g.smooth_x hr).comp _ hpp)
    hd hz hi hx hP hu hk hT hv ?_
  filter_upwards [hs, hw, hpr, ht.eventually (eventually_ne_nhds one_ne_zero)]
    with f hs hw hp ht
  exact hp.canonical.outgoing hw g.atlas g.frames hs.link (l.out_ne hs.link.out) ht

lemma at_base {a : ℝ} (hd : dx (l.x ∘ footprint U) (a, 0) ≠ 0)
    (hr : l.Ready (footprint U (a, 0)))
    (hp : ∀ᶠ z in 𝓝 (a, 0), l.Patch r P c U z)
    (hs : ∀ᶠ z in 𝓝 (a, 0), 0 < z.2 → g.Success (footprint U z)) :
    Witness g.A g.h₀ g.p₀ := by
  have hx := (g.smooth_x hr).comp _ hp.self_of_nhds.canonical.smooth_footprint
  obtain ⟨τ, hτ, rfl, ha⟩ := arc (by decide : (6 : WithTop ℕ∞) ≠ 0) hx hd
  let z (f : ℝ) := (τ f, f)
  have hz : ContDiffAt ℝ 6 z 0 := hτ.prodMk contDiffAt_id
  have ht := hz.continuousAt
  refine g.on_arc hc hz (fun _ => rfl) hr hd ha (ht.eventually hp) ?_
  filter_upwards [self_mem_nhdsWithin,
      (ht.eventually hs).filter_mono nhdsWithin_le_nhds] with f hf hs
  exact hs hf

lemma near_loss {a : Plane} (hp : ∀ᶠ z in 𝓝 a, l.Patch r P c U z)
    (hr : l.Ready (footprint U a))
    (h : footprint U a ∈ frontier g.S)
    (hn : ∃ᶠ q in 𝓝 (footprint U a), q ∈ frontier g.S ∧ l.x q ≠ l.x (footprint U a)) :
    Witness g.A g.h₀ g.p₀ := by
  have hpa := hp.self_of_nhds.canonical
  have ho := hpa.footprint_open
  have hr' := hpa.smooth_footprint.continuousAt.eventually (hr.eventually)
  -- In the chart, success locally fills the positive side.
  have hside : ∀ᶠ z in 𝓝 a, footprint U z ∈ g.S → 0 ≤ z.2 :=
    hp.mono fun _ hp (hs : g.Success _) => hp.side hs.stable
  have hedge : ∀ᶠ z in 𝓝 a, footprint U z ∈ frontier g.S → z.2 = 0 :=
    (hp.and hr').mono fun _ h hz => h.1.edge (g.loss hz h.2)
  have hs := fills g.isOpen (frontier_subset_closure h) ho
    (hp.mono fun _ hp => hp.canonical.smooth_footprint.continuousAt) hside hedge
  have hdiff : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ (l.x ∘ footprint U) z := by
    filter_upwards [hp, hr'] with z hp hr
    exact ((g.smooth_x hr).comp _ hp.canonical.smooth_footprint).differentiableAt (by decide)
  rcases a with ⟨a, f⟩
  obtain rfl : f = 0 := hedge.self_of_nhds h
  -- Move along the edge for nonzero tangential derivative.
  have htr := transverse ho hedge hn hdiff
  have ht : Tendsto (fun b => (b, (0 : ℝ))) (𝓝 a) (𝓝 (a, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨b, hd, hr, hp, hs⟩ := (htr.and_eventually
    (ht.eventually (hr'.and (hp.eventually_nhds.and hs.eventually_nhds)))).exists
  exact g.at_base hc hd hr hp hs

end Game

/-! ## Positive-energy affine rank obstruction -/

/-- Given a hinge at positive energy (1/2), get full infinitesimal affine rank,
witnessed in the specified component. -/
@[expose] public def Spec : Prop :=
  ∀ {m : Wedge} {D M A h p}, m.Pos → IsAtlas A →
    Gate.Hinge m D M (m.middle M (1 / 2)) A h p → Witness A h p

public theorem spec (tail : TailSpec) (phys : PhysicalSpec)
    (mid : MiddleSpec) (mel : Mel.Spec) : Spec := by
  intro m D M A h₀ p₀ hm ha hg
  obtain ⟨t, f, hc⟩ := hg.crossing
  obtain ⟨pre, post, hf⟩ := hg.frames
  let l : Launch := ⟨m, D, M, t, hm, tail, phys, mid⟩
  let g : Game l := ⟨A, h₀, p₀, pre, post, ha, hg, hf⟩
  obtain ⟨p, hr, h, hn⟩ := g.crossing_point hc
  obtain ⟨r, P, hP⟩ := chart FP.spec mel D.split m hm
  obtain ⟨_, _, _, rfl, hu⟩ := l.hasPatch (g.loss h hr) hP
  exact g.near_loss hP hu hr h hn

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos
