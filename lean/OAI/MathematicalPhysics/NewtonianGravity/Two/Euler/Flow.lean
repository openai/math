module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.State
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Minimum
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Collinear flow: API

Global evolution, McGehee equations, radius and clock cocycles;
transversality of wall contacts.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
open Set Filter
open scoped Topology
variable {m : Wedge} {z : State} {t : ℝ}

/-! ## Completeness

Along a maximal solution of the ambient analytic field we first
check validity is preserved, then bound the orbit over bounded times.
For validity, the constraint defect times squared radius multiplier
has zero derivative near every point of validity, so if initially
zero stays zero nearby. Use `Valid.eventually_defect` for the angle
interval and propagate by connectedness. For boundedness, the slowing
controls derivatives of `q` and log-radius immediately; once these
are bounded, control derivatives of `v` and `T`, and apply compactness.
-/

namespace Ambient

public lemma lift_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (x : E) {y : F} {f : F → G} (hf : AnalyticAt ℝ f y) :
    AnalyticAt ℝ (fun p : E × F => f p.2) (x, y) :=
  hf.comp_of_eq analyticAt_snd rfl

end Ambient
open Ambient

private lemma valid_dom (hz : m.Valid z) (a : ℝ × ℝ) : ((m, z), a) ∈ system.dom := by
  rw [system_dom]
  have hrate := lift_left a (hz.pos.analyticAt_rate z)
  have he := (lift_right (m, z) (analyticAt_fst (𝕜 := ℝ) (p := a))).rexp
  have hv := lift_left a (lift_right m z.analyticAt_v)
  have hb := lift_left a (lift_left z hz.pos.analyticAt_bStar)
  exact (analyticAt_const.prod (lift_left a (hz.pos.analyticAt_field hz.theta_mem))).prod
    ((hrate.mul hv).div_const.prod ((hrate.mul (he.pow 3)).div hb hz.pos.bStar_pos.ne'))

private structure Path (m : Wedge) (z : State) (I : Set ℝ)
    (f : ℝ → State) (L T : ℝ → ℝ) : Prop where
  valid0 : m.Valid z
  isOpen : IsOpen I
  ord : I.OrdConnected
  zero_mem : 0 ∈ I
  initial : f 0 = z
  deriv {t : ℝ} (ht : t ∈ I) : HasDerivAt f (m.field (f t)) t
  derivL {t : ℝ} (ht : t ∈ I) : HasDerivAt L (m.rate (f t) * (f t).v / 2) t
  derivT {t : ℝ} (ht : t ∈ I) :
    HasDerivAt T (m.rate (f t) * Real.exp (L t) ^ 3 / m.bStar) t

namespace Auxiliary

public lemma propagate {α : Type*} [TopologicalSpace α] {I : Set α} (hI : IsPreconnected I)
    {a b : α} (ha : a ∈ I) {P : α → Prop} (h : P a)
    (hp : ∀ x ∈ I, P x → ∀ᶠ y in 𝓝[I] x, P y)
    (hn : ∀ x ∈ I, ¬ P x → ∀ᶠ y in 𝓝[I] x, ¬ P y) (hb : b ∈ I) : P b := by
  have := isPreconnected_iff_preconnectedSpace.mp hI
  have hh (x : I) : Tendsto (↑) (𝓝 x) (𝓝[I] (x : α)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ continuous_subtype_val.continuousAt (Eventually.of_forall fun y => y.2)
  have hc : IsClopen {x : I | P x} :=
    ⟨isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx =>
        (hh x).eventually (hn x x.2 hx),
      isOpen_iff_mem_nhds.mpr fun x hx =>
        (hh x).eventually (hp x x.2 hx)⟩
  show (⟨b, hb⟩ : I) ∈ {x : I | P x}
  rw [hc.eq_univ ⟨⟨a, ha⟩, h⟩]
  trivial

public lemma const_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → E}
    (hf : ∀ x ∈ I, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x = f y := by
  have h := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun _ _ => norm_zero.le) hy hx
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

private lemma eventually_const {f : ℝ → ℝ} (h : ∀ᶠ x in 𝓝 t, HasDerivAt f 0 x) :
    ∀ᶠ x in 𝓝 t, f x = f t := by
  obtain ⟨a, b, ht, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact (show ∀ᶠ x in 𝓝 t, x ∈ Ioo a b from isOpen_Ioo.mem_nhds ht).mono fun x hx =>
    const_on ordConnected_Ioo (fun _ hw => hI hw) hx ht

end Auxiliary
open Auxiliary

namespace Path
variable {I : Set ℝ} {f : ℝ → State} {L g : ℝ → ℝ} (h : Path m z I f L g)
include h

private lemma valid (ht : t ∈ I) : m.Valid (f t) := by
  refine propagate (P := fun x => m.Valid (f x)) h.ord.isPreconnected h.zero_mem
    (h.initial.symm ▸ h.valid0) ?_ ?_ ht
  · intro x hx hv
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have hcf := (h.deriv hx).continuousAt
    have hd : ∀ᶠ y in 𝓝 x,
        HasDerivAt (fun s => defect m (f s) * Real.exp (2 * L s)) 0 y := by
      have ha : AnalyticAt ℝ m.u (f x) := fix_left (hv.pos.analyticAt_u hv.theta_mem)
      have he : ∀ᶠ z in 𝓝 (f x), AnalyticAt ℝ m.u z := (isOpen_analyticAt ℝ m.u).mem_nhds ha
      filter_upwards [h.isOpen.mem_nhds hx, hcf.eventually he] with y hy ha'
      have hd := deriv_defect hv.pos (h.deriv hy) ha'.differentiableAt
      refine (hd.mul ((h.derivL hy).const_mul 2).exp).congr_deriv ?_
      ring
    filter_upwards [eventually_const hd, hcf.eventually hv.eventually_defect] with y he hy
    have h0 : defect m (f x) = 0 := sub_eq_zero.mpr hv.sq
    exact hy (by est [he, h0, Real.exp_pos (2 * L y)])
  · exact fun x hx hn => (h.deriv hx).continuousAt.continuousWithinAt.eventually
      (m.isClosed_valid.isOpen_compl.mem_nhds hn)

end Path

public lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.State.slow_le (z : State) :
    z.slow ≤ 1 := by
  unfold State.slow
  est

public lemma rate_le (m : Wedge) (z : State) : m.rate z ≤ 1 := by
  have hs := z.slow_le
  unfold rate
  est [m.reg_le_one z.theta, z.slow_pos, hs]

public lemma Valid.rate_mul_v_mul_q_le (hz : m.Valid z) :
    |m.rate z * z.v * z.q| ≤ 1 := by
  have h := hz.rate_nonneg
  unfold rate State.slow at *
  est [m.reg_le_one z.theta, h, sq_nonneg (z.v - z.q), sq_nonneg (z.v + z.q)]

public lemma Valid.rate_mul_v_div_le (hz : m.Valid z) :
    |m.rate z * z.v / 2| ≤ 1 := by
  have h := hz.rate_nonneg
  unfold rate State.slow at *
  est [m.reg_le_one z.theta, h, sq_nonneg (z.v - 1), sq_nonneg (z.v + 1)]

private lemma bounded {J : Set ℝ} {B : ℝ} (hJ : J.OrdConnected) (hb : ∀ x ∈ J, |x| ≤ B)
    (h0 : (0 : ℝ) ∈ J) {g g' : ℝ → ℝ} {c : ℝ}
    (hg : ∀ x ∈ J, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ J, |g' x| ≤ c) :
    ∃ A, ∀ x ∈ J, |g x| ≤ A := by
  refine ⟨|g 0| + c * B, fun x hx => ?_⟩
  have hs := hJ.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hg y hy).hasDerivWithinAt) hg' h0 hx
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hs
  est [hs, hb x hx, (abs_nonneg _).trans (hg' x hx)]

private lemma Pos.bound_field_v (hm : m.Pos) (Q : ℝ) :
    ∃ c, ∀ y, m.Valid y → |y.q| ≤ Q → |(m.field y).v| ≤ c := by
  obtain ⟨A, hA⟩ := hm.exists_bound_u Q
  refine ⟨(A + Q / m.star) / 2, fun y hy hq => ?_⟩
  have hu := hA y hy ((le_abs_self _).trans hq)
  rw [field_v]
  est [y.slow_le, y.slow_pos, hu, hy.u_nonneg, m.rate_le y, hy.rate_nonneg, hq, hm.star_pos]

private lemma Path.compact {I : Set ℝ} {f : ℝ → State} {L g : ℝ → ℝ}
    (h : Path m z I f L g) (t : ℝ) :
    ∃ K, IsCompact K ∧ K ⊆ system.dom ∧
      ∀ x ∈ uIoo 0 t, x ∈ I → ((m, f x), L x, g x) ∈ K := by
  let J := I ∩ uIcc 0 t
  have hJ : J.OrdConnected := h.ord.inter ordConnected_uIcc
  have hb : ∀ x ∈ J, |x| ≤ |t| := by
    rintro x ⟨-, hx⟩
    change min 0 t ≤ x ∧ x ≤ max 0 t at hx
    est [hx]
  have h0 : (0 : ℝ) ∈ J := ⟨h.zero_mem, left_mem_uIcc⟩
  obtain ⟨Q, hq⟩ : ∃ Q, ∀ x ∈ J, |(f x).q| ≤ Q :=
    bounded hJ hb h0 (fun _ hx => deriv_fst (h.deriv hx.1))
      (fun _ hx => (h.valid hx.1).rate_mul_v_mul_q_le)
  obtain ⟨c, hc⟩ := h.valid0.pos.bound_field_v Q
  obtain ⟨V, hv⟩ : ∃ V, ∀ x ∈ J, |(f x).v| ≤ V :=
    bounded hJ hb h0 (fun _ hx => deriv_fst (deriv_snd (deriv_snd (h.deriv hx.1))))
      (fun x hx => hc _ (h.valid hx.1) (hq x hx))
  obtain ⟨A, hL⟩ := bounded hJ hb h0 (fun _ hx => h.derivL hx.1)
    (fun _ hx => (h.valid hx.1).rate_mul_v_div_le)
  have hd (x : ℝ) (hx : x ∈ J) :
      |m.rate (f x) * Real.exp (L x) ^ 3 / m.bStar| ≤ Real.exp A ^ 3 / m.bStar := by
    have he := Real.exp_le_exp.mpr ((le_abs_self _).trans (hL x hx))
    est [he, Real.exp_pos (L x), m.rate_le (f x),
      (h.valid hx.1).rate_nonneg, h.valid0.pos.bStar_pos]
  obtain ⟨B, hg⟩ := bounded hJ hb h0 (fun _ hx => h.derivT hx.1) hd
  refine ⟨_, ((isCompact_singleton (x := m)).prod (h.valid0.pos.compact_valid Q V)).prod
    ((isCompact_Icc (a := -A) (b := A)).prod (isCompact_Icc (a := -B) (b := B))), ?_, ?_⟩
  · rintro ⟨⟨m', y⟩, a⟩ hy
    obtain rfl : m' = m := hy.1.1
    exact valid_dom hy.1.2.1 a
  · intro x hx hx'
    have hx : x ∈ J := ⟨hx', Ioo_subset_Icc_self hx⟩
    exact ⟨⟨rfl, h.valid hx', hq _ hx, hv _ hx⟩, abs_le.mp (hL _ hx), abs_le.mp (hg _ hx)⟩

private noncomputable def orbit (m : Wedge) (z : State) (s : ℝ) : Space :=
  system.flow s ((m, z), 0, 0)

private abbrev interval (m : Wedge) (z : State) : Set ℝ :=
  system.times ((m, z), 0, 0)

private lemma initial : orbit m z 0 = ((m, z), 0, 0) := system.flow_zero _

private lemma dorbit (ht : t ∈ interval m z) :
    HasDerivAt (orbit m z) (rhs (orbit m z t)) t := by
  rw [← system_vec]
  exact system.hasDerivAt_flow ht

private lemma Valid.zero_mem (hz : m.Valid z) : 0 ∈ interval m z :=
  system.zero_mem_times.mpr (valid_dom hz _)

private lemma Valid.mass (hz : m.Valid z) (ht : t ∈ interval m z) :
    (orbit m z t).1.1 = m :=
  (const_on (f := fun s => (orbit m z s).1.1) (system.ordConnected_times _)
    (fun _ hx =>
      have hp := deriv_fst (dorbit hx)
      deriv_fst hp) ht hz.zero_mem).trans
    (congrArg (fun p : Space => p.1.1) initial)

private noncomputable def ℓ (m : Wedge) (z : State) (s : ℝ) := (orbit m z s).2.1

private lemma flow_eq : m.flow z = fun s => (orbit m z s).1.2 := funext (flow_def _ _)
private lemma T_eq : m.T z = fun s => (orbit m z s).2.2 := funext (T_def _ _)
private lemma R_eq : m.R z = fun s => Real.exp (ℓ m z s) := funext (R_def _ _)

private lemma Valid.orbit_eq (hz : m.Valid z) (ht : t ∈ interval m z) :
    orbit m z t = ((m, m.flow z t), ℓ m z t, m.T z t) := by
  rw [flow_eq, T_eq]
  exact Prod.ext (Prod.ext (hz.mass ht) rfl) rfl

private lemma Valid.path (hz : m.Valid z) :
    Path m z (interval m z) (m.flow z) (ℓ m z) (m.T z) := by
  have h' {t} (ht : t ∈ interval m z) :=
    show HasDerivAt (orbit m z) (rhs ((m, m.flow z t), ℓ m z t, m.T z t)) t from
      (dorbit ht).congr_deriv (congrArg rhs (hz.orbit_eq ht))
  refine ⟨hz, system.isOpen_times _, system.ordConnected_times _, hz.zero_mem,
    flow_zero _ _, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · nth_rw 1 [flow_eq]
    have hp := deriv_fst (h' ht)
    exact deriv_snd hp
  · have hp := deriv_snd (h' ht)
    exact deriv_fst hp
  · rw [T_eq]
    have hp := deriv_snd (h' ht)
    exact deriv_snd hp

private lemma Valid.all_times (hz : m.Valid z) (t : ℝ) : t ∈ interval m z := by
  obtain ⟨K, hk, hd, h⟩ := hz.path.compact t
  apply system.mem_times_of_compact (valid_dom hz _) hk hd
  intro x hx hx'
  change orbit m z x ∈ K
  rw [hz.orbit_eq hx']
  exact h x hx hx'

public section

lemma Valid.flow (hz : m.Valid z) (t : ℝ) : m.Valid (m.flow z t) :=
  hz.path.valid (hz.all_times t)

/-! ## Regularity -/

private lemma Valid.analytic_orbit (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × State × ℝ => orbit p.1 p.2.1 p.2.2) (m, z, t) := by
  have h : AnalyticOnNhd ℝ system.vec system.dom := by
    rw [system_vec, system_dom]
    exact fun _ h => h
  exact (system.analyticAt_flow h (hz.all_times t)).comp_of_eq
    ((lift_right m analyticAt_snd).prod
      ((analyticAt_fst.prod (lift_right m analyticAt_fst)).prod analyticAt_const)) rfl

lemma Valid.analyticAt_flow (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × State × ℝ => p.1.flow p.2.1 p.2.2) (m, z, t) := by
  simp only [flow_eq]
  exact analyticAt_snd.comp (analyticAt_fst.comp (hz.analytic_orbit t))

lemma Valid.analyticAt_R (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × State × ℝ => p.1.R p.2.1 p.2.2) (m, z, t) := by
  simp only [R_eq]
  exact (analyticAt_fst.comp (analyticAt_snd.comp (hz.analytic_orbit t))).rexp

lemma Valid.analyticAt_T (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (fun p : Wedge × State × ℝ => p.1.T p.2.1 p.2.2) (m, z, t) := by
  simp only [T_eq]
  exact analyticAt_snd.comp (analyticAt_snd.comp (hz.analytic_orbit t))

lemma Valid.analyticAt_time_flow (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (m.flow z) t :=
  fix_left (fix_left (hz.analyticAt_flow t))

lemma Valid.analyticAt_time_R (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (m.R z) t :=
  fix_left (fix_left (hz.analyticAt_R t))

lemma Valid.analyticAt_time_T (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (m.T z) t :=
  fix_left (fix_left (hz.analyticAt_T t))

lemma Valid.continuous_flow (hz : m.Valid z) : Continuous (m.flow z) :=
  continuous_iff_continuousAt.mpr fun t => (hz.analyticAt_time_flow t).continuousAt
lemma Valid.continuous_R (hz : m.Valid z) : Continuous (m.R z) :=
  continuous_iff_continuousAt.mpr fun t => (hz.analyticAt_time_R t).continuousAt
lemma Valid.continuous_T (hz : m.Valid z) : Continuous (m.T z) :=
  continuous_iff_continuousAt.mpr fun t => (hz.analyticAt_time_T t).continuousAt

section
variable {ι : Type*} {l : Filter ι} {M : ι → Wedge} {Z : ι → State} {s : ι → ℝ}

lemma Valid.tendsto_flow (hz : m.Valid z) (hM : Tendsto M l (𝓝 m))
    (hZ : Tendsto Z l (𝓝 z)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (M i).flow (Z i) (s i)) l (𝓝 (m.flow z t)) :=
  (hz.analyticAt_flow t).continuousAt.tendsto.comp (hM.prodMk_nhds (hZ.prodMk_nhds hs))

lemma Valid.tendsto_R (hz : m.Valid z) (hM : Tendsto M l (𝓝 m))
    (hZ : Tendsto Z l (𝓝 z)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (M i).R (Z i) (s i)) l (𝓝 (m.R z t)) :=
  (hz.analyticAt_R t).continuousAt.tendsto.comp (hM.prodMk_nhds (hZ.prodMk_nhds hs))

lemma Valid.tendsto_T (hz : m.Valid z) (hM : Tendsto M l (𝓝 m))
    (hZ : Tendsto Z l (𝓝 z)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (M i).T (Z i) (s i)) l (𝓝 (m.T z t)) :=
  (hz.analyticAt_T t).continuousAt.tendsto.comp (hM.prodMk_nhds (hZ.prodMk_nhds hs))

end

/-! ## Equations -/

lemma Valid.hasDerivAt_flow (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (m.flow z) (m.field (m.flow z t)) t :=
  hz.path.deriv (hz.all_times t)

lemma Valid.hasDerivAt_R (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (m.R z)
      (m.rate (m.flow z t) * (m.flow z t).v * m.R z t / 2) t := by
  rw [R_eq]
  refine (hz.path.derivL (hz.all_times t)).exp.congr_deriv ?_
  ring

lemma Valid.hasDerivAt_T (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (m.T z) (m.rate (m.flow z t) * m.R z t ^ 3 / m.bStar) t := by
  rw [R_eq]
  exact hz.path.derivT (hz.all_times t)

lemma Valid.hasDerivAt_q (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (fun s => (m.flow z s).q)
      (m.rate (m.flow z t) * (m.flow z t).v * (m.flow z t).q) t :=
  deriv_fst (hz.hasDerivAt_flow t)

lemma Valid.hasDerivAt_theta (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (fun s => (m.flow z s).theta)
      ((m.flow z t).slow * (m.flow z t).n) t :=
  have hp := deriv_snd (hz.hasDerivAt_flow t)
  deriv_fst hp

lemma Valid.hasDerivAt_v (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (fun s => (m.flow z s).v)
      ((m.field (m.flow z t)).v) t :=
  deriv_fst (deriv_snd (deriv_snd (hz.hasDerivAt_flow t)))

lemma Valid.hasDerivAt_n (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (fun s => (m.flow z s).n)
      ((m.field (m.flow z t)).n) t :=
  deriv_snd (deriv_snd (deriv_snd (hz.hasDerivAt_flow t)))

lemma Valid.hasDerivAt_theta_of_interior (hz : m.Valid z) (hi : m.Interior (m.flow z t)) :
    HasDerivAt (fun s => (m.flow z s).theta)
      (m.rate (m.flow z t) * m.w (m.flow z t)) t := by
  rw [← (hz.flow t).field_theta hi]
  exact hz.hasDerivAt_theta t

lemma Valid.hasDerivAt_v_of_interior (hz : m.Valid z) (hi : m.Interior (m.flow z t)) :
    HasDerivAt (fun s => (m.flow z s).v)
      (m.rate (m.flow z t) * ((m.w (m.flow z t))^2 + (m.flow z t).q / m.star) / 2) t := by
  rw [← (hz.flow t).field_v hi]
  exact hz.hasDerivAt_v t

lemma Valid.hasDerivAt_w (hz : m.Valid z) (hi : m.Interior (m.flow z t)) :
    HasDerivAt (fun s => m.w (m.flow z s))
      (m.rate (m.flow z t) *
        (m.V' (m.flow z t).theta / m.star - (m.flow z t).v * m.w (m.flow z t)) / 2) t := by
  have hm := hz.pos
  have dr : DifferentiableAt ℝ m.reg (m.flow z t).theta :=
    (fix_left (hm.analyticAt_reg _)).differentiableAt
  have h := dr.hasDerivAt.comp t (hz.hasDerivAt_theta_of_interior hi)
  have hne := hm.reg_pos hi
  refine ((hz.hasDerivAt_n t).div h hne.ne').congr_deriv ?_
  simp only [Function.comp_apply]
  rw [(hz.flow t).field_n hi, ← hi.reg_mul_w hm]
  est [hne]

/-! ## Evolution -/

private lemma weak_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I)
    (X : VF E) {f g : ℝ → E} (hf : X.SolvesOn f I)
    (hg : ∀ s ∈ I, HasDerivWithinAt g (X.vec (g s)) I s)
    (he : f a = g a) : EqOn f g I := by
  intro b hb
  refine propagate (P := fun x => f x = g x) hI.isPreconnected ha he ?_ ?_ hb
  · intro x hx h
    have hx' : g x ∈ X.dom := h ▸ hf.mem hx
    obtain ⟨c, d, hcd, hm⟩ := mem_nhds_iff_exists_Ioo_subset.mp <|
      eventually_nhdsWithin_iff.mp <|
      (hg x hx).continuousWithinAt.eventually (X.isOpen.mem_nhds hx')
    have hg' : X.SolvesOn g (I ∩ Ioo c d) :=
      ⟨fun _ hy => hm hy.2 hy.1, fun y hy => (hg y hy.1).mono inter_subset_left⟩
    have eq := (hf.mono inter_subset_left).unique hg' (hI.inter ordConnected_Ioo) ⟨hx, hcd⟩ h
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [isOpen_Ioo.mem_nhds hcd] with y hy hy'
    exact eq ⟨hy', hy⟩
  · intro x hx h
    have hc := (hf.continuousOn x hx).sub (hg x hx).continuousWithinAt
    exact (hc.tendsto.eventually_ne (sub_ne_zero.mpr h)).mono fun _ => sub_ne_zero.mp

/-- Uniqueness for the regularized state equations. -/
lemma Valid.flow_unique (hz : m.Valid z) {I : Set ℝ} (hI : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → State} (hf : f 0 = z)
    (hd : ∀ s ∈ I, HasDerivWithinAt f (m.field (f s)) I s) :
    EqOn (m.flow z) f I := by
  let X : VF State := {
    dom := {y | AnalyticAt ℝ m.field y}
    vec := m.field
    isOpen := isOpen_analyticAt ℝ m.field
    contDiff := fun _ hy => (AnalyticAt.contDiffAt hy).contDiffWithinAt }
  refine weak_unique hI h0 X ⟨?_, ?_⟩ hd ((flow_zero _ _).trans hf.symm)
  · exact fun t _ => fix_left (hz.pos.analyticAt_field (hz.flow t).theta_mem)
  · exact fun t _ => (hz.hasDerivAt_flow t).hasDerivWithinAt

private lemma Valid.unique (hz : m.Valid z) (f : ℝ → State) (hf : f 0 = z)
    (hd : ∀ s, HasDerivAt f (m.field (f s)) s) (t : ℝ) : m.flow z t = f t :=
  hz.flow_unique ordConnected_univ trivial hf
    (fun s _ => (hd s).hasDerivWithinAt) (mem_univ t)

private lemma ℓ_zero : ℓ m z 0 = 0 :=
  congrArg (fun p : Space => p.2.1) initial

private lemma Valid.dℓ (hz : m.Valid z) (t : ℝ) :
    HasDerivAt (ℓ m z) (m.rate (m.flow z t) * (m.flow z t).v / 2) t :=
  hz.path.derivL (hz.all_times t)

private lemma same (f g : ℝ → ℝ) (h : f 0 = g 0)
    (hd : ∀ x, HasDerivAt (fun s => f s - g s) 0 x)
    (t : ℝ) : f t = g t :=
  sub_eq_zero.mp ((const_on ordConnected_univ (fun x _ => hd x)
    (mem_univ t) (mem_univ 0)).trans (sub_eq_zero.mpr h))

lemma Valid.flow_add (hz : m.Valid z) (s t : ℝ) :
    m.flow z (s + t) = m.flow (m.flow z s) t :=
  ((hz.flow s).unique (fun x => m.flow z (s + x)) (by rw [add_zero])
    (fun x => (hz.hasDerivAt_flow _).comp_const_add s x) t).symm

lemma Valid.R_add (hz : m.Valid z) (s t : ℝ) :
    m.R z (s + t) = m.R z s * m.R (m.flow z s) t := by
  rw [R_eq, R_eq, ← Real.exp_add]
  apply congrArg
  refine same (fun x => ℓ m z (s + x)) (fun x => ℓ m z s + ℓ m (m.flow z s) x) ?_ ?_ t
  · rw [ℓ_zero, add_zero, add_zero]
  intro x
  have h := ((hz.flow s).dℓ x).const_add (ℓ m z s)
  refine (((hz.dℓ _).comp_const_add s x).sub h).congr_deriv ?_
  rw [hz.flow_add, sub_self]

lemma Valid.T_add (hz : m.Valid z) (s t : ℝ) :
    m.T z (s + t) = m.T z s + m.R z s ^ 3 * m.T (m.flow z s) t := by
  refine same (fun x => m.T z (s + x))
    (fun x => m.T z s + m.R z s ^ 3 * m.T (m.flow z s) x) ?_ ?_ t
  · rw [T_zero, mul_zero, add_zero, add_zero]
  intro x
  have h := (((hz.flow s).hasDerivAt_T x).const_mul (m.R z s ^ 3)).const_add (m.T z s)
  refine (((hz.hasDerivAt_T _).comp_const_add s x).sub h).congr_deriv ?_
  rw [hz.flow_add, hz.R_add]
  ring

lemma Valid.flow_neg (hz : m.Valid z) (t : ℝ) : m.flow (m.flow z t) (-t) = z := by
  rw [← hz.flow_add, add_neg_cancel, flow_zero]

private lemma deriv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {p : E} (h : HasDerivAt f p (-t)) :
    HasDerivAt (fun s => f (-s)) (-p) t :=
  (h.scomp_of_eq t (hasDerivAt_id t).neg rfl).congr_deriv (neg_one_smul ℝ p)

private lemma deriv_rev {f : ℝ → State} {p : State} (h : HasDerivAt f p t) :
    HasDerivAt (fun s => (f s).rev) p.rev t :=
  have hp := deriv_snd h
  (deriv_fst h).prodMk ((deriv_fst hp).prodMk (deriv_snd hp).neg)

lemma Valid.flow_rev (hz : m.Valid z) (t : ℝ) :
    m.flow z.rev t = (m.flow z (-t)).rev := by
  refine hz.rev.unique (fun x => (m.flow z (-x)).rev) (by rw [neg_zero, flow_zero]) ?_ t
  intro x
  rw [field_rev]
  exact deriv_neg (deriv_rev (hz.hasDerivAt_flow _))

lemma Valid.R_rev (hz : m.Valid z) (t : ℝ) : m.R z.rev t = m.R z (-t) := by
  rw [R_eq, R_eq]
  apply congrArg
  refine same _ (fun x => ℓ m z (-x)) ?_ ?_ t
  · simp only [neg_zero, ℓ_zero]
  intro x
  refine ((hz.rev.dℓ x).sub (deriv_neg (hz.dℓ _))).congr_deriv ?_
  rw [hz.flow_rev, rate_rev, State.v_rev, mul_neg, neg_div, sub_self]

lemma Valid.T_rev (hz : m.Valid z) (t : ℝ) : m.T z.rev t = -m.T z (-t) := by
  refine same _ (fun x => -m.T z (-x)) ?_ ?_ t
  · simp only [T_zero, neg_zero]
  intro x
  refine ((hz.rev.hasDerivAt_T x).sub (deriv_neg (hz.hasDerivAt_T _)).neg).congr_deriv ?_
  rw [hz.flow_rev, hz.R_rev, rate_rev, neg_neg, sub_self]

lemma Valid.q_flow (hz : m.Valid z) (t : ℝ) :
    (m.flow z t).q = z.q * m.R z t ^ 2 := by
  have h (x : ℝ) : HasDerivAt (fun s => (m.flow z s).q / m.R z s ^ 2) 0 x := by
    refine ((hz.hasDerivAt_q x).div ((hz.hasDerivAt_R x).pow 2)
      (pow_ne_zero 2 (m.R_pos z x).ne')).congr_deriv ?_
    apply div_eq_zero_iff.mpr
    left
    norm_num
    ring
  apply (div_eq_iff (pow_ne_zero _ (m.R_pos z t).ne')).mp
  have he := const_on ordConnected_univ (fun x _ => h x) (mem_univ t) (mem_univ 0)
  rwa [flow_zero, R_zero, one_pow, div_one] at he

lemma Valid.q_flow_zero (hz : m.Valid z) (hq : z.q = 0) (t : ℝ) :
    (m.flow z t).q = 0 := by rw [hz.q_flow, hq, zero_mul]

lemma Pos.flow_euler (hm : m.Pos) {v : ℝ} (hv : v^2 = 1) (t : ℝ) :
    m.flow (m.euler v) t = m.euler v := by
  refine (hm.valid_euler hv).unique (fun _ => m.euler v) rfl ?_ t
  intro s
  rw [hm.field_euler hv]
  exact hasDerivAt_const _ _

/-! ## Transverse contacts -/

lemma Valid.field_n_ne (hz : m.Valid z) {D : Wall} (hd : m.Contact D z) :
    (m.field z).n ≠ 0 :=
  right_ne_zero_of_mul (hz.sgn_field_n hd).ne'

lemma Valid.eventually_interior (hz : m.Valid z) (t : ℝ) :
    ∀ᶠ s in 𝓝[≠] t, m.Interior (m.flow z s) := by
  rcases (hz.flow t).interior_or_contact with hi | ⟨D, hd⟩
  · exact (hz.continuous_flow.continuousAt.continuousWithinAt).eventually
      (m.isOpen_interior.mem_nhds hi)
  · exact ((hz.hasDerivAt_n t).eventually_ne ((hz.flow t).field_n_ne hd)).mono
      fun s => (hz.flow s).interior_of_ne

namespace Auxiliary
variable {f : ℝ → ℝ} {u : ℝ}

lemma left_lt (hf : HasDerivAt f u t) (hu : 0 < u) :
    ∀ᶠ s in 𝓝[<] t, f s < f t := by
  have h := hf.tendsto_slope.eventually (lt_mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono (nhdsLT_le_nhdsNE _)] with s hs h
  rw [slope_def_field] at h
  change s < t at hs
  est [hs, h]

lemma right_gt (hf : HasDerivAt f u t) (hu : 0 < u) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have h := hf.tendsto_slope.eventually (lt_mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono (nhdsGT_le_nhdsNE _)] with s hs h
  rw [slope_def_field] at h
  change t < s at hs
  est [hs, h]

lemma mono_deriv {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ x ∈ I, ∃ v, HasDerivAt f v x ∧ 0 ≤ v) :
    MonotoneOn f I := by
  apply monotoneOn_of_deriv_nonneg hI.convex
  · exact fun x hx => (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun x hx =>
      (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_, hd, hv⟩ := h x (interior_subset hx)
    exact hd.deriv.symm ▸ hv

end Auxiliary

lemma Valid.exists_interior (hz : m.Valid z) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, m.Interior (m.flow z x) :=
  ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and
    ((hz.eventually_interior a).filter_mono (nhdsGT_le_nhdsNE _))).exists

/-- Strict monotonicity along an orbit when a derivative test gives
strict increase off contact and weak increase at contact. -/
lemma Valid.strict_deriv (hz : m.Valid z) {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (h : ∀ x ∈ I, ∃ v, HasDerivAt f v x ∧ 0 ≤ v ∧
      (m.Interior (m.flow z x) → 0 < v)) : StrictMonoOn f I := by
  have hm : MonotoneOn f I := mono_deriv hI fun x hx => by
    obtain ⟨_, hd, hv, -⟩ := h x hx
    exact ⟨_, hd, hv⟩
  intro a ha b hb hab
  obtain ⟨x, hx, hi⟩ := hz.exists_interior hab
  have hx' := hI.out ha hb (Ioo_subset_Icc_self hx)
  obtain ⟨_, hd, -, hv⟩ := h x hx'
  obtain ⟨y, hl, hy⟩ := ((right_gt hd (hv hi)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2))).exists
  have hy' := hI.out hx' hb (Ioo_subset_Icc_self hy)
  exact lt_of_le_of_lt (hm ha hx' hx.1.le) (hl.trans_le (hm hy' hb hy.2.le))

lemma Valid.strictMono_T (hz : m.Valid z) : StrictMono (m.T z) := by
  apply strictMonoOn_univ.mp
  refine hz.strict_deriv ordConnected_univ fun x _ => ⟨_, hz.hasDerivAt_T x, ?_, ?_⟩
  · est [(hz.flow x).rate_nonneg, m.R_pos z x, hz.pos.bStar_pos]
  · intro hi
    est [(hz.flow x).rate_pos hi, m.R_pos z x, hz.pos.bStar_pos]

variable {D : Wall}

lemma Valid.sgn_n_left (hz : m.Valid z) (hd : m.Contact D (m.flow z t)) :
    ∀ᶠ s in 𝓝[<] t, D.sgn * (m.flow z s).n < 0 := by
  have h := left_lt ((hz.hasDerivAt_n t).const_mul D.sgn) ((hz.flow t).sgn_field_n hd)
  simpa only [(hz.flow t).n_eq_zero hd, mul_zero] using h

lemma Valid.sgn_n_right (hz : m.Valid z) (hd : m.Contact D (m.flow z t)) :
    ∀ᶠ s in 𝓝[>] t, 0 < D.sgn * (m.flow z s).n := by
  have h := right_gt ((hz.hasDerivAt_n t).const_mul D.sgn) ((hz.flow t).sgn_field_n hd)
  simpa only [(hz.flow t).n_eq_zero hd, mul_zero] using h

namespace Auxiliary

lemma box {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {x : E} {y : F}
    {P : E × F → Prop} (h : ∀ᶠ p in 𝓝 (x, y), P p) :
    ∃ I ∈ 𝓝 y, ∀ᶠ a in 𝓝 x, ∀ b ∈ I, P (a, b) := by
  obtain ⟨U, hu, I, hi, h⟩ := mem_nhds_prod_iff.mp h
  refine ⟨I, hi, ?_⟩
  filter_upwards [hu] with a ha b hb
  exact h ⟨ha, hb⟩

/-- Analytic persistence of a simple zero. -/
lemma implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : E} {f : E × ℝ → ℝ} (ha : AnalyticAt ℝ f (x, t)) (h0 : f (x, t) = 0)
    {u : ℝ} (hd : HasDerivAt (fun s => f (x, s)) u t) (hu : u ≠ 0) :
    ∃ τ : E → ℝ, τ x = t ∧ AnalyticAt ℝ τ x ∧
      ∀ᶠ p in 𝓝 (x, t), f p = 0 ↔ p.2 = τ p.1 := by
  have hi : (fderiv ℝ (fun s => f (x, s)) t).IsInvertible := by
    rw [hd.hasFDerivAt.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 u hu),
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨τ, he, ha, -, ht⟩ := exists_implicit (n := ⊤) ha.contDiffAt top_ne_bot h0 hi
  exact ⟨τ, he, ha.analyticAt, ht.mono fun p h => h.trans eq_comm⟩

end Auxiliary

lemma Valid.analyticAt_pair (hz : m.Valid z) (t : ℝ) :
    AnalyticAt ℝ (fun p : (Wedge × State) × ℝ => (p.1.1, p.1.1.flow p.1.2 p.2))
      ((m, z), t) :=
  (lift_left t analyticAt_fst).prod ((hz.analyticAt_flow t).comp_of_eq
    ((lift_left t analyticAt_fst).prod ((lift_left t analyticAt_snd).prod analyticAt_snd)) rfl)

/-- The nearby contact time is unique and analytic in initial data. -/
lemma Valid.contact_time (hz : m.Valid z) (hd : m.Contact D (m.flow z t)) :
    ∃ τ : Wedge × State → ℝ, τ (m, z) = t ∧ AnalyticAt ℝ τ (m, z) ∧
    ∃ I ∈ 𝓝 t, ∀ᶠ p : Wedge × State in 𝓝 (m, z), p.1.Valid p.2 →
      τ p ∈ I ∧ p.1.Contact D (p.1.flow p.2 (τ p)) ∧
      ∀ s ∈ I, s ≠ τ p → p.1.Interior (p.1.flow p.2 s) := by
  let f := fun p : (Wedge × State) × ℝ => (p.1.1.flow p.1.2 p.2).n
  have ha := hz.analyticAt_pair t
  have hf : AnalyticAt ℝ f ((m, z), t) :=
    (lift_right m (m.flow z t).analyticAt_n).comp_of_eq ha rfl
  have hv := hz.flow t
  obtain ⟨τ, he, ht, h⟩ :=
    implicit hf (hv.n_eq_zero hd) (hz.hasDerivAt_n t) (hv.field_n_ne hd)
  obtain ⟨I, hi, hb⟩ := box (h.and (ha.continuousAt.eventually (hv.eventually_contact hd)))
  refine ⟨τ, he, ht, I, hi, ?_⟩
  have hc : Tendsto τ _ (𝓝 t) := he ▸ ht.continuousAt.tendsto
  filter_upwards [hb, hc.eventually (eventually_mem_set.mpr hi)] with p hp hτ hv
  obtain ⟨hn, hd⟩ := hp _ hτ
  exact ⟨hτ, (hd (hv.flow _)).mpr (hn.mpr rfl),
    fun s hs hne => (hv.flow _).interior_of_ne (mt (hp s hs).1.mp hne)⟩

lemma Valid.persist_contact (hz : m.Valid z) (hd : m.Contact D (m.flow z t))
    {I : Set ℝ} (hI : I ∈ 𝓝 t) :
    ∀ᶠ z' in 𝓝 z, m.Valid z' → ∃ s ∈ I, m.Contact D (m.flow z' s) := by
  obtain ⟨τ, he, ha, _, -, h⟩ := hz.contact_time hd
  have ht : Tendsto τ _ (𝓝 t) := he ▸ ha.continuousAt.tendsto
  have hh := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((ht.eventually (eventually_mem_set.mpr hI)).and h)
  exact hh.mono fun _ hp hv => ⟨_, hp.1, (hp.2 hv).2.1⟩

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
