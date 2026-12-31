module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereAdiaFrozen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereAdiaSolverSystem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Constraint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Adiabatic construction on one patch

See `Gas` for the transport engines. Here we use them and the radial solver.
The construction `Patch.Ready.build` takes data on the anchor, slowly tracking
the model along the path, and constrained along this curve. It gives a
solution throughout the open patch, tracking the model (and with exactly
the final values late). The hypothesis `Ready` on the patch holds for
all sufficiently small **standard** width parameters.

The main approximation estimate is that one radial update of a close
trial gives a close trial (including closeness even in radial derivative
of the state). The low moment need not be close pointwise in the root
halo; here we use instead that there is no radial concentration there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open Ultra.Extensions
open scoped FilterAll RealArith
open Ultra

@[expose] public section

/-! ## Sampling the fields on a curve -/

@[ext]
structure Sample where
  q : ℝ
  k : ℝ
  R : ℝ
  l : ℝ
  P : ℝ
  gas : ℝ → ℝ

def read (p : Pulse) (t : ℝ × ℝ) : Sample :=
  ⟨p.q t, p.k t, p.R t, p.l t, p.P t, fun u => p.gas (t,u)⟩

def frozen (r : Radial) (y : ℝ) : Sample :=
  read r.pulse (0,y)

lemma same_iff {p p' : Pulse} {t t' : ℝ × ℝ} :
    p.Same p' t t' ↔ read p t = read p' t' :=
  ⟨fun h => Sample.ext h.q_eq h.k_eq h.R_eq h.l_eq h.P_eq (funext h.gas_eq),
    fun h => ⟨congrArg Sample.q h, congrArg Sample.k h, congrArg Sample.R h, congrArg Sample.l h,
      congrArg Sample.P h, congrFun (congrArg Sample.gas h)⟩⟩

structure Varies (n : ℕ) (a : ℝ → Sample) : Prop where
  q : ContDiff ℝ n (fun s => (a s).q)
  k : ContDiff ℝ n (fun s => (a s).k)
  R : ContDiff ℝ n (fun s => (a s).R)
  l : ContDiff ℝ n (fun s => (a s).l)
  P : ContDiff ℝ n (fun s => (a s).P)
  gas : ContDiff ℝ n (fun t : ℝ × ℝ => (a t.1).gas t.2)

structure Follows (r : Radial) (y : ℝ) (a : Hy Sample) : Prop where
  q : Near (𝓝 (r.q y)) a.q
  k : Near (𝓝 (r.k y)) a.k
  R : Near (𝓝 (r.R y)) a.R
  l : Near (𝓝 (r.l y)) a.l
  P : Near (𝓝 (r.P y)) a.P
  tracks : Tracks r y a.gas

lemma Follows.congr {r : Radial} {y : ℝ} {a b : Hy Sample}
    (h : Follows r y a) (e : Ev (a = b)) : Follows r y b :=
  ⟨h.q.congr (filter_all _ => by rw [¡e]),
    h.k.congr (filter_all _ => by rw [¡e]),
    h.R.congr (filter_all _ => by rw [¡e]),
    h.l.congr (filter_all _ => by rw [¡e]),
    h.P.congr (filter_all _ => by rw [¡e]),
    h.tracks.congr (filter_all _ => by rw [¡e])⟩

lemma Route.Zone.follows {R : Route} {c : Side} {x y : ℝ}
    (h : R.Zone c x y) {X Y : Hy ℝ} (hX : Near (𝓝 x) X) (hY : Near (𝓝 y) Y) :
    Follows (R.profile c x) y (Adia.frozen (R.profile c X) Y) :=
  let n := hX.prodMk hY
  let q := n.map_nhds h.low.q
  let l := n.map_nhds h.low.l
  ⟨q, n.map_nhds h.low.k, n.map_nhds h.low.R, l, (Near.const 1).sub (q.mul l), h.tracks hX hY⟩

namespace Sample

variable (a : Sample)

def moment (i : ℕ) := Pulse.moment i a.gas

def D := a.R^2 * a.moment 0
def C := a.R^2 * a.moment 1
def U := a.R^2 * a.moment 2
def A := 2*a.l*a.P
def pd := (1 - 2*a.A - a.C)/2

def dR (d : ℝ) := (a.P - 1 + d*a.l)*a.R

def dl (d : ℝ) := a.k*a.l - a.pd - d*(a.l^2 - a.D)

def dP (d : ℝ) := -a.k*a.P - a.P^2 + a.U/4 - d*a.pd

end Sample

/-- Constraints on curve data. Here d is q minus the speed of the curve. -/
structure Tangential (a : ℝ → Sample) (s d : ℝ) : Prop where
  R : HasDerivAt (fun t => (a t).R) ((a s).dR d) s
  l : HasDerivAt (fun t => (a t).l) ((a s).dl d) s
  P : HasDerivAt (fun t => (a t).P) ((a s).dP d) s

def Constrained (b : ℝ → ℝ) (a : ℝ → Sample) : Prop :=
  ∀ s, Tangential a s ((a s).q - deriv b s)

def take (p : Pulse) (b : ℝ → ℝ) : ℝ → Sample :=
  fun s => read p (s,b s)

lemma varies {p : Pulse} {b : ℝ → ℝ} {n : ℕ} (hb : ContDiff ℝ n b)
    (h : ∀ s, p.Regular n (s,b s)) : Varies n (take p b) :=
  let f := contDiff_id.prodMk hb
  let c {v : Data} (hv : ∀ s, ContDiffAt ℝ n v (s,b s)) : ContDiff ℝ n (fun s => v (s,b s)) :=
    contDiff_iff_contDiffAt.mpr fun s => (hv s).comp s f.contDiffAt
  ⟨c (fun s => (h s).cd_q), c (fun s => (h s).cd_k), c (fun s => (h s).cd_R),
    c (fun s => (h s).cd_l), c (fun s => (h s).cd_P),
    contDiff_iff_contDiffAt.mpr fun t => ((h t.1).cd_gas t.2).comp t
      (((f.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)⟩

lemma tangential_iff {p : Pulse} {b : ℝ → ℝ} {s : ℝ}
    (hb : DifferentiableAt ℝ b s) (h : p.Regular 1 (s,b s)) (ha : p.Along 1 (s,b s)) :
    Tangential (take p b) s ((take p b s).q - deriv b s) ↔ p.Balances 1 (s,b s) := by
  let t := (s,b s)
  let d := p.q t - deriv b s
  have dr {v : Data} (hv : ContDiffAt ℝ (1 : ℕ) v t) {a} (e : Pulse.dy v t = a) :
      HasDerivAt (fun x => v (x,b x)) (p.K v t - d*a) s := by
    refine ((hv.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk hb.hasDerivAt)).congr_deriv ?_
    rw [show (1, deriv b s) = (1, p.q t) - d • ((0,1) : ℝ × ℝ) from by ext <;> simp [d],
      map_sub, map_smul, smul_eq_mul, ← e]
    rfl
  have R := dr h.cd_R ha.dy_R
  have l := dr h.cd_l ha.dy_l
  have P := dr h.cd_P ha.dy_P
  constructor
  · intro k
    exact ⟨by rarith [show _ = (p.P t - 1 + d*p.l t)*p.R t from R.unique k.R],
      sub_left_inj.mp (l.unique k.l), sub_left_inj.mp (P.unique k.P)⟩
  · intro k
    rw [k.K_R] at R
    rw [k.K_l] at l
    rw [k.K_P] at P
    exact ⟨R.congr_deriv (show _ = (p.P t - 1 + d*p.l t)*p.R t by rarith), l, P⟩

lemma constrained {p : Pulse} {b : ℝ → ℝ} (hb : Differentiable ℝ b)
    (h : ∀ s, p.Regular 1 (s,b s)) (hs : ∀ s, p.Solves 1 (s,b s)) :
    Constrained b (take p b) :=
  fun s => (tangential_iff (hb s) (h s) (hs s).toAlong).mpr (hs s).toBalances

def feed (a : ℝ → Sample) : Data := fun t => (a t.1).gas t.2

namespace Patch

variable (P : Patch)

structure Entry (p : Hy (ℝ → ℝ)) (a : Hy (ℝ → Sample)) : Prop where
  slow : Slow P.route.m p
  varies : Ev (Varies P.route.m a)
  follows {s : Hy ℝ} {x} : Near (𝓝 x) (p s) → Follows (P.model x) (P.box.a x) (a s)
  constrained : Ev (Constrained (fun s => P.box.a (p s)) a)
  core : P.region = .core → Ev (∀ s u, (a s).gas u = 0)
  start : Ev (∀ᶠ s in atBot, ∀ u, (a s).gas u = 0)
  late : Ev (∀ᶠ s in atTop, a s = frozen (P.model 1) (P.box.a 1))
  limited : P.region.side = .I → LimitedDiff (feed a)

structure Piece (p : Hy (ℝ → ℝ)) (w : Hy Pulse) : Prop where
  regular : Ev (∀ s, ∀ y ∈ P.box.inside (p s), w.Regular P.route.m (s,y))
  solves : Ev (∀ s, ∀ y ∈ P.box.inside (p s), w.Solves 1 (s,y))
  follows {s y : Hy ℝ} {x y₀} : P.Frame p s y x y₀ → Follows (P.model x) y₀ (read w (s,y))
  core : P.region = .core → Ev (∀ s, ∀ᶠ t in 𝓝 (s,-4), ∀ u, w.gas (t,u) = 0)
  early : Ev (∀ᶠ s in atBot, ∀ y ∈ P.box.seg (p s), ∀ u, w.gas ((s,y),u) ≠ 0 →
    P.region.IsStrip ∧ |y - P.center (p s)| < P.ε/2)
  late : Ev (∀ᶠ s in atTop, ∀ y ∈ P.box.seg (p s), read w (s,y) = frozen (P.model 1) y)
  limited : P.region.Feeds → LimitedDiff (traceGas w.gas (fun s => P.edge (p s)))

/-- We can construct a solution on this patch given appropriate data. -/
structure Ready : Prop where
  safe : P.Safe
  build {p : Hy (ℝ → ℝ)} {a : Hy (ℝ → Sample)} : P.Entry p a →
    ∃ w : Hy Pulse, P.Piece p w ∧ Ev (take w (fun s => P.box.a (p s)) = a)

end Patch
end

/-! ## Moment convergence

Use variable z and the density against dz. The decay condition says that
for moment 1 this density tends to zero as z tends to zero. -/

open Solver

namespace Tracks
open MeasureTheory

private def density (i : ℕ) (g : ℝ → ℝ) (z : ℝ) :=
  (z^2)^i * (g (z^2))^2 * z

private lemma eq {g : ℝ → ℝ} (h : ∀ u, g u ≠ 0 → u ∈ Ioo 0 (10000^2)) (i : ℕ) :
    Pulse.moment i g = ∫ z in (0:ℝ)..10000, density i g z := by
  have d : ∀ z ∈ Ioc (0:ℝ) 10000, HasDerivWithinAt (fun z => z^2) (2*z) (Ioc 0 10000) z :=
    fun z _ => (by simpa using hasDerivAt_pow 2 z : HasDerivAt _ _ _).hasDerivWithinAt
  have m : MonotoneOn (fun z => z^2) (Ioc (0:ℝ) 10000) :=
    fun _ hx _ _ h => pow_le_pow_left₀ hx.1.le h _
  have e := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc d m
    (fun u => u^i * g u^2)
  have im : (fun z : ℝ => z^2) '' Ioc 0 10000 = Ioc 0 (10000^2) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨sq_pos_of_pos hz.1, m hz (right_mem_Ioc.mpr (by norm_num)) hz.2⟩
    · exact fun u hu => ⟨√u, ⟨Real.sqrt_pos.mpr hu.1,
        (Real.sqrt_le_iff).mpr ⟨by norm_num, hu.2⟩⟩, Real.sq_sqrt hu.1.le⟩
  rw [im] at e
  rw [Pulse.moment_eq_interval g i (sq_nonneg _) h, intervalIntegral.integral_of_le (sq_nonneg _),
    e, ← integral_div, intervalIntegral.integral_of_le (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun z _ => by simp only [smul_eq_mul, density]; rarith)

private lemma near_density {r : Radial} {y : ℝ} {g : Hy (ℝ → ℝ)}
    (h : Tracks r y g) {i : ℕ} (hi : i = 1 ∨ r.q y ≠ 0)
    {Z : Hy ℝ} (hp : Ev (0 ≤ Z)) {z : ℝ} (hz : Near (𝓝 z) Z) :
    Near (𝓝 (density i (frozen r y).gas z)) (density i g Z) := by
  have n := (Near.const 0).le hz hp
  rcases hi with rfl|hne
  · rcases n.lt_or_eq with p|rfl
    · exact (((hz.pow 2).pow 1).mul ((h.gas_pos (sq_pos_of_pos p) (hz.pow 2)).pow 2)).mul hz
    rw [density, mul_zero]
    by_cases hZ : Ev (0 < Z)
    · exact (h.decay hZ hz).congr (filter_all _ => by
        have := ¡hZ; rw [density]; field_simp)
    · exact (Near.const 0).congr (filter_all _ => by
        rw [density, (¡hp).eq_or_lt.resolve_right ¡(ev_not.mpr hZ) |>.symm, mul_zero])
  · exact (((hz.pow 2).pow i).mul ((h.gas_off hne (hz.pow 2)).pow 2)).mul hz

/-- Moment convergence on the fiber. Valid for moment 1 anywhere, all
moments off the root. -/
public lemma moment {R : Route} {c : Side} {x y : ℝ} {g : Hy (ℝ → ℝ)}
    (h : Tracks (R.profile c x) y g) (hz : R.Zone c x y)
    (hc : Ev (Continuous g)) {i : ℕ} (hi : i = 1 ∨ (R.profile c x).q y ≠ 0) :
    Near (𝓝 ((frozen (R.profile c x) y).moment i)) (Pulse.moment i g) := by
  let g₀ := (frozen (R.profile c x) y).gas
  have f : Tracks (R.profile c x) y g₀ := hz.tracks (.const _) (.const _)
  have d : ContinuousOn (density i g₀) (Icc 0 10000) := fun z _ =>
    tendsto_iff_near.mpr fun _ n =>
      f.near_density hi (ev_and.mp n.mem_of_within).1 n.of_within
  obtain ⟨r,hr,_,hb⟩ := tiny_radius
    (fun r => ∀ z ∈ Icc 0 10000, |density i g z - density i g₀ z| ≤ r) (fun r hr => by
      refine ev_forall.mpr fun Z => ev_imp.mpr fun hp => ?_
      obtain ⟨z,_,n⟩ := isCompact_Icc.exists_near hp
      have hZ := (ev_and.mp hp).1
      have e := ((h.near_density hi hZ n).sub0R (f.near_density hi hZ n)).absR
      exact filter_all _ => (¡(e.ev_lt (.const r) (by rwa [abs_zero]))).le)
  have hn := hr.mul (.const |10000-0|)
  rw [zero_mul] at hn
  refine (Near.const (Pulse.moment i g₀)).transR (hn.squeezeR ?_)
  filter_upwards [h.support hz.q_le, f.support hz.q_le, hc, hb] with _ sg s₀ hc hb
  have c : Continuous (density i g) := by unfold density; fun_prop
  have le : (0:ℝ) ≤ 10000 := by norm_num
  rw [eq sg, eq s₀, ← intervalIntegral.integral_sub
    (c.intervalIntegrable ..) (d.intervalIntegrable_of_Icc le)]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  apply hb
  rw [uIoc_of_le le] at hz
  exact Ioc_subset_Icc_self hz

end Tracks

/-! ## Passing through a thin exceptional region -/

private lemma mvt_thin {a b : Hy ℝ} {M : ℝ} (hl : Ev (b - a ≤ M))
    (c : ℝ) (f f' : Hy (ℝ → ℝ))
    (hd : ∀ x : Hy ℝ, Ev (x ∈ Icc a b) → ¬ Near (𝓝 c) x →
      Ev (HasDerivWithinAt f (f' x) (Icc a b) x) ∧ Near (𝓝 0) (f' x))
    (ht : ∀ x y : Hy ℝ, Ev (x ∈ Icc a b) → Ev (y ∈ Icc a b) →
      Near (𝓝 c) x → Near (𝓝 c) y → Near (𝓝 0) (f y - f x)) :
    ∀ x y : Hy ℝ, Ev (x ∈ Icc a b) → Ev (y ∈ Icc a b) → Near (𝓝 0) (f y - f x) := by
  obtain ⟨d,nd,dp,g⟩ := tiny_radius (fun d => ∀ x ∈ Icc a b, d ≤ |x-c| →
    HasDerivWithinAt f (f' x) (Icc a b) x ∧ |f' x| ≤ d)
    (fun d dp => ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hxc => by
      obtain ⟨dd,nd⟩ := hd x hx (fun h => dp.not_ge (by
        simpa using (Near.const d).le ((h.sub0R (.const c)).absR) hxc))
      exact ev_and.mpr ⟨dd, filter_all _ => (¡(nd.absR.ev_lt (.const d) (by simpa))).le⟩)
  have away {x y : Hy ℝ} (hx : Ev (x ∈ Icc a b)) (hy : Ev (y ∈ Icc a b))
      (ha : Ev (∀ z ∈ uIcc x y, d ≤ |z-c|)) : Near (𝓝 0) (f y - f x) := by
    have len : Ev (|y-x| ≤ M) := filter_all _ => by
      rw [abs_le]; constructor <;> rarith [(¡hx).1, (¡hx).2, (¡hy).1, (¡hy).2, ¡hl]
    refine near_mvt len f f' (fun z hz => ?_)
    have mk := filter_all _ => (¡g) z (ordConnected_Icc.uIcc_subset ¡hx ¡hy ¡hz) ((¡ha) z ¡hz)
    exact ⟨filter_all _ => (¡mk).1.mono (ordConnected_Icc.uIcc_subset ¡hx ¡hy),
      nd.squeezeR (ev_and.mp mk).2⟩
  by_cases hing : Ev (∃ x ∈ Icc a b, |x-c| < d)
  swap
  · exact fun _ _ hx hy => away hx hy (filter_all _ => fun z hz => le_of_not_gt fun h =>
      (¡(ev_not.mpr hing)) ⟨z, ordConnected_Icc.uIcc_subset ¡hx ¡hy hz, h⟩)
  obtain ⟨u,hu⟩ := ev_exists.mp hing
  have near {x : Hy ℝ} (h : Ev (|x-c| ≤ d)) := (Near.const c).transR (nd.squeezeR h)
  have nu := near (filter_all _ => (¡hu).2.le)
  have go {x : Hy ℝ} (hx : Ev (x ∈ Icc a b)) : Near (𝓝 0) (f x - f u) := by
    have t := ht u
    by_cases n : Ev (|x-c| ≤ d)
    · exact t x (ev_and.mp hu).1 hx nu (near n)
    obtain ⟨r,hr⟩ := ev_exists.mp (show Ev (∃ r,
      r ∈ Icc a b ∧ |r-c| ≤ d ∧ ∀ z ∈ uIcc r x, d ≤ |z-c|) from by
        filter_upwards [hx, hu, ev_not.mpr n, dp] with _ hx hu n dp
        rcases lt_abs.mp (lt_of_not_ge n) with h|h
        · refine ⟨c+d, ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, ?_⟩
          · rarith [hu.1.1, abs_lt.mp hu.2]
          · rarith [hx.2,h]
          · rarith [dp]
          · rarith
          · rw [uIcc_of_le (by rarith [h])]; exact fun z hz => by rarith [hz.1, le_abs_self (z-c)]
        · refine ⟨c-d, ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, ?_⟩
          · rarith [hx.1,h]
          · rarith [hu.1.2, abs_lt.mp hu.2]
          · rarith
          · rarith [dp]
          · rw [uIcc_of_ge (by rarith [h])]; exact fun z hz => by rarith [hz.2, neg_abs_le (z-c)])
    obtain ⟨hm,hh⟩ := ev_and.mp hr
    obtain ⟨n,a⟩ := ev_and.mp hh
    simpa only [zero_add, sub_add_sub_cancel] using
      (away hm hx a).add (t r (ev_and.mp hu).1 hm nu (near n))
  exact fun _ _ hx hy => by simpa using (go hy).sub0R (go hx)

/-! ## Representing the model by solver variables -/

namespace Sample

variable (a : Sample)

private def val : Triple :=
  triple (a.R - 1) (a.P/a.R^2 - 1) (a.k + 3*(a.P - 1))

private def slope : Triple :=
  triple (-a.l*a.R) ((1 - a.C)/(2*a.R^2)) ((-1 + 3*a.C)/2)

private def state : State := (1,a.val)

private def src (i : Slot) : ℝ :=
  i.b a.state + i.c a.state * (i.σ 1 * a.moment i.order)

private lemma state_D : a.state.D = a.R := by
  simp only [state, val, triple, State.D]; rarith

private lemma state_P (hr : a.R ≠ 0) : a.state.D^2 * a.state.T / 1 = a.P := by
  rw [a.state_D]
  simp only [state, val, triple, State.T]
  field_simp
  rarith

private lemma state_k (hr : a.R ≠ 0) : a.state.k = a.k := by
  rw [State.k, a.state_D]
  simp only [state, val, triple]
  field_simp
  rarith

private lemma state_l (hr : a.R ≠ 0) : -1 * a.slope .r / a.state.D = a.l := by
  rw [state_D]; simp only [slope,triple]; field_simp

private lemma src_high (hr : a.R ≠ 0) {i : Slot} (hi : i ≠ .r) :
    a.src i = a.slope i := by
  cases i with
  | r => contradiction
  | t | h =>
    simp only [src, Slot.b, Slot.c, Slot.σ, Slot.order, state_D,
      slope, triple, Sample.C]
    field_simp <;> rarith

end Sample

namespace Route.Zone

variable {R : Route} {c : Side} {x y : ℝ}
private def shot (R : Route) (c : Side) (x y : ℝ) := Adia.frozen (R.profile c x) y

private lemma R_ne (h : R.Zone c x y) : (shot R c x y).R ≠ 0 := h.frozen.R_pos.ne'

private lemma C : (shot R c x y).C = (R.profile c x).C y :=
  Radial.pulse_C _ (0,y)

private lemma dval (h : R.Zone c x y) :
    HasDerivAt (fun y => (shot R c x y).val) (shot R c x y).slope y := by
  have g := h.frozen
  rw [Sample.slope, C]
  refine hasDerivAt_pi.mpr fun i => ?_
  let r := R.profile c x
  cases i
  · exact g.dR.sub_const 1
  · refine (((g.dP.div (g.dR.pow 2) (pow_ne_zero _ g.R_pos.ne'))).sub_const 1).congr_deriv ?_
    simp only [triple, Radial.A, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    change _ = (1 - r.C y)/(2*r.R y^2)
    have : r.R y ≠ 0 := g.R_pos.ne'
    dsimp only [r] at *
    field_simp
    rarith
  · refine (g.dk.add ((g.dP.sub_const 1).const_mul 3)).congr_deriv ?_
    simp only [triple]
    rarith

private lemma dslope (h : R.Zone c x y) (hg : x = 1 ∨ y ≠ R.root c x) :
    HasDerivAt (fun y => (shot R c x y).slope .r) ((shot R c x y).src .r) y := by
  let r := R.profile c x
  have dl : HasDerivAt r.l (r.l y ^ 2 - r.D y) y := by
    rcases hg with rfl|hne
    · have hi := R.roll.final_high
      rw [← R.path_one] at hi
      cases c
      · exact hi.dlI _ h.topI
      · exact hi.dlE _ h.1 h.2
    · exact h.frozen.dl_off (h.q_ne hne)
  refine (dl.neg.mul h.frozen.dR).congr_deriv ?_
  simp only [Sample.src, Slot.b, Slot.c, Slot.σ, Slot.order, Sample.state_D, Pi.neg_apply]
  have e : r.R y^2 * (shot R c x y).moment 0 = r.D y := Radial.pulse_D _ (0,y)
  rw [← e]; unfold r
  change _ = 0 + (R.profile c x).R y^3 * _
  rarith

private lemma cont_val (h : R.Zone c x y) :
    ContinuousAt (fun t : ℝ × ℝ => (shot R c t.1 t.2).val) (x,y) := by
  have p := continuousAt_const (y := (1:ℝ)) |>.sub (h.low.q.mul h.low.l)
  refine continuousAt_pi.mpr fun i => ?_
  cases i
  · exact h.low.R.sub continuousAt_const
  · exact (p.div (h.low.R.pow 2) (pow_ne_zero _ h.R_ne)).sub continuousAt_const
  · exact h.low.k.add (continuousAt_const.mul (p.sub continuousAt_const))

private lemma cont_slope (h : R.Zone c x y) :
    ContinuousAt (fun t : ℝ × ℝ => (shot R c t.1 t.2).slope) (x,y) := by
  simp only [Sample.slope, C]
  refine continuousAt_pi.mpr fun i => ?_
  cases i
  · exact h.low.l.neg.mul h.low.R
  · exact (continuousAt_const.sub h.low.C).div
      (continuousAt_const.mul (h.low.R.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ h.R_ne))
  · exact (continuousAt_const.add (continuousAt_const.mul h.low.C)).div_const _

end Route.Zone

private lemma Follows.val {r : Radial} {y : ℝ} {a : Hy Sample}
    (h : Follows r y a) (hr : r.R y ≠ 0) : Near (𝓝 (frozen r y).val) a.val :=
  near_pi.mpr fun
    | .r => h.R.sub (.const _)
    | .t => (h.P.div (h.R.pow 2) (pow_ne_zero _ hr)).sub (.const _)
    | .h => h.k.add ((Near.const _).mul (h.P.sub (.const _)))

namespace Patch

private def ref (P : Patch) (x y : ℝ) := frozen (P.model x) y

private structure Scale (P : Patch) (M : ℝ) : Prop where
  one : 1 ≤ M
  width : ∀ x ∈ Icc 0 1, P.box.width x ≤ M
  bounds : ∀ x ∈ Icc 0 1, ∀ y ∈ P.box.seg x,
    (P.ref x y).state ∈ State.region (M/2) ∧ ‖(P.ref x y).slope‖ ≤ M/2

private lemma Safe.scale {P : Patch} (h : P.Safe) : ∃ M, Scale P M := by
  refine Eventually.exists (f := atTop) (eventually_iff_near.mpr fun M hM => ?_)
  have le (b) : Ev (b ≤ M) := hM.ev (eventually_ge_atTop b)
  have lt {f : Hy ℝ} {a} (hf : Near (𝓝 a) f) : Ev (f ≤ M) :=
    filter_all _ => (¡(hf.ev_lt (.const _) (lt_add_one _))).le.trans ¡(le (a+1))
  have w : Ev (∀ x ∈ Icc 0 1, P.box.width x ≤ M) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_,_,n⟩ := isCompact_Icc.exists_near hx
    exact lt (n.map_nhds (P.cd_right.sub P.cd_left).continuous.continuousAt)
  have b : Ev (∀ x ∈ Icc 0 1, ∀ y ∈ P.box.seg x,
      (P.ref x y).state ∈ State.region (M/2) ∧ ‖(P.ref x y).slope‖ ≤ M/2) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨_,_,n⟩ := isCompact_Icc.exists_near hx
    obtain ⟨_,fr⟩ := frame_at (p := id) n hy
    have z := fr.zone h
    have q : Near (𝓝 (P.ref _ _).state) (P.ref x y).state :=
      (Near.const _).prodMk (fr.pair.map_nhds z.cont_val)
    have r := fr.pair.map_nhds z.low.R
    filter_upwards [lt ((Near.const 2).mul q.norm),
      lt ((Near.const 2).mul (fr.pair.map_nhds z.cont_slope).norm),
      lt ((Near.const 2).div r z.R_ne), r.ev_pos z.frozen.R_pos, le 1]
      with _ v s l pos one
    refine ⟨⟨(le_div_iff₀' (by norm_num)).mpr v, ?_⟩, (le_div_iff₀' (by norm_num)).mpr s⟩
    rw [Sample.state_D, div_le_iff₀ (by rarith [one])]
    rarith [show 2 ≤ M * (P.ref x y).R from (div_le_iff₀ pos).mp l]
  exact filter_all _ => ⟨¡(le 1), ¡w, ¡b⟩

/-! ## Setting up the solver -/

private def problem (P : Patch) (p : ℝ → ℝ) (a : ℝ → Sample) : Problem where
  box := P.box.along p
  x _ := 1
  q s := (a s).q
  a s := (a s).val
  d s := (a s).slope .r

private def refJet (P : Patch) (p : ℝ → ℝ) : Jet Triple where
  val t := (P.ref (p t.1) t.2).val
  slope t := (P.ref (p t.1) t.2).slope

private lemma Safe.valid {P : Patch} (h : P.Safe) {p : ℝ → ℝ} (hp : Continuous p) :
    (P.refJet p).Valid (P.box.along p) :=
  let F (t : ℝ × ℝ) := (p t.1,t.2)
  let f : Continuous F := (hp.comp continuous_fst).prodMk continuous_snd
  ⟨fun t hy => ((h.zone hy).cont_val.comp (f := F) (x := t) f.continuousAt).continuousWithinAt,
    fun t hy => ((h.zone hy).cont_slope.comp (f := F) (x := t) f.continuousAt).continuousWithinAt,
    fun hy => (h.zone hy).dval.hasDerivWithinAt⟩

private def Exact (P : Patch) (p : ℝ → ℝ) (a : ℝ → Sample) (H : ℝ) : Prop :=
  ∀ s, H ≤ s → p s = 1 ∧ a s = P.ref (p s) (P.box.a (p s))

private structure Setup (P : Patch) (p : Hy (ℝ → ℝ)) (a : Hy (ℝ → Sample))
    (H : Hy ℝ) (M C L η : ℝ) (W : Hy (Set (ℝ × ℝ))) (run : Hy (Pot → Gas)) : Prop
    extends P.Entry p a where
  safe : P.Safe
  exact : Ev (P.Exact p a H)
  scale : P.Scale M
  estimates : Estimates M C
  rate : Row.Rate C η L
  engine : P.Engine p (feed a) H (3*C) L η W run

namespace Setup

variable {P : Patch} {p : Hy (ℝ → ℝ)} {a : Hy (ℝ → Sample)} {H : Hy ℝ}
  {M C L η : ℝ} {W : Hy (Set (ℝ × ℝ))} {run : Hy (Pot → Gas)}
variable (h : P.Setup p a H M C L η W run)
include h

local notation "Q" => P.problem p a
local notation "J" => P.refJet p

private lemma pos : Ev (∀ s, 0 < (a s).R) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨x,n⟩ := h.slow.near s
  exact (h.follows n).R.ev_pos (h.safe.frozen (h.safe.a_mem x)).R_pos

private lemma valid : Ev ((Q).Valid P.route.m) := by
  filter_upwards [h.slow.cd, h.safe.along h.slow, h.varies, h.pos] with _ cd reg v pos
  refine ⟨reg, (Nat.le_trans (by decide) P.route.two_le), P.cd_a.comp cd,
    contDiff_const, v.q, contDiff_pi.mpr (fun i => ?_), v.l.neg.mul v.R⟩
  cases i
  · exact v.R.sub contDiff_const
  · exact (v.P.div (v.R.pow 2) (fun s => pow_ne_zero _ (pos s).ne')).sub contDiff_const
  · exact v.k.add (contDiff_const.mul (v.P.sub contDiff_const))

variable {s y : Hy ℝ} {x y₀ : ℝ}

private lemma refVal (fr : P.Frame p s y x y₀) :
    Near (𝓝 (P.ref x y₀).val) ((J).val (s,y)) :=
  fr.pair.map_nhds (fr.zone h.safe).cont_val

private lemma refSlope (fr : P.Frame p s y x y₀) :
    Near (𝓝 (P.ref x y₀).slope) ((J).slope (s,y)) :=
  fr.pair.map_nhds (fr.zone h.safe).cont_slope

private lemma model : Problem.Model Q P.route.m M J where
  width := filter_all _ => fun s => h.scale.width _ ((¡h.slow.range) s)
  bounded := by
    filter_upwards [h.valid, h.slow.cont, h.slow.range] with _ valid hp range
    exact ⟨valid, h.safe.valid hp, by rarith [h.scale.one],
      fun _ ht => (h.scale.bounds _ (range _) _ ht).1,
      fun _ ht => (h.scale.bounds _ (range _) _ ht).2⟩
  anchor s := by
    obtain ⟨x,n⟩ := h.slow.near s
    have fr := h.safe.frame_a n
    have g := ((h.follows n).val (fr.zone h.safe).R_ne)
    change Near (𝓝 (P.ref x (P.box.a x)).val) _ at g
    simpa only [sub_self] using! g.sub (h.refVal fr)

/-! ## Trials give emissions -/

variable {X : Hy (Jet Triple)}
variable (hx : Problem.Trial (P.problem p a) M (P.refJet p) W X)
include hx

local notation "v" => Problem.pot Q X
local notation "g" => run v
local notation "Y" => Problem.update Q X g

private lemma bd : Ev ((Q).Bounded X P.route.m M) := h.model.bound_trial hx

private lemma good : Ev ((v).Good (3*C)) :=
  filter_all _ => (¡(h.bd hx)).good h.estimates

private lemma state (fr : P.Frame p s y x y₀) :
    Near (𝓝 (P.ref x y₀).state) ((Q).state X (s,y)) :=
  (Near.const 1).prodMk ((h.refVal fr).trans_sub0 (hx.near fr.mem))

private lemma k (fr : P.Frame p s y x y₀) :
    Near (𝓝 (P.ref x y₀).k) ((v).k (s,y)) := by
  rw [← Sample.state_k (P.ref x y₀) (fr.zone h.safe).R_ne]
  exact ((h.state hx fr).map_nhds (State.cd_k (n := 1)).continuous.continuousAt).congr
    (filter_all _ => ((Q).pot_k X ¡h.model.reg ¡fr.mem).symm)

private lemma q (fr : P.Frame p s y x y₀) :
    Near (𝓝 (P.ref x y₀).q) ((v).q (s,y)) := by
  have fa := h.safe.frame_a fr.near_p
  let b : Hy ℝ := P.box.a (p s)
  have n : Near (𝓝 0) ((v).q (s,b) - (P.model (p s)).q b) :=
    ((h.follows fr.near_p).q.congr (.of_forall ((Q).pot_q X s).symm)).sub0R (fa.q h.safe)
  refine (fr.q h.safe).transR (n.transR (near_mvt (h.model.length fa.mem fr.mem)
    (fun r => (v).q (s,r) - (P.model (p s)).q r)
    (fun r => -(v).k (s,r) - -(P.model (p s)).k r) (fun r hr => ?_)))
  obtain ⟨_,ff⟩ := frame_at fr.near_p (filter_all _ => (¡h.model.reg).subset ¡fr.mem ¡hr)
  refine ⟨?_, (h.k hx ff).neg.sub0R (ff.k h.safe).neg⟩
  exact filter_all _ =>
    (((¡(h.good hx)).dq s r).sub (h.safe.frozen ¡ff.mem).dq).hasDerivWithinAt

omit h hx in
private lemma match_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {b t : ℝ} (sub : uIcc b t ⊆ S) (f F : ℝ → E) (e : f b = F b)
    (d : ∀ r ∈ uIcc b t, ∃ w, HasDerivWithinAt f w S r ∧ HasDerivWithinAt F w S r) :
    f t = F t := by
  have dn : ∀ r ∈ uIcc b t, HasDerivWithinAt (fun y => f y - F y) 0 (uIcc b t) r := by
    intro r hr; obtain ⟨_,a,a'⟩ := d r hr
    simpa using! (a.mono sub).sub (a'.mono sub)
  simpa [e, sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    dn (fun _ _ => (norm_zero (E := E)).le) (by exact convex_Icc ..) left_mem_uIcc right_mem_uIcc

private lemma stateEq : Ev (∀ s y, (s,y) ∈ W →
    (Q).state X (s,y) = (P.ref (p s) y).state) :=
  filter_all _ => fun _ _ hw => Prod.ext rfl ((¡hx.member).exact _
    ((¡h.engine.wedge).subset _ _ hw).2 hw)

private lemma trial : P.Trial p W (3*C) v where
  good := h.good hx
  near_q := h.q hx
  near_k := h.k hx
  exact_wedge := by
    filter_upwards [h.model.reg, h.engine.wedge, h.exact, h.stateEq hx, h.good hx]
      with _ reg wedge ex st good s y hw
    have ⟨hp,ha⟩ := ex s (wedge.subset s y hw).1
    rw [← hp]
    have hy := (wedge.subset s y hw).2
    have sub := reg.subset hy
    have k r (hr : r ∈ uIcc ((Q).box.a s) y) : (v).k (s,r) = (P.model (p s)).k r := by
      rw [(Q).pot_k X reg (sub hr), st _ _ (wedge.radial _ _ hw _ hr)]
      exact Sample.state_k _ (h.safe.zone (sub hr)).R_ne
    refine ⟨match_on sub (fun r => (v).q (s,r)) (P.model (p s)).q
      (((Q).pot_q X s).trans (congrArg Sample.q ha)) ?_, k y right_mem_uIcc⟩
    intro r hr
    exact ⟨_, (good.dq s r).hasDerivWithinAt, by
      rw [k r hr]; exact (h.safe.frozen (sub hr)).dq.hasDerivWithinAt⟩

private lemma emit : P.Emission p W (feed a) v g :=
  h.engine.emission (h.trial hx)

private lemma mat : Ev (Material (Q).box g (10000^2)) :=
  filter_all _ =>
    ⟨sq_nonneg _, fun _ ht => (¡(h.emit hx).cd) _ _ ht,
      fun _ ht => (¡((h.emit hx).support h.safe h.slow)) _ _ ht⟩

omit h hx in
private lemma high_slope (q : Problem) (u : Jet Triple) (G : Gas) (t : ℝ × ℝ)
    {i : Slot} (hi : i ≠ .r) :
    (q.update u G).slope t i = q.src u G i t := by
  cases i <;> trivial

/-! ## Exactness of the update -/

private lemma slopeEq : Ev (∀ s y, (s,y) ∈ W → (Y).slope (s,y) = (J).slope (s,y)) := by
  filter_upwards [h.bd hx, h.engine.wedge, h.exact, h.stateEq hx,
    (h.emit hx).exact_wedge, h.mat hx] with _ bd wedge ex st gg mat s y hw
  obtain ⟨hs,hy⟩ := wedge.subset _ _ hw
  obtain ⟨hp,ha⟩ := ex s hs
  have sub := bd.subset hy
  have eq {r} (hr : r ∈ uIcc ((Q).box.a s) y) (i : Slot) :
      (Q).src X g i (s,r) = (P.ref (p s) r).src i := by
    have ww := wedge.radial _ _ hw _ hr
    have e : moment g i.order (s,r) = (P.ref (p s) r).moment i.order := by
      conv_rhs => rw [hp]
      exact congrArg (Pulse.moment _) (funext (gg s r ww))
    simp only [Problem.src, Row.src, Problem.row, st s r ww, e]
    rfl
  funext i
  by_cases hi : i = .r
  · subst i
    refine match_on sub (fun r => (Y).slope (s,r) .r) (fun r => (J).slope (s,r) .r)
      (((Q).slope_a ..).trans (congrArg (fun b => b.slope .r) ha)) (fun r hr =>
        ⟨_, bd.deriv_slope mat (sub hr), ?_⟩)
    rw [eq hr]
    exact ((h.safe.zone (sub hr)).dslope (.inl hp)).hasDerivWithinAt
  · rw [high_slope _ _ _ _ hi, eq right_mem_uIcc]
    exact Sample.src_high _ (h.safe.zone hy).R_ne hi

private lemma valEq : Ev (∀ t ∈ (Q).box.dom, t ∈ W → (Y).val t = (J).val t) := by
  filter_upwards [h.bd hx, h.mat hx, h.engine.wedge, h.exact, h.slopeEq hx, h.model.bounded]
    with _ bd mat wedge ex eq model
  rintro ⟨s,y⟩ hy hw
  have sub := bd.subset hy
  have ha := (ex s (wedge.subset _ _ hw).1).2
  refine match_on sub (fun r => (Y).val (s,r)) (fun r => (J).val (s,r))
    (((Q).val_a ..).trans (congrArg Sample.val ha))
    (fun r hr => ⟨_, (bd.valid_update mat).deriv (sub hr), ?_⟩)
  rw [eq s r (wedge.radial _ _ hw _ hr)]
  exact model.jet.deriv (sub hr)

/-! ## The update stays close -/

omit h hx in
private lemma near_src (fr : P.Frame p s y x y₀) (safe : P.Safe)
    {z : Hy State} (nz : Near (𝓝 (P.ref x y₀).state) z)
    {G : Hy (ℝ → ℝ)} (tr : Tracks (P.model x) y₀ G) (hc : Ev (Continuous G))
    (i : Slot) (hi : i ≠ .r ∨ y₀ ≠ P.center x) :
    Near (𝓝 ((P.ref x y₀).src i)) (i.b z + i.c z * (i.σ 1 * Pulse.moment i.order G)) := by
  have pos : 0 < (P.ref x y₀).state.D := by
    rw [Sample.state_D]; exact (fr.frozen safe).R_pos
  refine (nz.map_nhds (i.cd_b (n := 1) pos).continuousAt).add
    ((nz.map_nhds (i.cd_c (n := 1)).continuous.continuousAt).mul
      ((Near.const _).mul (tr.moment (fr.zone safe) hc ?_)))
  exact hi.imp (fun ne => by cases i <;> trivial) (fr.zone safe).q_ne

private lemma src (fr : P.Frame p s y x y₀) (i : Slot) (hi : i ≠ .r ∨ y₀ ≠ P.center x) :
    Near (𝓝 ((P.ref x y₀).src i)) ((Q).src X g i (s,y)) :=
  near_src fr h.safe (h.state hx fr) ((h.emit hx).tracks fr)
    (filter_all _ => continuous_iff_continuousAt.mpr fun u =>
      ((¡(h.emit hx).cd) s y ¡fr.mem u).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)) i hi

omit hx in
private lemma frozen_deriv (fr : P.Frame p s y x y₀) (ho : y₀ ≠ P.center x) :
    Ev (HasDerivAt (fun r => (J).slope (s,r) .r) ((P.ref (p s) y).src .r) y) ∧
    Near (𝓝 ((P.ref x y₀).src .r)) ((P.ref (p s) y).src .r) := by
  have off : Ev (y ≠ P.center (p s)) :=
    fr.near_y.ev_ne (P.route.near_root _ fr.near_p) ho
  refine ⟨filter_all _ => (h.safe.zone ¡fr.mem).dslope (.inr ¡off),
    near_src fr h.safe (z := (P.ref (p s) y).state) ((Near.const 1).prodMk (h.refVal fr))
      ((fr.zone h.safe).tracks fr.near_p fr.near_y) ?_ .r (.inr ho)⟩
  exact filter_all _ => continuous_iff_continuousAt.mpr fun u =>
    ((h.safe.zone ¡fr.mem).cd_gas ¡off u).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)

private lemma thin {u w : Hy ℝ} (fu : P.Frame p s u x (P.center x))
    (fw : P.Frame p s w x (P.center x)) :
    Near (𝓝 0) ((Y).slope (s,w) .r - (Y).slope (s,u) .r) := by
  have strip : P.region.IsStrip := by
    by_contra hn; exact h.safe.off hn fu.seg rfl
  have t := (h.emit hx).thin strip s u w fu.mem fw.mem (fu.near_y.sub0R fw.near_y)
  have n := ((Bound.const C).mul_nearR t).absR
  rw [abs_zero] at n
  refine n.squeezeR ?_
  filter_upwards [h.bd hx, h.mat hx, fu.mem, fw.mem] with _ bd mat hu hw
  let f := (Q).src X g .r
  let m := moment g 0
  have cf := Box.slice (bd.cont_src mat .r) s
  have e : (Y).slope (s,w) .r - (Y).slope (s,u) .r = ∫ r in u..w, f (s,r) := by
    simp only [Problem.update, Jet.pi, anti, Slot.order, ↓reduceIte, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (cf.mono (bd.subset hw)).intervalIntegrable
      (cf.mono (bd.subset hu)).intervalIntegrable
  have sub := ordConnected_Icc.uIcc_subset hu hw
  rw [e, ← intervalIntegral.integral_const_mul]
  apply abs_integral_le (((Box.slice (mat.cont 0) s).mono sub).intervalIntegrable.const_mul C)
  intro r hr
  change |0 + Slot.r.c ((Q).state X (s,r)) * (1 * m (s,r))| ≤ C * m (s,r)
  have hm : 0 ≤ m (s,r) := moment_zero_nonneg ..
  rw [zero_add, one_mul, abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_right ((h.estimates.c .r).bound (bd.region _ (sub hr))) hm

private lemma r_close (fr : P.Frame p s y x y₀) :
    Near (𝓝 0) ((Y).slope (s,y) .r - (J).slope (s,y) .r) := by
  have a0 := h.safe.frame_a fr.near_p
  have b := h.follows fr.near_p
  have na : Near (𝓝 ((P.ref x (P.box.a x)).slope .r)) ((Y).slope (s,(Q).box.a s) .r) :=
    (b.l.neg.mul b.R).congr (.of_forall ((Q).slope_a X g s).symm)
  refine (na.sub0R ((h.refSlope a0).apply .r)).transR (mvt_thin
    (filter_all _ => (¡h.model.width) s) (P.center x)
    (fun r => (Y).slope (s,r) .r - (J).slope (s,r) .r)
    (fun r => (Q).src X g .r (s,r) - (P.ref (p s) r).src .r)
    ?_ ?_ _ _ a0.mem fr.mem)
  · intro r hr hn
    obtain ⟨z,ff⟩ := frame_at fr.near_p hr
    have off : z ≠ P.center x := by rintro rfl; exact hn ff.near_y
    obtain ⟨d,n⟩ := h.frozen_deriv ff off
    refine ⟨?_, (h.src hx ff .r (.inr off)).sub0R n⟩
    exact filter_all _ => ((¡(h.bd hx)).deriv_slope ¡(h.mat hx) ¡hr).sub
      (¡d).hasDerivWithinAt
  · intro u w hu hw nu nw
    have fu : P.Frame p s u x (P.center x) := ⟨hu, fr.near_p, nu⟩
    have fw : P.Frame p s w x (P.center x) := ⟨hw, fr.near_p, nw⟩
    exact ((h.thin hx fu fw).sub0R
      (((h.refSlope fw).apply .r).sub0R ((h.refSlope fu).apply .r))).congr
        (.of_forall (sub_sub_sub_comm ..))

private lemma works : Problem.Works Q J W X g (10000^2) where
  material := h.mat hx
  exact := h.valEq hx
  slope {t} ht := by
    obtain ⟨x,y₀,fr⟩ := P.frame h.slow ht
    refine near_pi.mpr fun i => ?_
    by_cases hi : i = .r
    · subst i; exact h.r_close hx fr
    · have n := h.src hx fr i (.inl hi)
      rw [(P.ref x y₀).src_high (fr.zone h.safe).R_ne hi] at n
      exact (n.congr (.of_forall (high_slope _ _ _ t hi).symm)).sub0R ((h.refSlope fr).apply i)

/-! ## Fixed point to solution -/

omit h hx in
private lemma read_eq {q : Problem} {u : Jet Triple} {G : Gas} {t : ℝ × ℝ}
    (reg : q.box.Regular) (ht : t ∈ q.box.dom) (he : q.x t.1 = 1)
    {d : Sample} (hr : d.R ≠ 0)
    (val : u.val t = d.val) (slope : u.slope t .r = d.slope .r)
    (hq : (q.pot u).q t = d.q) (hG : ∀ w, G (t,w) = d.gas w) :
    read (q.pulse u G) t = d := by
  have st : q.state u t = d.state := Prod.ext he val
  apply Sample.ext hq _ _ _ _ (funext hG)
  all_goals simp only [read, Problem.pulse]
  · rw [q.pot_k u reg ht, st, d.state_k hr]
  · rw [st, he, d.state_D, one_mul]
  · rw [st, he, slope, d.state_l hr]
  · rw [st, he, d.state_P hr]

local notation "w" => Problem.pulse Q X g
variable (fixed : Ev ((P.problem p a).Fixed X (run ((P.problem p a).pot X))
  P.route.m M (3*C) (10000^2)))
include fixed

private lemma anchor : Ev (take w (fun s => P.box.a (p s)) = a) :=
  filter_all _ => funext fun s =>
    read_eq (¡fixed).toRegular ((¡fixed).anchor s) rfl ((¡h.pos) s).ne'
      ((¡fixed).anchor_val s) ((¡fixed).anchor_slope s) ((Q).pot_q X s) ((¡(h.emit hx).anchor) s)

private lemma late_fixed : Ev (∀ᶠ s in atTop, ∀ y ∈ P.box.seg (p s),
    read w (s,y) = frozen (P.model 1) y) := by
  filter_upwards [fixed, h.engine.wedge, h.slow.stop, hx.member,
    h.slopeEq hx, (h.trial hx).exact_wedge, (h.emit hx).exact_wedge]
    with _ fixed wedge stop mem slope eq ee
  filter_upwards [wedge.late, stop] with s hw hp y hy
  have t := hw y hy
  rw [← hp] at eq ee ⊢
  exact read_eq fixed.toRegular hy rfl (h.safe.zone hy).R_ne (mem.exact _ hy t)
    (congrFun ((fixed.same.slope hy).trans (slope s y t)) _) (eq s y t).1 (ee s y t)

private lemma follows_fixed (fr : P.Frame p s y x y₀) :
    Follows (P.model x) y₀ (read w (s,y)) := by
  let d := P.ref x y₀
  have hr : d.R ≠ 0 := (fr.zone h.safe).R_ne
  have n := h.state hx fr
  have D := n.map_nhds (State.cd_D (n := 1)).continuous.continuousAt
  have T := n.map_nhds (State.cd_T (n := 1)).continuous.continuousAt
  have S : Near (𝓝 d.slope) (X.slope (s,y)) :=
    ((h.refSlope fr).trans_sub0 ((h.works hx).slope fr.mem)).congr
      (filter_all _ => ((¡fixed).same.slope ¡fr.mem).symm)
  refine ⟨h.q hx fr, h.k hx fr, ?_, ?_, ?_, (h.emit hx).tracks fr⟩
  · change Near (𝓝 d.R) _
    rw [← d.state_D, ← one_mul d.state.D]
    exact (Near.const 1).mul D
  · change Near (𝓝 d.l) _
    rw [← d.state_l hr]
    exact ((Near.const _).mul (S.apply .r)).div D (d.state_D ▸ hr)
  · change Near (𝓝 d.P) _
    rw [← d.state_P hr]
    exact ((D.pow 2).mul T).div (.const 1) one_ne_zero

private lemma piece : P.Piece p w := by
  have e := h.emit hx
  have both : Ev (∀ s, ∀ y ∈ P.box.inside (p s),
      (w).Regular P.route.m (s,y) ∧ (w).Solves 1 (s,y)) := by
    filter_upwards [fixed, e.gain, e.transport, h.constrained, h.anchor hx fixed]
      with _ fixed gain tr c anchor
    have u := fixed.strong gain
    have along {s y} (hy : y ∈ P.box.inside (p s)) :=
      u.along hy one_ne_zero (ν := 1) ⟨u.dy_q hy, tr s y hy⟩
    intro s y hy
    have b := u.inside s
    have d := u.cd_anchor.differentiable u.nz s
    have ha : (w).Balances 1 _ := (tangential_iff d
      ((u.regular b one_ne_zero).mono u.one) (along b)).mp (by
        have cc : Constrained _ (take w _) := Eq.mpr (congrArg (Constrained _) anchor) c
        exact cc s)
    refine ⟨u.regular hy one_ne_zero,
      Constraint.propagate isPreconnected_Ioo (fun r hr => ?_) b ha hy⟩
    exact (u.eventually hr).mono fun _ ht =>
      ⟨(u.regular ht one_ne_zero).mono P.route.two_le, along ht⟩
  exact ⟨filter_all _ => fun s y hy => ((¡both) s y hy).1,
    filter_all _ => fun s y hy => ((¡both) s y hy).2, h.follows_fixed hx fixed,
    e.core, e.early, h.late_fixed hx fixed, e.limited⟩

omit hx fixed in
private lemma build : ∃ z : Hy Pulse, P.Piece p z ∧ Ev (take z (fun s => P.box.a (p s)) = a) := by
  have sol := Problem.solve h.model h.estimates h.rate run (fun _ => h.works) ?_
    (fun _ _ hu hv => h.engine.compare (h.trial hu) (h.trial hv))
  · obtain ⟨_,hu,hf⟩ := sol
    exact ⟨_, h.piece hu hf, h.anchor hu hf⟩
  · intro T
    obtain ⟨K,hk⟩ := h.engine.bound T
    exact ⟨K, fun _ hu => filter_all _ => fun _ ht hs => (¡(hk _ (h.trial hu))) _ hs _ ht⟩

end Setup

/-! ## Choosing the parameters -/

private lemma ready_of_engine {P : Patch} (safe : P.Safe) {M C η : ℝ}
    (scale : P.Scale M) (est : Estimates M C)
    (engine : ∀ (p : Hy (ℝ → ℝ)) (d : Hy Data) (H : Hy ℝ), P.Input p d H →
      ∃ L, Row.Rate C η L ∧ ∃ (W : Hy (Set (ℝ × ℝ))) (run : Hy (Pot → Gas)),
        P.Engine p d H (3*C) L η W run) : P.Ready := by
  refine ⟨safe, ?_⟩
  intro p a h
  obtain ⟨H,hH⟩ := ev_exists.mp (show Ev (∃ H, P.Exact p a H) from by
    filter_upwards [h.late, h.slow.stop] with _ l st
    exact eventually_atTop.mp ((st.and l).mono fun _ hs => ⟨hs.1, by rw [hs.1]; exact hs.2⟩))
  have i : P.Input p (feed a) H := by
    refine ⟨h.slow, filter_all _ => (¡h.varies).gas, fun hn => (h.follows hn).tracks,
      fun hr => filter_all _ => fun _ => (¡(h.core hr)) _ _, h.start, ?_, h.limited⟩
    filter_upwards [hH] with _ ex s hs
    obtain ⟨hp,ha⟩ := ex s hs
    rw [hp] at ha
    exact ⟨hp, congrFun (congrArg Sample.gas ha)⟩
  obtain ⟨L,r,W,run,e⟩ := engine _ _ _ i
  exact Setup.build ⟨h, safe, hH, scale, est, r, e⟩

private lemma shrink {R : Route} {c : Side} {ε δ M : ℝ} (le : ε ≤ δ)
    (s : Scale ⟨R,.strip c,δ⟩ M) : Scale ⟨R,.strip c,ε⟩ M where
  one := s.one
  width x hx := by
    apply le_trans _ (s.width x hx)
    simp only [Box.width, box, center]
    rarith [le]
  bounds x hx y hy := s.bounds x hx y (by
    simp only [Box.seg, box, center] at *
    constructor <;> rarith [le,hy.1,hy.2])

public lemma ready [FiniteAPI] [StripAPI] (R : Route) (r : Region) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Ready ⟨R,r,ε⟩ := by
  suffices dich : (r = .core ∨ r = .third) ∨ (∃ c, r = .strip c) by
    rcases dich with fin|⟨c,rfl⟩
    · filter_upwards [R.eventually_safe, FiniteAPI.shortFlight R r fin] with ε s t
      obtain ⟨M,h⟩ := Safe.scale (P := ⟨R,r,ε⟩) s
      obtain ⟨C,e⟩ := estimates h.one
      obtain ⟨η,hη,L,l,rates⟩ := Row.rates e.pos
      refine ready_of_engine (η := η) s h e fun p d H i => ?_
      obtain ⟨_,le,g⟩ := t p d H i (3*C) η L (by rarith [e.pos]) hη l
      exact ⟨_,rates _ le,g⟩
    · obtain ⟨δ,s⟩ := R.eventually_safe.exists
      obtain ⟨M,h⟩ := Safe.scale (P := ⟨R,.strip c,δ⟩) s
      obtain ⟨C,e⟩ := estimates h.one
      obtain ⟨η,hη,L,l,rates⟩ := Row.rates e.pos
      filter_upwards [R.eventually_safe,
        StripAPI.strip R c (3*C) η L (by rarith [e.pos]) hη l,
        eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds s.pos)] with ε safe t le
      exact ready_of_engine safe (shrink le h) e fun p d H i =>
        ⟨L, rates L le_rfl, t p d H i⟩
  cases r with
  | core => exact .inl (.inl rfl)
  | third => exact .inl (.inr rfl)
  | strip => exact .inr ⟨_,rfl⟩

end Patch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia
