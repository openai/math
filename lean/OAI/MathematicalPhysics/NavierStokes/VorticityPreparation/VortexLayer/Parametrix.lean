module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Solver.ApproximateSolver

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Solver.Problem.PropagationByFrozenKernels
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Soft
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
import OAI.Analysis.AsymptoticField.Symbol.Comp
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac


open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-! ## Vertical derivative transfers for soft spectral gauges

Purely vertical factors can enter at the price of their jets.
-/

namespace VorticityPreparation.VortexLayer.Spec
open Analysis.AsymptoticField
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Paired gauge at positive order as lower-order gauge on function and derivative. -/
lemma vp_succ_iff
    {w : Weight} {d A r : ℝ} {q : ℕ} {f g : Bool × R3 → E}
    (hd : d ≠ 0)
    (hg : ∀ b X z, HasDerivAt (fun y => f (b, put X y)) (d⁻¹ • g (b, put X z)) z) :
    ((Vert w d (q + 1)).pair r).Bounds f A ↔
      ((Vert w d q).pair r).Bounds f A ∧ ((Vert w d q).pair r).Bounds g A := by
  have aux (f₀ g₀ : R3 → E)
      (hg₀ : ∀ X z, HasDerivAt (fun y => f₀ (put X y)) (d⁻¹ • g₀ (put X z)) z) :
      (Vert w d (q + 1)).Bounds f₀ A ↔
        (Vert w d q).Bounds f₀ A ∧ (Vert w d q).Bounds g₀ A := by
    rw [vert_succ_deriv (f' := fun x => d⁻¹ • g₀ x) hg₀]
    simp only [smul_inv_smul₀ hd]
  rw [Gauge.pair_iff, Gauge.pair_iff, Gauge.pair_iff, and_and_and_comm, ← forall_and]
  apply and_congr (forall_congr' fun b => aux _ _ (hg b))
  refine aux _ _ ?_
  intro X z
  refine (((hg true X z).sub (hg false X z)).const_smul _).congr_deriv ?_
  rw [← smul_sub, smul_comm]

namespace Soft
variable [Scale] {w : RepresentativeSequence Weight} {d r A : RepresentativeSequence ℝ} {q : ℕ}

/-- Soft bounds follow directly from pure-vertical jets. -/
lemma of_vertical_jet {σ : ℝ} {f : RepresentativeSequence (ℝ → E)}
    (hf : ∀ z, GJetAt (.upto (fun _ => q)) σ d f z A) :
    Soft (fun i => Vert (w i) (d i) q) (fun i x => f i (x 2)) A := by
  have hs : Ev i, ∀ z, ContDiffAt ℝ q (f i) z :=
    holds_all.mpr (fun z => (hf z).smooth (fun _ => q) (holds_of_all fun _ => le_rfl))
  refine of_eps fun ε he => ?_
  have hb : Ev i, ∀ j : Fin (q + 1), ∀ z,
      ‖d i ^ j.val • iteratedDeriv j.val (f i) z‖ ≤ scalePower ε i * |A i| := by
    refine holds_all_fin.mpr fun j => holds_all.mpr fun z => ?_
    have hj := (hf z).iter_std (n := j.val) (holds_of_all fun _ => Nat.le_of_lt_succ j.isLt) ε he
    internal i [hj]
    rw [norm_smul, norm_pow, Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (le_abs_self _).trans hj
  internal i
  refine (vert_iter ?_).mpr ?_
  · simpa only [put_2] using fun (_ : R2) => contDiff_iff_contDiffAt.mpr hs
  · intro j hj z
    simp only [put_2]
    exact (Gauge.const _ _).mono (hb ⟨j, Nat.lt_succ_of_le hj⟩ z)

variable {f : RepresentativeSequence (Bool × R3 → E)}

lemma vp_le (hf : Soft (fun i => (Vert (w i) (d i) q).pair (r i)) f A)
    {q' : ℕ} (hle : q' ≤ q) :
    Soft (fun i => (Vert (w i) (d i) q').pair (r i)) f A :=
  pair_iff.mpr ⟨fun b => (hf.face b).vert_le hle, hf.delta.vert_le hle⟩

lemma vp_rescale (hf : Soft (fun i => (Vert (w i) (d i) q).pair (r i)) f A)
    {d' : RepresentativeSequence ℝ} (hd : Ev i, 0 < d i) (hle : q = 0 ∨ d' ≼ d) :
    Soft (fun i => (Vert (w i) (d' i) q).pair (r i)) f A := by
  rcases hle with rfl | hle
  · rw [pair_iff] at *
    simp only [vert_zero] at *
    exact hf
  exact pair_iff.mpr ⟨fun b => (hf.face b).vert_rescale hd hle, hf.delta.vert_rescale hd hle⟩

end Soft
end VorticityPreparation.VortexLayer.Spec

/-! ## Soft bounds for the truncated profiles

On inexpensive (within a sub-power loss) arguments, profile jets are
inexpensive, with an extra gain `1/M` on the difference of profiles
provided `log M ≤ K`. -/

namespace VorticityPreparation.VortexLayer.Solver

open Analysis.AsymptoticField Filter
open scoped ContDiff Topology
variable [Scale]

lemma gjet_deriv {f : RepresentativeSequence (ℝ → ℝ)}
    {d d' : Depth} {r x A : RepresentativeSequence ℝ} {σ : ℝ}
    (hf : HAt d σ r f x A) (hd : ∀ k ∈ d', (fun i => k i + 1) ∈ d)
    (hr : Ev i, r i ≠ 0) :
    GJetAt d' σ r (fun i => deriv (f i)) x (A / r) :=
  (hf.fderiv hd hr).map_const (ContinuousLinearMap.apply ℝ ℝ 1)

namespace Profile

variable {K M x : RepresentativeSequence ℝ}

private lemma iter {f : RepresentativeSequence (ℝ → ℝ)}
    {A : RepresentativeSequence ℝ} (hf : GJetAt .all 2 1 f x A) (j : ℕ) :
    GJetAt .all 2 1 (fun i => iteratedDeriv j (f i)) x A := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    simpa only [div_one, iteratedDeriv_succ] using
      (gjet_deriv (d' := .all) ih.toHAt (fun _ _ => trivial)
        (holds_of_all fun _ => one_ne_zero))

local notation "χ" => Real.smoothTransition

private lemma transition (x : RepresentativeSequence ℝ) : GJetAt .all 2 1 (fun _ => χ) x 1 :=
  HAt.id.smoothTransition le_rfl

private lemma transition_deriv (x : RepresentativeSequence ℝ) :
    GJetAt .all 2 1 (fun _ => deriv χ) x 1 := by
  simpa using iter (transition x) 1

private lemma quad (hx : x ≼ 1) : HAt .all 2 1 (fun _ y => y ^ 2 / 4) x 1 := by
  have hi : GJetAt .all 2 1 (fun _ y => y) x 1 := GJetAt.id hx (Growth.refl _)
  simpa only [div_eq_mul_inv, one_pow, one_mul] using
    ((hi.pow 2).mul (.const (Growth.const (4 : ℝ)⁻¹))).toHAt

private lemma room_jet (K : RepresentativeSequence ℝ) (hx : x ≼ 1) :
    HAt .all 2 1 (fun i => room (K i)) x 1 :=
  (HAt.const _).sub (quad hx)

private lemma mass_jet (x : RepresentativeSequence ℝ) (hK : Ev i, 2 ≤ K i) :
    GJetAt .all 2 1 (fun i _ => (mass (K i))⁻¹) x 1 := by
  refine .const (Growth.of_le ?_)
  internal i
  have hp := zero_lt_one.trans_le (one_le_mass hK)
  rw [Real.norm_of_nonneg (inv_pos.mpr hp).le, Pi.one_apply, abs_one]
  exact inv_le_one_of_one_le₀ (one_le_mass hK)

lemma phi_jet (hK : Ev i, 2 ≤ K i) (hx : x ≼ 1) (j : ℕ) {d : Depth} :
    GJetAt d 2 1 (fun i => iteratedDeriv j (phi (K i))) x 1 := by
  refine (iter ?_ j).order (Depth.le_all d)
  have hb : GJetAt .all 2 1 (fun _ => bell) x 1 := by
    refine (quad hx).neg.exp (Growth.of_le (holds_of_all fun i => ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.one_apply, abs_one,
      Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hc := (transition _).comp (room_jet K hx)
  have ht := (transition_deriv _).comp (room_jet K hx)
  simpa only [one_mul] using! (mass_jet x hK).mul ((hb.mul hc).add (hb.mul ht))

private lemma tail_jet (h : Ev i, 0 < M i ∧ M i ≤ Real.exp (K i))
    (hx : x ≼ 1) : GJetAt .all 2 1 (fun i => tail (K i)) x M⁻¹ := by
  by_cases hr : Ev i, 1 < room (K i) (x i)
  · refine GJetAt.zero.congr ?_
    internal i [hr]
    filter_upwards [(smooth_room (K i)).continuous.continuousAt.eventually
      (lt_mem_nhds hr)] with y hy
    have he : χ =ᶠ[𝓝 (room (K i) y)] fun _ => 1 :=
      (lt_mem_nhds hy).mono fun _ hz => Real.smoothTransition.one_of_one_le hz.le
    simp [tail, he.deriv_eq]
  have hr' := holds_not.mpr hr
  have hb : GJetAt .all 2 1 (fun _ => bell) x M⁻¹ := by
    have hc := (Growth.const (Real.exp 1)).mul (Growth.refl M⁻¹)
    rw [one_mul] at hc
    refine (quad hx).neg.exp (hc.mono ?_)
    internal i
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.mul_apply, Pi.inv_apply]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_anti₀ h.1 h.2)
      (Real.exp_pos _).le)
    rw [← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by unfold room at hr'; linarith)
  have ht := (transition_deriv _).comp (room_jet K hx)
  simpa only [mul_one] using! hb.mul ht

lemma delta_jet (hK : Ev i, 2 ≤ K i) (h : Ev i, 0 < M i ∧ M i ≤ Real.exp (K i))
    (hx : x ≼ 1) (j : ℕ) {d : Depth} :
    GJetAt d 2 1 (fun i y =>
      iteratedDeriv j (flux (K i)) y - iteratedDeriv j (phi (K i)) y) x M⁻¹ := by
  have he : GJetAt .all 2 1 (fun i => flux (K i) - phi (K i)) x M⁻¹ := by
    have he := (mass_jet x hK).mul (tail_jet h hx)
    rw [one_mul] at he
    refine he.neg.congr (holds_of_all fun i => .of_forall fun y => ?_)
    rw [Pi.sub_apply, flux, phi, raw]
    ring
  refine ((iter he j).order (Depth.le_all d)).congr
    (holds_of_all fun i => .of_forall fun y => ?_)
  have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (iteratedDeriv_sub ((smooth_flux _).of_le hj).contDiffAt
    ((smooth_phi _).of_le hj).contDiffAt).symm

end Profile
end VorticityPreparation.VortexLayer.Solver

namespace VorticityPreparation.VortexLayer.Solver
open Analysis.AsymptoticField Problem Spec Set
open scoped ContDiff FastVector

/-! ## Setup for the single-pair kernel estimates

We work on a sequence of instances with a large scale for which K
is sub-power and M large.

The main estimate is `Est`: soft gauge bounds, with commutator
kernel output gaining `1/M`. The kernel differentiation identity
lets us exchange output order and kernel index in these estimates.
-/

section Estimates
variable [Scale] {Q : ℕ} {vis src : Bool}

def inputOrder (Q : ℕ) (vis src : Bool) := if src then rhsOrder Q vis else Q

/-- A test for `Rows` along the sequence: a pair of times and an input
of given size and order. -/
structure Scene (Q : ℕ) (vis src : Bool) where
  p : RepresentativeSequence (Problem Q vis)
  good : ∀ i, (p i).Good
  inexpensive : (fun i => (p i).K) ≼ 1
  large : (1 : RepresentativeSequence ℝ) ≺ fun i => (p i).M
  t : RepresentativeSequence ℝ
  s : RepresentativeSequence ℝ
  lag : Ev i, t i - s i ∈ Icc 0 (p i).K
  X : RepresentativeSequence ℝ
  pos : Ev i, 0 < X i
  f : RepresentativeSequence State
  input : Ev i,
    ((p i).gauge (inputOrder Q vis src) (s i)).Bounds (f i) (X i / (p i).M)

namespace Scene

variable (c : Scene Q vis src)

abbrev K : RepresentativeSequence ℝ := fun i => (c.p i).K
abbrev M : RepresentativeSequence ℝ := fun i => (c.p i).M
abbrev d (r : RepresentativeSequence ℝ) : RepresentativeSequence ℝ := fun i => (c.p i).d (r i)
abbrev a (r : RepresentativeSequence ℝ) : RepresentativeSequence (ℝ → ℝ) := fun i => (c.p i).a (r i)
abbrev dt := c.d c.t
abbrev seed : RepresentativeSequence ℝ := fun i => (c.p i).seed
abbrev width : RepresentativeSequence (ℝ → ℝ) := fun i => (c.p i).width (c.t i) (c.s i)
abbrev gauge (n : ℕ) := fun i => (c.p i).gauge n (c.t i)

/-- Sample width (any other width will be comparable). -/
abbrev W : RepresentativeSequence ℝ := fun i => c.width i 0

/-- Cost per kernel differentiation. -/
def H := 1 + c.dt / c.W

/-- A radius covering support. -/
def radius := 2 * c.K * (c.K * c.W)

abbrev loss : RepresentativeSequence ℝ := fun i => (c.p i).loss src (c.t i - c.s i)

abbrev jet (n : ℕ) := GJetAt (E := ℝ) (F := ℝ) (.upto (fun _ => n)) 2 c.dt

def Short : Prop := vis = false ∨ Ev i, c.t i - c.s i ≤ (c.K i)⁻¹

/-- An order at which we can start estimates (without using a
differentiation identity of the kernel). -/
def Start (n : ℕ) : Prop := n ≤ inputOrder Q vis src ∧ (n = 0 ∨ c.Short)

def out (K : RepresentativeSequence Kernel) : RepresentativeSequence State :=
  fun i => send (K i) (c.t i) (c.s i) (c.f i)

abbrev S (j : ℕ) := c.out (fun i => (c.p i).kernel j)
abbrev T (j : ℕ) := c.out (fun i => (c.p i).comm j)

def Est (j n : ℕ) (Y : RepresentativeSequence ℝ) : Prop :=
  Soft (c.gauge n) (c.S j) Y ∧ Soft (c.gauge n) (c.T j) (Y * c.M⁻¹)

variable {n : ℕ}

include c in
lemma order : 3 ≤ Q := (c.good 0).order

include c in
lemma input_one : 1 ≤ inputOrder Q vis src := by
  have := c.order
  unfold inputOrder rhsOrder
  split_ifs <;> omega

lemma Start.le {c : Scene Q vis src} (h : c.Start n) : n ≤ Q := by
  refine h.1.trans ?_
  unfold inputOrder rhsOrder
  split_ifs <;> omega

lemma in_order : Ev i, c.s i ≤ c.t i :=
  c.lag.mono fun _ h => sub_nonneg.mp h.1

lemma two_K : Ev i, 2 ≤ c.K i := holds_of_all fun i => (c.good i).two_K

lemma M_pos : Ev i, 0 < c.M i := holds_of_all fun i => (c.good i).M_pos
lemma d_pos (r) : Ev i, 0 < c.d r i := holds_of_all fun i => (c.good i).d_pos _
lemma W_pos : Ev i, 0 < c.W i := holds_of_all fun i => (c.p i).width_pos ..

lemma width_pos (y : RepresentativeSequence ℝ) : Ev i, 0 < c.width i (y i) :=
  holds_of_all fun i => (c.p i).width_pos ..

lemma log : Ev i, 0 < c.M i ∧ c.M i ≤ Real.exp (c.K i) :=
  holds_of_all fun i => ⟨(c.good i).M_pos, (c.good i).log⟩

lemma fits : Ev i, Fits (fun _ => c.f i) :=
  c.input.mono fun i h => (c.good i).fits_const h c.input_one

lemma Est.mono {c : Scene Q vis src} {j} {Y Z} (h : c.Est j n Y) (hle : Y ≼ Z) :
    c.Est j n Z :=
  ⟨h.1.mono hle, h.2.mono (hle.mul (Growth.refl _))⟩

/-! ### Kernel index versus order -/

lemma a_high {r u : RepresentativeSequence ℝ} (he : Ev i, r i ≤ u i)
    (y : RepresentativeSequence ℝ) (hle : n ≤ Q + 1) :
    HAt (.upto (fun _ => n)) 2 (c.d r) (c.a u) y c.M⁻¹ where
  smooth k _ := holds_of_all fun i =>
    ((c.good i).a_contDiff _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  high k hk := by
    refine ⟨_, Growth.refl _, Growth.of_le ?_⟩
    change Ev i, k i ≤ n at hk
    internal i
    rw [abs_of_pos ((c.good i).d_pos (r i)), Real.norm_of_nonneg jetSeminorm_nonneg]
    exact (jetSeminorm_mono (hk.trans hle) le_rfl le_rfl).trans
      (((c.good i).slow _ _ he _).trans (le_abs_self _))

abbrev slope i (y : ℝ) := c.dt i * deriv (c.a c.t i) y

lemma slope_jet (hn : n ≤ Q) (y) : c.jet n c.slope y c.M⁻¹ := by
  have hi : Ev i, c.dt i ≠ 0 := (c.d_pos c.t).mono fun _ h => h.ne'
  have hg := c.a_high (holds_of_all fun _ => le_rfl) y (le_refl (Q + 1)) (r := c.t)
  refine ((GJetAt.const (Growth.refl c.dt)).mul (gjet_deriv hg ?_ hi)).weaken ?_
  · intro k hk
    change Ev i, k i ≤ n at hk
    exact hk.mono fun _ h => Nat.succ_le_succ (h.trans hn)
  · refine (Growth.refl _).congr ?_
    internal i
    rw [Pi.mul_apply, Pi.div_apply, mul_div_cancel₀ _ hi]

/-- Purely vertical multiplier enters our gauges at jet cost. -/
lemma jet_mul {f : RepresentativeSequence (ℝ → ℝ)}
    {F : RepresentativeSequence State} {A B : RepresentativeSequence ℝ}
    (hf : ∀ y, c.jet n f y A) (hF : Soft (c.gauge n) F B) :
    Soft (c.gauge n) (fun i x => f i (x.2 2) • F i x) (A * B) :=
  ((Soft.of_vertical_jet hf).pair _).smul hF

private lemma vert_iff {F G : RepresentativeSequence State}
    (h : Ev i, HasVert (c.dt i) (F i) (G i)) {Y} :
    Soft (c.gauge (n + 1)) F Y ↔ Soft (c.gauge n) F Y ∧ Soft (c.gauge n) G Y := by
  have he : Ev i, ∀ A, (c.gauge (n + 1) i).Bounds (F i) A ↔
      (c.gauge n i).Bounds (F i) A ∧ (c.gauge n i).Bounds (G i) A := by
    internal i
    intro A
    exact vp_succ_iff ((c.good i).d_pos _).ne'
      (fun b X => h (b, X))
  constructor
  · rintro ⟨_, h₁, h₂⟩
    refine ⟨⟨_, h₁, ?_⟩, ⟨_, h₁, ?_⟩⟩
    · internal i
      exact ((he _).mp h₂).1
    · internal i
      exact ((he _).mp h₂).2
  · rintro ⟨hf, hg⟩
    refine Soft.of_eps fun ε hε => ?_
    have h₁ := hf.eps hε
    have h₂ := hg.eps hε
    internal i
    exact (he _).mpr ⟨h₁, h₂⟩

/-- Exchange between order and kernel index. We estimate kernel and
commutator together. Their differentiation formulas are triangular:
the commutator produces also a kernel term, but with small coefficient
(the scaled slope of `a`) so no loss in these estimates. -/
lemma est_succ (hn : n ≤ Q) {j Y} :
    c.Est j (n + 1) Y ↔ c.Est j n Y ∧ c.Est (j + 1) n Y := by
  have hS : Ev i, HasVert (c.dt i) (c.S j i) (c.S (j + 1) i) :=
    c.fits.mono fun i h => (c.good i).kernel_vert h j _ _
  have hT : Ev i, HasVert (c.dt i) (c.T j i) (fun x =>
      c.T (j + 1) i x - c.slope i (x.2 2) • c.S j i x) :=
    c.fits.mono fun i h => (c.good i).comm_vert h j _ _
  have hb (h : Soft (c.gauge n) (c.S j) Y) :
      Soft (c.gauge n) (fun i x => c.slope i (x.2 2) • c.S j i x) (Y * c.M⁻¹) := by
    rw [mul_comm]; exact c.jet_mul (c.slope_jet hn) h
  unfold Est
  rw [c.vert_iff hS, c.vert_iff hT, and_and_and_comm]
  constructor
  · rintro ⟨⟨h, u⟩, v, z⟩
    exact ⟨⟨h, u⟩, v, (z.add (hb h)).congr (holds_of_all fun _ _ => sub_add_cancel ..)⟩
  · rintro ⟨⟨h, u⟩, v, z⟩
    exact ⟨⟨h, u⟩, v, z.sub (hb h)⟩

lemma est_raise {Y} (hn : n ≤ Q) (h : ∀ j, c.Est j 0 Y) :
    ∀ j, c.Est j n Y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    exact fun j => (c.est_succ hn').mpr ⟨ih hn' _, ih hn' _⟩

lemma T_inviscid (hv : vis = false) (j) (Y) :
    Soft (c.gauge n) (c.T j) Y := by
  refine (Soft.zero _ _).congr (holds_of_all fun i x => ?_)
  obtain ⟨X, z, rfl⟩ := point_surj x
  simp [T, out, send_point, (c.good i).comm_euler hv]

/-! ## Width costs and vertical jets

The singular-loss estimate uses the lower bound on heat time; the
slow-variation estimate uses also the upper bound.
-/

lemma lag_range : Ev i, 0 ≤ c.t i - c.s i ∧ c.t i - c.s i ≤ c.K i := c.lag

lemma seed_pos : Ev i, 0 < c.seed i := holds_of_all fun i => (c.p i).seed_pos

lemma dt_range : Ev i, 0 < c.dt i ∧ c.dt i ≤ 1 :=
  holds_of_all fun i => ⟨(c.good i).d_pos _, ((c.good i).d_range _).2⟩

lemma seed_le : Ev i, c.seed i ≤ c.dt i :=
  holds_of_all fun i => (c.good i).seed_small _

lemma seed_W : c.seed ≼ c.W := by
  have h : Ev i, c.seed i ≤ c.W i :=
    c.in_order.mono fun i h => (c.good i).seed_le_width h 0
  growth [c.seed_pos, h]

lemma width_comparable (y : RepresentativeSequence ℝ) :
    (fun i => c.width i (y i)) ≼ c.W ∧ c.W ≼ fun i => c.width i (y i) := by
  have h : Ev i, c.width i (y i) ≤ c.K i * c.W i ∧
      c.W i ≤ c.K i * c.width i (y i) :=
    c.in_order.mono fun i h => ⟨(c.good i).width_compare h .., (c.good i).width_compare h ..⟩
  constructor <;> growth [h, c.width_pos y, c.W_pos, c.inexpensive]

lemma W_lower (hv : vis = true) : (c.t - c.s) * c.dt ^ 2 ≼ c.W ^ 2 := by
  have h : Ev i, (c.t i - c.s i) * c.dt i ^ 2 ≤ c.K i ^ 5 * c.W i ^ 2 :=
    c.lag.mono fun i h => (c.good i).width_lower hv (sub_nonneg.mp h.1) h.2 0
  growth [h, c.inexpensive, c.lag_range]

lemma W_upper : ∃ r : RepresentativeSequence ℝ, (Ev i, r i ≤ c.t i) ∧ c.W ≼ c.d r := by
  have h : Ev i, ∃ r ≤ c.t i, c.W i ≤ c.K i ^ 2 * (c.p i).d r :=
    c.lag.mono fun i h => by
      obtain ⟨r, hr, he⟩ := (c.good i).width_upper (sub_nonneg.mp h.1) h.2
      exact ⟨r, hr.2, he 0⟩
  obtain ⟨r, he⟩ := holds_exists.mp h
  exact ⟨r, he.mono fun _ h => h.1, by growth [he, c.inexpensive, c.W_pos]⟩

lemma radius_pos : Ev i, 0 < c.radius i := by
  unfold radius
  growth [c.two_K, c.W_pos]

lemma radius_le : c.radius ≼ c.W := by unfold radius; growth [c.inexpensive]

lemma one_loss : (1 : RepresentativeSequence ℝ) ≼ c.loss := by
  cases src with
  | false => exact Growth.refl _
  | true =>
    change (1 : RepresentativeSequence ℝ) ≼ (c.seed ^ 2 + (c.t - c.s))⁻¹
    growth [c.seed_pos, c.lag_range, c.seed_le, c.dt_range, c.inexpensive]

lemma loss_pos : Ev i, 0 < c.loss i := by
  cases src with
  | false => exact holds_of_all fun _ => one_pos
  | true => exact c.lag.mono fun i h => inv_pos.mpr (add_pos_of_pos_of_nonneg
      (pow_pos (c.p i).seed_pos _) h.1)

lemma one_H : (1 : RepresentativeSequence ℝ) ≼ c.H := by unfold H; growth [c.W_pos, c.dt_range]

lemma ratio_H : c.dt * c.W⁻¹ ≼ c.H := by unfold H; growth [c.W_pos, c.dt_range]

/-- Smoothing by two derivatives affordable with the allowed singularity:
`(d(t)/W)^2` costs at most order `1/(seed²+t-s)`. -/
lemma H_loss (hv : vis = true) (hs : src = true) : c.H ^ 2 ≼ c.loss := by
  subst src
  have hl : (1 : RepresentativeSequence ℝ) ≼ (c.seed ^ 2 + (c.t - c.s))⁻¹ := c.one_loss
  change c.H ^ 2 ≼ (c.seed ^ 2 + (c.t - c.s))⁻¹
  unfold H
  growth [hl, c.dt_range, c.W_lower hv, c.seed_W, c.W_pos]

lemma H_long (h : ¬ c.Short) : c.H ≼ 1 := by
  unfold Short at h
  rw [not_or, ← holds_not] at h
  have hv := Bool.eq_true_of_not_eq_false h.1
  have hl := h.2.mono (fun _ he => not_le.mp he)
  unfold H
  growth [hl, c.two_K, c.inexpensive, c.W_lower hv]

lemma d_short (hs : c.Short) (r) (hr : Ev i, r i ∈ uIcc (c.s i) (c.t i)) :
    c.d r ≼ c.dt ∧ c.dt ≼ c.d r := by
  rcases hs with hv | hs
  · have he : c.d r = c.dt := funext fun i => (c.good i).fixed hv _ _
    rw [he]
    exact ⟨Growth.refl _, Growth.refl _⟩
  have hb : Ev i, c.d r i ≤ c.K i * c.dt i ∧ c.dt i ≤ c.K i * c.d r i := by
    have he := c.in_order
    internal i
    rw [uIcc_of_le he] at hr
    have hd : |c.t i - r i| ≤ (c.K i)⁻¹ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact (sub_le_sub_left hr.1 _).trans hs
    exact ⟨(c.good i).d_local _ _ hd, (c.good i).d_local _ _ (abs_sub_comm (c.t i) (r i) ▸ hd)⟩
  constructor <;> growth [hb, c.dt_range, c.d_pos r, c.inexpensive]

lemma a_jet (hn : n ≤ Q) (r y) :
    GJetAt (.upto (fun _ => n)) 2 (c.d r) (c.a r) y 1 := by
  have he : Ev i, 0 ≤ c.a r i (y i) ∧ c.a r i (y i) ≤ c.K i :=
    holds_of_all fun i => (c.good i).a_range _ _
  exact ⟨(c.a_high (holds_of_all fun _ => le_rfl) y (Nat.le_succ_of_le hn)).weaken
    (by growth [c.large]), by growth [he, c.inexpensive]⟩

lemma shifted {f : RepresentativeSequence (ℝ → ℝ)} {A z u} (h : c.jet n f (z - u) A) :
    c.jet n (fun i y => f i (y - u i)) z A :=
  h.comp (x := z) (f := fun i y => y - u i) (HAt.id.sub (HAt.const u))

/-- Slow variation on the width scale: this is the gain
for the commutator kernel. -/
lemma a_difference (hn : n ≤ Q) {u : RepresentativeSequence ℝ} (hu : u ≼ c.W) (z) :
    c.jet n (fun i y => c.a c.t i (y - u i) - c.a c.t i y) z c.M⁻¹ := by
  have h := fun y => c.a_high (r := c.t) (holds_of_all fun _ => le_rfl) y (Nat.le_succ_of_le hn)
  refine ⟨((h (z - u)).comp (x := z) (f := fun i y => y - u i)
    (HAt.id.sub (HAt.const u))).sub (h z), ?_⟩
  obtain ⟨r, hr, hW⟩ := c.W_upper
  refine (HAt.lipschitz_segment (x := z) (y := z - u)
    (fun y _ => c.a_high hr y (le_refl (Q + 1)))
    (holds_of_all fun _ => Nat.zero_lt_succ _)
    ((c.d_pos r).mono fun _ h => h.ne')).trans ?_
  rw [sub_right_comm, sub_self, zero_sub]
  growth [hu, hW]

private lemma history_jet (hs : c.Short) (hn : n ≤ Q) (y) :
    c.jet n (fun i => (c.p i).history (c.t i) (c.s i)) y (c.W ^ 2) := by
  by_cases hv : vis = false
  · refine GJetAt.zero.congr (holds_of_all fun i => .of_forall fun z => ?_)
    simp [history, diffusion, (c.good i).zero hv]
  refine (GJetAt.intervalIntegral (g := fun i => (c.p i).diffusion) ?_ ?_).weaken
    (c.W_lower (Bool.eq_true_of_not_eq_false hv))
  · intro k _
    refine holds_of_all fun i => ⟨univ, Filter.univ_mem, ?_⟩
    apply SpatialContDiffOn.mul
    · exact ((c.good i).a_smooth.mono (subset_univ _)).of_le (WithTop.coe_le_coe.mpr le_top)
    · exact cxOn_param (((c.good i).d_cont.comp continuous_fst).pow 2).continuousOn
  · intro r hr
    obtain ⟨hr, hr'⟩ := c.d_short hs r hr
    simpa only [one_mul] using!
      (((c.a_jet hn r y).shrink hr').mul (.const (hr.pow 2)))

private lemma width_sq_jet (hs : c.Short) (hn : n ≤ Q) (y) :
    c.jet n (fun i z => c.width i z ^ 2) y (c.W ^ 2) := by
  refine ((GJetAt.const (c.seed_W.pow 2)).add (c.history_jet hs hn y)).congr ?_
  exact c.in_order.mono fun i h => .of_forall fun _ => (c.good i).width_sq h _

/-- The width jet: high orders used only at short lag. -/
lemma width_jet (hst : c.Start n) (y) : c.jet n c.width y c.W := by
  obtain ⟨h₁, h₂⟩ := c.width_comparable y
  rcases hst.2 with he | hs
  · subst n
    refine gJetAt_upto.mpr ⟨_, _, Growth.refl _, h₁.mag, holds_of_all fun i => ?_⟩
    have hc : Continuous (c.width i) :=
      (c.good i).width_cont continuous_const continuous_const continuous_id
    exact ⟨(show ContDiff ℝ (↑(0 : ℕ)) _ by simpa using hc).contDiffAt, by simp⟩
  · have hj := (c.width_sq_jet hs hst.le y).toHAt.sqrt
      ((c.width_pos y).mono fun _ h => pow_pos h _) (h₂.pow 2)
    have he (i z) : √(c.width i z ^ 2) = c.width i z := Real.sqrt_sq ((c.p i).width_pos ..).le
    simp only [he] at hj
    exact hj.weaken h₁

lemma inverse_jet (hst : c.Start n) (y) :
    c.jet n (fun i z => (c.width i z)⁻¹) y c.W⁻¹ :=
  (c.width_jet hst y).toHAt.inv (c.W_pos.mono fun _ h => h.ne')
    ((c.width_comparable y).2.trans (Growth.self_mag _))

/-! ## Starting estimates at a fixed pair of times

Here we work at any order `n` allowed by `Start`: the input
has the order, and this order is zero unless `Short`. Costs
are expressed using `H`, which can be as bad as
`(seed² + t - s)^(-1/2)` in the viscous case.

The kernel estimates are made with *offset* held fixed:
the kernel jet and input spectral estimate can just multiply,
and the offset integral is estimated absolutely. -/

abbrev offset (k : RepresentativeSequence Kernel)
    (u : RepresentativeSequence ℝ) : RepresentativeSequence (ℝ → ℝ) :=
  fun i y => k i (c.t i, y) (c.s i) (y - u i)

/-- Estimates on kernels of support within radius. -/
structure Rate (k : RepresentativeSequence Kernel) (n : ℕ) (C : RepresentativeSequence ℝ) : Prop where
  compact : Ev i, CompactKernel (k i)
  support : Ev i, ∀ y u, c.radius i < |u| → k i (c.t i, y) (c.s i) (y - u) = 0
  jets : ∀ u, u ≼ c.W → ∀ z, c.jet n (c.offset k u) z (c.W⁻¹ * C)

open Profile

/-- The jet cost includes `H^j`: we are working at kernel index `j`.
For the commutator, we gain `1/M`. -/
lemma jets (hst : c.Start n) (j : ℕ) {u : RepresentativeSequence ℝ} (hu : u ≼ c.W) (z) :
    c.jet n (c.offset (fun i => (c.p i).kernel j) u) z (c.W⁻¹ * c.H ^ j) ∧
    c.jet n (c.offset (fun i => (c.p i).comm j) u) z (c.W⁻¹ * (c.H ^ j * c.M⁻¹)) := by
  let v : RepresentativeSequence (ℝ → ℝ) := fun i y => (c.width i (y - u i))⁻¹
  let b : RepresentativeSequence (ℝ → ℝ) := fun i y => u i * v i y
  let φ : RepresentativeSequence (ℝ → ℝ) := fun i y => iteratedDeriv j (phi (c.K i)) (b i y)
  let δ : RepresentativeSequence (ℝ → ℝ) := fun i y => iteratedDeriv j (flux (c.K i)) (b i y) - φ i y
  have hv : c.jet n v z c.W⁻¹ := c.shifted (c.inverse_jet hst _)
  have hb : c.jet n b z 1 :=
    ((GJetAt.const hu).mul hv).weaken (by growth)
  have hp : c.jet n φ z 1 :=
    (phi_jet c.two_K hb.value j).comp (f := b) (x := z) hb.toHAt
  have hg : c.jet n δ z c.M⁻¹ :=
    (delta_jet c.two_K c.log hb.value j).comp (f := b) (x := z) hb.toHAt

  have scale : c.jet n (fun i y => c.dt i * v i y) z c.H :=
    ((GJetAt.const (Growth.refl _)).mul hv).weaken c.ratio_H
  have factor := hv.mul (scale.pow j)
  constructor
  · have h := factor.mul hp
    rw [mul_one] at h
    refine h.congr (holds_of_all fun i => .of_forall fun y => ?_)
    simp only [offset, kernel, atom, sub_sub_cancel, div_eq_mul_inv]
    rfl
  · -- Combine coefficient variation and profile difference.
    have h₁ := (c.shifted (z := z) (u := u) (c.a_jet hst.le c.t _)).mul hg
    have h₂ := (c.a_difference hst.le hu z).mul hp
    rw [one_mul] at h₁
    rw [mul_one] at h₂
    rw [← mul_assoc]
    refine (factor.mul (h₁.add h₂)).congr (c.in_order.mono fun i he => .of_forall fun y => ?_)
    simp only [offset, Problem.comm, (c.good i).rate_eq he,
      kernel, atom, sub_sub_cancel, div_eq_mul_inv,
      δ, φ, b, v, a, dt, d, width, K]
    ring

lemma rates (hst : c.Start n) (j : ℕ) :
    c.Rate (fun i => (c.p i).kernel j) n (c.H ^ j) ∧
    c.Rate (fun i => (c.p i).comm j) n (c.H ^ j * c.M⁻¹) := by
  have h : Ev i, ∀ y u, c.radius i < |u| →
      (c.p i).kernel j (c.t i, y) (c.s i) (y - u) = 0 ∧
      (c.p i).comm j (c.t i, y) (c.s i) (y - u) = 0 := by
    refine c.in_order.mono fun i he y u hu => (c.good i).kernel_vanish j ?_
    rw [sub_sub_cancel]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ((c.good i).width_compare he (y - u) 0)
        (mul_nonneg zero_le_two (c.good i).K_pos.le)) hu
  exact ⟨⟨holds_of_all fun i => (c.good i).kernel_compact j,
      h.mono (fun _ h y u hu => (h y u hu).1), fun _ hu z => (c.jets hst j hu z).1⟩,
    ⟨holds_of_all fun i => (c.good i).comm_compact j,
      h.mono (fun _ h y u hu => (h y u hu).2), fun _ hu z => (c.jets hst j hu z).2⟩⟩

abbrev Y := c.X / c.M

lemma data (hst : c.Start n) : Soft (c.gauge n) c.f c.Y := by
  have hd : n = 0 ∨ c.dt ≼ c.d c.s :=
    hst.2.imp_right fun h => (c.d_short h _ (holds_of_all fun _ => left_mem_uIcc)).2
  exact ((Soft.of_bounds c.input).vp_le hst.1).vp_rescale (c.d_pos _) hd

/-- From jets to gauge cost: the kernel integrates in offset, and
at fixed offset it is just a pure-vertical multiplier and translation.
Integration length pays for the `W⁻¹` factor in the jets. -/
lemma out_rate (hst : c.Start n) {k : RepresentativeSequence Kernel} {C} (hk : c.Rate k n C) :
    Soft (c.gauge n) (c.out k) (c.Y * C) := by
  let f (i) := piece (k i) (c.t i) (c.s i) (c.f i)
  let A := c.W⁻¹ * C * c.Y
  have h (u : RepresentativeSequence ℝ) (hu : Ev i, |u i| ≤ c.radius i) :
      Soft (c.gauge n) (fun i => f i (u i)) A := by
    have he : u ≼ c.W := by growth [hu, c.radius_le]
    exact c.jet_mul (hk.jets u he) ((c.data hst).pair_vert_shift (fun i => (-u i) • ez))
  obtain ⟨R, hR, hb⟩ := Soft.uniform (f := f) (g := fun i _ => c.gauge n i)
    (s := fun i => {u | |u| ≤ c.radius i}) (a := fun i _ => A i) h
  refine ⟨fun i => 2 * c.radius i * (R i * |A i|), ?_, ?_⟩
  · unfold A
    growth [hR.growth, c.radius_le]
  · obtain ⟨hc, hs, _⟩ := hk
    have hf := c.fits
    have hr := c.radius_pos
    internal i
    exact hf.send_bounds hc hr.le hs hb

/-- Starting estimate. -/
lemma base (hst : c.Start n) (j : ℕ) : c.Est j n (c.Y * c.H ^ j) := by
  obtain ⟨h, h'⟩ := c.rates hst j
  refine ⟨c.out_rate hst h, ?_⟩
  rw [mul_assoc]
  exact c.out_rate hst h'

/-! ## Single-pair conclusion

We transfer order to and from the kernel index.
-/

lemma est_two {Y} :
    c.Est 0 Q Y ↔ c.Est 0 (Q - 2) Y ∧ c.Est 1 (Q - 2) Y ∧ c.Est 2 (Q - 2) Y := by
  have := c.order
  have hr := c.est_succ (n := Q - 2 + 1) (j := 0) (Y := Y) (by omega)
  rw [show Q - 2 + 1 + 1 = Q by omega] at hr
  rw [hr, c.est_succ (by omega), c.est_succ (by omega)]
  exact and_assoc.trans (and_congr_right fun _ => and_iff_right_of_imp And.left)

/-- Output order Q. When short:
for initial data, directly. For source data (input order Q-2 in
the viscous case), also use estimates up to kernel index 2,
paying via the singular loss.
Long: raise from output order zero, as we can afford any fixed index. -/
lemma est : c.Est 0 Q (c.Y * c.loss) := by
  by_cases hs : c.Short
  case neg =>
    have hst : c.Start 0 := ⟨Nat.zero_le _, Or.inl rfl⟩
    apply c.est_raise le_rfl
    intro j
    refine (c.base hst j).mono ((Growth.refl _).mul (.trans ?_ c.one_loss))
    simpa only [one_pow] using (c.H_long hs).pow j
  by_cases hv : vis = true ∧ src = true
  case neg =>
    have hst : c.Start Q := by
      refine ⟨?_, Or.inr hs⟩
      unfold inputOrder rhsOrder
      split_ifs <;> first | exact le_rfl | exact (hv ⟨by assumption, by assumption⟩).elim
    refine (c.base hst 0).mono ((Growth.refl _).mul ?_)
    simpa only [pow_zero] using c.one_loss
  have hst : c.Start (Q - 2) := ⟨by simp [inputOrder, rhsOrder, hv.1, hv.2], Or.inr hs⟩
  have low {j} (hj : c.H ^ j ≼ c.H ^ 2) : c.Est j (Q - 2) (c.Y * c.loss) :=
    (c.base hst j).mono ((Growth.refl _).mul (hj.trans (c.H_loss hv.1 hv.2)))
  exact c.est_two.mpr
    ⟨low (by growth [c.one_H]), low (by growth [c.one_H]), low (Growth.refl _)⟩

/-- The output order estimate for index 0 gives the commutator estimate
even at index 2 (the one we needed), since that is only required
at output order Q-2 in the viscous case. -/
lemma comm_est :
    Soft (c.gauge (rhsOrder Q vis)) (c.T 2) (c.Y * c.loss * c.M⁻¹) := by
  cases vis with
  | false => exact c.T_inviscid rfl _ _
  | true => exact (c.est_two.mp c.est).2.2.2

/-- Pay the soft bounds to the `Rows` budget. -/
lemma finish :
    Ev i,
      (c.gauge Q i).Bounds (c.S 0 i) (c.X i / (c.p i).price * c.loss i) ∧
      (c.gauge (rhsOrder Q vis) i).Bounds (c.T 2 i) (c.Y i / (c.p i).price * c.loss i) := by
  have hp : Ev i, 0 < (c.p i).price := holds_of_all fun i => (c.good i).price_pos
  have he : (fun i => (c.p i).price) ≼ 1 := by
    unfold price; growth [c.inexpensive]
  refine holds_and.mpr ⟨c.est.1.bounds ?_ ?_, c.comm_est.bounds ?_ ?_⟩
  all_goals
    growth [hp, he, c.large, c.M_pos, c.loss_pos, c.pos]

theorem rows (p : RepresentativeSequence (Problem Q vis)) (hg : ∀ i, (p i).Good)
    (hK : (fun i => (p i).K) ≼ 1) (hM : (1 : RepresentativeSequence ℝ) ≺ fun i => (p i).M) :
    Ev i, (p i).Rows src := by
  simp only [Rows, holds_all, holds_imp]
  intro t s hlag X hX f hf
  exact finish (Q := Q) (vis := vis) (src := src) ⟨p, hg, hK, hM, t, s, hlag, X, hX, f, hf⟩

theorem approx (p : RepresentativeSequence (Problem Q vis)) (hg : ∀ i, (p i).Good)
    (hK : (fun i => (p i).K) ≼ 1) (hM : (1 : RepresentativeSequence ℝ) ≺ fun i => (p i).M) :
    Ev i, ∃ u, (p i).Approx u := by
  have hr : Ev i, ∀ src, (p i).Rows src := holds_all_fin.mpr fun _ => rows p hg hK hM
  have hpos : Ev i, 0 < (p i).M := holds_of_all fun i => (hg i).M_pos
  have hp : Ev i, (p i).price ≤ (p i).M := by
    unfold price; growth [hK, hM, hpos]
  internal i [hp, hr]
  exact Step.approx (hg i) ((hg i).step_of_rows hp hr)

end Scene
end Estimates

/-- Nonlinear spectral-gauge solver to exponential accuracy.
The power separation `C` is allowed to depend on the desired regularity order. -/
public theorem approx (Q : ℕ) (vis : Bool) :
    ∃ C : ℕ, ∀ p : Problem Q vis, p.K ^ C ≤ p.M → p.Good → ∃ u, p.Approx u := by
  refine polynomial Problem.K Problem.M (fun _ h => h.two_K) ?_
  intro scale p hg hK hM
  apply Scene.approx p hg hK
  rw [← scalePower_zero]
  exact (smaller_scalePower zero_lt_one).trans_growth (ceil_growth hM).2

end VorticityPreparation.VortexLayer.Solver

end

end OAI.MathematicalPhysics.NavierStokes
