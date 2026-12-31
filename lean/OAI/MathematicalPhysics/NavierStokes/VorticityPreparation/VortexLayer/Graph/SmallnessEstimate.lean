module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Near.SpectralEstimateOfNearOperator
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalLift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.CoefficientsInGraphStateEquation
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Smallness estimate for graph coefficients

We check the polynomial estimates **once**, in a general gauge, to
use both for the spectral gauges and for local bounds (also secants).

See `Test.coeff_est`. We can subtract a leading vertical diffusion.
Besides the vertical diffusion directions, everything in the expressions
has at least one of:

* a velocity or its derivative (supplied in dimensionless units);
* a diffusion coefficient, used in *frame units*, not at the tiny vertical
  differentiation length.

These are assumed small, bounded by `η/c` up to inexpensive losses.
This suffices also for the longitude forcing (weighted by c). Finally,
for vertical diffusion, if requested we rescale to a longer length;
if subtracting a nonzero leading vertical diffusion, we use slow
variation of geometry (and smallness of the longitude correction
in unweighted units).

This calculation works unchanged for the optional fixed units
(case without longitude forcing).

-/

open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped FastVector

namespace VorticityPreparation.VortexLayer.Graph

open Spec

/-!
## Elementary scale budget for graph estimates

The assumptions have a separation exponent C that can be chosen
last. We fix a unit of loss `K = M^.001` and make the geometric and
fixed costs (including those depending on the spectral order) small
even on this scale. All estimates here are quantitative over ℝ.

* `Setup.Basic` pays fixed costs.
* `Setup.Ready` also covers the costs and separation hypotheses of
  the spectral gauge estimates.
* They follow from the initial scale assumptions for all sufficiently
  large choices of exponent.

-/

section

namespace Setup

variable (p : Setup)

/-- A unit of affordable cost. -/
def fee := p.M ^ (0.001 : ℝ)

/-- All fixed costs absorbed. -/
structure Basic : Prop extends p.OK 100000000 where
  stretch_le : ‖stretch‖ ≤ p.fee
  read_le : Principal.readerCost ≤ p.fee

/-- A gauge with two pairings. The inner one controls secants,
the outer one is used for Lipschitz estimates. -/
def spec (w : Weight) (d : ℝ) (q : ℕ) (a : ℝ) :=
  ((Vert w d q).pair p.s).pair a

abbrev slice (t : ℝ) : Slice := ⟨p.toFrame, t⟩

variable {p} {C : ℕ}

namespace OK

variable (h : p.OK C)

include h

lemma start : p.t₀ ∈ p.I := ⟨le_rfl, h.time⟩

lemma M_one : 1 ≤ p.M := (h.scales _ h.start).M_one

lemma GZ : 1 ≤ p.G ∧ p.G ≤ p.Z := ⟨h.one, h.Z_G⟩

lemma EZ : 2 ≤ p.E ∧ p.E ≤ p.Z := ⟨h.ρ_ok.two, h.Z_E⟩

lemma Z_two : 2 ≤ p.Z := h.EZ.1.trans h.EZ.2

lemma B_pos : 0 < p.B := h.B_pos_of_mem h.start

lemma mono {C' : ℕ} (hC : C' ≤ C) : p.OK C' :=
  { h with
    large := (Nat.cast_le.mpr hC).trans h.large
    sep := (pow_le_pow_right₀ (one_le_two.trans h.Z_two) hC).trans h.sep }

lemma fee_pow (a : ℕ) (hC : a * 1000 ≤ C) :
    p.Z ^ a ≤ p.fee := by
  have h₁ := (h.mono hC).sep
  rw [pow_mul] at h₁
  have h₂ := one_le_pow₀ (one_le_two.trans h.Z_two) (n := a)
  unfold fee
  trop [h₁, h₂]

lemma fee_le : p.fee ^ 1000 ≤ p.M := by unfold fee; trop [h.M_one]

lemma Z_fee (hC : 1000 ≤ C) : p.Z ≤ p.fee := by
  simpa only [pow_one] using h.fee_pow 1 hC

end OK

namespace Basic

variable (h : p.Basic)

include h

lemma E_big : 100000000 ≤ p.E := h.large

lemma Z_big : 100000000 ≤ p.Z := h.E_big.trans h.Z_E

lemma Z_fee : p.Z ≤ p.fee := h.toOK.Z_fee (by decide)

lemma fee_big : 100000000 ≤ p.fee := h.Z_big.trans h.Z_fee

lemma two : 2 ≤ p.fee := h.Z_two.trans h.Z_fee

lemma purse : 2 ≤ p.fee ∧ p.fee ^ 1000 ≤ p.M := ⟨h.two, h.fee_le⟩

lemma fee_M : p.fee ≤ p.M := by pay [h.purse]

lemma M_two : 2 ≤ p.M := h.two.trans h.fee_M

lemma Z_allow : p.Z ^ 100 ≤ p.fee := h.fee_pow _ (by decide)

lemma V_exp : p.V ≤ Real.exp (p.E / 1000) := by
  have e : Real.sqrt p.E ≤ p.E / 1000 := by pay [h.E_big]
  exact (Real.log_le_iff_le_exp (h.scales _ h.start).V_pos).mp (h.logV.trans e)

lemma M_exp : p.M ≤ Real.exp (p.E / 1000) :=
  (h.scales _ h.start).M_le.trans h.V_exp

end Basic

/-! ### Getting the budgets -/

lemma eventually_large (x : ℝ) : ∀ᶠ C : ℕ in atTop, ∀ {p : Setup}, p.OK C → x ≤ p.E := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  filter_upwards [eventually_ge_atTop n] with C hC p hp
  exact (hn.trans (Nat.cast_le.mpr hC)).trans hp.large

lemma eventually_afford (x : ℝ) : ∀ᶠ C : ℕ in atTop, ∀ {p : Setup}, p.OK C → x ≤ p.fee := by
  filter_upwards [eventually_ge_atTop 1000, eventually_large x] with C hC hx p hp
  exact ((hx hp).trans hp.Z_E).trans (hp.Z_fee hC)

lemma eventually_basic : ∀ᶠ C : ℕ in atTop, ∀ {p : Setup}, p.OK C → p.Basic := by
  filter_upwards [eventually_ge_atTop 100000000,
      eventually_afford ‖stretch‖, eventually_afford Principal.readerCost] with C hC h₁ h₂ p hp
  exact ⟨hp.mono hC, h₁ hp, h₂ hp⟩

/-- Budget for working in a particular spectral gauge. -/
structure Ready (p : Setup) (σ : ℝ) (w : Weight) (q : ℕ) : Prop extends p.Basic where
  loss : 2 * (2 * 2 ^ (q + 1)) ≤ p.fee
  evaluation : ∃ e, EvalCriterion (max 2 σ) q e ∧
    EvalSep e w (p.Z ^ 100) ∧ (p.Z ^ 100) ^ e ≤ p.fee
  cap : w.cap ≤ p.Z
  kernel : ∃ n : ℕ, (∀ i : Near.Input q, i.Z ^ n ≤ i.N → i.Good) ∧
    Allows w (p.Z ^ n) ∧ p.Z ^ n ≤ p.fee
  accurate : TailBS.C ≤ p.E

lemma Ready.spec_loss {σ : ℝ} {w : Weight} {q : ℕ} (h : p.Ready σ w q)
    (d a : ℝ) : (p.spec w d q a).loss ≤ p.fee := by
  rw [spec, Gauge.pair_loss, Gauge.pair_loss, vert_loss]
  exact h.loss

variable [KernelTheory]

lemma eventually_ready (σ : ℝ) (q : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {p : Setup}, p.OK C →
      ∀ {w : Weight}, w.cap ≤ p.Z → Allows w (p.Z ^ C) → p.Ready σ w q := by
  obtain ⟨e, _, eval⟩ := EvalAux.criterion (max 2 σ) q
  obtain ⟨n, kernel⟩ := Near.gauge_bound q
  filter_upwards [eventually_basic, eventually_afford (2 * (2 * 2 ^ (q + 1))),
      eventually_ge_atTop ((100 * e) * 1000), eventually_ge_atTop (n * 1000),
      eventually_large TailBS.C] with C h₁ h₂ he hn ha p hp w hc hw
  have hZ := one_le_two.trans hp.Z_two
  have hz : p.Z ≤ p.Z ^ 100 := le_self_pow₀ hZ (by decide)
  have hne : n ≤ C := by omega
  have he' : 100 * e ≤ C := by omega
  exact
    { h₁ hp with
      loss := h₂ hp
      evaluation := ⟨e, eval, ⟨hp.Z_two.trans hz, hc.trans hz, hw.mono (by
        rw [← pow_mul]; exact pow_le_pow_right₀ hZ he')⟩,
        by rw [← pow_mul]; exact hp.fee_pow _ he⟩
      cap := hc
      kernel := ⟨n, kernel, hw.mono (pow_le_pow_right₀ hZ hne), hp.fee_pow _ hn⟩
      accurate := ha hp }

lemma eventually_trivial (σ : ℝ) :
    ∀ᶠ C : ℕ in atTop, ∀ {p : Setup}, p.OK C → p.Ready σ Weight.trivial 0 := by
  filter_upwards [eventually_ready σ 0] with C hC p hp
  exact hC hp (by change 0 ≤ p.Z; pay [hp.Z_two]) (fun _ _ => zero_le_one)

end Setup

/-! ### More scale inequalities -/

namespace Setup

open VortexLayer.Window

/-- Largest diffusion length in frame units, up to geometric factors. -/
def τ (p : Setup) (t : ℝ) := p.unit t / p.V

namespace Basic

variable {p : Setup} (h : p.Basic) {t : ℝ} (ht : t ∈ p.I)

include h ht

lemma d_le : p.d t ≤ p.span t :=
  (h.scales _ ht).vert_le (vis := true) (by intro he; cases he)

lemma τ_range : 0 < p.τ t ∧ p.c t * p.τ t ≤ (p.M ^ 100)⁻¹ := by
  have s := h.scales _ ht
  unfold τ
  exact ⟨div_pos s.unit_pos s.V_pos, by trop [s.c_one, s.M_one, s.V_one, s.viscosity]⟩

lemma b_large : (p.b t)⁻¹ ≤ p.V := by
  unfold Frame.b
  split <;> rw [inv_inv]
  exact (h.scales _ ht).R_le

lemma rate_range : 0 < (p.slice t).rate ∧ (p.slice t).rate ≤ 1 := by
  have s := h.scales _ ht
  unfold Slice.rate
  exact ⟨inv_pos.mpr (mul_pos s.V_pos s.b_pos), by trop [s.V_one, s.b_pos, h.b_large ht]⟩

lemma A_le : ‖(p.slice t).A‖ ≤ p.unit t * p.b t := by
  have s := h.scales _ ht
  rw [Slice.A, norm_smul]
  trop [s.norm_up, s.b_pos]

lemma A_range : ‖(p.slice t).A‖ ≤ 1 := (h.A_le ht).trans (h.scales _ ht).unit_mul_b_le

lemma A_rate : ‖(p.slice t).A‖ * (p.slice t).rate ≤ p.τ t := by
  have s := h.scales _ ht
  unfold Slice.rate τ
  trop [s.V_one, s.b_pos, s.unit_one, h.A_le ht]

lemma d_one : p.d t ≤ 1 :=
  (h.d_le ht).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (h.scales _ ht).R_one))

lemma c_le : p.c t ≤ p.V := by
  have s := h.scales _ ht
  unfold Frame.c
  split
  · exact s.V_one
  trop [s.R_one, s.R_le]

end Basic
end Setup

/-! ### Paired gauge operations -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s A B : ℝ} {f : Bool → E}

variable {p : Setup} {w : Weight} {d a : ℝ} {q : ℕ}

lemma Both.spec (h : Both p.s f A A) :
    (p.spec w d q a).Bounds (fun x => f x.2.1) A := by
  have h₁ : ((Vert w d q).pair p.s).Bounds (fun x => f x.1) A :=
    Gauge.pair_iff.mpr ⟨fun i => ((Vert w d q).const _).mono (h.1 i),
      ((Vert w d q).const _).mono h.2⟩
  exact h₁.pair a

lemma spec_both {g : Twice → E} (h : (p.spec w d q a).Bounds g A) (x : R3) :
    Both p.s (fun i => g (false, i, x)) A A := by
  unfold Setup.spec at h
  exact (h.face false).both x

private lemma pair_switch {D : Type} {g : Gauge D} {f : Bool → Bool × D → E}
    (h : ∀ i, (g.pair s).Bounds (f i) A)
    (hd : (g.pair s).Bounds (fun x => s • (f true x - f false x)) A) :
    (g.pair s).Bounds (fun x => f x.1 x) (A + A) :=
  Gauge.pair_iff.mpr ⟨fun i => ((h i).face i).mono (le_add_of_nonneg_right hd.nonneg),
    ((h true).delta.add (hd.face false)).congr fun _ => by
      rw [← smul_add, sub_add_sub_cancel]⟩

/-- If we want data depending on the inner toggle, it suffices to bound
using constant data at either setting and to bound their magnified difference. -/
lemma spec_switch {f : Bool → Twice → E}
    (h : ∀ i, (p.spec w d q a).Bounds (f i) A)
    (hd : (p.spec w d q a).Bounds (fun x => p.s • (f true x - f false x)) A) :
    (p.spec w d q a).Bounds (fun x => f x.2.1 x) (A + A) := by
  unfold Setup.spec at *
  exact Gauge.pair_iff.mpr
    ⟨fun i => pair_switch (fun j => (h j).face i) (hd.face i),
     pair_switch (fun j => (h j).delta) (hd.delta.congr fun x => by
       rw [← smul_sub, sub_sub_sub_comm, smul_comm, smul_sub a])⟩

/-! ### Further elementary bounds in any gauge -/

variable {I F H : Type} {g : Gauge I}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma fstG {u : I → E × F} (h : g.Bounds u A) :
    g.Bounds (fun i => (u i).1) A :=
  h.map_one _ (ContinuousLinearMap.norm_fst_le ℝ E F)

lemma sndG {u : I → E × F} (h : g.Bounds u A) :
    g.Bounds (fun i => (u i).2) A :=
  h.map_one _ (ContinuousLinearMap.norm_snd_le ℝ E F)

lemma isoG {u : I → E} (L : E ≃ₗᵢ[ℝ] F) (h : g.Bounds u A) :
    g.Bounds (fun i => L (u i)) A :=
  h.map_one _ L.toLinearIsometry.norm_toContinuousLinearMap_le

lemma flipG {u : I → R3 →L[ℝ] Mat 3 3} (h : g.Bounds u A) :
    g.Bounds (fun i => (u i).flip) A :=
  isoG (E := R3 →L[ℝ] Mat 3 3) (F := R3 →L[ℝ] Mat 3 3)
    (ContinuousLinearMap.flipₗᵢ ℝ R3 R3 R3) h

lemma compG {u : I → F →L[ℝ] H} {v : I → E →L[ℝ] F}
    (hu : g.Bounds u A) (hv : g.Bounds v B) :
    g.Bounds (fun i => (u i).comp (v i)) (g.loss * A * B) :=
  hu.bilin_one hv (ContinuousLinearMap.compL ℝ E F H)
    (ContinuousLinearMap.norm_compL_le ..)

lemma transpG {u : I → Mat 3 3} (h : g.Bounds u A) :
    g.Bounds (fun i => transp (u i)) A :=
  h.map_one (transpCLM ℝ) norm_transpCLM_le

lemma scaleG {u : I → R3} {r : ℝ} (h : g.Bounds u A) (hr : |r| ≤ 1) :
    g.Bounds (fun i => vertScale r (u i)) A :=
  h.map_one (vertScale r) ((norm_vertScale_le r).trans (max_le le_rfl hr))

lemma zG {u : I → R3} (h : g.Bounds u A) :
    g.Bounds (fun i => (u i) 2) A :=
  h.map_one (EuclideanSpace.proj 2) (norm_euc_proj_le 2)

lemma putG {u : I → R3} {v : I → ℝ} (hu : g.Bounds u A) (hv : g.Bounds v B) :
    g.Bounds (fun i => put (hor (u i)) (v i)) (A + B) := by
  have h : g.Bounds (fun i => v i • ez) B :=
    hv.map_one (ContinuousLinearMap.toSpanSingleton ℝ ez) (by simp)
  exact ((scaleG hu (by simp : |(0 : ℝ)| ≤ 1)).add h).congr fun _ => by
    apply coord_ext <;> simp

lemma sumG {u : Fin 3 → I → E} (h : ∀ j, g.Bounds (u j) A) :
    g.Bounds (fun i => ∑ j, u j i) (3 * A) :=
  (g.sum (fun j _ => h j)).mono (by simp)

lemma piG {u : Fin 3 → I → E} (h : ∀ j, g.Bounds (u j) A) :
    g.Bounds (fun i j => u j i) (3 * A) :=
  (sumG fun j => (h j).map_one _
    (ContinuousLinearMap.norm_single_le_one ℝ (fun _ : Fin 3 => E) j)).congr fun i =>
      Finset.univ_sum_single (fun j => u j i)

end

/-! ## Algebra estimates -/

open scoped Principal.Fast

namespace Slice

variable (s : Slice)

def ray (i : Fin 3) (x : R3) := s.C x (unitVec i)

lemma D_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (u : R3 → F) : s.D (a • u) = a • s.D u := by
  funext x
  rw [Pi.smul_apply, D, fderiv_const_smul_field]
  rfl

lemma D_noise (r : ℝ) (i : Fin 3) (x : R3) :
    s.D (s.noise r i) x = (r * s.rate) • s.D (s.ray i) x :=
  congrFun (s.D_smul (r * s.rate) (s.ray i)) x

lemma DD_noise (r : ℝ) (i : Fin 3) (x : R3) :
    s.D (s.D (s.noise r i)) x = (r * s.rate) • s.D (s.D (s.ray i)) x := by
  change s.D (s.D ((r * s.rate) • s.ray i)) x = _
  rw [D_smul, D_smul, Pi.smul_apply]

end Slice

namespace Setup

variable (p : Setup) (t : ℝ) {ι : Type} (g : Gauge ι)
  (x y : ι → R3) (r : ι → ℝ) (u : ι → GS) (β : ι → Vel)
  (v : Bool) (d n η : ℝ)

local notation "sl" => p.slice t
local notation "K" => p.fee
local notation "ε" => η / p.c t

/-- Bounds for the geometric inputs. `x` is the graph variable and
`y` the flat argument. -/
structure Gear : Prop where
  C : g.Bounds (fun j => (sl).C (y j)) (K ^ 4)
  C_close : g.Bounds (fun j => (sl).C (y j) - (sl).C (p.pole (x j 2))) ((p.M ^ 80)⁻¹)
  DC : g.Bounds (fun j => (sl).D (sl).C (y j)) (K ^ 4)
  ray₁ (i : Fin 3) : g.Bounds (fun j => (sl).D ((sl).ray i) (y j)) (K ^ 4)
  ray₂ (i : Fin 3) : g.Bounds (fun j => (sl).D ((sl).D ((sl).ray i)) (y j)) (K ^ 4)

/-- Criteria for a coefficient bound. `v` requests subtraction of
leading diffusion and `d` a rescaling of vertical directions.
`n` can be zero to turn off viscosity altogether.
`η` measures the size of the inputs. -/
structure Test : Prop extends p.Basic, p.Gear t g x y where
  mem : t ∈ p.I
  loss : g.loss ≤ K
  state : g.Bounds u (p.M ^ 2)
  vel : g.Bounds β ε
  d_le : |d| ≤ 1
  root : g.Bounds r n
  n_le : n ≤ 2
  paid : n * p.τ t ≤ ε
  η_nn : 0 ≤ η
  η_le : η ≤ 1
  vertical : g.Bounds (fun j => d * r j - (if v then 1 else 0)) η
  reserve : v = true → (p.M ^ 60)⁻¹ ≤ η

namespace Test

variable {p t g x y r u β v d n η} (h : p.Test t g x y r u β v d n η)
include h

lemma cash : 2 ≤ K ∧ 1 ≤ g.loss ∧ g.loss ≤ K :=
  ⟨h.two, g.one_le_loss, h.loss⟩

lemma rad : 1 ≤ p.c t := (h.scales _ h.mem).c_one

lemma rates : 0 < (sl).rate ∧ (sl).rate ≤ 1 := h.rate_range h.mem

lemma n_range : 0 ≤ n ∧ n ≤ 2 := ⟨h.root.nonneg, h.n_le⟩

lemma eps : 0 ≤ ε ∧ ε ≤ 1 :=
  ⟨h.vel.nonneg, by trop [h.rad, h.η_nn, h.η_le]⟩

/-! ### The drifts -/

lemma driftVel :
    g.Bounds (fun j => (sl).driftVel (y j) (β j)) (K ^ 20 * ε) := by
  have h₁ := h.C.clm_apply (fstG h.vel)
  have h₂ := ((flipG h.DC).clm_apply (fstG h.vel)).add (compG h.C (sndG h.vel))
  have h₃ := (compG (g.const (sl).A) h₂).map_le stretch h.stretch_le
  exact (h₁.prod (h₂.prod h₃)).mono (by pay [h.cash, h.A_range h.mem, h.eps])

variable (i : Fin 3)

lemma beam :
    g.Bounds (fun j => (sl).ray i (y j)) (K ^ 5) :=
  (h.C.clm_apply ((g.const (unitVec i : R3)).mono (norm_unitVec i).le)).mono
    (by pay [h.cash])

/-- Budget for noise fields and their first two frame derivatives. Small
after applying A. -/
def flux (p : Setup) (t n : ℝ) := p.fee ^ 10 * n * (p.slice t).rate

lemma flux_range : 0 ≤ flux p t n ∧ flux p t n ≤ K ^ 11 := by
  unfold flux
  constructor <;> pay [h.cash, h.n_range, h.rates]

lemma A_flux : ‖(sl).A‖ * flux p t n ≤ K ^ 10 * ε := by
  unfold flux
  pay [h.cash, h.n_range, h.rates, h.A_rate h.mem, h.paid]

lemma noise_budget {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → F} (hf : g.Bounds f (K ^ 5)) :
    g.Bounds (fun j => (r j * (sl).rate) • f j) (flux p t n) :=
  ((h.root.mul (g.const (sl).rate)).smul hf).mono (by
    unfold flux
    pay [h.cash, h.n_range, h.rates])

lemma noise₁ :
    g.Bounds (fun j => (sl).D ((sl).noise (r j) i) (y j)) (flux p t n) :=
  (h.noise_budget ((h.ray₁ i).mono (by pay [h.two]))).congr
    fun _ => ((sl).D_noise ..).symm

lemma noise₂ :
    g.Bounds (fun j => (sl).D ((sl).D ((sl).noise (r j) i)) (y j)) (flux p t n) :=
  (h.noise_budget ((h.ray₂ i).mono (by pay [h.two]))).congr
    fun _ => ((sl).DD_noise ..).symm

lemma Y : g.Bounds (fun j => (sl).Y (r j) (y j) i) (K ^ 10 * ε) :=
  ((h.noise_budget (h.beam i)).map (sl).A).mono h.A_flux

lemma AY' :
    g.Bounds (fun j => (sl).A.comp ((sl).D ((sl).noise (r j) i) (y j))) (K ^ 11 * ε) :=
  (compG (g.const (sl).A) (h.noise₁ i)).mono
    (by pay [h.cash, h.flux_range, h.A_flux, h.eps])

lemma noiseStretch :
    g.Bounds (fun j => (sl).noiseStretch (r j) (y j) i) (K ^ 12 * ε) :=
  ((h.AY' i).map_le stretch h.stretch_le).mono (by pay [h.two, h.eps])

lemma driftSq :
    g.Bounds (fun j => (sl).driftSq (r j) (y j) i) (K ^ 40 * ε) := by
  have h₁ := (h.noise₁ i).clm_apply (h.Y i)
  have h₂ := ((flipG (h.noise₂ i)).clm_apply (h.Y i)).add
    (compG (h.noise₁ i) (h.AY' i))
  have h₃ := ((compG (g.const (sl).A) ((h.noise₂ i).clm_apply (h.Y i))).map_le
    stretch h.stretch_le).add (compG (h.noiseStretch i) (h.noiseStretch i))
  exact (h₁.prod (h₂.prod h₃)).mono
    (by pay [h.cash, h.flux_range, h.A_range h.mem, h.eps])

lemma drift :
    g.Bounds (fun j => (sl).drift (r j) (y j) (β j)) (K ^ 50 * ε) :=
  ((sumG h.driftSq).sub h.driftVel).mono (by pay [h.cash, h.eps])

local notation "a" => (fun j => Slice.drift sl (r j) (y j) (β j))

lemma speed :
    g.Bounds (fun j => (sl).speed (a j)) (K ^ 51 * ε) := by
  have hz : g.Bounds (fun j => if p.fast then (a j).1 2 else 0) (K ^ 50 * ε) := by
    cases hf : p.fast
    · exact g.zero.mono h.drift.nonneg
    · exact zG (fstG h.drift)
  exact (putG ((fstG h.drift).map_one _ (h.A_range h.mem)) hz).mono
    (by pay [h.two, h.eps])

lemma lonTerm :
    g.Bounds (fun j => (sl).lonTerm (a j)) (K ^ 60 * η) := by
  unfold Slice.lonTerm
  by_cases hf : (sl).f.fast = true
  · simp_rw [ite_eq_left hf]
    exact g.zero.mono (by pay [h.two, h.η_nn])
  simp_rw [ite_eq_right hf]
  have h₁ := zG ((fstG h.drift).map_one _ (h.A_range h.mem))
  have h₂ := (transpG (compG (g.const (sl).A) (fstG (sndG h.drift)))).clm_apply (g.const ez)
  have h₃ := (g.zero.prod (g.zero.prod (h₁.prod h₂))).map_le GS.packL GS.norm_packL_le
  exact (h₃.csmul (p.c t)).mono
    (by pay [h.cash, h.rad, h.η_nn, h.A_range h.mem, norm_ez])

lemma lower :
    g.Bounds (fun j => (sl).lower (a j) (u j)) (K ^ 70 * p.M ^ 2 * η) :=
  (((sndG (sndG h.drift)).clm_apply h.state).add h.lonTerm).mono
    (by pay [h.cash, h.rad, h.η_nn, h.M_one])

/-! ### Vertical part

At the differentiation scale for the estimate, vertical diffusion
directions are not small. But they are almost independent of the horizontal
variable: the change `J` is near identity, and the geometric matrix `C`
is close to its value at the pole.
-/

lemma J_error :
    g.Bounds (fun j => p.J t (u j) - 1) ((p.M ^ 80)⁻¹) := by
  unfold Frame.J
  cases hf : p.fast
  · simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel_left]
    have hj := h.state.map_one GS.j GS.norm_j_le
    have ho := (g.const ez).bilin_one hj (outerCLM ℝ) norm_outerCLM_le
    exact (ho.csmul (p.c t)⁻¹).mono (by
      pay [h.cash, h.purse, norm_ez, (h.scales _ h.mem).c_large hf])
  · simp only [↓reduceIte, sub_self]
    exact g.zero.mono (by pay [h.M_one])

lemma tilted_change :
    g.Bounds (fun j => p.J t (u j) ((sl).ray i (y j)) - (sl).ray i (y j))
      ((p.M ^ 70)⁻¹) :=
  (h.J_error.clm_apply (h.beam i)).mono (by pay [h.cash, h.purse])

lemma tilted :
    g.Bounds (fun j => p.J t (u j) ((sl).ray i (y j))) (K ^ 6) :=
  (((h.tilted_change i).add (h.beam i)).congr (fun _ => sub_add_cancel ..)).mono
    (by pay [h.purse])

lemma v_change :
    g.Bounds (fun j =>
      (if v then 1 else 0) * p.J t (u j) ((sl).ray i (y j)) 2 -
        p.leadingQ v t (x j 2) i) η := by
  unfold Window.leadingQ
  by_cases hv : v = true
  · simp_rw [ite_eq_left hv, one_mul]
    have hr : g.Bounds (fun j => (sl).ray i (y j) - (sl).ray i (p.pole (x j 2)))
        ((p.M ^ 70)⁻¹) :=
      (h.C_close.clm_apply (g.const (unitVec i))).mono
        (by pay [h.cash, h.purse, (norm_unitVec i : ‖(unitVec i : R3)‖ = 1)])
    exact (zG (((h.tilted_change i).add hr).congr (fun _ => sub_add_sub_cancel ..))).mono
      (by pay [h.purse, h.reserve hv])
  · simp_rw [ite_eq_right hv, zero_mul, sub_zero]
    exact g.zero.mono h.η_nn

lemma v_part :
    g.Bounds (fun j => d * r j * p.J t (u j) ((sl).ray i (y j)) 2 -
        p.leadingQ v t (x j 2) i) (K ^ 10 * η) := by
  have hv := (h.vertical.mul (zG (h.tilted i))).add (h.v_change i)
  exact (hv.mono (by pay [h.cash, h.η_nn])).congr fun _ => by
    rw [sub_mul, sub_add_sub_cancel]

lemma dir :
    g.Bounds (fun j =>
      vertScale d ((sl).dir (r j) (y j) (u j) i) -
        p.leadingQ v t (x j 2) i • ez) (K ^ 20 * η) := by
  have hboth := putG (h.Y i) (h.v_part i)
  refine (hboth.mono (by pay [h.two, h.rad, h.η_nn])).congr fun j => ?_
  apply coord_ext
  · simp [Slice.dir]
  · simp [Slice.dir, Slice.ray, mul_assoc]

/-- Master coefficient estimate. -/
theorem coeff_est :
    g.Bounds (fun j =>
      ((sl).coeff (r j) (y j) (u j) (β j)).rescale d - p.leading v t (x j))
      (p.M ^ 4 * η) := by
  have hm := piG (fun i => (h.dir i).prod ((h.noiseStretch i).csmul 2))
  have hc := h.lower.prod ((scaleG h.speed h.d_le).prod hm)
  refine (hc.mono (by pay [h.purse, h.rad, h.η_nn])).congr fun j => ?_
  simp only [Principal.rescale, Window.leading, Slice.coeff,
    Principal.zeroth, Principal.drift, Principal.dir, Principal.cross,
    Prod.mk_sub_mk, Pi.sub_def, sub_zero]

end Test
end Setup

/-! ### Additivity in the velocity terms -/

lemma leading_false (p : Window) (t : ℝ) (x : R3) :
    p.leading false t x = 0 := by
  simp only [Window.leading, Window.leadingQ, Bool.false_eq_true, ↓reduceIte, zero_smul]
  rfl

lemma rescale_one (c : Principal) : c.rescale 1 = c := by
  simp only [Principal.rescale, vertScale_one, one_apply_eq_self]
  rfl

namespace Slice

variable (s : Slice)

lemma driftVel_add (x : R3) (β γ : Vel) :
    s.driftVel x (β + γ) = s.driftVel x β + s.driftVel x γ := by
  simp only [driftVel, Prod.fst_add, Prod.snd_add]
  rw [map_add, map_add, ContinuousLinearMap.comp_add, add_add_add_comm,
    ContinuousLinearMap.comp_add, map_add]
  rfl

lemma driftSq_zero (x : R3) (i : Fin 3) : s.driftSq 0 x i = 0 := by
  have hd : s.D (s.noise 0 i) x = 0 := by rw [D_noise, zero_mul, zero_smul]
  have hy : s.Y 0 x i = 0 := by simp [Y, noise]
  simp [driftSq, noiseStretch, hd, hy]

lemma drift_add (r : ℝ) (x : R3) (β γ : Vel) :
    s.drift r x (β + γ) = s.drift r x β + s.drift 0 x γ := by
  simp only [drift, driftVel_add, driftSq_zero, Finset.sum_const_zero, zero_sub,
    ← sub_eq_add_neg, sub_add_eq_sub_sub]

lemma lonTerm_add (a b : Drift) :
    s.lonTerm (a + b) = s.lonTerm a + s.lonTerm b := by
  unfold lonTerm
  split
  · rw [add_zero]
  · rw [← smul_add, GS.add_pack]
    simp only [Prod.fst_add, Prod.snd_add, map_add, PiLp.add_apply,
      ContinuousLinearMap.comp_add, ← transpCLM_apply, add_apply, add_zero]

lemma lower_add (a b : Drift) (u : GS) :
    s.lower (a + b) u = s.lower a u + s.lower b u := by
  simp only [lower, Prod.snd_add, add_apply, lonTerm_add]
  rw [add_add_add_comm]

lemma speed_add (a b : Drift) :
    s.speed (a + b) = s.speed a + s.speed b := by
  apply coord_ext
  · simp [speed]
  · cases hf : s.f.fast <;> simp [speed, hf]

lemma act_add (r : ℝ) (y : R3) (u : GS) (β γ : Vel) (d : ℝ) (f : R3 → GS) (x : R3) :
    (s.coeff r y u (β + γ)).act d f x =
      (s.coeff r y u β).act d f x + (s.coeff 0 y u γ).act d f x := by
  simp only [Principal.act, coeff, Principal.zeroth, Principal.drift, Principal.dir,
    Principal.cross, drift_add, lower_add, speed_add, map_add,
    dir_zero, map_zero, Finset.sum_const_zero, add_zero]
  rw [add_add_add_comm, add_right_comm]

lemma act_euler (hg : s.f.fast = false) (y : R3) (u : GS) (β : Vel)
    (d : ℝ) (f : R3 → GS) (x : R3) :
    (s.coeff 0 y u β).act d f x = (s.coeff 0 y u β).act 0 f x := by
  simpa only [s.rescale_coeff_euler hg, zero_mul] using
    (s.coeff 0 y u β).rescale_act 0 d f x

end Slice

/-! ### Evaluating on a local sample -/

lemma zero_act (d : ℝ) (f : R3 → GS) (x : R3) : (0 : Principal).act d f x = 0 := by
  simp [Principal.act, Principal.zeroth, Principal.drift, Principal.dir, Principal.cross]

lemma Setup.Basic.act {p : Setup} (hp : p.Basic)
    {c : Bool → Principal} {f : Bool → R3 → GS} {d A B : ℝ} {x : R3}
    (hc : Both p.s c A A) (hA : A ≤ 1)
    (hs : Both p.s (fun i => Principal.sample 1 d (f i) x) B B) :
    Both p.s (fun i => (c i).act d (f i) x) (p.M * A * B) (p.M * A * B) := by
  let g := p.spec Weight.trivial d 0 1
  have hl : g.loss = 8 := by
    unfold g Setup.spec
    rw [Gauge.pair_loss, Gauge.pair_loss, vert_loss]
    norm_num
  have h₁ : g.Bounds (fun i => c i.2.1) A := hc.spec
  have h₂ : g.Bounds (fun i => Principal.sample 1 d (f i.2.1) x) B := hs.spec
  have hr := Principal.reader_sub_bounds h₁ g.zero (h₁.congr fun _ => (sub_zero _).symm)
  have h : g.Bounds (fun i => (c i.2.1).act d (f i.2.1) x) (p.M * A * B) := by
    refine ((hr.clm_apply h₂).mono ?_).congr ?_
    · pay [hl, h₁.nonneg, h₂.nonneg, hp.read_le, Principal.readerCost_nonneg, hA, hp.purse]
    · intro i
      rw [sub_apply, ← Principal.act_eq, ← Principal.act_eq, zero_act, sub_zero]
  exact spec_both h 0

end VorticityPreparation.VortexLayer.Graph

end

end OAI.MathematicalPhysics.NavierStokes
