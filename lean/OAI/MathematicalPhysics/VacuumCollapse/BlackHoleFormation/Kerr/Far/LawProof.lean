module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend.LawBridge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend.LawPDE
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Verification of the far system

Final step: the boundary properties. The result `exists_law` near the
end of this file supplies the system that gets used for the far estimates.
Here's a guide to its derivation. Most details are in namespace `Backend`,
not used directly for the estimates.

## Variables

* Internal null vectors `l n`, `b n` = outgoing and incoming (L and N),
  chosen by angular point n. The boost generator k has eigenvalue +1 on b.
  Its action on Weyl spinors is H.
* The projector P on spinors keeps weight +2. The `deep` variables
  (connection components needing stronger control) omit Lorentz components
  of weight +1, and the Schouten slot.
* The system is for differences against reference fields of parameter p(t).
  In `Law.EqAt`, u = Weyl spinor difference, a = connection difference.

## Algebra in the construction

* `good_shape`: the leading asymptotic system for spinors has the
  symmetries, positivity and rotational equivariance needed in the energy.
* `high_Weyl`: curvature from the projected component lands in Lorentz weight
  +1. In turn this weight annihilates the projected component.
* `L_eq`: our spinor operator including corrections. It's the contraction
  (symbol C) of the spinor covariant derivative. We use the angular
  derivatives twisted by rotations; this effectively adds `adj` (a rotation
  term) to the Lorentz connection in the potential.
* `Packet`: model data at a point used by all the coefficients in the
  system. `Extensions.good` shows how to get the desired smooth factors
  from vanishing properties.

## Equations

`Realizes.eqAt`. Using Cartan and model contracts. The conormal reduction
uses the alignment of the parallel tractor. The transport uses contraction
of the curl equation with the threading field.

## Boundary calculation (this file)

At a model point we need improved vanishing for P→P couplings. The cases of
interest are

* Schwarzschild near infinity;
* or Kerr exactly at infinity.

A single formula covers both (`Special.sandwich`). Cheat-sheet:

* `along_l`, `along_b`: α,β are the coframe components dual to incoming
  and outgoing, respectively. Their symbols are S,A in our notation. On
  the projected subspace S=1, A=0. And `sandwich_C` describes any projected
  symbol.
* Time covector: combination of α and β up to a transverse term, which
  costs nothing when projecting.
* `adjusted`: after angular adjustment in the potential, the Lorentz
  connection has an α term proportional to the boost, with coefficient
  x − 3x². It gives the 2x damping (H acts by 2). The remaining terms:
  raising (weight +1), so can be dropped on projected spinors; rotation
  about n, times β (output projection kills its symbol); and a shift-of-
  connection term.
* Such a shift, counting also the dilation connection, contributes nothing
  by an algebraic identity (`shift_zero`). The dilation also appears in
  the radial derivative coefficient; with our model conventions it's
  x² α in the cases considered.

All this is transferred to the coefficients at zero perturbation in
`Realizes.boundary`, using the near-scri agreement of the extended data
(up to clipping p).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

open scoped Extensions.Matrix

set_option autoImplicit false
open scoped Matrix ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

noncomputable section

section
namespace Backend
open SmoothBranching
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing
open SmoothBranching.CEFE

/-! ## Cancellation of the shift of Weyl connection -/

private def shiftTerm (s u : V 4) (y : Spin) :=
  ρ (skew u s) y - (3 * mdot u s) • y

private lemma shift_flat (s y) :
    ∑ i, C (e4 i) (shiftTerm s (e4 i) y) = 0 := by
  rw [Fin.sum_univ_four]
  vring

private lemma shift_zero (F E : Mat 4 4) (hinv : E * F = 1) (s y) :
    contract F (fun i => shiftTerm s (E.col i) y) = 0 := by
  have h (i) : E i ᵥ* F = e4 i := by
    change (E * F) i = _
    rw [hinv]
    funext j
    simp [Matrix.one_apply, e4, Pi.single_apply, eq_comm]
  have hd : (fun i => shiftTerm s (E.col i) y) =
      ∑ j, fun i => E j i • shiftTerm s (e4 j) y := by
    let l : V 4 →ₗ[ℝ] Spin := (show IsLinearMap ℝ (fun u => shiftTerm s u y) from by
      change IsLinearMap ℝ (fun u => Spin.act (skew u s) y - _)
      poly_fam).mk' _
    funext i
    rw [Finset.sum_apply]
    change l (E.col i) = ∑ j, E j i • l (e4 j)
    simp only [← map_smul, ← map_sum]
    congr 1
    funext k
    simp [e4, Pi.single_apply]
  rw [hd, map_sum]
  simp only [contract_rank, h, shift_flat]

/-! ## Pointwise calculation -/

/-- Either Schwarzschild near the boundary, or a family member exactly on the boundary. -/
private structure Special (p z : V 4) : Prop where
  small : ‖p‖ < 1/100
  band : x z ∈ Model.band
  far : x z < 1/5
  alt : p = 0 ∨ x z = 0

section
variable {p z : V 4}
local notation "n" => ang z
local notation "r" => x z
local notation "d" => (2 - x z)⁻¹
local notation "E" => Model.E p z
local notation "cof" => Raw.cof (Model.raw p z)
local notation "F" => (Raw.cof (Model.raw p z))⁻¹
local notation "conn" => Raw.A (Model.raw p z)
local notation "α" => Model.α p z
local notation "β" => Model.β p z
local notation "γ" => Model.γ p z
local notation "μ" => Model.μ p z

namespace Special

variable (h : Special p z)
include h

private lemma lt : r < 2 := Model.band_lt h.band

private lemma unit : dot n n = 1 := (dot_eq ..).symm.trans (ang_dot h.lt)

private lemma inv : cof * F = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Model.det_raw h.small h.band))

private lemma row {q a} (he : ∀ i, q i = a ⬝ᵥ E (e4 i)) : q ᵥ* F = a := by
  have eq : q = a ᵥ* cof := funext he
  rw [eq, Matrix.vecMul_vecMul, h.inv, Matrix.vecMul_one]

private lemma c : Model.c p z = 0 := by
  rcases h.alt with hp|hx
  · rw [hp, Model.c_zero]
  · rw [Model.c, hx, zero_mul]

private lemma q : Model.q p z = 1 := by simp [Model.q, h.c]

private lemma D : Model.D p r = 1 - 2*r := by
  rcases h.alt with hp|hx
  · rw [hp, Model.D_zero]
  · simp [Model.D, Model.A, hx]

private lemma transverse (u) : γ u = fderiv ℝ ang z u := by
  rcases h.alt with hp|hx
  · simp [hp, Model.γ]
  · simp [Model.γ, h.c, Model.δ, hx]

-- Covectors in frame components.

private lemma along (u c t) :
    mdot (E u) (c • b n + t • l n) = -(α u * t + β u * c) := by
  simpa only [Model.resolve, tx_zero_zero, add_zero, dotProduct_zero] using!
    Model.mdot_resolve h.lt (α u) (β u) c t (Model.ang_dot_γ p h.lt u) (dotProduct_zero _)

private lemma along_l (u) : (-flat (l n)) ⬝ᵥ E u = α u := by
  rw [neg_dotProduct, flat_dot]
  simpa using congrArg Neg.neg (h.along u 0 1)

private lemma along_b (u) : (-flat (b n)) ⬝ᵥ E u = β u := by
  rw [neg_dotProduct, flat_dot]
  simpa using congrArg Neg.neg (h.along u 1 0)

private lemma βrow : (fun i => β (e4 i)) ᵥ* F = -flat (b n) :=
  h.row fun _ => (h.along_b _).symm

private lemma αrow : (fun i => α (e4 i)) ᵥ* F = -flat (l n) :=
  h.row fun _ => (h.along_l _).symm

omit h in
private lemma lateral {v} (hv : v ⬝ᵥ n = 0) (u) :
    tx 0 v ⬝ᵥ E u = v ⬝ᵥ γ u := by
  have e (w : V 4) : tx 0 v ⬝ᵥ w = v ⬝ᵥ sp w := by
    simp [dotProduct, Fin.sum_univ_succ, sp]
  simp [e, Model.E, Model.N, Model.L, sp_add, sp_smul, sp_tx,
    dotProduct_add, dotProduct_smul, dotProduct_neg, hv]

private lemma time : τ ᵥ* F =
    (1 - r^2 * (1-2*r) / 2) • (-flat (l n)) + (-flat (b n)) + tx 0 (Model.v p z) := by
  have hv : Model.v p z ⬝ᵥ n = 0 :=
    (dotProduct_comm ..).trans (dot_cross_self ..)
  refine h.row fun i => ?_
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, h.along_l, h.along_b,
    smul_eq_mul, lateral hv, h.transverse]
  have he := Model.θ_eq h.small h.band (e4 i)
  rw [Model.b_far p h.far.le, Model.P, h.D, h.q, one_mul, Model.θ] at he
  have ht : τ i = e4 i 0 := by simp [τ, e4, Pi.single_apply, eq_comm]
  rw [ht, sub_eq_iff_eq_add.mp he]
  ring

private lemma om_eval (u i) : om n d i ⬝ᵥ u = Model.J z (γ u) i := by
  rw [om_dot, Model.J, h.transverse, fderiv_ang h.lt, map_smul, map_sub, map_smul,
    cross_self, smul_zero, sub_zero]
  rfl

private lemma om_row (i) :
    om n d i ᵥ* F = tx 0 (cross (e3 i) n) := by
  rw [← cross_eq]
  refine h.row fun j => ?_
  have he := h.om_eval (e4 j) i
  rw [e4, dotProduct_single, mul_one] at he
  rw [he, lateral ((dotProduct_comm ..).trans (dot_cross_self ..))]
  rw [dotProduct_comm, triple_product_permutation, e3, single_dotProduct, one_mul]
  rfl

private lemma scale_eq : scale conn ᵥ* F = r^2 • (-flat (l n)) := by
  refine h.row fun i => ?_
  change mdot (E (e4 i)) (Model.shift p z) = _
  rw [← flat_dot, Model.shift_far h.small h.band h.far.le, Model.d, h.q, h.D,
    (plin% flat).map_smul, smul_neg, ← neg_smul,
    show r * ((1-2*r) / (2*1) - 1/2) = -(r^2) by ring]
  rfl

-- Connection

private lemma deriv_s : deriv (Model.s p) r = -(2 * (r-3*r^2)) := by
  have hi := hasDerivAt_id' r
  have hD : HasDerivAt (Model.D p) ((2*r) * Model.spinSq p - 2*Model.mass p) r := by
    simpa using! ((((hi.pow 2).mul_const (Model.spinSq p)).const_add 1).sub
      (hi.const_mul (2 * Model.mass p)))
  have hs := (((hi.pow 2).mul hD).const_sub 1).congr_of_eventuallyEq (f₁ := Model.s p)
    ((ge_mem_nhds h.far).mono fun _ => Model.s_far p)
  rw [hs.deriv, h.D, Pi.pow_apply]
  rcases h.alt with hp|hx
  · rw [hp, Model.mass_zero, Model.spinSq_zero]; ring
  · rw [hx]; ring

private lemma height (u) : Model.h p z u = -(r - 3*r^2) * α u := by
  have hf : Model.f p =ᶠ[𝓝 r] (fun _ => 1) :=
    by
      filter_upwards [Model.isOpen_band.mem_nhds h.band, ge_mem_nhds h.far] with w hb hw
      exact Model.f_far h.small hb hw
  have hk : Model.k' p z = r - 3*r^2 := by
    rw [Model.k', h.deriv_s, h.q, h.c]; ring
  rw [Model.h, hk, hf.deriv_eq, deriv_const, zero_mul, sub_zero]
  rcases h.alt with hp|hx
  · simp [hp, Model.Uminus]
  · rw [hx, zero_mul, sub_zero]

private lemma twist (u) :
    Model.X p z u = 0 ∧
    Model.Y p z u = μ • Model.J z (γ u) ∧
    Model.τ p z u = 2*μ * β u := by
  simp only [Model.X, Model.Y, Model.τ, Model.tStar, h.q, h.c,
    Model.f_far h.small h.band h.far.le, Model.k_far p h.far.le]
  rcases h.alt with hp|hx
  · have : Model.J z 0 = 0 := map_zero _
    simp [hp, Model.Uminus, Model.Uplus, this]
  · simp [hx]

private lemma adjusted (i) :
    ((conn + adj n d) i).γ =
      ((r - 3*r^2) * α (e4 i)) • k n +
      skew (b n) (tx 0 (μ • Model.J z (γ (e4 i)))) +
      (2*μ * β (e4 i)) • rot n +
      skew (E (e4 i)) (Model.shift p z) := by
  have hadj : (adj n d i).γ = rot (Model.J z (fderiv ℝ ang z (e4 i))) := by
    apply congrArg rot
    funext j
    simpa only [h.transverse, e4, dotProduct_single, mul_one] using h.om_eval (e4 i) j
  have hNL : skew (Model.N z) (Model.L z) = -(k n) := by vring
  have hR : IsLinearMap ℝ rot := by poly_fam
  change Model.gamma p z (e4 i) + (adj n d i).γ = _
  obtain ⟨hx,hy,ht⟩ := h.twist (e4 i)
  rw [Model.gamma, Model.gammaLC, h.height, hNL, neg_mul, neg_smul_neg, hx, hy, ht,
    tx_zero_zero, (plin% (skew (Model.L z))).map_zero, add_zero, hadj,
    show Model.rotAlg = rot from rfl, hR.map_sub, hR.map_smul,
    show Model.N z = b n from rfl]
  abel

private lemma kill_raising {y} (hy : μ = 0 ∨ P n y = y) (v) :
    ρ (skew (b n) (tx 0 (μ • Model.J z v))) y = 0 := by
  rcases hy with hy|hy
  · rw [hy, zero_smul, tx_zero_zero, (plin% (skew (b n))).map_zero, map_zero, zero_apply]
  · have hi : High n (skew (b n) (tx 0 (μ • Model.J z v))) := by
      rw [High, Model.J, cross_eq]
      vring_mod [h.unit]
    rw [← hy]
    exact hi.annihilates h.unit y

private lemma potential {y} (hy : μ = 0 ∨ P n y = y) :
    contract F (pot (conn + adj n d) y) =
      (r - 3*r^2) • S n (H n y) + (2*μ) • A n (ρ (rot n) y) := by
  have hpot : pot (conn + adj n d) y =
      (fun i => α (e4 i) • ((r - 3*r^2) • H n y)) +
      (fun i => β (e4 i) • ((2*μ) • ρ (rot n) y)) +
      (fun i => shiftTerm (Model.shift p z) ((cof).col i) y) := by
    funext i
    have he : ((conn + adj n d) i).lam = mdot (E (e4 i)) (Model.shift p z) :=
      add_zero _
    rw [pot_apply, h.adjusted, he]
    simp only [map_add, map_smul, add_apply, smul_apply, h.kill_raising hy,
      add_zero, Pi.add_apply, shiftTerm, show (cof).col i = E (e4 i) from rfl,
      show ρ (k n) = H n from rfl]
    module
  rw [hpot, map_add, shift_zero _ _ h.inv, add_zero, map_add, contract_rank,
    contract_rank, h.αrow, h.βrow, map_neg, map_neg, C_flat_l, C_flat_b, neg_neg,
    neg_neg, map_smul, map_smul]

-- Collect coefficients

private lemma corr_time : corr n r d F conn (some .time) =
    (r^2 * (r-1/2)) • S n + C (tx 0 (Model.v p z)) := by
  rw [corr, h.time, map_add, map_add, map_smul, map_neg, map_neg, C_flat_l, C_flat_b, T]
  module

private lemma corr_radial : corr n r d F conn (some .radial) =
    (r/2) • (S n - P n) - r^2 • S n := by
  rw [corr, h.scale_eq, map_smul, map_neg, C_flat_l, neg_neg]

private lemma corr_ang (i) : corr n r d F conn (some (.ang i)) = 0 := by
  rw [corr, h.om_row, C_transverse, sub_self]

private lemma corr_zero (hp : p = 0) (hx : r = 0) (i) :
    corr n r d F conn i = 0 := by
  have hu : μ = 0 := hp ▸ Model.μ_zero z
  have hv : Model.v p z = 0 := hp ▸ Model.v_zero z
  match i with
  | some .time => rw [h.corr_time]; simp [hx, hv]
  | some .radial => rw [h.corr_radial]; simp [hx]
  | some (.ang i) => exact h.corr_ang i
  | none =>
    refine ContinuousLinearMap.ext fun y => ?_
    rw [corr, sub_apply, ContinuousLinearMap.comp_apply, h.potential (.inl hu)]
    simp [hu, hx]

private def defect : Option Axis → ℝ → ℝ
  | some .time => fun t => t - 1/2
  | some .radial => fun _ => -1
  | some (.ang _) => fun _ => 0
  | none => fun _ => -6

private lemma sandwich (i y) :
    P n (corr n r d F conn i (P n y)) =
      (r^2 * defect i r) • P n y := by
  have pp := P_P h.unit y
  match i with
  | some .time =>
    have hv : tx 0 (Model.v p z) ⬝ᵥ b n = 0 := by
      rw [Model.v, cross_eq, dotProduct, Fin.sum_univ_four]
      vring
    rw [h.corr_time, add_apply, smul_apply, S_P h.unit, map_add, sandwich_C h.unit,
      hv, zero_smul, add_zero, map_smul, pp, defect]
  | some .radial =>
    rw [h.corr_radial, sub_apply, smul_apply, smul_apply, sub_apply, S_P h.unit,
      pp, sub_self, smul_zero, zero_sub, map_neg, map_smul, pp, defect, mul_neg_one, neg_smul]
  | some (.ang i) =>
    rw [h.corr_ang, zero_apply, map_zero, defect, mul_zero, zero_smul]
  | none =>
    have pA (w) : P n (A n w) = 0 := by
      rw [A_apply, map_smul, map_sub, map_smul, P_H h.unit, sub_self, smul_zero]
    rw [corr, sub_apply, ContinuousLinearMap.comp_apply, h.potential (.inr pp), smul_apply,
      pp, H_P h.unit, map_smul, S_P h.unit, defect]
    simp only [map_smul, map_sub, map_add, pA, pp]
    module

end Special

end

/-! ## Asymptotics for the extended coefficients -/

namespace Realizes
open Special

variable {s δ} (h : Realizes s δ)
include h

private lemma both_coeff {n : V 3} (hn : dot n n = 1) {r : ℝ} (hr : |r| < δ)
    (p) (alt : p = 0 ∨ r = 0) (i) :
    s.law.PP i (n,(r,p),0) = (r^2 * defect i r) • P n ∧
    (p = 0 → r = 0 → s.coeff i (n,(r,p),0) = 0) := by
  have hn' : rad n = 1 := rad_eq_one.mpr ((dot_eq ..).trans hn)
  have hr' := Model.band_lt (h.band hr)
  -- Represent the polar pair by a spacetime point
  obtain ⟨z, rfl, rfl⟩ : ∃ z, n = ang z ∧ r = x z :=
    ⟨_, (ang_polar 0 hr' hn').symm, (x_polar 0 hr' hn').symm⟩
  obtain ⟨q, hq, he, hc⟩ := h.fits hr p
  have hq0 (hp : p = 0) : q = 0 := (he (by rw [hp, norm_zero]; exact h.pos)).trans hp
  have hs : Special q z :=
    ⟨hq, h.band hr, (((le_abs_self _).trans_lt hr).trans_le h.small).trans (by norm_num),
      alt.imp_left hq0⟩
  have hf := h.frame hr p 0 (by rw [norm_zero]; exact h.pos)
  have ek : s.coeff i (ang z,(x z,p),0) =
      corr (ang z) (x z) (2-x z)⁻¹ (Model.raw q z).cof⁻¹ (Model.raw q z).A i := by
    dsimp only [Extensions.coeff, Extensions.packet]
    rw [hf, hc, add_zero]
    rfl
  constructor
  · refine ContinuousLinearMap.ext fun y => ?_
    change P (ang z) (s.coeff i (ang z,(x z,p),0) (P (ang z) y)) = _
    rw [ek]
    exact hs.sandwich i y
  · exact fun hp hx => ek.trans (hs.corr_zero (hq0 hp) hx i)

lemma boundary : s.AtBoundary := by
  have hz : |(0 : ℝ)| < δ := by rw [abs_zero]; exact h.pos
  refine ⟨fun i n hn => (h.both_coeff hn hz 0 (.inl rfl) i).2 rfl rfl, ?_, ?_⟩
  · intro i n hn p
    rw [(h.both_coeff hn hz p (.inr rfl) i).1]
    simp
  intro i n hn
  have hd : DifferentiableAt ℝ (defect i) 0 := by
    match i with
    | some .time => exact differentiableAt_id.sub_const _
    | some .radial | some (.ang _) | none => exact differentiableAt_const _
  have hp := (((hasDerivAt_id' (0 : ℝ)).pow 2).mul hd.hasDerivAt).smul_const (P n)
  simp only [Pi.pow_apply, Pi.mul_apply] at hp
  norm_num at hp
  refine hp.congr_of_eventuallyEq ?_
  exact (continuous_abs.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ hr =>
    (h.both_coeff hn hr 0 (.inl rfl) i).1

end Realizes
end Backend
end

open Backend

/-- The far-field system holds for Cartan solutions in threading gauge, in
the regime specified in `Spec.eqAt`. -/
public theorem exists_law [CartanAPI] [Model.Solution] :
    ∃ L : Backend.System, Spec (preset L) := by
  obtain ⟨s, δ, h⟩ := Realizes.exists_realization
  have hs : Spec s.law :=
    ⟨s.good h.boundary, fun _ _ _ => ⟨rfl,rfl⟩, δ, h.pos, fun v => h.eqAt v⟩
  exact ⟨s.law, hs⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
