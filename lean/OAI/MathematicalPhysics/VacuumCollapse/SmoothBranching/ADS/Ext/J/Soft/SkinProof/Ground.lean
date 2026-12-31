module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.WidthLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Surface and edge toolkit I: normal algebra, propagation, averaging
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.SkinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc ProfileProof
open scoped ComplexConjugate Matrix

-- Internal lemmas here share assumptions for convenience.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory]

local notation "ι" => Fin 4
local notation "M" => Matrix ι ι KC

/-!
## Moment formula and normal principal part

Towards `Surface`, `Edge` (ADS jbelt).
Here we prove:
* the formula for `dmom` adapted to a Gaussian background,
  with dependence on field derivatives neatly through `curl`,
* the `Brick` rules: compatibility of principal coefficients
  and their invertibility.

Indices, weights and coordinates as in Surface. Using EE
conventions including factor two; conormal chosen (+dx).
-/

section Algebra

variable {G : Rest}

theorem live (hg : Face G) : G.Live :=
  ⟨hg.reg, hg.sym, hg.neg, hg.det⟩

theorem face (hg : G.Valid) (h : G.Gaussian) : Face G :=
  ⟨hg.reg, hg.sym, hg.neg, hg.det, h⟩

/-! ### Normal and tangent algebra -/

def n : ι → KC := fun i => if i = 2 then 1 else 0

theorem dot_n (v : ι → KC) : v ⬝ᵥ n = v 2 := by
  simp [dotProduct, n]

theorem n_dot (v : ι → KC) : n ⬝ᵥ v = v 2 :=
  (dotProduct_comm ..).trans (dot_n v)

theorem n_norm : n ⬝ᵥ n = 1 := dot_n _

def N : M := Matrix.vecMulVec n n

theorem N_mul (h : M) (i j) : (N * h) i j = n i * h 2 j := by
  rw [N, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, Matrix.vecMul, n_dot]

theorem mul_N (h : M) (i j) : (h * N) i j = h i 2 * n j := by
  rw [N, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply, Matrix.mulVec, dot_n]

theorem pair_N (h : M) : EE.pair h N = h 2 2 := by
  simp [EE.pair, N, Matrix.vecMulVec_apply, mul_ite, n]

theorem trace_N : N.trace = 1 := n_norm

theorem flat_eq (h : M) (i j) :
    flat h i j = if i = 2 ∨ j = 2 then 0 else h i j := rfl

theorem tan_flat {h : M} (s : h.IsSymm) : Tan (flat h) :=
  ⟨Matrix.ext fun i j => by
      simp only [Matrix.transpose_apply, flat_eq, or_comm, s.apply],
    fun j => by simp only [flat_eq, true_or, ↓reduceIte]⟩

section
variable {h k : M}

theorem tan_col (t : Tan h) (j) : h j 2 = 0 :=
  (t.1.apply ..).trans (t.2 _)

theorem tan_smul (t : Tan h) (c : KC) : Tan (c • h) :=
  ⟨t.1.smul c, fun j => by rw [Matrix.smul_apply, t.2, smul_zero]⟩

theorem tan_sub (t : Tan h) (s : Tan k) : Tan (h-k) :=
  ⟨t.1.sub s.1, fun j => by rw [Matrix.sub_apply, t.2, s.2, sub_self]⟩

theorem tan_raise (t : Tan h) (s : Tan k) : Tan (h*k*h) := by
  constructor
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, t.1.eq, s.1.eq, mul_assoc]
  · intro j
    rw [mul_assoc, Matrix.mul_apply]
    simp only [t.2, zero_mul, Finset.sum_const_zero]

theorem tan_mul_n (t : Tan h) : h *ᵥ n = 0 :=
  funext fun j => (dot_n _).trans (tan_col t j)

theorem tan_mul_N (t : Tan h) : h * N = 0 :=
  Matrix.ext fun i j => by rw [mul_N, tan_col t, zero_mul, Matrix.zero_apply]

theorem tan_N_mul (t : Tan h) : N * h = 0 :=
  Matrix.ext fun i j => by rw [N_mul, t.2, mul_zero, Matrix.zero_apply]
end

/-- Block-diagonal with unit normal. -/
structure Gauss (g : M) : Prop where
  sym : g.IsSymm
  col (i) : g i 2 = n i

namespace Gauss
variable {g u : M} (t : Gauss g)
include t

theorem row (j) : g 2 j = n j :=
  (t.sym.apply ..).trans (t.col _)

theorem mul_n : g *ᵥ n = n :=
  funext fun _ => (dot_n _).trans (t.col _)

theorem split : flat g = g - N := by
  ext i j : 1
  rw [flat_eq, Matrix.sub_apply, N, Matrix.vecMulVec_apply]
  by_cases hi : i = 2
  · rw [ite_eq_left (.inl hi), hi, t.row, show n 2 = 1 from rfl, one_mul, sub_self]
  rw [show n i = 0 by simp [n, hi], zero_mul, sub_zero]
  by_cases hj : j = 2
  · rw [ite_eq_left (.inr hj), hj, t.col, show n i = 0 by simp [n, hi]]
  · exact ite_eq_right (not_or.mpr ⟨hi, hj⟩)

theorem tan : Tan (flat g) := tan_flat t.sym

theorem inv (d : IsUnit g.det) : Gauss g⁻¹ := by
  have e : g⁻¹ *ᵥ n = n := calc
    _ = g⁻¹ *ᵥ (g *ᵥ n) := by rw [t.mul_n]
    _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ d, Matrix.one_mulVec]
  exact ⟨t.sym.inv, fun i => (dot_n _).symm.trans (congrFun e i)⟩

theorem Nmul : N * g = N :=
  Matrix.ext fun i j => by rw [N_mul, t.row]; rfl

theorem mulN : g * N = N :=
  Matrix.ext fun i j => by rw [mul_N, t.col]; rfl

theorem flat_inv (s : Gauss u) (e : g*u = 1) : flat g * flat u = 1-N := by
  rw [t.split, sub_mul, tan_N_mul s.tan, sub_zero, s.split, mul_sub, e, t.mulN]

theorem pair_flat {h} (s : Tan h) : EE.pair (flat g) h = EE.pair g h := by
  rw [t.split, EE.sub_pair, EE.pair_comm N, pair_N, s.2, sub_zero]

end Gauss

section
variable (hg : Face G)
include hg

theorem g_gauss (X) : Gauss (G.gc X) := by
  have s := sym_gc (live hg) X
  refine ⟨s, fun i => ?_⟩
  rw [s.apply, Rest.gc, Matrix.map_apply, hg.gaussian, n]
  split
  · exact map_one _
  · exact map_zero _

theorem gi (X) : G.gc X * (G.gc X)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (det_ne (live hg) X).isUnit

theorem ig (X) : (G.gc X)⁻¹ * G.gc X = 1 :=
  Matrix.nonsing_inv_mul _ (det_ne (live hg) X).isUnit

theorem u_gauss (X) : Gauss (G.gc X)⁻¹ :=
  (g_gauss hg X).inv (det_ne (live hg) X).isUnit
end

/-! ### Damped sandwich -/

def damping (a : KC) (Q : M) : M →ₗ[KC] M where
  toFun h := Q*h*Q - (a * EE.pair Q h) • Q
  map_add' u v := by rw [mul_add, add_mul, EE.pair_add, mul_add, add_smul, add_sub_add_comm]

  map_smul' c u := by
    rw [Matrix.mul_smul, Matrix.smul_mul, EE.pair_smul, mul_left_comm a,
      mul_smul, RingHom.id_apply, smul_sub]

theorem damping_apply (a Q h) :
    damping a Q h = Q*h*Q - (a * EE.pair Q h) • Q := rfl

theorem damping_tan {Q h} (a) (t : Tan Q) (s : Tan h) : Tan (damping a Q h) :=
  tan_sub (tan_raise t s) (tan_smul t _)

theorem damping_cancel {Q P h} (t : Tan Q) (s : Tan P) (e : Tan h)
    (i : P*Q = 1-N) (j : Q*P = 1-N)
    {a b} (hab : a+b = 3*a*b) :
    damping b P (damping a Q h) = h := by
  have pq : EE.pair P Q = 3 := by
    rw [EE.pair_eq_trace, s.1.eq, i, Matrix.trace_sub, Matrix.trace_one, trace_N]
    norm_num
  have ph : P*(Q*h*Q) = h*Q := by
    rw [← mul_assoc, ← mul_assoc, i, sub_mul, tan_N_mul e, one_mul, sub_zero]
  have pp : EE.pair P (Q*h*Q) = EE.pair Q h := by
    rw [EE.pair_eq_trace, s.1.eq, ph, Matrix.trace_mul_comm, EE.pair_eq_trace, t.1.eq]
  rw [damping_apply, damping_apply, EE.pair_sub, pp, EE.pair_smul, pq,
    mul_sub P, sub_mul, ph, mul_assoc h, j, mul_sub h, tan_mul_N e, mul_one, sub_zero,
    Matrix.mul_smul, Matrix.smul_mul, i, sub_mul, one_mul, tan_N_mul s, sub_zero,
    sub_sub, ← add_smul]
  rw [show (_ : KC)+_ = 0 by linear_combination EE.pair Q h * hab, zero_smul, sub_zero]

theorem brick_damping (G : Rest) (X h) :
    brick G X h = G.mu X • damping 1 (flat (G.gc X)⁻¹) h := by
  rw [damping_apply, one_mul]; rfl

theorem unbrick_damping (G : Rest) (X h) :
    unbrick G X h = (G.mu X)⁻¹ • damping 2⁻¹ (flat (G.gc X)) h := by
  rw [damping_apply, inv_mul_eq_div]; rfl

theorem tan_brick (hg : Face G) {h} (X) (t : Tan h) : Tan (brick G X h) := by
  rw [brick_damping]
  exact tan_smul (damping_tan _ (u_gauss hg X).tan t) _

theorem half_eq : (EE.half : KC) = 2⁻¹ := by
  simp [EE.half]

/-! ### Principal symbol -/

theorem symbol_normal {g u h} (su : Gauss u) (e : g*u = 1) (t : Tan h) :
    EE.symbol g u n h = damping 1 (flat u) h := by
  let c := EE.pair u h
  have sy : EE.sym n (-(EE.half * c) • n) = -(c • N) := by
    ext i j : 1
    simp only [EE.sym, Matrix.of_apply, Pi.smul_apply, half_eq, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, N, Matrix.vecMulVec_apply]
    ring
  have r : EE.ricciSymbol u n h = h + c • N := by
    rw [EE.ricciSymbol, EE.gaugeSymbol, su.mul_n, n_norm, one_smul, tan_mul_n t,
      zero_sub, ← neg_smul, sy, sub_neg_eq_add]
  have hl : flat u * h * flat u = u*h*u := by
    rw [su.split, sub_mul, tan_N_mul t, sub_zero, mul_sub, mul_assoc _ _ N,
      tan_mul_N t, mul_zero, sub_zero]
  have pc : EE.half * EE.pair u (h + c • N) = c := by
    rw [EE.pair_add, EE.pair_smul, pair_N, su.col, half_eq]
    change 2⁻¹ * (c + c * 1) = c
    ring
  rw [EE.symbol, r, EE.rev, pc, EE.raise, mul_sub, mul_add, Matrix.mul_smul, su.mulN,
    Matrix.mul_smul, sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, su.Nmul,
    mul_assoc u g, e, mul_one, damping_apply, one_mul, su.pair_flat t, hl, su.split, smul_sub]
  change _ = _ - (c • u - _)
  abel

theorem bump_jet (hg : Face G) {h : MF} {X} {a}
    (z : h X = 0) (d : EE.Spot.dm h X = 0)
    (dd : EE.Spot.ddm h X = EE.plane n (-a))
    (t : Tan a) :
    G.L h X = -brick G X a := by
  have s : Tan (-a) := by simpa only [neg_one_smul] using tan_smul t (-1)
  rw [Rest.L, EE.Spot.linDensity, z, d, dd,
    EE.linDensity_plane _ _ _ (u_gauss hg X).sym _ _ _ s.1,
    symbol_normal (u_gauss hg X) (gi hg X) s, map_neg, smul_neg, brick_damping]

theorem bump (hg : Face G) {h} (X : K4) (t : Tan h) :
    G.L (bump22 (X 2) h) X = -brick G X h := by
  let d (Y : K4) := Y 2 - X 2
  let e (k : ι) : K := (Pi.single k 1 : K4) 2
  have hd (Y k) : HasDifZ d Y (Pi.single k 1) (e k) := by
    rw [← sub_zero (e k)]
    exact ((HasDifZ.id (x := Y) (v := Pi.single k 1)).apply 2).sub (.const (X 2))
  have h1 (Y k) :
      HasDifZ (fun Z => d Z ^ 2 / 2) Y (Pi.single k 1) (d Y * e k) := by
    have a := ((hd Y k).pow 2).mul (.const 2⁻¹)
    beta_reduce at a
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, add_zero] at a
    rw [show _ * 2⁻¹ = d Y * e k by ring] at a
    simp only [div_eq_mul_inv]
    exact a
  have h2 (Y k i j) : Cal.D k (fun Z => bump22 (X 2) h Z i j) Y =
      (d Y * e k) • h i j := by
    have a := ((h1 Y k).smul (.const (h i j))).difZ
    rw [smul_zero, add_zero] at a
    exact a
  refine bump_jet hg ?_ ?_ ?_ t
  · simp [bump22]
  · ext k i j : 2
    exact (h2 X k i j).trans (by simp [d])
  · ext k l i j : 3
    change Cal.D k (Cal.D l _) X = _
    rw [funext fun Y => h2 Y l i j]
    refine (((hd X k).mul (.const (e l))).smul (.const (h i j))).difZ.trans ?_
    have en (k) : algebraMap K KC (e k) = n k := by
      by_cases p : k = 2
      · simp [e, n, p]
      · simp [e, n, p]
    rw [smul_zero, add_zero, mul_zero, add_zero, Algebra.smul_def, map_mul, en, en,
      EE.plane, neg_smul_neg, Matrix.smul_apply, smul_eq_mul]

/-! ### Momentum -/

open EE.Spot

theorem dm_eq {h : MF} (hr : Reg h) (X k) : dm h X k = Cal.D k h X :=
  Matrix.ext fun i j =>
    (((hr.holAt X).hasDifZ (Pi.single k 1)).linear (Matrix.entryLinearMap K KC i j)).difZ

theorem dm_const (h : M) (X) : dm (fun _ : K4 => h) X = 0 :=
  funext fun k => Matrix.ext fun i j => Cal.D_const (x := X) k (h i j)

/-- Signed derivative combination seen by conormal momentum. -/
def curl (dh : ι → M) : M :=
  Matrix.of fun i j => dh 2 i j - (dh i j 2 + dh j i 2)

/-- Variation of the second fundamental form for unnormalized conormal. -/
def dB (u : M) (dg : ι → M) (h c : M) : M :=
  (EE.half : KC) • c - Matrix.of (EE.christ (EE.linInv u h) dg 2)

/-- Momentum as a polynomial in background, field and curl. -/
def sweep (μ : KC) (u : M) (dg : ι → M) (h c : M) : M :=
  let P := flat u
  let B := (EE.half : KC) • dg 2
  let r := EE.linInv P h
  let z := dB u dg h c
  (2 * EE.linVol μ u h) • (P*B*P - EE.pair P B • P) +
  (2 * μ) • (r*B*P + P*z*P + P*B*r -
    (EE.pair r B + EE.pair P z) • P - EE.pair P B • r)

open WAction.Skin

theorem w_eq (hg : Face G) (X) : w G.gc radial X = n :=
  (u_gauss hg X).mul_n

theorem lsq_eq (hg : Face G) (X) : lsq G.gc radial X = 1 := by
  rw [lsq, w_eq hg]; exact n_norm

theorem tangent_eq (hg : Face G) (X) :
    tangent G.gc radial X = flat (G.gc X)⁻¹ := by
  simp only [tangent, lsq_eq hg, inv_one, one_smul, w_eq hg, (u_gauss hg X).split]
  rfl

theorem christ_row (hg : Face G) (X dh i j) :
    EE.christ (G.gc X)⁻¹ dh 2 i j = -(EE.half * curl dh i j) := by
  simp only [EE.christ, (u_gauss hg X).row, n, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, curl, Matrix.of_apply]
  rw [← mul_neg, neg_sub]

theorem dg_col (hg : Face G) (X i j) : dm G.gc X i j 2 = 0 := by
  change Cal.D i (fun Y => G.gc Y j 2) X = 0
  rw [funext fun Y => (g_gauss hg Y).col j, Cal.D_const]

theorem dg_tan (hg : Face G) (X i) : Tan (dm G.gc X i) := by
  have s := (metricAt_c (live hg) X).jet.d_symm i
  exact ⟨s, fun j => (s.apply ..).trans (dg_col hg X i j)⟩

theorem second_eq (hg : Face G) (X) :
    second G.gc radial X = (EE.half : KC) • dm G.gc X 2 := by
  ext i j : 1
  have e : dv radial X i j = 0 := Cal.D_const i (n j)
  rw [WAction.Skin.second, Matrix.of_apply, nablaCov, EE.nablaCov, e]
  simp [radial, christ, christ_row hg, curl, dg_col hg]

theorem dSecond_eq (hg : Face G) (h X) :
    dSecond G.gc radial h X =
      dB (G.gc X)⁻¹ (dm G.gc X) (h X) (curl (dm h X)) := by
  ext i j : 1
  simp [dSecond, radial, dB, linChrist, EE.linChrist, christ_row hg]
  abel

theorem dmom_eq (hg : Face G) (h X) :
    dmom G h X =
      sweep (G.mu X) (G.gc X)⁻¹ (dm G.gc X) (h X) (curl (dm h X)) := by
  simp only [dmom, dMom, dMeanNum, dTangent, mom, dVol, meanNum,
    tangent_eq hg, second_eq hg, dSecond_eq hg, sweep]

theorem skin_facts [WAction.Skin.Theory] (hg : Face G) (X) :
    WAction.Skin.Facts G.mu G.gc radial X := by
  apply WAction.Skin.facts _ (volumeAt (live hg) X)
  refine ⟨metricAt_c (live hg) X, fun j => Cal.nice_const _, .of_forall fun Y => ?_,
    by rw [lsq_eq hg]; exact one_ne_zero⟩
  ext i j : 1
  simp only [Cal.Jac, Matrix.transpose_apply, Matrix.of_apply, radial, Cal.D_const]

theorem dmom_normal [WAction.Skin.Theory] (hg : Face G) {h}
    (hr : Reg h) (hs : SymF h) : NormalF (dmom G h) := by
  have s : SymF (dmom G h) :=
    fun X => (skin_facts hg X).d_symm ⟨hr.niceM X, .of_forall hs⟩
  exact ⟨s, fun X j => (s X |>.apply _ _).trans
    ((dot_n _).symm.trans (congrFun ((skin_facts hg X).d_tan h) j))⟩

private theorem affine (k d f g P z c : M) (a μ : KC) :
    k + (2*μ) • (d + P*(z+(EE.half : KC) • c)*P + f -
      (a + EE.pair P (z+(EE.half : KC) • c)) • P - g) =
    k + (2*μ) • (d + P*z*P + f - (a + EE.pair P z) • P - g) +
      μ • damping 1 P c := by
  have p : (2*μ)*EE.half = μ := by rw [half_eq]; ring
  simp only [damping_apply, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    EE.pair_add, EE.pair_smul, add_smul, one_mul, mul_smul (EE.half : KC),
    smul_sub, smul_add, smul_smul _ (EE.half : KC), p]
  abel

theorem sweep_curl (μ u dg h c) :
    sweep μ u dg h c = sweep μ u dg h 0 + μ • damping 1 (flat u) c := by
  have e : dB u dg h c = dB u dg h 0 + (EE.half : KC) • c := by
    rw [dB, dB, smul_zero, zero_sub, add_comm, sub_eq_add_neg]
  rw [sweep, sweep, e, affine]

theorem curl_zero : curl 0 = 0 := by
  ext i j : 1; simp [curl]

theorem curl_normal {h : MF} (hr : Reg h) (hn : NormalF h) (X) :
    curl (dm h X) = Cal.D 2 h X := by
  have t (Y) : Tan (h Y) := ⟨hn.sym Y, hn.row Y⟩
  have e (i j) : dm h X i j 2 = 0 := by
    change Cal.D i (fun Y => h Y j 2) X = 0
    rw [funext fun Y => tan_col (t Y) j, Cal.D_const]
  ext i j : 1
  rw [curl, Matrix.of_apply, e, e, add_zero, sub_zero, dm_eq hr]

/-! ### Conclusion -/

theorem brick_rules (hg : Face G) : Brick G where
  brick_unbrick X t := by
    have s := g_gauss hg X
    have r := u_gauss hg X
    rw [brick_damping, unbrick_damping, map_smul, smul_inv_smul₀ (mu_ne_zero (live hg) X)]
    exact damping_cancel s.tan r.tan t (r.flat_inv s (ig hg X))
      (s.flat_inv r (gi hg X)) (by norm_num)
  unbrick_brick X t := by
    have s := g_gauss hg X
    have r := u_gauss hg X
    rw [unbrick_damping, brick_damping, map_smul, inv_smul_smul₀ (mu_ne_zero (live hg) X)]
    exact damping_cancel r.tan s.tan t (s.flat_inv r (gi hg X))
      (r.flat_inv s (ig hg X)) (by norm_num)
  tan_brick := tan_brick hg
  tan_unbrick X t := by
    rw [unbrick_damping]
    exact tan_smul (damping_tan _ (g_gauss hg X).tan t) _
  add X h k := by simp only [unbrick_damping, map_add, smul_add]
  smul X h c := by rw [unbrick_damping, map_smul, smul_comm, unbrick_damping]
  bump := bump hg
  dmom_eq hr hn X := by
    rw [dmom_eq hg, dmom_eq hg, dm_const, curl_zero, curl_normal hr hn,
      sweep_curl, brick_damping]

end Algebra

/-!
## Bookkeeping polynomiality of the momentum

Towards `Surface`, `Edge` (ADS jbelt). We verify once that the
momentum variation formula is a polynomial tensor expression.
We verify this in an interface designed to make it straightforward
to deduce all of:

* local regularity (`Hol`, liftability),
* price and Lipschitz price of this dependence,
* homogeneity and linearity,
* reversal equivariance,
* compatibility with conjugation.
-/

section Gauge
open scoped RealArith

set_option genSizeOf false
set_option genInjectivity false

/-- Graded subalgebra of scalar families. Three gradings:

* cost, upper bound;
* homogeneity in the field, exact;
* parity for reversal, true = odd.
-/
structure Gauge (A : Type) where
  ok : ℕ → ℕ → Bool → (A → KC) → Prop
  mono {d k b f} : ok d k b f → ∀ {e}, d ≤ e → ok e k b f
  add {d k b f g} : ok d k b f → ok d k b g → ok d k b (fun a => f a + g a)
  sub {d k b f g} : ok d k b f → ok d k b g → ok d k b (fun a => f a - g a)
  mul {d k b f e l c g} : ok d k b f → ok e l c g →
    ok (d+e) (k+l) (xor b c) (fun a => f a * g a)
  zero {d k b} : ok d k b (fun _ => 0)
  half : ok 0 0 false (fun _ => EE.half)
  two : ok 0 0 false (fun _ => 2)

/-- Index parity. -/
def odd (i : ι) : Bool := i != 2

namespace Gauge
variable {A : Type} (R : Gauge A)

def mat (d k) (F : A → M) :=
  ∀ i j, R.ok d k (xor (odd i) (odd j)) (fun a => F a i j)

def tri (d k) (F : A → ι → M) :=
  ∀ l i j, R.ok d k (xor (odd l) (xor (odd i) (odd j))) (fun a => F a l i j)

variable {d e k l : ℕ} {b : Bool}

theorem sum {f : ι → A → KC} (h : ∀ i, R.ok d k b (f i)) :
    R.ok d k b (fun a => ∑ i, f i a) := by
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact R.zero
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact R.add (h i) ih

variable {F G : A → M}

theorem mat_mono (h : R.mat d k F) (p : d ≤ e) : R.mat e k F :=
  fun i j => R.mono (h i j) p

theorem mat_add (h : R.mat d k F) (g : R.mat d k G) :
    R.mat d k (fun a => F a + G a) :=
  fun i j => R.add (h i j) (g i j)

theorem mat_sub (h : R.mat d k F) (g : R.mat d k G) :
    R.mat d k (fun a => F a - G a) :=
  fun i j => R.sub (h i j) (g i j)

theorem mat_neg (h : R.mat d k F) :
    R.mat d k (fun a => -F a) := by
  simpa only [zero_sub] using R.mat_sub (F := fun _ => 0) (fun _ _ => R.zero) h

theorem smul {f} (h : R.ok d k false f) (g : R.mat e l F) :
    R.mat (d+e) (k+l) (fun a => f a • F a) := by
  intro i j
  simpa using R.mul h (g i j)

theorem mm (h : R.mat d k F) (g : R.mat e l G) :
    R.mat (d+e) (k+l) (fun a => F a * G a) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply R.sum
  intro t
  simpa [Bool.xor_assoc] using R.mul (h i t) (g t j)

theorem pair (h : R.mat d k F) (g : R.mat e l G) :
    R.ok (d+e) (k+l) false (fun a => EE.pair (F a) (G a)) :=
  R.sum fun i => R.sum fun j => by simpa using R.mul (h i j) (g i j)

theorem flat_mat (h : R.mat d k F) : R.mat d k (fun a => flat (F a)) := by
  intro i j
  by_cases p : i = 2 ∨ j = 2
  · simp only [flat_eq, ite_eq_left p]; exact R.zero
  · simp only [flat_eq, ite_eq_right p]; exact h i j

variable {D : A → ι → M}

theorem tri_normal (h : R.tri d k D) : R.mat d k (fun a => D a 2) := by
  intro i j
  simpa [odd] using h 2 i j

theorem curl_mat (h : R.tri d k D) : R.mat d k (fun a => curl (D a)) := by
  intro i j
  simp only [curl, Matrix.of_apply]
  refine R.sub (R.tri_normal h i j) (R.add ?_ ?_)
  · simpa [odd] using h i j 2
  · simpa [odd, Bool.xor_comm] using h j i 2

theorem chr (h : R.mat d k F) (g : R.tri e l D) :
    R.mat (d+e) (k+l) (fun a => Matrix.of (EE.christ (F a) (D a) 2)) := by
  intro i j
  have p (t) : R.ok e l (xor (odd t) (xor (odd i) (odd j)))
      (fun a => D a i j t + D a j i t - D a t i j) := by
    refine R.sub (R.add ?_ ?_) (g t i j)
    · rw [Bool.xor_comm, Bool.xor_assoc]; exact g i j t
    · rw [Bool.xor_comm (odd i), Bool.xor_comm, Bool.xor_assoc]; exact g j i t
  have q := R.mul R.half (R.sum (b := xor (odd i) (odd j)) (fun t => by
    simpa [odd] using R.mul (h 2 t) (p t)))
  simpa [EE.christ] using q

/-- Inputs: volume at cost 0, inverse metric at cost 3,
metric derivatives at cost 2, field at cost 0, its curl at cost 1.
Then output at cost 14. -/
theorem sweep_mat {μ} {c : A → M}
    (m : R.ok 0 0 false μ) (u : R.mat 3 0 F) (dg : R.tri 2 0 D)
    (h : R.mat 0 1 G) (hc : R.mat 1 1 c) :
    R.mat 14 1 (fun a => sweep (μ a) (F a) (D a) (G a) (c a)) := by
  have P := R.flat_mat u
  have V := R.mul (R.mul R.half m) (R.pair u h)
  have B := R.smul R.half (R.tri_normal dg)
  have r := R.mat_neg (R.mm (R.mm P h) P)
  have l := R.mat_neg (R.mm (R.mm u h) u)
  have d := R.chr l dg
  have z := R.mat_sub (R.mat_mono (R.smul R.half hc) (by decide)) d
  have w := R.mat_sub (R.mm (R.mm P B) P) (R.smul (R.pair P B) P)
  have w₁ := R.mat_mono (e := 14) (R.smul (R.mul R.two V) w) (by decide)
  have rBP := R.mm (R.mm r B) P
  have PzP := R.mm (R.mm P z) P
  have PBr := R.mm (R.mm P B) r
  have a := R.mat_add (R.mat_add (R.mat_mono rBP (by decide)) PzP)
    (R.mat_mono PBr (by decide))
  have Pz := R.pair P z
  have b := R.smul (R.add (R.mono (R.pair r B) (by decide)) Pz) P
  have last := R.smul (R.pair P B) r
  have w₂ := R.mat_sub (R.mat_sub a b) (R.mat_mono last (by decide))
  have t := R.smul (R.mul R.two m) w₂
  have v := R.mat_add w₁ t
  exact v

theorem moment (X : A → K4) (g : A → Rest) (h : A → MF)
    (hg : ∀ a, Face (g a))
    (m : R.ok 0 0 false (fun a => (g a).mu (X a)))
    (u : R.mat 3 0 (fun a => ((g a).gc (X a))⁻¹))
    (dg : R.tri 2 0 (fun a => EE.Spot.dm (g a).gc (X a)))
    (v : R.mat 0 1 (fun a => h a (X a)))
    (w : R.tri 1 1 (fun a => EE.Spot.dm (h a) (X a))) :
    R.mat 14 1 (fun a => dmom (g a) (h a) (X a)) := by
  simp only [fun a => dmom_eq (hg a)]
  exact R.sweep_mat m u dg v (R.curl_mat w)

end Gauge

open EE.Spot

variable {G : Rest}

/-! ### Regularity -/

private def regGauge : Gauge K4 where
  ok _ _ _ := Reg
  mono h _ _ := h
  add := Reg.add
  sub := Reg.sub
  mul := Reg.mul
  zero := .zero
  half := .const _
  two := .const _

theorem dmom_reg (hg : Face G) {h} (hr : Reg h) : Reg (dmom G h) :=
  .matrix (regGauge.moment id (fun _ => G) (fun _ => h) (fun _ => hg)
    (reg_mu (live hg)) (reg_inv (live hg)).entry
    (fun k i j => ((reg_gc (live hg)).entry i j).D k)
    hr.entry (fun k i j => (hr.entry i j).D k))

private def holGauge (U : Set K4) : Gauge K4 where
  ok _ _ _ f := Hol f U
  mono h _ _ := h
  add := Hol.add
  sub := Hol.sub
  mul := Hol.mul
  zero {_ _ _} := .const _
  half := .const _
  two := .const _

theorem hol_gc {U} (g : Hol G.g U) : Hol G.gc U :=
  hol_matrix_iffZ.mpr fun i j => (g.entryZ i j).linear (Algebra.linearMap K KC)

theorem hol_mu (hg : Face G) {U} (g : Hol G.g U) : Hol G.mu U := by
  have h : Hol (vol G.g) U := by
    have p (X) := (hg.det X).neg
    rw [funext (vol_eq (live hg))]
    exact fun _ hc hu => (g.detZ.neg hc hu).sqrt (p _).low
      (fun _ _ => (p _).price.sub (p _).price)
  exact h.linear (Algebra.linearMap K KC)

theorem dmom_hol (hg : Face G) {h U} (wu : WideZ U) (g : Hol G.g U) (v : Hol h U) :
    Hol (dmom G h) U :=
  let z := hol_gc g
  hol_matrix_iffZ.mpr ((holGauge U).moment id (fun _ => G) (fun _ => h)
    (fun _ => hg) (hol_mu hg g) (z.matrix_invZ (fun X _ => det_exact (live hg) X)).entryZ
    (fun k i j => (z.entryZ i j).hol_difZ_const wu (Pi.single k 1)) v.entryZ
    (fun k i j => (v.entryZ i j).hol_difZ_const wu (Pi.single k 1)))

theorem dmom_uniform (hg : Face G) {h w} (g : UniformZ w G.g) (v : UniformZ w h) :
    UniformZ w (dmom G h) :=
  ⟨(dmom_reg hg ⟨w,v⟩).lifts,
    fun X => dmom_hol hg (.disc ..) (g.hol X) (v.hol X)⟩

section
variable {A S : Type} [Reps A S]

private def liftGauge (U : Set A) : Gauge A where
  ok _ _ _ f := LiftsOn f U
  mono h _ _ := h
  add := LiftsOn.add
  sub := LiftsOn.sub
  mul := LiftsOn.mul
  zero := .const _
  half := .const _
  two := .const _

theorem lifts_dmom (hg : Face G) {X : A → K4} {U} (lx : LiftsOn X U) {h : A → MF}
    (lh : LiftsOn (fun a => h a (X a)) U)
    (ld : ∀ k i j, LiftsOn (fun a => dm (h a) (X a) k i j) U) :
    LiftsOn (fun a => dmom G (h a) (X a)) U :=
  .matrix ((liftGauge U).moment X (fun _ => G) h (fun _ => hg)
    (lx.post (reg_mu (live hg)).lifts) (lx.post (reg_inv (live hg)).lifts).entry
    (fun k i j => lx.post (((reg_gc (live hg)).entry i j).D k).lifts) lh.entry ld)

end

/-! ### Linearity -/

private def addGauge : Gauge (Fin 3) where
  ok _ k _ f := (k = 0 → ∀ i, f i = f 2) ∧ (k = 1 → f 2 = f 0 + f 1)
  mono h _ _ := h
  add h g := ⟨fun e i => congrArg₂ _ (h.1 e i) (g.1 e i),
    fun e => (congrArg₂ _ (h.2 e) (g.2 e)).trans (add_add_add_comm ..)⟩
  sub h g := ⟨fun e i => congrArg₂ _ (h.1 e i) (g.1 e i),
    fun e => (congrArg₂ _ (h.2 e) (g.2 e)).trans (add_sub_add_comm ..)⟩
  mul {d k b f e l c v} h g := by
    refine ⟨fun s i => congrArg₂ _ (h.1 (by omega) i) (g.1 (by omega) i), fun s => ?_⟩
    beta_reduce
    rcases show k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0 by omega with ⟨p,q⟩ | ⟨p,q⟩
    · rw [h.1 p 0, h.1 p 1, g.2 q, mul_add]
    · rw [g.1 q 0, g.1 q 1, h.2 p, add_mul]
  zero := ⟨fun _ _ => rfl, fun _ => (add_zero _).symm⟩
  half := ⟨fun _ _ => rfl, by simp⟩
  two := ⟨fun _ _ => rfl, by simp⟩

theorem dmom_add (hg : Face G) {h k} (hr : Reg h) (kr : Reg k) :
    dmom G (h+k) = dmom G h + dmom G k := by
  ext X i j : 2
  have c (d b) (z) : addGauge.ok d 0 b (fun _ => z) :=
    ⟨fun _ _ => rfl, by simp⟩
  refine (addGauge.moment (fun _ => X) (fun _ => G) ![h,k,h+k]
    (fun _ => hg) (c ..) (fun _ _ => c ..) (fun _ _ _ => c ..)
    (fun _ _ => ⟨fun e => (Nat.succ_ne_zero _ e).elim, fun _ => rfl⟩)
    (fun d a b => ⟨fun e => (Nat.succ_ne_zero _ e).elim, fun _ => ?_⟩) i j).2 rfl
  exact Cal.D_add (hr.niceM X a b) (kr.niceM X a b) d

private def smulGauge (c : KC) : Gauge Bool where
  ok _ k _ f := f true = c ^ k * f false
  mono h _ _ := h
  add h g := (congrArg₂ _ h g).trans (mul_add ..).symm
  sub h g := (congrArg₂ _ h g).trans (mul_sub ..).symm
  mul h g := (congrArg₂ _ h g).trans (by rw [pow_add, mul_mul_mul_comm])
  zero := (mul_zero _).symm
  half := by rw [pow_zero, one_mul]
  two := by rw [pow_zero, one_mul]

private def duo {A : Type} (x y : A) (b : Bool) : A :=
  if b then x else y

theorem sweep_smul (μ u dg h z) (c : KC) :
    sweep μ u dg (c • h) (c • z) = c • sweep μ u dg h z := by
  have p (d b a) : (smulGauge c).ok d 0 b (fun _ => a) :=
    show a = c ^ 0 * a from by rw [pow_zero, one_mul]
  have m (d) (a : M) : (smulGauge c).mat d 1 (duo (c • a) a) :=
    fun i j => show c * a i j = c ^ 1 * a i j from by rw [pow_one]
  ext i j : 1
  have e : sweep μ u dg (c • h) (c • z) i j = c ^ 1 * sweep μ u dg h z i j :=
    (smulGauge c).sweep_mat (p _ _ μ) (F := fun _ => u) (D := fun _ => dg)
      (fun _ _ => p ..) (fun _ _ _ => p ..) (m _ h) (m _ z) i j
  rw [e, pow_one]; rfl

theorem curl_smul (c : KC) (dh) : curl (c • dh) = c • curl dh := by
  ext i j : 1
  simp [curl, mul_sub, mul_add]

theorem dmom_smul (hg : Face G) (c : KC) {h} (hr : Reg h) :
    dmom G (c • h) = c • dmom G h := by
  funext X
  have e : dm (c • h) X = c • dm h X :=
    funext fun k => Matrix.ext fun i j => Cal.D_const_mul c (hr.niceM X i j) k
  rw [Pi.smul_apply, dmom_eq hg, dmom_eq hg, Pi.smul_apply, e, curl_smul, sweep_smul]

theorem dmom_zero (hg : Face G) : dmom G 0 = 0 := by
  simpa using dmom_smul hg 0 .zero

/-- Pointwise retiming at a trace with vanishing mixed components. -/
theorem dmom_multiply (hg : Face G) {h} (hr : Reg h) {c : K4 → KC} (cr : Reg c)
    {X} (cd : Cal.D 2 c X = 0) (t : Tan (h X)) :
    dmom G (fun Y => c Y • h Y) X = c X • dmom G h X := by
  have d (k i j) : dm (fun Y => c Y • h Y) X k i j =
      Cal.D k c X * h X i j + c X * dm h X k i j :=
    Cal.D_mul (cr.nice X) (hr.niceM X i j) k
  have e : curl (dm (fun Y => c Y • h Y) X) = c X • curl (dm h X) := by
    ext i j : 1
    simp [curl, d, cd, tan_col t, mul_sub, mul_add]
  rw [dmom_eq hg, dmom_eq hg, e, sweep_smul]

/-! ### Conjugation -/

private def barGauge : Gauge Bool where
  ok _ _ _ f := f true = conj (f false)
  mono h _ _ := h
  add h g := (congrArg₂ _ h g).trans (map_add ..).symm
  sub h g := (congrArg₂ _ h g).trans (map_sub ..).symm
  mul h g := (congrArg₂ _ h g).trans (map_mul ..).symm
  zero := (map_zero _).symm
  half := by rw [half_eq, map_inv₀, map_ofNat]
  two := (map_ofNat ..).symm

theorem dmom_bar (hg : Face G) {h} (hr : Reg h) :
    dmom G (bar h) = bar (dmom G h) := by
  ext X i j : 2
  refine barGauge.moment (fun _ => X) (fun _ => G) (duo (bar h) h) (fun _ => hg)
    ?_ ?_ ?_ (fun _ _ => rfl) ?_ i j
  · exact (KC.conj_ofK _).symm
  · let c := (conj : KC →+* KC).mapMatrix (m := ι)
    have g : c (G.gc X) = G.gc X := congrFun (bar_gc G) X
    have u : (G.gc X)⁻¹ = c (G.gc X)⁻¹ := by
      apply left_inv_eq_right_inv (ig hg X)
      exact calc
        _ = c (G.gc X) * c (G.gc X)⁻¹ := (congrArg (· * _) g).symm
        _ = _ := by rw [← map_mul, gi hg, map_one]
    exact fun i j => congrArg (fun T : M => T i j) u
  · intro k i j
    have e := jet4_bar ((reg_gc (live hg)).holAt X) (.d k i j)
    rw [bar_gc] at e
    exact e
  · exact fun k i j => jet4_bar (hr.holAt X) (.d k i j)

/-! ### Reversal -/

private def sgn (b : Bool) : K := if b then -1 else 1

private theorem sgn_xor (a b) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem weight (i : ι) : revWeight i = if i = 2 then 1 else -1 := by
  fin_cases i <;> rfl

private theorem sgn_odd (i) : sgn (odd i) = revWeight i := by
  fin_cases i <;> rfl

private def revGauge : Gauge Bool where
  ok _ _ b f := f true = sgn b • f false
  mono h _ _ := h
  add h g := (congrArg₂ _ h g).trans (smul_add ..).symm
  sub h g := (congrArg₂ _ h g).trans (smul_sub ..).symm
  mul h g := (congrArg₂ _ h g).trans (by
    rw [sgn_xor, mul_smul, smul_mul_assoc, mul_smul_comm])
  zero := (smul_zero _).symm
  half := (one_smul K _).symm
  two := (one_smul K _).symm

private theorem rev_gauss {g} (h : Gauss g) (i j) :
    g i j = (revWeight i * revWeight j) • g i j := by
  by_cases hi : i = 2 <;> by_cases hj : j = 2
  · simp [weight, hi, hj]
  · simp [hi, h.row, n, hj]
  · simp [hj, h.col, n, hi]
  · simp [weight, hi, hj]

section
variable [PlaneTheory] [IntegrationTheory]

private theorem dm_rev {h : MF} (hr : Reg h) (X k i j) :
    dm (revF h) X k i j =
      sgn (xor (odd k) (xor (odd i) (odd j))) • dm h (rev X) k i j := by
  let v : K4 := Pi.single k 1
  have dr : difZ rev X v = revWeight k • v :=
    calc
      _ = rev v := (HasDifZ.id.linear revLin).difZ
      _ = _ := by
        funext i
        by_cases e : i = k <;> simp [rev_apply, v, e]
  have p := (hr.entry i j).holAt (rev X)
  have q := (hr.entry i j).pre_rev.holAt X
  simp only [sgn_xor, sgn_odd]
  refine (q.difZ_const_smul _ v).trans ?_
  rw [p.difZ_comp (reg_rev.holAt X), dr, p.difZ_dir_smul, smul_smul,
    mul_comm _ (revWeight k)]
  rfl

theorem dmom_rev (hg : Face G) (r : G.Reversible) {h} (hr : Reg h) :
    dmom G (revF h) = revF (dmom G h) := by
  ext X i j : 2
  have g : G.gc X = G.gc (rev X) := calc
    _ = revF G.gc X := congrFun (rev_gc r).symm X
    _ = _ := Matrix.ext fun a b => (rev_gauss (g_gauss hg _) a b).symm
  rw [revF_apply, ← sgn_odd, ← sgn_odd, ← sgn_xor]
  refine revGauge.moment (duo X (rev X)) (fun _ => G) (duo (revF h) h)
    (fun _ => hg) ?_ ?_ ?_ ?_ (dm_rev hr X) i j
  · change G.mu X = (1 : K) • G.mu (rev X)
    rw [one_smul, rev_mu r]
  · intro a b
    change (G.gc X)⁻¹ a b = sgn _ • (G.gc (rev X))⁻¹ a b
    rw [sgn_xor, sgn_odd, sgn_odd, g]
    exact rev_gauss (u_gauss hg _) _ _
  · intro k a b
    have e := dm_rev (reg_gc (live hg)) X k a b
    rw [rev_gc r] at e
    exact e
  · intro a b
    change revF h X a b = sgn _ • h (rev X) a b
    rw [sgn_xor, sgn_odd, sgn_odd]; rfl

end

/-! ### Characters -/

/-- Two-point character rule. -/
theorem dmom_char (hg : Face G) {X Y : K4} {c : KC} {h : MF}
    (m : G.mu X = G.mu Y) (g : G.gc X = G.gc Y)
    (dg : dm G.gc X = dm G.gc Y)
    (v : h X = c • h Y)
    (d : dm h X = c • dm h Y) :
    dmom G h X = c • dmom G h Y := by
  rw [dmom_eq hg, dmom_eq hg, m, g, dg, v, d, curl_smul, sweep_smul]

theorem dmom_flo (hg : Face G) (s : Still G.g) {h l} (hr : Reg h) (f : Flo l h) :
    Flo l (dmom G h) := by
  intro X y u k e
  refine dmom_char hg (still_mu s X y u k e) (still_gc s X y u k e) ?_ (f X y u k e) ?_
  · exact funext fun d => Matrix.ext fun i j =>
      ((still_gc s).entry i j).D d X y u k e
  · exact funext fun d => Matrix.ext fun i j =>
      (f.entry i j).D (hr.entry i j).holAt d X y u k e

/-! ### Lipschitz prices -/

variable [PlaneTheory] [IntegrationTheory]
variable {p q t b : ℝ} {H : Rest}

private structure Bounds (t p : ℝ) (x y : KC) : Prop where
  left : Price p x
  right : Price p y
  gap : Price (p+t) (x-y)

private theorem Bounds.mono {x y} (h : Bounds t p x y) (e : q ≤ p) : Bounds t q x y :=
  ⟨h.left.mono e, h.right.mono e, h.gap.mono (by rarith [e])⟩

private theorem both {x} (h : Price p (x : KC)) : Bounds t p x x :=
  ⟨h,h,by rw [sub_self]; exact Price.zero⟩

private theorem prod {x y u v} (h : Bounds t p x y) (g : Bounds t q u v) :
    Bounds t (p+q) (x*u) (y*v) := by
  refine ⟨h.left.mul g.left,h.right.mul g.right,?_⟩
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  exact .add ((h.gap.mul g.left).mono (by rarith)) ((h.right.mul g.gap).mono (by rarith))

private def costGauge (hb : 0 ≤ b) (t p : ℝ) : Gauge Bool where
  ok d k _ f := Bounds t (k*p-d*b) (f true) (f false)
  mono h _ e := h.mono (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hb) _)
  add h g := ⟨h.left.add g.left,h.right.add g.right,by
    beta_reduce; rw [add_sub_add_comm]; exact h.gap.add g.gap⟩
  sub h g := ⟨h.left.sub g.left,h.right.sub g.right,by
    beta_reduce; rw [sub_sub_sub_comm]; exact h.gap.sub g.gap⟩
  mul h g := (prod h g).mono (by rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul]; rarith)
  zero := both Price.zero
  two := both ((Price.ofNat 2).mono (by simp))
  half := by
    beta_reduce
    rw [half_eq]
    have h : Low 0 (2 : KC) := by simpa using low_two.ofK
    exact both (h.inv.mono (by simp))

private theorem inv_gap (hg : Face G) (hh : Face H) {X}
    (g : Price (-3*b) (G.gc X)⁻¹)
    (h : Price (-3*b) (H.gc X)⁻¹)
    (d : Price q (G.gc X - H.gc X)) :
    Price (q-6*b) ((G.gc X)⁻¹ - (H.gc X)⁻¹) := by
  have r := ((g.matMul d).matMul h).neg
  rw [mul_sub, sub_mul, ig hg, one_mul, mul_assoc, gi hh, mul_one, neg_sub] at r
  exact r.mono (by rarith)

private theorem inv_price (hg : Face G) {X} (g : Price (-b) (G.gc X)) :
    Price (-3*b) (G.gc X)⁻¹ :=
  (g.matrix_invZ (det_exact (live hg) X).low).mono (by rw [Fintype.card_fin]; ring_nf; exact le_rfl)

private theorem dm_local {X} {h : MF} (hh : Hol h (disc b X))
    (ph : ∀ Y ∈ disc b X, Price p (h Y)) (k i j) :
    Price (p-b) (dm h X k i j) :=
  price_partial_disc (hh.entryZ i j) (fun _ hy => (ph _ hy).entry i j) mem_disc_self k

private theorem local_price (hb : 0 ≤ b) (hg : Face G) (hk : Face H) {h : MF} {X}
    (g : Hol G.g (disc b X)) (k : Hol H.g (disc b X)) (hh : Hol h (disc b X))
    (pg : ∀ Y ∈ disc b X, Price (-b) (G.g Y))
    (pk : ∀ Y ∈ disc b X, Price (-b) (H.g Y))
    (d : ∀ Y ∈ disc b X, Price q (G.g Y - H.g Y))
    (ph : ∀ Y ∈ disc b X, Price p (h Y)) (i j) :
    Bounds (q-3*b) (p-14*b) (dmom G h X i j) (dmom H h X i j) := by
  have pgc (Y) (hy : Y ∈ disc b X) : Price (-b) (G.gc Y) :=
    fun _ _ => ((pg Y hy).entry ..).ofK
  have pkc (Y) (hy : Y ∈ disc b X) : Price (-b) (H.gc Y) :=
    fun _ _ => ((pk Y hy).entry ..).ofK
  have dc (Y) (hy : Y ∈ disc b X) : Price q (G.gc Y - H.gc Y) := by
    intro l m
    change Price q (KC.ofK _ - KC.ofK _)
    rw [← KC.ofK_sub]
    exact ((d Y hy).entry l m).ofK
  rw [show p-14*b = ((1 : ℕ) : ℝ)*p-((14 : ℕ) : ℝ)*b by simp]
  refine (costGauge hb (q-3*b) p).moment (fun _ => X) (duo G H) (fun _ => h)
    (fun | true => hg | false => hk) ?_ ?_ ?_ ?_ ?_ i j
  · have r := (bridge_det (Bridge.reflect (s := q+b) (pk _ mem_disc_self)
      (pg _ mem_disc_self) ((d _ mem_disc_self).mono (by rarith)))).gap
    exact ⟨(mu_exact (live hg) X).price.mono (by simp),
      (mu_exact (live hk) X).price.mono (by simp),
      (price_mu_sub (live hg) (live hk) r).mono (by push_cast; rarith)⟩
  · intro i j
    have a := inv_price hg (pgc _ mem_disc_self)
    have z := inv_price hk (pkc _ mem_disc_self)
    exact ⟨(a.entry i j).mono (by push_cast; rarith),
      (z.entry i j).mono (by push_cast; rarith),
      ((inv_gap hg hk a z (dc _ mem_disc_self)).entry i j).mono (by push_cast; rarith)⟩
  · intro l i j
    refine ⟨(dm_local (hol_gc g) pgc l i j).mono (by push_cast; rarith),
      (dm_local (hol_gc k) pkc l i j).mono (by push_cast; rarith), ?_⟩
    have e : dm (fun Y => G.gc Y - H.gc Y) X l i j = dm G.gc X l i j - dm H.gc X l i j :=
      Cal.D_sub ((reg_gc (live hg)).niceM X i j) ((reg_gc (live hk)).niceM X i j) l
    have r := dm_local ((hol_gc g).sub (hol_gc k)) dc l i j
    rw [e] at r
    exact r.mono (by push_cast; rarith [hb])
  · exact fun i j => both (((ph _ mem_disc_self).entry i j).mono (by simp))
  · exact fun l i j => both ((dm_local hh ph l i j).mono (by simp))

variable {x : K} {X : K4} {h : MF}

theorem stay (hx : X 2 ∈ disc b x) {Y} (hy : Y ∈ disc b X) : Y 2 ∈ disc b x := by
  rw [← disc_eq hx]
  exact (mem_disc.mp hy).apply 2

theorem around_disc {A : Type} [Arcs A] {f : K4 → A}
    (hf : ∀ Z, Z 2 = x → Hol f (disc b Z))
    (hx : X 2 ∈ disc b x) : Hol f (disc b X) := by
  have d : X ∈ disc b (Function.update X 2 x) := by
    rw [mem_disc, high_pi_iff]
    intro i
    by_cases hi : i = 2
    · rw [hi, Pi.sub_apply, Function.update_self]
      exact hx
    · simp [hi]
  rw [disc_eq d]; exact hf _ (Function.update_self ..)

theorem price_local (hg : Face G) (hb : 0 ≤ b) (g : Marked G b x)
    (hx : X 2 ∈ disc b x)
    (hh : Around b x h) (ph : ∀ Y ∈ disc b X, Price p (h Y)) :
    Price (p-100*b) (dmom G h X) :=
  fun i j =>
    (local_price (q := 0) hb hg hg (around_disc g.hol hx) (around_disc g.hol hx)
      (around_disc hh hx) (fun _ hy => g.paid _ (stay hx hy))
      (fun _ hy => g.paid _ (stay hx hy)) (fun _ _ => by rw [sub_self]; exact Price.zero)
      ph i j).left.mono (by rarith [hb])

theorem price (hg : Face G) (hb : 0 ≤ b) (g : Marked G b x)
    (hh : Around b x h) (ph : along p b x h) : along (p-100*b) b x (dmom G h) :=
  fun _ hx => price_local hg hb g hx hh (fun _ hy => ph _ (stay hx hy))

theorem lip (hg : Face G) (hk : Face H) (hb : 0 ≤ b)
    (g : Marked G b x) (k : Marked H b x) (d : along q b x (G.g - H.g))
    (hh : Around b x h) (ph : along p b x h) :
    along (p+q-100*b) b x (dmom G h - dmom H h) :=
  fun _ hx i j =>
    (local_price hb hg hk (around_disc g.hol hx) (around_disc k.hol hx) (around_disc hh hx)
      (fun _ hy => g.paid _ (stay hx hy))
      (fun _ hy => k.paid _ (stay hx hy))
      (fun _ hy => d _ (stay hx hy))
      (fun _ hy => ph _ (stay hx hy)) i j).gap.mono (by rarith [hb])

end Gauge

/-!
## The radial constraint row

Towards `Surface`. The row depends only on the first normal jet
of the perturbation along the hypersurface. (Here claimed for
normal perturbations.) Moreover, when the tangential equations are
satisfied, Bianchi gives transport via the tested-divergence
identity, first for tangential components, then for the normal
component.
-/

section Row

variable {G : Rest}

open EE.Spot

variable [IntegrationTheory]

variable {X : K4} {h k : MF} {x : K}

/-! ### Comparing jets -/

theorem D_tangent {f g : K4 → KC} {i} (ne : i ≠ 2)
    (e : ∀ Y, Y 2 = X 2 → f Y = g Y) :
    Cal.D i f X = Cal.D i g X :=
  difZ_congr_line (.of_forall fun a => e _ (by simp [Ne.symm ne]))

theorem dm_jet (hr : Reg h) (kr : Reg k) (e : JetEq x h k)
    (hx : X 2 = x) : dm h X = dm k X := by
  funext l
  by_cases ne : l = 2
  · rw [ne, dm_eq hr, dm_eq kr, (e X hx).2]
  · ext i j : 1
    refine D_tangent ne ?_
    exact fun Y hy => congrArg (fun m : M => m i j) (e Y (hy.trans hx)).1

theorem track_jet (hg : Face G) (hr : Reg h) (kr : Reg k)
    (e : JetEq x h k) (l) : track l G x h = track l G x k := by
  have s (u) (a b) : slot G h (section4 x u) a b = slot G k (section4 x u) a b := by
    rw [slot, slot, dmom_eq hg, dmom_eq hg, dm_jet hr kr e (by rfl), (e _ rfl).1]
  funext a
  simp only [track, s]

theorem dd_tan (hr : Reg h) (hn : NormalF h) (X i j) :
    Tan (ddm h X i j) := by
  refine ⟨(symmAt hr hn.sym X).jet.dd_symm i j, fun k => ?_⟩
  change Cal.D i (Cal.D j (fun Y => h Y 2 k)) X = 0
  simp only [hn.row]
  rw [funext (fun Y : K4 => Cal.D_const (x := Y) j (0 : KC)), Cal.D_const]

theorem tangent_L (hg : Face G) (hr : Reg h) (hn : NormalF h) (z : h X = 0)
    (d : ∀ Y, Y 2 = X 2 → dm h Y = 0) :
    Tan (G.L h X) := by
  have van (i j) (ne : i ≠ 2) : ddm h X i j = 0 := by
    ext l m : 1
    change Cal.D i (fun Y => dm h Y j l m) X = 0
    refine Eq.trans (D_tangent ne ?_) (Cal.D_const i (0 : KC))
    intro Y hy; rw [d Y hy]; rfl
  have t := dd_tan hr hn X 2 2
  have dd : ddm h X = EE.plane n (-(ddm h X 2 2)) := by
    funext i j
    rw [EE.plane, neg_smul_neg]
    by_cases hi : i = 2
    · subst i
      by_cases hj : j = 2
      · simp [hj, n]
      · rw [(symmAt hr hn.sym X).jet.comm, van _ _ hj]
        simp [n, hj]
    · rw [van _ _ hi]
      simp [n, hi]
  rw [bump_jet hg z (d X rfl) dd t, ← neg_one_smul KC]
  exact tan_smul (tan_brick hg X t) _

theorem null_entry {m : M} (t : Tan m) (g : M) (j) :
    (m * g) 2 j = 0 := by
  simp [Matrix.mul_apply, t.2]

theorem row_jet (hg : Face G) (hr : Reg h) (kr : Reg k)
    (hn : NormalF h) (kn : NormalF k)
    (e : JetEq x h k) (hx : X 2 = x) :
    row G h X = row G k X := by
  have t : Tan (G.L (h-k) X) := by
    refine tangent_L hg (hr.sub kr) (hn.sub kn)
      (sub_eq_zero.mpr (e X hx).1) (fun Y hy => ?_)
    calc
      _ = dm h Y - dm k Y := funext fun l => Matrix.ext fun i j =>
        Cal.D_sub (hr.niceM Y i j) (kr.niceM Y i j) l
      _ = 0 := sub_eq_zero.mpr (dm_jet hr kr e (hy.trans hx))
  funext j
  have p := null_entry t (G.gc X) j
  rw [L_sub G hr kr, Pi.sub_apply, sub_mul, Matrix.sub_apply, sub_eq_zero] at p
  rw [row, row, p]

/-! ### Row algebra -/

theorem pair_tan (f : M) {w} (t : Tan w) :
    EE.pair f w = EE.pair (flat f) w := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [flat_eq]
  split
  next h =>
    rcases h with rfl | rfl
    · simp [t.2]
    · simp [tan_col t]
  next => rfl

def cross (G : Rest) (h : MF) (X : K4) : M := h X * G.gc X

theorem cross_back (hg : Face G) (h X) :
    cross G h X * (G.gc X)⁻¹ = h X := by rw [cross, mul_assoc, gi hg, mul_one]

theorem mixed_cross (G : Rest) (h X j) :
    mixed G h X j = 2 * cross G h X 2 j := rfl

theorem mixed_eq (hg : Face G) (s : (h X).IsSymm) (t : (k X).IsSymm)
    (f : flat (h X) = flat (k X))
    (e : mixed G h X = mixed G k X) :
    h X = k X := by
  have c (j) : cross G h X 2 j = cross G k X 2 j :=
    mul_left_cancel₀ two_ne_zero (congrFun e j)
  have v (j) : h X 2 j = k X 2 j := by
    rw [← cross_back hg h X, ← cross_back hg k X]
    simp only [Matrix.mul_apply, c]
  ext i j : 1
  by_cases a : i = 2 ∨ j = 2
  · rcases a with rfl | rfl
    · exact v j
    · rw [s.apply, t.apply, v]
  · have y := congrArg (fun m : M => m i j) f
    simpa only [flat_eq, ite_eq_right a] using y

theorem cross_vanish (hg : Face G) {i j : ι}
    (f : flat (h X) = 0)
    (ni : i ≠ 2) (nj : j ≠ 2) :
    cross G h X i j = 0 := by
  rw [cross, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases nl : l = 2
  · rw [nl, (g_gauss hg X).row]; simp [n, nj]
  · have a : h X i l = 0 := by
      simpa only [flat_eq, ite_eq_right (not_or.mpr ⟨ni,nl⟩), Matrix.zero_apply] using
         congrArg (fun m : M => m i l) f
    rw [a, zero_mul]

theorem cross_last (hg : Face G) {i : ι}
    (s : (h X).IsSymm)
    (z : ∀ j, j ≠ 2 → mixed G h X j = 0)
    (ni : i ≠ 2) :
    cross G h X i 2 = 0 := by
  have eq : cross G h X i 2 = h X i 2 := by
    simp [cross, Matrix.mul_apply, (g_gauss hg X).col, n]
  rw [eq, s.apply, ← cross_back hg h X, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases nl : l = 2
  · rw [nl, (u_gauss hg X).row]; simp [n, ni]
  · have p := z l nl
    rw [mixed_cross, mul_eq_zero] at p
    rw [p.resolve_left two_ne_zero, zero_mul]

/-! ### Transport -/

/-- Constant coordinate vector. -/
def eVec (j : ι) : K4 → ι → KC := fun _ => Pi.single j 1

theorem lie_eVec (j : ι) (f : MF) :
    lieCov (eVec j) f = fun X => dm f X j := by
  funext X
  have d (k l) : dv (eVec j) X k l = 0 :=
    Cal.D_const (x := X) k ((Pi.single j 1 : ι → KC) l)
  ext a b : 1
  simp only [lieCov, EE.lieCov, Matrix.of_apply, d, zero_mul, add_zero]
  simp [eVec, Pi.single_apply]

theorem cross_reg (hg : Face G) (hr : Reg h) :
    Reg (cross G h) := by
  apply Reg.matrix
  intro i j
  simp only [cross, Matrix.mul_apply]
  exact .fun_sum fun k _ => (hr.entry i k).fun_mul ((reg_gc (live hg)).entry k j)

/-- For divergence-free symmetric density satisfying the tangential
equation, divergence of the mixed tensor is ordinary divergence-zero.
Use the tested-divergence identity with constant vector. -/
theorem sum_D_cross (hg : Face G) (hr : Reg h) (s : SymF h)
    (f : flat (h X) = 0) (d : divDen G.gc h X = 0) (j) :
    ∑ i, Cal.D i (fun Y => cross G h Y i j) X = 0 := by
  have m := (metricAt_c (live hg) X).pair_lieCov (X := eVec j)
    (symmAt hr s X) (fun _ => Cal.nice_const _)
  have v (Y) : h Y *ᵥ G.gc Y *ᵥ eVec j Y = fun i => cross G h Y i j := by
    simp [eVec, cross]; rfl
  rw [lie_eVec, pair_tan _ (dg_tan hg X j), f, EE.zero_pair,
    d, zero_dotProduct, sub_zero, funext v] at m
  exact (mul_eq_zero.mp m.symm).resolve_left two_ne_zero

variable {D : Set K}

theorem const_interval {f : K → KC} (lf : Lifts f) {a b}
    (d : ∀ t ∈ Set.uIcc a b, HasDifZ f t 1 0) :
    f b = f a :=
  sub_eq_zero.mp ((integralZ_eq_sub (lf.mono (Set.subset_univ _)) (.const 0)
    (fun t ht => d t (Set.uIoo_subset_uIcc_self ht))).symm.trans (integralZ_zero _))

theorem const_slab (sd : Slab D) {f : K → KC} (lf : Lifts f)
    (d : ∀ t ∈ D, HasDifZ f t 1 0) (hx : x ∈ D) :
    f x = f 0 := by
  apply const_interval lf
  rw [← segment_eq_uIcc, segment_eq_image]
  rintro _ ⟨a, ha, rfl⟩
  simp only [smul_zero, zero_add]
  exact d _ (sd.star x hx a ha.1 ha.2)

theorem const_slab_radial (sd : Slab D) {f : K4 → KC} (hr : Reg f)
    (d : ∀ Y, Y 2 ∈ D → Cal.D 2 f Y = 0)
    (hx : X 2 ∈ D) :
    f X = f (Function.update X 2 0) := by
  have l : Lifts (fun t => f (Function.update X 2 t)) := by
    refine LiftsOn.post ?_ hr.lifts
    apply LiftsOn.pi
    intro i
    by_cases e : i = 2
    · simp only [e, Function.update_self]; exact .id
    · simp only [Function.update_of_ne e]; exact .const _
  suffices f (Function.update X 2 (X 2)) = _ by simpa using this
  refine const_slab sd l ?_ hx
  intro t ht
  rw [← d (Function.update X 2 t) (by simpa using ht)]
  refine ((hr.holAt _).hasDifZ _).congr_line (.of_forall fun a => congrArg f ?_)
  funext i
  by_cases p : i = 2 <;> simp [p]

section
variable (sd : Slab D) (hg : Face G) (hr : Reg h) (s : SymF h)
  (f : ∀ X, X 2 ∈ D → flat (h X) = 0)
  (d : ∀ X, X 2 ∈ D → divDen G.gc h X = 0)
include sd hg hr s f d

theorem transport_col (hx : X 2 ∈ D) (j)
    (van : ∀ Y, Y 2 ∈ D → ∀ i, i ≠ 2 → cross G h Y i j = 0) :
    mixed G h X j = mixed G h (Function.update X 2 0) j := by
  rw [mixed_cross, mixed_cross]
  congr 1
  refine const_slab_radial sd ((cross_reg hg hr).entry 2 j) ?_ hx
  intro Y hy
  have e := sum_D_cross hg hr s (f Y hy) (d Y hy) j
  rw [Finset.sum_eq_single_of_mem 2 (Finset.mem_univ _)] at e
  · exact e
  · intro i _ ne
    exact (D_tangent ne (fun Z ez => van Z (ez.symm ▸ hy) i ne)).trans (Cal.D_const i 0)

theorem transport (hx : X 2 ∈ D) (j)
    (init : j ≠ 2 ∨ (∀ Y, Y 2 = 0 → ∀ k, k ≠ 2 → mixed G h Y k = 0)) :
    mixed G h X j = mixed G h (Function.update X 2 0) j := by
  have tg (Y : K4) (hy : Y 2 ∈ D) (k) (nk : k ≠ 2) :=
    transport_col sd hg hr s f d hy k (fun Z hz _ ni => cross_vanish hg (f Z hz) ni nk)
  by_cases nj : j = 2
  · have z := init.resolve_left (not_not.mpr nj)
    subst j
    refine transport_col sd hg hr s f d hx 2 (fun Y hy i ni => cross_last hg (s Y) ?_ ni)
    exact fun k nk => (tg Y hy k nk).trans (z _ (Function.update_self ..) k nk)
  · exact tg X hx j nj

theorem vanish (init : ∀ X, X 2 = 0 → mixed G h X = 0) (hx : X 2 ∈ D) : h X = 0 := by
  refine mixed_eq hg (s X) (k := 0) ?_ ?_ ?_
  · exact Matrix.isSymm_zero
  · rw [f X hx]
    ext i j : 1
    simp [flat_eq]
  · funext j
    rw [transport sd hg hr s f d hx j (.inr fun Y hy k _ => congrFun (init Y hy) k),
      init _ (Function.update_self ..)]
    simp [mixed]

end

/-! ### Conclusion -/

theorem row_facts (hg : Face G) : RowFacts G where
  eq_of := mixed_eq hg
  jet_row hr kr hn kn e _ := row_jet hg hr kr hn kn e
  jet_track := track_jet hg
  propagate sd f z X hx := by
    refine vanish (h := dense G) sd hg (reg_density (live hg)) (sym_density (live hg)) f
      (fun Y _ => (metricAt_c (live hg) Y).divDen_density _ (volumeAt (live hg) Y))
      (fun Y hy => ?_) hx
    funext j
    simp [mixed, z Y hy]
  linear sd v hr s f z X hx :=
    vanish sd hg (reg_L (live hg) hr) (sym_L (live hg) hr s) f
      (fun Y hy => div_L (live hg) hr s (v Y hy)) z hx
  translate sd v hr s f X hx j init :=
    transport sd hg (reg_L (live hg) hr) (sym_L (live hg) hr s) f
      (fun Y hy => div_L (live hg) hr s (v Y hy)) hx j init

end Row

/-!
## Taking the torus zero mode

Two commuting averages. On fast-periodic functions the composite
kills all tangential derivatives; this includes the ordinary circle
average as a special case. We use it on pairings whose factors
transform by opposite characters.
-/

section FastMean

variable {G : Rest}

variable [IntegrationTheory] [GenericTheory]

/-! ### Translation averages -/

variable {f : K4 → KC}

def avg (d : K4) (f : K4 → KC) (X : K4) : KC :=
  ∫ᶻ t, f (X + (t : K) • d) ∂unitZ

theorem lifts_line (hf : Reg f) (X d : K4) {U : Set K} :
    LiftsOn (fun t => f (X + t • d)) U :=
  .post (.add (.const X) (.smul .id (.const d))) hf.lifts

theorem reg_avg (hf : Reg f) (d) : Reg (avg d f) := by
  obtain ⟨w,u⟩ := hf
  refine ⟨w, ?_, fun X c hc hX => ?_⟩
  · exact .integralZ_finite (f := fun X (t : K) => f (X + t • d)) (by
      change LiftsOn (fun p : K4 × K => f (p.1 + p.2 • d)) _
      exact .post (.add (.fst .id) (.smul (.snd .id) (.const d))) u.lifts)
  · refine arc_integralZ_finite (fun t _ => u.hol (X + t • d)
      (hc.add (.const _)) ?_) (fun s _ => lifts_line ⟨w,u⟩ (c s) d)
    intro s hs
    simpa only [mem_disc, add_sub_add_right_eq_sub] using hX hs

theorem D_avg (hf : Reg f) (d i X) :
    Cal.D i (avg d f) X = avg d (Cal.D i f) X := by
  let v : K4 := Pi.single i 1
  let l (y t : K) := X + y • v + t • d
  have hl {U} : LiftsOn (Function.uncurry l) U :=
    .add (.add (.const X) (.smul (.fst .id) (.const v)))
      (.smul (.snd .id) (.const d))
  have h := hasDifZ_integralZ (μ := unitZ) (t := 0)
      (f := fun y t => f (l y t)) (g := fun y t => Cal.D i f (l y t)) .univ
      (hl.post hf.lifts) (hl.post (hf.D i).lifts) (fun y _ t _ =>
        ((hf.holAt (l y t)).hasDifZ v).congr_line (.of_forall fun s => congrArg f (by
          simp [l, add_smul, ← add_assoc, add_right_comm])))
  simp only [l, zero_smul, add_zero] at h
  exact HasDifZ.difZ (h.congr_line (.of_forall fun s => by simp; rfl))

def Fixed (f : K4 → KC) (d : K4) := ∀ X, f (X+d) = f X

theorem avg_fixed {e} (h : Fixed f e) (d) : Fixed (avg d f) e := by
  unfold Fixed at h
  intro X
  simp only [avg, add_right_comm X e, h]

theorem avg_continuous (hf : Reg f) {d : K4} (h : ∀ k : K, IntK k → Fixed f (k • d))
    (c : K) : Fixed (avg d f) (c • d) := by
  intro X
  have p : PeriodicZ (fun t : K => f (X + t • d)) := fun t k e => by
    beta_reduce
    rw [add_smul, ← add_assoc, h k (cartInt_k.mp e) _]
  refine Eq.trans ?_ (unitZ_translate c p (lifts_line hf X d))
  simp only [avg, add_smul, ← add_assoc, add_right_comm X (c • d)]

theorem D_zero {i} (h : ∀ t : K, Fixed f (t • Pi.single i 1)) (X) :
    Cal.D i f X = 0 :=
  (difZ_congr_line (.of_forall fun t => h t X)).trans
    (Cal.D_const (x := X) i (f X))

/-! ### The fast means -/

def d0 (a : K) : K4 := (2*K.pi/a) • Pi.single 0 1
def d3 : K4 := (2*K.pi) • Pi.single 3 1

def bothAvg (a : K) (f : K4 → KC) : K4 → KC :=
  avg d3 (avg (d0 a) f)

theorem zero_mode (a x f) :
    meanFast a x f = bothAvg a f (Pi.single 2 x) := by
  unfold meanFast mean bothAvg avg
  refine integralZ_congr' (fun t _ => integralZ_congr' (fun y _ => congrArg f ?_))
  funext i
  fin_cases i <;> simp [section4, d3, d0] <;> ring

theorem reg_both (hf : Reg f) (a) : Reg (bothAvg a f) :=
  reg_avg (reg_avg hf _) _

theorem D_both (hf : Reg f) (a i) :
    Cal.D i (bothAvg a f) = bothAvg a (Cal.D i f) := by
  funext X
  rw [bothAvg, D_avg (reg_avg hf _), funext (D_avg hf _ _)]
  rfl

variable {a b : K}

/-- Averaging in Y kills all dependence in Y. -/
theorem avg_fixed0 (ha : a ≠ 0) (hf : Reg f) (p : Fast a b f) (t : K) :
    Fixed (avg (d0 a) f) (t • Pi.single 0 1) := by
  have hn := K.pi_ne_zero
  rw [show t • (Pi.single 0 1 : K4) = (t*a/(2*K.pi)) • d0 a by
    rw [d0, smul_smul]; congr 1; field_simp]
  refine avg_continuous hf (fun k hk X => ?_) _
  rw [show k • d0 a = shift4 (k*(2*K.pi/a)) 0 0 by
    funext i; fin_cases i <;> simp [d0, shift4]]
  exact p _ _ _ _ .zero (by
    convert hk using 1; rw [mul_zero, add_zero]; field_simp)

/-- Thus the Y-average is independently periodic in the angle. -/
theorem avg_fixed3 (ha : a ≠ 0) (hf : Reg f) (p : Fast a b f)
    (k : K) (hk : IntK k) : Fixed (avg (d0 a) f) (k • d3) := by
  let y := -(b*k)*(2*K.pi)/a
  have hn := K.pi_ne_zero
  have hp : a*y/(2*K.pi)+b*k = 0 := by unfold y; field_simp; ring
  intro X
  rw [← avg_fixed0 ha hf p y (X + k • d3), add_assoc,
    show k • d3 + y • Pi.single 0 1 = shift4 y 0 k by
      funext i; fin_cases i <;> simp [d3, shift4, mul_comm]]
  exact avg_fixed (fun X => p X y 0 k hk (hp.symm ▸ IntK.zero)) _ X

theorem tangent_d (ha : a ≠ 0) (hf : Reg f) (p : Fast a b f)
    {i} (hi : i ≠ 2) (x) : meanFast a x (Cal.D i f) = 0 := by
  rw [zero_mode, ← D_both hf]
  refine D_zero (fun t => ?_) _
  fin_cases i
  · exact avg_fixed (avg_fixed0 ha hf p t) _
  · refine avg_fixed (avg_fixed (fun X => ?_) _) _
    change f (X + t • Pi.single 1 1) = _
    rw [show t • (Pi.single 1 1 : K4) = shift4 0 t 0 by
      funext i; fin_cases i <;> simp [shift4]]
    exact p _ _ _ _ .zero (by simp)
  · exact (hi rfl).elim
  · have hn := K.pi_ne_zero
    change Fixed _ (t • Pi.single 3 1)
    rw [show t • (Pi.single 3 1 : K4) = (t/(2*K.pi)) • d3 by
      rw [d3, smul_smul]; congr 1; field_simp]
    exact avg_continuous (reg_avg hf _) (avg_fixed3 ha hf p) _

theorem reg_meanFast (hf : Reg f) (a) : Reg (fun x => meanFast a x f) := by
  simp only [zero_mode]
  exact (reg_both hf a).pre_linear (LinearMap.single K (fun _ : ι => K) 2)

theorem dif_meanFast (hf : Reg f) (a x) :
    HasDifZ (fun t => meanFast a t f) x 1 (meanFast a x (Cal.D 2 f)) := by
  simp only [zero_mode, ← D_both hf]
  refine (((reg_both hf a).holAt _).hasDifZ _).congr_line
    (.of_forall fun t => congrArg (bothAvg a f) ?_)
  funext i
  by_cases e : i = 2 <;> simp [e]

theorem mean_const (c : KC) : mean (fun _ => c) = c := by
  rw [mean, integralZ_const, unitZ_mass, one_smul]

theorem meanFast_change (h : Still f) (a x) :
    meanFast a x f = mean (fun u => f (section4 x u)) := by
  have e (u y) :
      f (Function.update (section4 x u) 0 (y/a)) = f (section4 x u) := by
    convert h (section4 x u) (y/a) 0 0 .zero using 2
    funext i; fin_cases i <;> simp [section4, shift4]
  simp only [meanFast, e, mean_const]

theorem meanFast_eq {x} {g} (h : ∀ X, X 2 = x → f X = g X) (a) :
    meanFast a x f = meanFast a x g := by
  unfold meanFast
  exact congrArg _ (funext fun u => congrArg _ (funext fun y => h _ rfl))

theorem meanFast_sub (a x) (f g : K4 → KC) :
    meanFast a x (fun X => f X - g X) = meanFast a x f - meanFast a x g := by
  simp only [meanFast, mean, integralZ_sub]

theorem meanFast_zero (a x) : meanFast a x (fun _ => 0) = 0 := by
  simp only [meanFast, mean_const]

/-! ### Divergence -/

variable {V : K4 → ι → KC}

open WAction.Skin (divergence)

theorem mean_div (ha : a ≠ 0) (r : Reg V) (p : Fast a b V) (x) :
    meanFast a x (divergence V) = meanFast a x (Cal.D 2 (fun X => V X 2)) := by
  calc
    _ = ∑ i, meanFast a x (Cal.D i (fun X => V X i)) := by
      simp only [meanFast, mean, divergence, integralZ_sum]
    _ = _ := Finset.sum_eq_single_of_mem 2 (Finset.mem_univ _) (fun i _ hi =>
      tangent_d ha (r.apply i) (fun _ _ _ _ hk e => congrFun (p _ _ _ _ hk e) i) hi x)

theorem dif_div (ha : a ≠ 0) (r : Reg V) (p : Fast a b V) (x) :
    HasDifZ (fun t => meanFast a t (fun X => V X 2)) x 1 (meanFast a x (divergence V)) := by
  rw [mean_div ha r p]; exact dif_meanFast (r.apply 2) a x

theorem div_null (ha : a ≠ 0) (r : Reg V) (p : Fast a b V)
    (z : ∀ X, V X 2 = 0) (x) :
    meanFast a x (divergence V) = 0 := by
  have h : Cal.D 2 (fun _ : K4 => (0 : KC)) = fun _ => 0 :=
    funext fun _ => Cal.D_const ..
  rw [mean_div ha r p, funext z, h, meanFast_zero]

end FastMean

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.SkinProof
