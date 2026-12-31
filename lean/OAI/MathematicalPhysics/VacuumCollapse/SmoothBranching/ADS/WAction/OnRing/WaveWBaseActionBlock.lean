module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar

import Mathlib.Tactic.LinearCombination

/-!
# Compact equations in differential rings

* `WAction.OnRing`: differential ring versions of the compact operators;
  dual-lifting formulas. Working in differential rings lets us augment
  spacetime derivatives with variations of any order.
* `OnRing.N_conformal`: explicit compact Ricci equation, via the
  conformal transformation formula of EE.
* `OnRing.Block`: formulas in Fefferman–Graham gauge, for expanding at
  the wall and extracting tree interactions.

We take the derivations + compact data + volume-density argument as
inputs. As in the local API we don't require a choice of signature or a
volume intrinsic to the metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ext Ext.EE
open scoped Matrix DualNumber

variable {ι R : Type} [CommRing R] [Algebra ℚ R]
variable (D : CoordD ι R)

local notation "M" => Matrix ι ι R

def jet (g : M) : Raw.MJ ι R :=
  (g, D.dm g, D.ddm g)

def wjet (z : R) (g : M) : Raw.MJ ι R :=
  Raw.weight z (D.ds z) (D.dds z) (jet D g)

theorem jet_duo (g h : M) :
    jet D.dual (duoM g h) = Raw.duoJ (jet D g) (jet D h) := by
  rw [jet, D.dm_duoM, D.ddm_duoM]; rfl

theorem wjet_duo (z : R) (g h : M) :
    wjet D.dual (duo z 0) (duoM g h) = Raw.duoJ (wjet D z g) (wjet D z h) := by
  simp only [wjet, jet_duo, CoordD.ds, CoordD.dds, CoordD.dv, CoordD.dual_duo, map_zero,
    Raw.weight, Raw.duoJ, Matrix.of_apply, sq,
    show (6 : R[ε]) = duo 6 0 from rfl, two_duo,
    duo_mul, duoM_smul, duoM_sub, duoM_add,
    zero_mul, mul_zero, add_zero, zero_smul]

theorem jet_zero : jet D 0 = 0 := by
  ext <;> simp [jet, CoordD.ddm, CoordD.dm]

theorem wjet_zero (z : R) : wjet D z 0 = 0 := by
  simp [wjet, jet_zero, Raw.weight]
  exact ⟨rfl, rfl⟩

theorem wjet_const (z : R) (g : M) :
    wjet D.dual (duo z 0) (duoM g 0) = Raw.constJ (wjet D z g) := by
  rw [wjet_duo, wjet_zero]; rfl

variable [Fintype ι] [DecidableEq ι]

variable (o : Kind) (z μ : R) (g : Matrix ι ι R)

def data : Raw.State ι R :=
  (wjet D z g, g⁻¹, μ)

/-- Lifted volume density in the dual numbers at variation h. -/
def volDuo (h : M) : R[ε] :=
  duo μ (Raw.dvol μ g⁻¹ h)

theorem volDuo_zero (h : M) :
    volDuo 0 g h = 0 := by
  simp [volDuo, Raw.dvol]
  rfl

theorem data_duo (hg : IsUnit g.det) (h : M) :
    data D.dual (duo z 0) (volDuo μ g h) (duoM g h) =
      Raw.tangent (data D z μ g) (wjet D z h) := by
  rw [data, wjet_duo, inv_duoM hg]; rfl

theorem data_sound (hg : IsMetric g) :
    Raw.Sound (data D z μ g) :=
  ⟨hg, rfl⟩

def T : M :=
  Raw.T o (data D z μ g)

def dT (h : M) : M :=
  Raw.dT o (data D z μ g) (wjet D z h)

def d2T (h k : M) : M :=
  Raw.d2T o (data D z μ g) (wjet D z h) (wjet D z k)

def d3T (h k l : M) : M :=
  Raw.d3T o (data D z μ g) (wjet D z h) (wjet D z k) (wjet D z l)

def p2T (h k c : M) : M :=
  Raw.p2T o (data D z μ g) (wjet D z h) (wjet D z k) (wjet D z c)

def p3T (h k l a b c : M) : M :=
  Raw.p3T o (data D z μ g) (wjet D z h) (wjet D z k) (wjet D z l)
    (wjet D z a) (wjet D z b) (wjet D z c)

abbrev N := T D .ric z 0 g
abbrev dN := dT D .ric z 0 g
abbrev d2N := d2T D .ric z 0 g
abbrev d3N := d3T D .ric z 0 g
abbrev p2N := p2T D .ric z 0 g
abbrev p3N := p3T D .ric z 0 g

abbrev B := T D .ein z 0 g
abbrev dB := dT D .ein z 0 g
abbrev d2B := d2T D .ein z 0 g
abbrev d3B := d3T D .ein z 0 g
abbrev p2B := p2T D .ein z 0 g
abbrev p3B := p3T D .ein z 0 g

abbrev S := T D .den z μ g
abbrev dS := dT D .den z μ g
abbrev d2S := d2T D .den z μ g
abbrev d3S := d3T D .den z μ g
abbrev p2S := p2T D .den z μ g
abbrev p3S := p3T D .den z μ g

section

-- Help typeclass search at iterated dual numbers.

attribute [local instance] Raw.dualRing Raw.dualAlg

variable {g} (hg : IsUnit g.det)
include hg

theorem T_duo (h : M) :
    T D.dual o (duo z 0) (volDuo μ g h) (duoM g h) =
      duoM (T D o z μ g) (dT D o z μ g h) := by
  rw [T, data_duo D z μ g hg, Raw.T_tangent]; rfl

theorem dT_duo (h k c : M) :
    dT D.dual o (duo z 0) (volDuo μ g h) (duoM g h) (duoM k c) =
      duoM (dT D o z μ g k) (p2T D o z μ g h k c) := by
  rw [dT, data_duo D z μ g hg, wjet_duo, Raw.dT_tangent_p2]; rfl

theorem p2T_duo (h k l a b c f : M) :
    p2T D.dual o (duo z 0) (volDuo μ g h) (duoM g h)
        (duoM k c) (duoM l b) (duoM a f) =
      duoM (p2T D o z μ g k l a) (p3T D o z μ g h k l a b c + dT D o z μ g f) := by
  rw [p2T, data_duo D z μ g hg, wjet_duo, wjet_duo, wjet_duo, Raw.p2T_tangent]; rfl

theorem N_duo (h : M) :
    N D.dual (duo z 0) (duoM g h) =
      duoM (N D z g) (dN D z g h) := by
  simpa only [volDuo_zero] using T_duo D .ric z 0 hg h

theorem dN_duo (h k c : M) :
    dN D.dual (duo z 0) (duoM g h) (duoM k c) =
      duoM (dN D z g k) (p2N D z g h k c) := by
  simpa only [volDuo_zero] using dT_duo D .ric z 0 hg h k c

theorem p2N_duo (h k l a b c f : M) :
    p2N D.dual (duo z 0) (duoM g h) (duoM k c) (duoM l b) (duoM a f) =
      duoM (p2N D z g k l a) (p3N D z g h k l a b c + dN D z g f) := by
  simpa only [volDuo_zero] using p2T_duo D .ric z 0 hg h k l a b c f

theorem dT_const (h k : M) :
    dT D.dual o (duo z 0) (volDuo μ g h) (duoM g h) (duoM k 0) =
      duoM (dT D o z μ g k) (d2T D o z μ g h k) := by
  rw [dT, data_duo D z μ g hg, wjet_const, Raw.dT_tangent_const]; rfl

theorem d2T_const (h k l : M) :
    d2T D.dual o (duo z 0) (volDuo μ g h) (duoM g h) (duoM k 0) (duoM l 0) =
      duoM (d2T D o z μ g k l) (d3T D o z μ g h k l) := by
  rw [d2T, data_duo D z μ g hg, wjet_const, wjet_const, Raw.d2T_tangent_const]; rfl

theorem N_second (h k c : M) :
    N D.dual.dual (duo (duo z 0) 0) (duoM (duoM g h) (duoM k c)) =
      duoM (duoM (N D z g) (dN D z g h))
        (duoM (dN D z g k) (p2N D z g h k c)) := by
  rw [N_duo _ _ (isUnit_det_duoM hg h), N_duo D z hg, dN_duo D z hg]

theorem N_third (h k l a b c f : M) :
    N D.dual.dual.dual (duo (duo (duo z 0) 0) 0)
        (duoM (duoM (duoM g h) (duoM k c)) (duoM (duoM l b) (duoM a f))) =
      duoM
        (duoM (duoM (N D z g) (dN D z g h))
          (duoM (dN D z g k) (p2N D z g h k c)))
        (duoM (duoM (dN D z g l) (p2N D z g h l b))
          (duoM (p2N D z g k l a) (p3N D z g h k l a b c + dN D z g f))) := by
  rw [N_second _ _ (isUnit_det_duoM hg h), N_duo D z hg, dN_duo D z hg, dN_duo D z hg,
    p2N_duo D z hg]

end

theorem dT_zero : dT D o z μ g 0 = 0 := by
  rw [dT, wjet_zero, (Raw.dT_linear _ _).map_zero]

/-! ## Compact conformal Ricci -/

theorem metricJet (hg : IsMetric g) : IsMetricJet g (D.dm g) (D.ddm g) :=
  ⟨⟨hg.isSymm, fun _ => hg.isSymm.map _, fun _ _ => (hg.isSymm.map _).map _,
     fun i j => Matrix.ext fun _ _ => D.commute i j _⟩, hg.isUnit_det⟩

omit [Fintype ι] [DecidableEq ι] in
theorem dds_symm : (D.dds z).IsSymm :=
  Matrix.IsSymm.ext fun i j => D.commute j i z

theorem N_jet [EE.Theory] (hd : Fintype.card ι = 4)
    {dz : ι → R} {ddz : M} (hz : ddz.IsSymm)
    {dg : ι → M} {ddg : ι → ι → M} (hg : IsMetricJet g dg ddg) :
    Raw.N (Raw.weight z dz ddz (g, dg, ddg), g⁻¹, μ) =
      let H := hess (christ g⁻¹ dg) dz ddz
      z ^ 2 • ricci g⁻¹ dg ddg +
        (2 * z) • H +
        (z * pair g⁻¹ H + 3 * (1 - dz ⬝ᵥ (g⁻¹ *ᵥ dz))) • g := by
  change ricci g⁻¹ (weightOne z dz g dg) (weightTwo z dz ddz g dg ddg) +
    (3 : R) • g = _
  rw [(hg.weightFacts z dz hz).ricci_weight, conformalTerm, hd]
  simp only [hg.isMetric.pair_inv, Matrix.mul_sub, Matrix.mul_smul,
    g.nonsing_inv_mul hg.isUnit_det, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, hd, Nat.cast_ofNat, smul_eq_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (-3 * (dz ⬝ᵥ (g⁻¹ *ᵥ dz)) * g i j) * (two_mul_half (R := R))

theorem N_conformal [EE.Theory] (hd : Fintype.card ι = 4)
    {g : M} (hg : IsMetric g) :
    N D z g =
      z ^ 2 • D.ricci g + (2 * z) • D.hess g z +
      (z * pair g⁻¹ (D.hess g z) + 3 * (1 - D.ds z ⬝ᵥ (g⁻¹ *ᵥ D.ds z))) • g :=
  N_jet z 0 g hd (dds_symm D z) (metricJet D g hg)

/-! ## Ordinary curvature in terms of Christoffels -/

def ricciConn (Γ : ι → ι → ι → R) : M :=
  Matrix.of fun i j => ∑ a,
    (D a (Γ a j i) - D j (Γ a a i) +
      ∑ b, (Γ a a b * Γ b j i - Γ a j b * Γ b a i))

theorem ricci_eq {g : M} (hg : IsUnit g.det) :
    D.ricci g = ricciConn D (D.christ g) := by
  unfold ricciConn
  simp only [D.deriv_christ hg]
  rfl

/-- Divergence (connection torsion-free) of a mixed tensor,
one upper and one lower index. -/
def divMix (Γ : ι → ι → ι → R) (A : M) (i : ι) : R :=
  ∑ a, (D a (A a i) + ∑ b, (Γ a a b * A b i - Γ a i b * A b a))

omit [DecidableEq ι] in
theorem divMix_smul {s : R} (hs : D.IsConst s) (Γ : ι → ι → ι → R) (A : M) (i : ι) :
    divMix D Γ (s • A) i = s * divMix D Γ A i := by
  simp only [divMix, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz, hs _,
    mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_add, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)

/-! ## Fefferman–Graham gauge

The compact four-dimensional metric has the form `border γ`:
unit in the 00 (`y`) component, `γ` in the tangential block, zero in the mixed slots.
The second fundamental form is `K = γ'/2` in this gauge. See

* `christ` lemmas and `ricci_yy/yi/ij`: unweighted block decomposition;
* `N_yy/yi/ij`: with defining function `y`;
* `quad_yy/yi/ij`: same compact equations as low-degree polynomials
  after introducing extra variables: tangential metric and connection,
  and extrinsic curvature with two indices down and with one up (both
  divided by a factor of y).

As before index zero first. We compute just the three blocks as
there's no need to compute both off-diagonals (symmetry).
-/

namespace Block

open Collar

variable (D : CoordD (Fin 4) R)

def subD : CoordD (Fin 3) R :=
  ⟨fun i => D i.succ, fun i j => D.commute i.succ j.succ⟩

def prime (γ : M3 R) : M3 R :=
  γ.map (D 0)

def K (γ : M3 R) : M3 R :=
  (half : R) • prime D γ

/-- Shape operator. -/
def shape (γ : M3 R) : M3 R :=
  γ⁻¹ * K D γ

variable {γ : M3 R}

theorem K_symm (hγ : IsMetric γ) : (K D γ).IsSymm :=
  (hγ.isSymm.map _).smul _

theorem K_sq_symm (hγ : IsMetric γ) : (K D γ * shape D γ).IsSymm := by
  rw [Matrix.IsSymm, shape, Matrix.transpose_mul, Matrix.transpose_mul, (K_symm D hγ).eq,
    hγ.inv_isSymm.eq, Matrix.mul_assoc]

section

omit [Algebra ℚ R]

theorem border_mul_inv (hγ : IsUnit γ.det) :
    border γ * border γ⁻¹ = 1 := by
  rw [border_mul, γ.mul_nonsing_inv hγ, border_one]

theorem border_inv (hγ : IsMetric γ) :
    (border γ)⁻¹ = border γ⁻¹ :=
  Matrix.inv_eq_right_inv (border_mul_inv hγ.isUnit_det)

theorem border_metric (hγ : IsMetric γ) :
    IsMetric (border γ) :=
  ⟨by rw [Matrix.IsSymm, border_transpose, hγ.isSymm.eq],
    Matrix.isUnit_det_of_right_inverse (border_mul_inv hγ.isUnit_det)⟩

theorem border_duo (γ h : M3 R) :
    border (duoM γ h) = duoM (border γ) (block 0 0 0 h) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [border, block_zero, block_succ, put_zero, put_succ, duoM_apply] <;> rfl

end

omit [Algebra ℚ R] in
private theorem sum4 (f : Fin 4 → R) :
    ∑ i, f i = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ _

variable (hγ : IsMetric γ)
include hγ

theorem shape_sum (i j : Fin 3) :
    half * ∑ a, γ⁻¹ i a * D 0 (γ j a) = shape D γ i j := by
  rw [shape, K, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [hγ.isSymm.apply a j]; rfl

theorem christ_yyy :
    D.christ (border γ) 0 0 0 = 0 := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, put_succ, sum4]

theorem christ_yyi (i : Fin 3) :
    D.christ (border γ) 0 0 i.succ = 0 := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]

theorem christ_yiy (i : Fin 3) :
    D.christ (border γ) 0 i.succ 0 = 0 := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]

theorem christ_yij (i j : Fin 3) :
    D.christ (border γ) 0 i.succ j.succ = -K D γ i j := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]
  rfl

theorem christ_iyy (i : Fin 3) :
    D.christ (border γ) i.succ 0 0 = 0 := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]

theorem christ_iyj (i j : Fin 3) :
    D.christ (border γ) i.succ 0 j.succ = shape D γ i j := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]
  exact shape_sum D hγ _ _

theorem christ_ijy (i j : Fin 3) :
    D.christ (border γ) i.succ j.succ 0 = shape D γ i j := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]
  exact shape_sum D hγ _ _

theorem christ_ijk (i j k : Fin 3) :
    D.christ (border γ) i.succ j.succ k.succ = (subD D).christ γ i j k := by
  unfold CoordD.christ christ
  rw [border_inv hγ]
  simp [CoordD.dm, border, block_succ, put_succ, sum4]
  rfl

theorem ricci_yy :
    D.ricci (border γ) 0 0 =
      -(D 0 (shape D γ).trace) - (shape D γ * shape D γ).trace := by
  rw [ricci_eq D (border_metric hγ).isUnit_det]
  simp [ricciConn, sum4, christ_yyy D hγ, christ_yyi D hγ,
    christ_yiy D hγ, christ_iyy D hγ, christ_iyj D hγ, christ_ijy D hγ, christ_ijk D hγ]
  simp [Matrix.trace, Matrix.mul_apply, Finset.sum_add_distrib, sub_eq_add_neg]

theorem ricci_yi (i : Fin 3) :
    D.ricci (border γ) 0 i.succ =
      divMix (subD D) ((subD D).christ γ) (shape D γ) i - D i.succ (shape D γ).trace := by
  rw [ricci_eq D (border_metric hγ).isUnit_det]
  simp [ricciConn, sum4, christ_yyy D hγ, christ_yyi D hγ,
    christ_yiy D hγ, christ_yij D hγ, christ_iyy D hγ, christ_ijy D hγ, christ_ijk D hγ]
  simp [divMix, Matrix.trace, Finset.sum_add_distrib, subD]
  abel

theorem ricci_ij (i j : Fin 3) :
    D.ricci (border γ) i.succ j.succ =
      (subD D).ricci γ i j -
      prime D (K D γ) i j +
      2 * (K D γ * shape D γ) i j -
      (shape D γ).trace * K D γ i j := by
  rw [ricci_eq D (border_metric hγ).isUnit_det, ricci_eq _ hγ.isUnit_det]
  simp [ricciConn, sum4, christ_yyy D hγ, christ_yyi D hγ,
    christ_yiy D hγ, christ_yij D hγ, christ_iyj D hγ, christ_ijy D hγ, christ_ijk D hγ]
  have hp : ∑ x, shape D γ x j * K D γ x i = (K D γ * shape D γ) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(K_symm D hγ).apply i x, mul_comm]
  rw [(K_symm D hγ).apply i j, ← Matrix.mul_apply, (K_sq_symm D hγ).apply i j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hp, Matrix.trace, Matrix.diag_apply, subD, prime, Matrix.map_apply, two_mul]
  abel

/-- Defining function is first coordinate. -/
def RadialCoord (y : R) : Prop :=
  D.ds y = Pi.single 0 1

variable {y : R} (hy : RadialCoord D y)

include hy

/-- The defining-function Hessian is the second fundamental form. -/
theorem hess_eq :
    D.hess (border γ) y = block 0 0 0 (K D γ) := by
  have e : D.dds y = 0 := by
    ext i j
    rw [CoordD.dds, hy, Matrix.of_apply, CoordD.dv, Pi.single_apply]
    split <;> simp
  ext i j
  rw [CoordD.hess, hy, e, hess, Matrix.of_apply, nablaCov]
  simp only [Pi.single_apply, Matrix.zero_apply, zero_sub, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [block_succ, put_succ, christ_yyy D hγ, christ_yyi D hγ, christ_yiy D hγ, christ_yij D hγ]

theorem lap_eq :
    pair (border γ)⁻¹ (D.hess (border γ) y) = (shape D γ).trace := by
  rw [hess_eq D hγ hy, (border_metric hγ).pair_inv, border_inv hγ]
  simp [shape, Matrix.trace, Matrix.mul_apply, border, sum4, block_succ, put_succ]

theorem norm_eq :
    D.ds y ⬝ᵥ ((border γ)⁻¹ *ᵥ D.ds y) = 1 := by
  rw [hy, border_inv hγ]
  simp [border]

section

variable [EE.Theory]

theorem N_eq :
    N D y (border γ) =
      y ^ 2 • D.ricci (border γ) + (2 * y) • block 0 0 0 (K D γ) +
      (y * (shape D γ).trace) • border γ := by
  rw [N_conformal D y (Fintype.card_fin _) (border_metric hγ),
    norm_eq D hγ hy, lap_eq D hγ hy, hess_eq D hγ hy, sub_self, mul_zero, add_zero]

theorem N_yy :
    N D y (border γ) 0 0 =
      y ^ 2 * (-(D 0 (shape D γ).trace) - (shape D γ * shape D γ).trace) +
      y * (shape D γ).trace := by
  rw [N_eq D hγ hy, ← ricci_yy D hγ]
  simp [border]

theorem N_yi (i : Fin 3) :
    N D y (border γ) 0 i.succ =
      y ^ 2 * (divMix (subD D) ((subD D).christ γ) (shape D γ) i -
        D i.succ (shape D γ).trace) := by
  rw [N_eq D hγ hy, ← ricci_yi D hγ]
  simp [border, put_succ]

theorem N_ij :
    (N D y (border γ)).submatrix Fin.succ Fin.succ =
      y ^ 2 • ((subD D).ricci γ - prime D (K D γ) +
        (2 : R) • (K D γ * shape D γ) - (shape D γ).trace • K D γ) +
      (2 * y) • K D γ +
      (y * (shape D γ).trace) • γ := by
  ext i j
  rw [N_eq D hγ hy]
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, ricci_ij D hγ]
  simp [border, block_succ, put_succ]

end

/-! ### Quadratic presentation -/

variable {h d : M3 R} (hp : prime D γ = y • h) (hd : γ⁻¹ * h = d)

omit hγ hy

include hp in
theorem K_eq :
    K D γ = (half * y) • h := by
  rw [K, hp, smul_smul]

include hp hd in
theorem shape_eq :
    shape D γ = (half * y) • d := by
  rw [shape, K_eq D hp, Matrix.mul_smul, hd]

include hy

theorem RadialCoord.zero : D 0 y = 1 := by
  simpa [CoordD.ds] using congrFun hy 0

theorem RadialCoord.succ (i : Fin 3) : D i.succ y = 0 := by
  simpa [CoordD.ds] using congrFun hy i.succ

include hp in
theorem prime_K_eq :
    prime D (K D γ) = (half : R) • h + (half * y) • prime D h := by
  rw [K_eq D hp]
  ext i j
  simp only [prime, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Derivation.leibniz, hy.zero, half, Derivation.map_algebraMap]
  ring

variable [EE.Theory]
include hγ hp hd

theorem quad_yy :
    N D y (border γ) 0 0 =
      y ^ 2 * (-(half * y) * D 0 d.trace - (half * y) ^ 2 * (d * d).trace) := by
  rw [N_yy D hγ hy, shape_eq D hp hd]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Derivation.leibniz, hy.zero, half, Derivation.map_algebraMap]
  ring

theorem quad_yi (i : Fin 3) :
    N D y (border γ) 0 i.succ =
      y ^ 2 * ((half * y) *
        (divMix (subD D) ((subD D).christ γ) d i - D i.succ d.trace)) := by
  have hc (j : Fin 3) : D j.succ (half * y) = 0 := by
    simp [Derivation.leibniz, half, hy.succ]
  rw [N_yi D hγ hy, shape_eq D hp hd, divMix_smul (subD D) hc, Matrix.trace_smul,
    smul_eq_mul, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, ← mul_sub]

theorem quad_ij :
    (N D y (border γ)).submatrix Fin.succ Fin.succ =
      y ^ 2 • ((subD D).ricci γ +
        (half : R) • (h - y • prime D h) +
        (2 * (half * y) ^ 2) • (h * d) +
        d.trace • ((half : R) • γ - (half * y) ^ 2 • h)) := by
  rw [N_ij D hγ hy, prime_K_eq D hy hp, shape_eq D hp hd, K_eq D hp,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit hγ hy hp hd [EE.Theory]

theorem RadialCoord.dual (r : RadialCoord D y) : RadialCoord D.dual (duo y 0) := by
  funext i
  cases i using Fin.cases <;>
    simp [CoordD.ds, D.dual_duo, r.zero, r.succ] <;> rfl

omit [Algebra ℚ R] in
theorem block_duo (γ h : M3 R) :
    block 0 0 0 (duoM γ h) = duoM (block 0 0 0 γ) (block 0 0 0 h) := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block_zero, block_succ, put_zero, put_succ, duoM_apply] <;> rfl

end Block

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.OnRing
