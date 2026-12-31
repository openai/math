module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Lead
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# First-order operators; physical tester

[EPacket.Symbol, Slice.3] After velocity (`Lead`), next step in the positive
branch coordinates. Our physical read can be applied even off graph as a
first-order (in time) test on displacement, killing *arbitrary* pure gauges.

* TT is blind to temporal derivatives of gauge. But although its principal
  test kills gauge it can still see low-order contributions.
* Build four auxiliary tests recovering the gauge variable elliptically
  and also blind to temporal derivatives, now using a time derivative. At
  principal level, three longitudinal-spatial components see gauge with
  lowered spatial index. Differentiating one in time and subtracting the
  corresponding temporal-spatial component also reveals the lowered time
  index.
* Subtract the entire gauge response of TT using the auxiliary tests and a
  spatial parametrix.

Also prepares the constraint test (also first-order). Followed by `Frame` for assembly.
Here we construct the test and prove cancellation identities of spatial
symbols. `Leakage` will use these on fields to prove the key `Y_J` (test
annihilates gauge), even as geometry varies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped ER.PolyRel.Tactic Est

open ER PS Pad
open scoped Matrix.Norms.Elementwise

/-! ## First-order operators -/

open scoped Matrix

abbrev Col (ι : Type) := ι → ℝ

/-- A spacetime first-order operator on the glass. Takes values and first derivatives.
Coefficients given by a graded prescription from the low geometry. -/
structure Body (ι κ : Type) [Fintype ι] where
  fn : Inp ℝ → Col κ → Four (Col κ) → Col ι
  linear (j) : IsLinearMap ℝ (Function.uncurry (fn j))
  smooth {j : Inp ℝ} : Temporal (unpack j.g) → ∀ u v, CAt ⊤ (fun k => fn k u v) j
  lowScale (j : Inp ℝ) (s u) : fn (j.scale s) u 0 = s • fn j u 0
  highScale (j : Inp ℝ) (s v) : fn (j.scale s) 0 v = fn j 0 v

namespace Body

theorem C_high (j : Inp ℝ) (u v) :
    j.linC u (Inp.mk 0 v 0 0) = Raw.lorenz u v := by
  have hz : (Inp.mk 0 0 0 0 : Inp ℝ) = 0 := by funext i; cases i <;> rfl
  rw [j.linC_decomp]
  change Raw.lorenz u v + j.linC u (Inp.mk 0 0 0 0) = _
  rw [hz, (j.linC_linear u).map_zero, add_zero]

theorem J_high (g : Ten ℝ) (p z dv) :
    Raw.J g p z 0 dv = (2 : ℝ) • pack (fun i => Raw.mv g (dv i)) := by simp [Raw.J]

theorem J_low (g : Ten ℝ) (p z v) :
    Raw.J g p z v 0 = ∑ i, v i • Raw.physD g p z i := by
  have hl : IsLinearMap ℝ (Raw.J g p z 0) := by polylinear
  rw [Raw.J, ← J_high g p z, hl.map_zero, add_zero]

/-- Linearized constraint. -/
def C : Body (Fin 4) IdS where
  fn j u v := j.linC j.u (Inp.mk u v 0 0)
  linear j := by unfold Function.uncurry; polylinear
  smooth {j} ht u v := by
    polysmooth
    exact Inp.smooth_u (Inp.good_of_temporal ht).1
  lowScale j s u := by
    have hu : (Inp.mk u 0 0 0).scale s = Inp.mk u 0 0 0 := by
      funext i
      cases i <;> simp [Inp.scale, Inp.mk, IdI.weight]
    have he : (j.scale s).u = j.u := by unfold Inp.u; rw [Inp.scale_g]
    rw [he, ← j.linC_scale, hu]
  highScale j s v := by
    rw [C_high, C_high]; unfold Inp.u; rw [Inp.scale_g]

/-- Gauge action. -/
def J : Body IdS (Fin 4) where
  fn j := Raw.J j.g j.p j.z
  linear j := by unfold Function.uncurry; polylinear
  smooth _ _ _ := by polysmooth
  lowScale j s v := by
    rw [J_low, J_low, Inp.scale_g, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (j.scale s).p i = s • j.p i := by funext; simp [Inp.p, Inp.scale, IdI.weight]
    have hz : (j.scale s).z i = s * j.z i := by
      change s ^ 1 * j.z i = _
      rw [pow_one]
    rw [Raw.physD, Raw.physD, hp, hz]
    module
  highScale j s v := by rw [J_high, J_high, Inp.scale_g]

end Body

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {S : Scope} {P : Patch S}

namespace Body

variable (L : Body ι κ)

def low (j : Inp ℝ) := columns (fun u => L.fn j u 0)

def high (j : Inp ℝ) (a : Fin 4) := columns (fun v => L.fn j 0 (Pi.single a v))

-- Characterization for use both in spatial symbol and on actual fields.

theorem low_mulVec (j : Inp ℝ) (u) : L.low j *ᵥ u = L.fn j u 0 :=
  Glass.columns_mulVec (((L.linear j).mk' _).comp (LinearMap.inl ..)).isLinear u

theorem high_mulVec (j : Inp ℝ) (a v) :
    L.high j a *ᵥ v = L.fn j 0 (Pi.single a v) :=
  Glass.columns_mulVec
    ((((L.linear j).mk' _).comp (LinearMap.inr ..)).comp (LinearMap.single ..)).isLinear v

theorem high_sum (j : Inp ℝ) (v) :
    ∑ a, L.high j a *ᵥ v a = L.fn j 0 v := by
  simp only [high_mulVec]
  let h := ((L.linear j).mk' _).comp (LinearMap.inr ..)
  exact (map_sum h _ _).symm.trans (congrArg _ (Finset.univ_sum_single v))

theorem formula (j : Inp ℝ) (u v) :
    L.fn j u v = L.low j *ᵥ u + ∑ a, L.high j a *ᵥ v a := by
  rw [low_mulVec, high_sum]
  simpa using (L.linear j).map_add (u, 0) (0, v)

def sym (G : Glass) (x : X 4) (k : X 4) :=
  ∑ a, k a • L.high (G.input x) a

def sp (G : Glass) (z : Z4) := L.sym G z.1 (X.cons 0 z.2)

theorem sym_mulVec (G : Glass) (x : X 4) (k : X 4) (v) :
    L.sym G x k *ᵥ v = L.fn (G.input x) 0 (fun a => k a • v) := by
  rw [sym, Matrix.sum_mulVec, ← high_sum]
  simp [Matrix.smul_mulVec, Matrix.mulVec_smul]

omit [Fintype κ] in
theorem sym_cons (G : Glass) (x : X 4) (t : ℝ) (ξ : X 3) :
    L.sym G x (X.cons t ξ) = L.sp G (x, ξ) + t • L.high (G.input x) 0 := by
  simp only [sp, sym, Fin.sum_univ_succ, X.cons_zero, X.cons_succ, zero_smul, zero_add]
  rw [add_comm]

theorem C_sym (G : Glass) (x : X 4) (k : X 4) (v) :
    C.sym G x k *ᵥ v = Raw.symC (G.inv x) k v := by
  rw [sym_mulVec, C]
  exact (C_high ..).trans (Raw.lorenz_symbol ..)

theorem J_sym (G : Glass) (x : X 4) (k : X 4) (v) :
    J.sym G x k *ᵥ v = Raw.symJ (G.g x) k v := by
  rw [sym_mulVec, J]
  refine (J_high ..).trans ?_
  rw [Raw.symJ, Raw.symMul]
  congr 2
  funext i j
  change Raw.mv (G.g x) (k i • v) j = _
  simp only [Raw.mv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

end Body

namespace Rig.Geo

variable {R : Rig P} {g : ℋ (ℝ → Glass)} (hg : R.Geo g) (L : Body ι κ)
include hg

theorem low :
    R.Field S.slot (fun t x => cx (L.low ((g t).input x))) := by
  have h := hg.graded (f := L.low) 1
    (fun _ ht => Glass.columns_reg (fun u => L.smooth ht u 0))
    (fun s j => by
      ext; simp [Body.low, columns, L.lowScale])
  simpa using! h.clm cxL

theorem high (a : Fin 4) :
    R.Field 0 (fun t x => cx (L.high ((g t).input x) a)) := by
  have h := hg.graded (f := fun j => L.high j a) 0
    (fun _ ht => Glass.columns_reg (fun _ => L.smooth ht 0 _))
    (fun s j => by
      ext; simp [Body.high, columns, L.highScale])
  simpa using! h.clm cxL

end Rig.Geo

namespace Body

variable (L : Body ι κ)

-- The two spatial symbols (scaled operator `h L = d0 + d1 δ`).

def d0 : Pen S 1 (Mx ι κ) where
  margin := .full
  fn G h z := h • cx (L.low (G.input z.1)) +
    ∑ i, Glass.xi i z • cx (L.high (G.input z.1) i.succ)
  law {P _ _ _} hg hh := by
    change Rig.Step _ S.outer _ at hh
    est [hh.bold, (hg.low L).bold, fun a => (hg.high L a).bold,
      fun i => hg.point (Glass.xi_ofPoint i)] <;> cash P

def d1 : Pen S 0 (Mx ι κ) where
  margin := .full
  fn G _ z := cx (L.high (G.input z.1) 0)
  law hg _ := by simpa using (hg.high L 0).bold

variable (N : Node P)

theorem has_d0_zero :
    (L.d0.q N 0).Has (fun z => Complex.I • cx (L.sp N.g z)) := by
  apply (L.d0.has_q N 0).congr
  intro z _
  evt []
  have : (0 : Coin P).val = 0 := rfl
  rw [sp, sym, Fin.sum_univ_succ]
  simp [this, d0, cx_sum, cx_smul, Glass.xi, Finset.smul_sum, mul_smul]

theorem has_d1 (c : Coin P) :
    (L.d1.q N c).Has (fun z => cx (L.high (N.g.input z.1) 0)) := L.d1.has_q N c

variable (W : Rule κ)

/-- Symbol on velocity graph. -/
def onGraph : Pen S 1 (Mx ι κ) :=
  L.d0 + L.d1 ◆[1] S.velocity W

theorem onGraph_q (c : Coin P) :
    (L.onGraph W).q N c = L.d0.q N c + L.d1.q N c ⋆[c] N.vel W c := by
  rw [onGraph, Pen.add_q, Pen.prod_q]
  rfl

theorem has_cov :
    ((L.onGraph W).q N 0).Has
      (fun z => Complex.I • cx (L.sym N.g z.1 (N.g.cov z))) := by
  rw [onGraph_q, Coin.zero_star, N.vel_zero, Node.root, point_scalarUnit]
  apply Q.Has.congr (by est [L.has_d0_zero N, L.has_d1 N])
  intro z _
  evt []
  change Complex.I • cx (L.sp N.g z) + N.g.rho z • cx (L.high (N.g.input z.1) 0) =
    Complex.I • cx (L.sym N.g z.1 (X.cons (-N.g.ham z) z.2))
  rw [sym_cons, cx_add, cx_smul, smul_add, smul_smul, Glass.rho,
      Complex.ofReal_neg, mul_neg, neg_mul]

omit [Fintype κ] in
theorem dt_sym (G : Glass) (x : X 4) :
    L.high (G.input x) 0 = L.sym G x (X.cons 1 0) := by
  simp [sym, Fin.sum_univ_succ]

end Body

/-! ## Longitudinal tests -/

namespace Tester

-- Flat matrix algebra first.

open Glass

def flat (k v : X 4) : Ten ℝ := (2 : ℝ) • Raw.symMul k v

def dt : X 4 := X.cons 1 0

def inc := columns (flat dt)

def take := columns (fun h : Ten ℝ =>
  X.cons (unpack h 0 0 / 2) (fun i => unpack h 0 i.succ))

def A (z : Z4) := columns (fun h : Ten ℝ =>
  X.cons 0 (fun i => unpack h 1 i.succ + z.2 i / (2 * n z) * unpack h 1 1))

def B (z : Z4) := columns (fun h : Ten ℝ =>
  X.cons (unpack h 1 1 / (2 * n z)) (0 : X 3))

def met (g : Ten ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (unpack g)

theorem inc_mul (v : X 4) : inc *ᵥ v = flat dt v :=
  columns_mulVec (by unfold flat; polylinear) v

-- Componentwise linearity of these flat expressions.

local macro "flat_linear" : tactic =>
  `(tactic| (
    constructor <;> intros <;> funext i <;> induction i using Fin.cases <;>
    simp only [unpack, X.cons_zero, X.cons_succ, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] <;> ring))

theorem take_mul (h : Ten ℝ) :
    take *ᵥ h = X.cons (unpack h 0 0 / 2) (fun i => unpack h 0 i.succ) := by
  apply columns_mulVec
  flat_linear

theorem flat_entry (k v) (i j : Fin 4) :
    unpack (flat k v) i j = k i * v j + k j * v i := by
  change 2 * unpack (pack (fun i j => k i * v j)) i j = _
  rw [unpack_pack]
  simp [half]

theorem met_mul (g : Ten ℝ) (v : X 4) : met g *ᵥ v = Raw.mv g v := rfl

theorem A_mul (z : Z4) (h : Ten ℝ) :
    A z *ᵥ h =
      X.cons 0 (fun i => unpack h 1 i.succ + z.2 i / (2 * n z) * unpack h 1 1) := by
  apply columns_mulVec
  flat_linear

theorem B_mul (z : Z4) (h : Ten ℝ) :
    B z *ᵥ h = X.cons (unpack h 1 1 / (2 * n z)) (0 : X 3) := by
  apply columns_mulVec
  flat_linear

theorem take_inc : take * inc = 1 := by
  apply Matrix.ext_of_mulVec_single; intro v
  rw [← Matrix.mulVec_mulVec, take_mul, inc_mul, Matrix.one_mulVec]
  funext i; induction i using Fin.cases <;> simp [flat_entry, dt]

theorem dt1 : dt 1 = 0 := rfl

theorem A_inc (z : Z4) : A z * inc = 0 := by
  apply Matrix.ext_of_mulVec_single; intro v
  rw [← Matrix.mulVec_mulVec, A_mul, inc_mul, Matrix.zero_mulVec]
  funext i; induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [flat_entry, dt1, show dt i.succ = 0 from by simp [dt]]

theorem B_inc (z : Z4) : B z * inc = 0 := by
  apply Matrix.ext_of_mulVec_single; intro v
  rw [← Matrix.mulVec_mulVec, B_mul, inc_mul, Matrix.zero_mulVec]
  funext i; induction i using Fin.cases <;> simp [flat_entry, dt1]

theorem met_inv {g u : Ten ℝ} (hu : Raw.IsInv g u) : met g * met u = 1 := by
  apply Matrix.ext_of_mulVec_single; intro v
  rw [← Matrix.mulVec_mulVec, met_mul, met_mul, hu.mv_mv, Matrix.one_mulVec]

theorem high0 (G : Glass) (x : X 4) :
    Body.J.high (G.input x) 0 = inc * met (G.g x) := by
  apply Matrix.ext_of_mulVec_single; intro v
  rw [← Matrix.mulVec_mulVec, inc_mul, met_mul, Body.dt_sym, Body.J_sym]
  rfl

-- Principal test applied to spatial Lie part.

theorem elliptic {G : Glass} {z : Z4} (h : G.Good z) :
    -(A z - B z * Body.J.sp G z * met (G.inv z.1) * take) * Body.J.sp G z =
      n z • met (G.g z.1) := by
  apply Matrix.ext_of_mulVec_single; intro v
  have hs (w) : Body.J.sp G z *ᵥ w =
      flat (X.cons 0 z.2) (Raw.mv (G.g z.1) w) := Body.J_sym ..
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec,
    Matrix.sub_mulVec, hs, met_mul, h.isInv.mv_mv, A_mul, B_mul, take_mul]
  rw [met_mul]
  have hc (x) (f : X 3) : X.cons x f 1 = f 0 := rfl
  have hf : z.2 0 = -n z := by simp [n]
  funext i
  induction i using Fin.cases <;>
    simp only [flat_entry, hc, hf, X.cons_succ, X.cons_zero, Pi.neg_apply,
      Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, zero_div] <;>
    field_simp [h.cone.ne'] <;> ring

end Tester

namespace Glass

theorem tt_mul (G : Glass) (z : Z4) (h) :
    G.tt z *ᵥ h = G.flux z • Raw.readTT (G.axes z) h := by
  change ((G.topB z *ᵥ h) ∘ BIndex.y) = _
  rw [topB, Matrix.smul_mulVec, split_mulVec]
  rfl

namespace Good

variable {G : Glass} {z : Z4} (h : G.Good z)
include h
open Tester

theorem tt_sym_zero {k : X 4} (hk : ∀ i, k ⬝ᵥ G.axes z i = 0) :
    G.tt z * Body.J.sym G z.1 k = 0 := by
  apply Matrix.ext_of_mulVec_single; intro i
  rw [← Matrix.mulVec_mulVec, Body.J_sym, tt_mul,
    Raw.readTT_symJ ⟨hk, h.screen.ortho⟩, smul_zero, Matrix.zero_mulVec]

theorem tt_sp : G.tt z * Body.J.sp G z = 0 := by
  apply h.tt_sym_zero
  intro i
  have hk : X.cons (-G.ham z) z.2 ⬝ᵥ G.axes z i = 0 := h.screen.ker i
  rw [dotProduct, Fin.sum_univ_succ] at hk ⊢
  simpa [h.axes_time] using hk

theorem tt_inc : G.tt z * inc = 0 := by
  have hz : G.tt z * Body.J.high (G.input z.1) 0 = 0 := by
    rw [Body.dt_sym]
    apply h.tt_sym_zero
    intro
    rw [dotProduct, Fin.sum_univ_succ]
    simp [h.axes_time]
  rw [high0, ← Matrix.mul_assoc] at hz
  rw [← Matrix.mul_one (G.tt z * inc), ← met_inv h.isInv, ← Matrix.mul_assoc, hz,
    Matrix.zero_mul]

end Good

theorem n_ofPoint : OfPoint 1 (fun _ => n) where
  raw := rfl
  reg _ := n_reg _
  dil _ _ _ := by rw [n_dil, Real.rpow_one, smul_eq_mul]

theorem ni_ofPoint : OfPoint (-1) (fun _ z => (n z)⁻¹) where
  raw := rfl
  reg hs := (n_reg _).inv hs.cone.ne'
  dil _ _ ht := by rw [n_dil, Real.rpow_neg ht.le, Real.rpow_one, smul_eq_mul, mul_inv]

end Glass

omit [DecidableEq κ] in
def rows {σ : Type} [Fintype σ] (i : σ → ι) : Matrix ι κ ℝ →L[ℝ] Matrix σ κ ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x.submatrix i id
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

theorem Glass.tt_ofPoint : Glass.OfPoint (1 / 2) Glass.tt :=
  Glass.topB_ofPoint.clm (rows BIndex.y)

namespace Tester
open scoped Pad.Q

open Glass

def metL : Ten ℝ →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := met
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

theorem met_point : OfPoint 0 (fun G z => met (G.g z.1)) where
  raw := rfl
  reg _ := CAt.clm (contDiffAt_fst.fst) metL
  dil _ _ _ := by simp

theorem metInv_point : OfPoint 0 (fun G z => met (G.inv z.1)) where
  raw := rfl
  reg hs := (inv_reg hs).clm metL
  dil _ _ _ := by simp

theorem A_point : OfPoint 0 (fun _ => A) where
  raw := rfl
  reg hs := by
    unfold pointFn A
    refine columns_reg fun h => contDiffAt_pi.mpr ?_
    intro i; induction i using Fin.cases with
    | zero => exact contDiffAt_const
    | succ i =>
      exact contDiffAt_const.add (((contDiffAt_pi.mp contDiffAt_snd i).div
        (contDiffAt_const.mul (n_reg _)) (mul_ne_zero (by norm_num) hs.cone.ne')).mul
        contDiffAt_const)
  dil _ _ ht := by
    rw [Real.rpow_zero, one_smul]
    unfold A
    simp only [n_dil, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (2 : ℝ) _ (n _), mul_div_mul_left _ _ ht.ne']

theorem B_point : OfPoint (-1) (fun _ => B) where
  raw := rfl
  reg hs := by
    unfold pointFn B
    refine columns_reg fun h => contDiffAt_pi.mpr ?_
    intro i; induction i using Fin.cases with
    | zero =>
      exact contDiffAt_const.div (contDiffAt_const.mul (n_reg _))
        (mul_ne_zero (by norm_num) hs.cone.ne')
    | succ => exact contDiffAt_const
  dil _ _ ht := by
    rw [Real.rpow_neg ht.le, Real.rpow_one]
    ext i
    induction i using Fin.cases <;>
      simp only [B, columns, n_dil, div_eq_mul_inv, mul_inv, Matrix.of_apply,
        X.cons_zero, X.cons_succ, Matrix.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring

/-! ## Quantized tester

* Probe `probe0 + probeDt δ`; spatial operator `response` on gauge variable.
* Cancellation across temporal orders: `probe0_time` and identities above it.
* Ellipticity at the principal level: `has_response`.
* `y0`, `y1`: use the exact gauge cancellation.
-/

def metric : Pen S 0 (Mx (Fin 4) (Fin 4)) :=
  .point (met_point.clm cxL)

def inverse : Pen S 0 (Mx (Fin 4) (Fin 4)) :=
  .point (metInv_point.clm cxL)

def top : Pen S (1 / 2) (Mx (Fin 2) IdS) :=
  .point (tt_ofPoint.clm cxL)

def probeBase : Pen S 0 (Mx (Fin 4) IdS) :=
  .point (A_point.clm (Complex.I • cxL))

def probeDt : Pen S (-1) (Mx (Fin 4) IdS) :=
  .point (B_point.clm cxL)

def probe0 : Pen S 0 (Mx (Fin 4) IdS) :=
  probeBase - probeDt ◆[0] Body.J.d0 ◆[0] inverse ◆[0] (.const (cx take))

def response : Pen S 1 (Mx (Fin 4) (Fin 4)) :=
  probe0 ◆[1] Body.J.d0 + probeDt ◆[1] Body.J.d0.dt

def ni : Pen S (-1) ℂ :=
  .point (ni_ofPoint.clm Complex.ofRealCLM)

def target : Pen S (-1) (Mx (Fin 4) (Fin 4)) :=
  ni ◆[-1] inverse

variable (N : Node P) (c : Coin P)

theorem has_metric : (metric.q N c).Has (fun z => cx (met (N.g.g z.1))) :=
  metric.has_q N c

theorem has_inverse : (inverse.q N c).Has (fun z => cx (met (N.g.inv z.1))) :=
  inverse.has_q N c

theorem has_probeBase : (probeBase.q N c).Has (fun z => Complex.I • cx (A z)) :=
  probeBase.has_q N c

theorem has_probeDt : (probeDt.q N c).Has (fun z => cx (B z)) :=
  probeDt.has_q N c

theorem has_top : (top.q N c).Has (fun z => cx (N.g.tt z)) :=
  top.has_q N c

theorem has_ni : (ni.q N c).Has (fun z => ↑((n z)⁻¹)) :=
  ni.has_q N c

scoped macro "wipe_page" : tactic =>
  `(tactic| try dsimp only [Q.point, Q.D, Q.clm, Join.m_mat, Join.m_scalar, Join.m_mat_scalar,
      Join.m_vec])

-- Reduce to identity between representatives where geometry regular.

scoped syntax &"plates " term:max ident ident (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| plates $n $z $h $[[$hs,*]]?) =>
    `(tactic| (
      first
        | apply Q.Has.congr (by est $[[$hs,*]]?)
        | pages $[[$hs,*]]?
          apply Like.of_eq
      intro $z hz
      evt [Node.reg $n hz] with $h
      wipe_page))

attribute [local est high] has_metric has_inverse has_probeBase has_probeDt has_top has_ni
  Body.has_d0_zero

theorem cx_zero {a b : Type} : cx (0 : Matrix a b ℝ) = 0 := by ext; simp [cx]

local notation "I₀" => Q.const _ (cx inc)
local notation "T₀" => Q.const _ (cx take)

theorem temporal :
    Body.J.d1.q N c = I₀ ⋆[c] metric.q N c := by
  rw [Coin.const_left]
  plates N z h [Body.J.has_d1 N c]
  rw [high0, cx_mul]

theorem top_inc : top.q N c ⋆[c] I₀ = 0 := by
  rw [Coin.const_right]
  plates N z h
  rw [← cx_mul, h.tt_inc, cx_zero]

theorem probeBase_inc : probeBase.q N c ⋆[c] I₀ = 0 := by
  rw [Coin.const_right]
  plates N z h
  rw [Matrix.smul_mul, ← cx_mul, A_inc, cx_zero, smul_zero]

theorem probeDt_inc : probeDt.q N c ⋆[c] I₀ = 0 := by
  rw [Coin.const_right]
  plates N z h
  rw [← cx_mul, B_inc, cx_zero]

theorem take_temporal :
    T₀ ⋆[c] Body.J.d1.q N c = metric.q N c := by
  rw [temporal, ← star_assoc, Coin.const_left, point_const, Join.m_mat, ← cx_mul,
      take_inc, cx_one]
  exact unit_star _

theorem inv_metric : inverse.q N c ⋆[c] metric.q N c = unitMx _ _ := by
  rw [Coin.slow_left _ (f := fun x => cx (met (N.g.inv x))) (has_inverse N c)]
  plates N z h
  rw [← cx_mul, met_inv h.isInv.symm, cx_one]

theorem probe0_time :
    probe0.q N c ⋆[c] Body.J.d1.q N c = -(probeDt.q N c ⋆[c] Body.J.d0.q N c) := by
  rw [probe0, Pen.sub_q, Pen.prod_q, Pen.const_q, Pen.prod_q, Pen.prod_q,
    Pairing.sub_left, star_assoc, take_temporal, star_assoc, inv_metric, star_unit,
    temporal, ← star_assoc, probeBase_inc, Pairing.zero_left, zero_sub]

theorem has_response :
    (response.q N 0).Has (fun z => cx (n z • met (N.g.g z.1))) := by
  simp only [response, probe0, Pen.add_q, Pen.sub_q, Pen.prod_q, Pen.const_q,
    Pen.dt_q, Coin.zero_star, Coin.push_zero, Pairing.zero_right, add_zero]
  plates N z h
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
      Matrix.smul_mul, smul_smul,
      Complex.I_mul_I, neg_one_smul, ← Matrix.neg_mul]
  simp only [← cx_mul, ← cx_sub, ← cx_neg, elliptic h.toGood]

theorem has_target :
    (target.q N 0).Has (fun z => cx ((n z)⁻¹ • met (N.g.inv z.1))) := by
  simp only [target, Pen.prod_q, Coin.zero_star]
  plates N z h
  rw [cx_smul]

theorem pair : (response (S := S)).InversePair target where
  weight := by norm_num
  right N := by
    plates N z h [has_response N, has_target N]
    rw [← cx_mul, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ h.cone.ne',
        met_inv h.isInv, cx_one]
  left N := by
    plates N z h [has_response N, has_target N]
    rw [← cx_mul, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ h.cone.ne',
        met_inv h.isInv.symm, cx_one]

/-- TT contamination times inverse gauge response. -/
def cancel : Pen S (1 / 2) (Mx (Fin 2) (Fin 4)) :=
  top ◆[3/2] Body.J.d0 ◆[1/2] pair.inv

theorem cancel_zero : cancel.q N 0 = 0 := by
  have he : top.q N 0 ⋅₀ Body.J.d0.q N 0 = 0 := by
    plates N z h
    rw [Matrix.mul_smul, ← cx_mul, h.tt_sp, cx_zero, smul_zero]
  simp [cancel, he, Pairing.zero_left]

theorem cancel_response :
    cancel.q N c ⋆[c] response.q N c = top.q N c ⋆[c] Body.J.d0.q N c := by
  rw [cancel, Pen.prod_q, star_assoc, pair.inv_prod, star_unit, Pen.prod_q]

-- Test row, before restricting its geometry input channels.

def y0 : Pen S (1 / 2) (Mx (Fin 2) IdS) :=
  top - cancel ◆[1/2] probe0

def y1 : Pen S (-(1 / 2)) (Mx (Fin 2) IdS) :=
  -(cancel ◆[-(1/2)] probeDt)

theorem y0_zero : y0.q N 0 = top.q N 0 := by
  simp [y0, cancel_zero, Pairing.zero_left]

theorem y1_zero : y1.q N 0 = 0 := by
  simp [y1, cancel_zero, Pairing.zero_left]

end Tester

/-! Restrict geometry to just the optical and scale channels, so that
even variations of the tester only see variations in those channels. -/

namespace Glass

def z (G : Glass) (x : X 4) := Raw.z (G.fr.a x)

def zAux (v : X 4) : Aux ℝ
  | .z i => v i
  | _ => 0

def zAuxL : X 4 →L[ℝ] Aux ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := zAux
    map_add' := by intros; funext i; cases i <;> simp [zAux]
    map_smul' := by intros; funext i; cases i <;> simp [zAux]
  }

def zL : Film →L[ℝ] X 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => Raw.z f.2.1
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

def scrubL : Film →L[ℝ] Film :=
  (.prod (.fst ..) (.prod (zAuxL.comp zL) 0))

def scrub (G : Glass) : Glass := ofFilm (fun x => scrubL (G.film x))

end Glass

theorem Patch.Fits.scrub {g : ℋ Glass} (h : P.Fits g) : P.Fits g.scrub :=
  ⟨h.valid, (show P.mat.OK 0 g.film from h.field).clm Glass.scrubL, h.time⟩

def Node.scrub (N : Node P) : Node P := ⟨N.g.scrub, N.fits.scrub⟩

theorem Patch.Arc.scrub {g : ℋ (ℝ → Glass)} (h : P.Arc g) :
    P.Arc (fun t => (g t).scrub) :=
  ⟨fun t ht => (h.fits t ht).scrub,
    ((show P.mat.Line 0 (fun t => (g t).film) from
      ⟨fun t ht => (h.fits t ht).field, h.plot⟩).clm Glass.scrubL).plot, h.close⟩

theorem Rig.Geo.scrub {R : Rig P} {g : ℋ (ℝ → Glass)} (hg : R.Geo g) :
    R.Geo (fun t => (g t).scrub) := hg.arc.scrub

namespace Pen

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ} (a : Pen S w E)

def scrub : Pen S w E where
  margin := a.margin
  fn G := a.fn G.scrub
  law hg hh := a.law hg.scrub hh

theorem scrub_q (N : Node P) (c : Coin P) : a.scrub.q N c = a.q N.scrub c := rfl

end Pen

/-- Physical tester, after restricting geometry input. -/
def test0 : Pen S (1 / 2) (Mx (Fin 2) IdS) := Tester.y0.scrub

def test1 : Pen S (-(1 / 2)) (Mx (Fin 2) IdS) := Tester.y1.scrub

theorem test0_zero (N : Node P) :
    (test0.q N 0).Has (fun z => cx (N.g.tt z)) := by
  rw [test0, Pen.scrub_q, Tester.y0_zero]
  exact Tester.has_top N.scrub _

theorem test1_zero (N : Node P) : test1.q N 0 = 0 := Tester.y1_zero N.scrub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
