module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint -- internal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Riccati symbols

Notation: u′=v, v′=m u + n v. Low-frequency mass added, Weyl-product convention.
`m = −c ξξ − mass + i μ + ...`, `n = 2 i dξ + ν + ...`.
Seek a graph v=A u with `∂ₜ A + A#A − m − n#A = 0` modulo lower orders.
Principal part `−i p` solving the quadratic; subprincipal part `B`.

The `m,n` expansions come from the left symbols `mLeft,nLeft`. This file
defines the symbols and proves pointwise formulas.
In particular, we check the link with geometric transport (`B_high`) and
the alternate-amplitude transport (`beta_eq`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Extensions

open PDO Ray Torus
open scoped Matrix.Norms.Elementwise

namespace HF

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative in the spatial Hamiltonian direction (Poisson bracket). -/
def hamD (p : Symb d ℝ) (a : Symb d E) : Symb d E :=
  fun z => ∑ i, (dv i p z • dx i a z - dx i p z • dv i a z)

theorem fderiv_hamil (a : Symb d E) (p : Symb d ℝ) (z : Phase d) :
    fderiv ℝ a z (hamil p z) = hamD p a z := /-impl-/ by
  rw [fderiv_eq_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, hamD]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, ← neg_smul]
  rfl

theorem material_hamil {a : ℝ → Symb d E} {t : ℝ} {z : Phase d}
    (h : DifferentiableAt ℝ (Function.uncurry a) (t, z)) (p : Symb d ℝ) :
    fderiv ℝ (Function.uncurry a) (t, z) (1, hamil p z) =
      PDO.dt a t z + hamD p (a t) z := /-impl-/ by
  rw [show (1, hamil p z) = ((1, 0) : ℝ × Phase d) + (0, hamil p z) by simp, map_add]
  congr 1
  · exact h.along_left.deriv.symm
  · have H := (h.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv
    change fderiv ℝ (a t) z = _ at H
    rw [← fderiv_hamil, H]
    rfl

end HF

namespace Ric
open scoped Entries Price

variable {ι : Type}

/-- Low-frequency mass. -/
def mass (R : ℝ) (ξ : X 3) : ℝ := R^2 * Real.smoothTransition (2 - len ξ / R)

variable (R : ℝ) (L : LinearEq ι)

/-- Half the separation of the two roots. -/
def gap (t : ℝ) (z : Phase 3) : ℝ :=
  Real.sqrt ((L.prin (event t z)).quad z.2 + mass R z.2)

def shiftDot (t : ℝ) (z : Phase 3) : ℝ :=
  (L.prin (event t z)).d ⬝ᵥ z.2

/-- Signed Hamiltonian; `−i p` solves the Riccati principal quadratic. -/
def p (e : Bool) (t : ℝ) (z : Phase 3) : ℝ :=
  sign e * gap R L t z - shiftDot L t z

/-- Scalar `HF.hamD` (written with `*`). -/
def pois (p a : Symb 3 ℝ) (z : Phase 3) : ℝ :=
  ∑ i, (dv i p z * dx i a z - dx i p z * dv i a z)

variable [DecidableEq ι]

/-- Subprincipal in m is i μ. -/
def mu (t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  let x := event t z
  ∑ j : Fin 3, z.2 j • ((L x).b j.succ -
    (∑ i : Fin 3, pd i.succ (fun y => (L.prin y).c i j) x) • (1 : Matrix ι ι ℝ))

/-- Subprincipal in n is ν. -/
def nu (t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  let x := event t z
  (L x).b 0 - (∑ i : Fin 3, pd i.succ (fun y => (L.prin y).d i) x) • (1 : Matrix ι ι ℝ)

/-- Riccati graph subprincipal part. -/
def B (e : Bool) (t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  let h := p R L e
  (-2 * (h t z + shiftDot L t z))⁻¹ •
    (mu L t z - h t z • nu L t z +
      (dt h t z - pois (shiftDot L t) (h t) z) • (1 : Matrix ι ι ℝ))

/-- Instantaneous log `brR` rate. -/
def brRate (e : Bool) (t : ℝ) (z : Phase 3) : ℝ :=
  (z.2 ⬝ᵥ (hamil (p R L e t) z).2) / brR R z.2 ^ 2

/-- Generator subprincipal for W=v−A∓u after shifting by level j. -/
def beta (j : ℝ) (e : Bool) (t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  nu L t z - B R L (!e) t z + (j * brRate R L e t z) • (1 : Matrix ι ι ℝ)

/-! ## Mass -/

theorem nonneg_mass (R : ℝ) (ξ : X 3) : 0 ≤ mass R ξ := /-impl-/
  mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)

section
variable {R} {ξ : X 3}

theorem mass_high (hR : 0 < R) (hξ : 2 * R < len ξ) : mass R ξ = 0 := /-impl-/ by
  rw [mass, Real.smoothTransition.zero_of_nonpos (by price), mul_zero]

theorem mass_low (hR : 0 < R) (hξ : len ξ ≤ R) : mass R ξ = R^2 := /-impl-/ by
  rw [mass, Real.smoothTransition.one_of_one_le (by price), mul_one]

theorem cAt_mass {k : ℕ∞} (hR : 0 < R) (ξ : X 3) : CAt k (mass R) ξ := /-impl-/ by
  by_cases h : ξ = 0
  · apply CAt.congr (f := fun _ => R^2) contDiffAt_const
    have e : len ξ < R := by rw [h, len_zero]; exact hR
    filter_upwards [continuous_len.continuousAt.eventually (gt_mem_nhds e)] with η hη
    exact mass_low hR (le_of_lt hη)
  · exact contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp _
      (contDiffAt_const.sub ((contDiffAt_len h).div_const R)))

theorem disc_pos {q : WP} (hg : q.Good) (hR : 0 < R) : 0 < q.quad ξ + mass R ξ := /-impl-/ by
  by_cases h : ξ = 0
  · rw [h, mass_low hR (by rw [len_zero]; exact hR.le), WP.quad_bil, Mat.bil_zero_left, zero_add]
    exact pow_pos hR _
  · exact add_pos_of_pos_of_nonneg (hg.2 _ h) (nonneg_mass _ _)

end

/-! ## B and geometric transport -/

variable {L R} {e : Bool} {t : ℝ} {z : Phase 3}

open _root_.Filter
open scoped Topology

-- begin internal

section
omit [DecidableEq ι]

private theorem pois_swap (a b : Symb 3 ℝ) :
    pois a b z = -pois b a z := by entries (defs := [pois])

private theorem pois_self (a : Symb 3 ℝ) : pois a a z = 0 := by
  entries (defs := [pois])

private theorem matdir {a : ℝ → Symb 3 ℝ}
    (ha : DifferentiableAt ℝ (Function.uncurry a) (t, z)) (b : Symb 3 ℝ) :
    fderiv ℝ (Function.uncurry a) (t, z) (1, hamil b z) =
      dt a t z + pois b (a t) z :=
  HF.material_hamil ha b

private theorem cat_event : CAt 1 (fun w : ℝ × Phase 3 => event w.1 w.2) (t, z) :=
  contDiffAt_id.fst.xcons contDiffAt_id.snd.fst

private theorem cat_shift (h : CAt 1 L.prin (event t z)) :
    CAt 1 (Function.uncurry (shiftDot L)) (t, z) := by
  have hd := contDiffAt_pi.mp (h.comp (t, z) cat_event).snd
  have hz : CAt 1 (fun w => w.2.2) (t, z) := contDiffAt_id.snd.snd
  exact ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => (hd i).mul (contDiffAt_pi.mp hz i)

private theorem deriv_shift (h : CAt 1 L.prin (event t z)) :
    dt (shiftDot L) t z =
      ∑ i, pd 0 (fun y => (L.prin y).d i) (event t z) * z.2 i := by
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (CAt.diff1 (contDiffAt_pi.mp h.snd i)).along_time.mul_const (z.2 i)).deriv

private theorem pd_ell {x : X 4} (h : CAt 1 L.prin x) (i : Fin 4) :
    pd i (fun y => (L.prin y).ell) x =
      Fin.cons (X.cons 0 (fun j => -pd i (fun y => (L.prin y).d j) x))
        (fun j => X.cons (-pd i (fun y => (L.prin y).d j) x)
          (fun k => -pd i (fun y => (L.prin y).c j k) x)) := by
  have d : CAt 1 (fun y => (L.prin y).ell) x :=
    ((WP.cAt_ell _).lower le_top).chain h
  funext j k
  rw [← pd_apply i d.diff1 j, ← pd_apply i (CAt.diff1 (contDiffAt_pi.mp d j)) k]
  revert k
  cases j using Fin.cases with
  | zero =>
    refine Fin.cases ?_ (fun j => ?_)
    · exact pd_const i 1
    · exact pd_neg i
  | succ j =>
    refine Fin.cases ?_ (fun j => ?_)
    · exact pd_neg i
    · exact pd_neg i

-- Compute derivative of temporal speed on the characteristic sheet via
-- spatial Hamiltonian flow, using that the latter lifts (`fderiv_liftCov`).

private theorem speed_reduced (h : CAt 1 L.prin (event t z))
    (hg : (L.prin (event t z)).Good) (hz : z.2 ≠ 0) :
    let p := Wave.ham L.prin e
    speedDer L.prin (event t z) (cov (L.prin (event t z)) e z.2) =
      -dt p t z - dt (shiftDot L) t z + pois (shiftDot L t) (p t) z := by
  intro p
  let f (v : Phase 4) := (L.prin v.1).ell.mv v.2 0
  let g := Function.uncurry (liftCov L.prin e)
  have dg := (cAt_liftCov h (hg.2 _ hz) e).diff1
  have df : DifferentiableAt ℝ f (g (t, z)) := by
    have df := ((WP.cAt_ell _).lower le_top).chain h
    have d : CAt 1 (fun v => v) (g (t, z)) := contDiffAt_id
    have db := CAt.chain (f := Prod.fst) (x := g (t, z)) df d.fst
    exact CAt.diff1 (contDiffAt_pi.mp (db.mv d.snd) 0)
  have hp : DifferentiableAt ℝ (Function.uncurry p) (t, z) :=
    (cAt_ham h (hg.2 _ hz) e).diff1
  have hs := (cat_shift h).diff1
  have eq : f ∘ g = -Function.uncurry p - Function.uncurry (shiftDot L) :=
    funext fun _ => WP.mv_zero _ _
  calc
    _ = fderiv ℝ f (g (t, z)) (hamVec L.prin (event t z) (liftCov L.prin e t z).2) :=
      (fderiv_speed h.diff1).symm
    _ = fderiv ℝ (f ∘ g) (t, z) (1, hamil (p t) z) := by
      rw [fderiv_comp _ df dg, ContinuousLinearMap.comp_apply,
        fderiv_liftCov h.diff1 hg hz e]
    _ = _ := by
      rw [eq, fderiv_sub hp.neg hs, fderiv_neg, sub_apply,
        neg_apply, matdir hp, matdir hs, pois_self, pois_swap (p t)]
      price

end

omit [DecidableEq ι] in
private theorem speed_eq :
    -2 * (Wave.ham L.prin e t z + shiftDot L t z) =
    2 * (L.prin (event t z)).ell.mv (cov (L.prin (event t z)) e z.2) 0 := by
  rw [WP.mv_zero]
  entries (defs := [cov, Wave.ham, shiftDot])

-- end internal

/-- Pointwise Weyl Riccati formula for the geometric generator.
Principal symbol good only at the point suffices. -/
theorem bmat_formula (h : CAt 1 L.prin (event t z)) (hg : (L.prin (event t z)).Good)
    (hz : z.2 ≠ 0) :
    let p := Wave.ham L.prin e
    (-2 * (p t z + shiftDot L t z)) • bmat L e t z =
    mu L t z - p t z • nu L t z +
      (dt p t z - pois (shiftDot L t) (p t) z) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  dsimp only
  rw [show bmat L e t z = gen L (event t z) (cov (L.prin (event t z)) e z.2) from rfl]
  rw [speed_eq, mul_smul, gen_eq (hg.speed_ne e hz), speed_reduced h hg hz, deriv_shift h]
  ext i j
  simp only [waveDrift, nu, mu, pd_ell h, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  entries (defs := [cov, Wave.ham])

omit [DecidableEq ι] in
theorem p_high (hR : 0 < R) (hz : 2 * R < freq z) :
    p R L e t z = Wave.ham L.prin e t z := /-impl-/ by
  unfold p Wave.ham root gap shiftDot
  rw [mass_high hR hz, add_zero]

omit [DecidableEq ι] in
theorem p_high_near (hR : 0 < R) (hz : 2 * R < freq z) :
    p R L e t =ᶠ[𝓝 z] Wave.ham L.prin e t := /-impl-/ by
  have hc : Continuous (freq : Phase 3 → ℝ) := continuous_len.comp continuous_snd
  exact (hc.continuousAt.eventually (lt_mem_nhds hz)).mono (fun _ => p_high hR)

/-- Above twice the cutoff, B for the massive dispersion relation
is exactly the geometric generator. -/
theorem B_high (h : CAt 1 L.prin (event t z)) (hg : (L.prin (event t z)).Good)
    (hR : 0 < R) (hz : 2 * R < freq z) :
    B R L e t z = bmat L e t z := /-impl-/ by
  have hn : z.2 ≠ 0 := len_pos.mp (by unfold freq at hz; price)
  have ne : -2 * (Wave.ham L.prin e t z + shiftDot L t z) ≠ 0 := by
    rw [speed_eq]
    exact mul_ne_zero (by norm_num) (hg.speed_ne e hn)
  have eu : dt (p R L e) t z = dt (Wave.ham L.prin e) t z :=
    congrArg (fun f => deriv f t) (funext fun _ => p_high hR hz)
  have eb : pois (shiftDot L t) (p R L e t) z = pois (shiftDot L t) (Wave.ham L.prin e t) z := by
    unfold pois dv dx
    simp only [pd_congr _ (p_high_near hR hz)]
  unfold B
  dsimp only
  rw [eu, eb, p_high hR hz, ← bmat_formula h hg hn, inv_smul_smul₀ ne]

/-! ## beta and B -/

-- begin internal

section
omit [DecidableEq ι]

private theorem dg (h : CAt 1 L.prin (event t z)) (hg : (L.prin (event t z)).Good)
    (hR : 0 < R) : DifferentiableAt ℝ (Function.uncurry (gap R L)) (t, z) := by
  have hq := h.comp (t, z) cat_event
  have hc := CAt.mat_iff.mp hq.fst
  have hd := contDiffAt_pi.mp hq.snd
  have ha : CAt 1 (fun w => (L.prin (event w.1 w.2)).a) (t, z) :=
    CAt.mat_iff.mpr fun i j => (hc i j).add ((hd i).mul (hd j))
  have hz : CAt 1 (fun w => w.2.2) (t, z) := contDiffAt_id.snd.snd
  have hu := CAt.chain (f := fun w => w.2.2) (x := (t, z)) (cAt_mass hR _) hz
  exact (CAt.diff1 ((ha.bil hz hz).add hu)).sqrt (disc_pos hg hR).ne'

-- The scalar correction in B can be written using the material gap derivative;
-- in fact that derivative is sign independent.

private theorem corr (h : CAt 1 L.prin (event t z)) (hg : (L.prin (event t z)).Good)
    (hR : 0 < R) (e f : Bool) :
    dt (p R L f) t z - pois (shiftDot L t) (p R L f t) z =
      sign f * fderiv ℝ (Function.uncurry (gap R L)) (t, z) (1, hamil (p R L e t) z) -
        dt (shiftDot L) t z := by
  have hg := dg h hg hR
  have hs := (cat_shift h).diff1
  have ta : dt (p R L f) t z = sign f * dt (gap R L) t z - dt (shiftDot L) t z := by
    exact ((hg.along_left.differentiableAt.hasDerivAt.const_mul (sign f)).sub
      hs.along_left.differentiableAt.hasDerivAt).deriv
  have dir (a b) : pois a b z = fderiv ℝ b z (hamil a z) :=
    (HF.fderiv_hamil b a z).symm
  have pa (a i) : pois a (p R L i t) z =
      sign i * pois a (gap R L t) z - pois a (shiftDot L t) z := by
    have g : DifferentiableAt ℝ (gap R L t) z :=
      hg.comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
    have s : DifferentiableAt ℝ (shiftDot L t) z :=
      hs.comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
    rw [dir, dir, dir, show p R L i t = sign i • gap R L t - shiftDot L t from rfl,
      fderiv_sub (g.const_smul (sign i)) s, fderiv_const_smul g]
    rfl
  rw [matdir hg, ta, pa, pois_self, pois_swap (p R L e t), pa, pois_self, pois_swap (gap R L t)]
  ring

end

-- end internal

/-- beta differs from B by material rate of `log(gap) + j log(brR)`. -/
theorem beta_eq (h : CAt 1 L.prin (event t z)) (hg : (L.prin (event t z)).Good)
    (hR : 0 < R) (j : ℝ) :
    beta R L j e t z = B R L e t z +
      ((fderiv ℝ (Function.uncurry (gap R L)) (t, z) (1, hamil (p R L e t) z) /
        gap R L t z) + j * brRate R L e t z) • (1 : Matrix ι ι ℝ) := /-impl-/ by
  dsimp only [beta, B]
  rw [corr h hg hR e (!e), corr h hg hR e e]
  have hg' : gap R L t z ≠ 0 := (Real.sqrt_pos.mpr (disc_pos hg hR)).ne'
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, p]
  cases e <;>
    simp only [Bool.not_true, Bool.not_false, sign, Bool.false_eq_true, ↓reduceIte,
      sub_add_cancel, one_mul, neg_mul] <;> entries [hg']

end Ric

/-! ## Weyl symbols -/

variable {ι κ : Type}

namespace HF

variable {d : ℕ}

/-- Sobolev weight as diagonal matrix. -/
def weightM (ι : Type) [DecidableEq ι] (R j : ℝ) : Symb d (Matrix ι ι ℂ) :=
  fun z => (brR R z.2 ^ j) • (1 : Matrix ι ι ℂ)

/-- Sobolev conjugation of Weyl symbols. -/
def shiftM [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R j : ℝ) (a : Symb d (Matrix ι κ ℂ)) : Symb d (Matrix ι κ ℂ) :=
  compM (1/2) (weightM ι R j) (compM (1/2) a (weightM κ R (-j)))

end HF

namespace Ric

/-- Matrix symbol in phase dimension 6. -/
abbrev SymbM (ι : Type) := Symb 3 (Matrix ι ι ℂ)

def cplx (a : Symb 3 (Matrix ι ι ℝ)) : SymbM ι := fun z => (a z).map Complex.ofReal

/-- Weyl Riccati residual. -/
def res [Fintype ι] (m n A : ℝ → SymbM ι) (t : ℝ) : SymbM ι :=
  dt A t + compM (1/2) (A t) (A t) - m t - compM (1/2) (n t) (A t)

variable [DecidableEq ι] (R : ℝ) (L : LinearEq ι)

/-- Left symbol for the displacement coefficient, with low mass. -/
def mLeft (t : ℝ) : SymbM ι := fun z =>
  let x := event t z
  (-(∑ i, ∑ j, (L.prin x).c i j * z.2 i * z.2 j) - mass R z.2) • (1 : Matrix ι ι ℂ) +
    (∑ i, (Complex.I * z.2 i) • ((L x).b i.succ).map Complex.ofReal) +
    (Matrix.of ((L x).low none)).map Complex.ofReal

/-- Left symbol for velocity coefficient. -/
def nLeft (t : ℝ) : SymbM ι := fun z =>
  (2 * Complex.I * shiftDot L t z) • (1 : Matrix ι ι ℂ) +
    ((L (event t z)).b 0).map Complex.ofReal

/-- Exact massive coefficients for smooth waves. -/
def mSmooth (t : ℝ) := rebaseM (-(1/2)) (mLeft R L t)
def nSmooth (t : ℝ) := rebaseM (-(1/2)) (nLeft L t)

end Ric

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
