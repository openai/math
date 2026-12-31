module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Tariff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Margins
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.Solid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.RowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsSkew

/-!
# Rough skew-symmetry and high-frequency coercivity

In weighting for energy, we can afford to have a rough background
without needing rough PDO calculus.

* The bad terms have the form `A (High f)`, for test `f` and a
  differential operator `A` with small coefficients, principal
  symbol symmetric. `Tariff.Hush.rough` estimates their energy
  contribution (skew-symmetry to leading order; `Skew.skew` is
  the key estimate).
* This gives a secant estimate `Tariff.Cloth.elastic`. Also allows
  replacing the background by a smoothed proxy: `Cloth.cost`.
* Thus high-frequency coercivity from the principal and subprincipal
  positive-commutator data: `SmoothTest.gain` for the proxy, then
  `Crest.defect`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget

noncomputable section

open scoped Dominance

open scoped Accelerate FastAdditive
open scoped FastGear Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

namespace Tariff
open Gear
open Tay
open DSS (Ready)

variable {k : ℋ ℕ} {s : ℝ} {d : ℋ ℝ}

/-! ## Top order of a wave

In the quasilinear error, the jet will land on the metric route.
Only the second derivative slots can produce loss. Separate their
order 1 operator applied to the input wave.
-/

def hess (i j : Fin 4) (z : Loc) : ℂ := (-(z.2 i * z.2 j) : ℝ)

lemma op_hess {k : ℕ} {u : Met} (i j : Fin 4) (hu : Gear.Has k 20 u) :
    DSS.op (hess i j) u = slot (.two i j) u := by
  funext x
  by_cases e : x = 0
  · simp [e, DSS.op_zero, slot, Dr.word]
  exact DSS.op_freq [i, j] (ready (by simp)) hu.2 e (fun ξ => by simp [hess])

lemma hess_tone (i j : Fin 4) : Tone k 2 1 (hess i j) := by
  have a := (std.xi.apply i).mul (std.xi.apply j)
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at a
  refine ⟨a.neg.clm Complex.ofRealCLM, Ev.all ⟨?_, fun _ _ => rfl⟩, Ev.all zero_le_one⟩
  intro x hx ξ; simp [hess]

/-- Order-one symbol: Hessian times principal symbol of `High`. -/
def flash (p : Coat) (i j : Fin 4) : Loc → ℂ := hess i j * p.ia

lemma flash_symm (p : Coat) (i j : Fin 4) : flash p i j = flash p j i := by
  funext z
  simp only [flash, Pi.mul_apply, hess, mul_comm (z.2 i)]

lemma flash_imag (p : Coat) (i j : Fin 4) (z : Loc) :
    conj (flash p i j z) = -flash p i j z := by
  rw [flash, Pi.mul_apply, map_mul, Coat.ia_imag, mul_neg, hess, Complex.conj_ofReal]

variable {D : Tariff k s d} {I : Set ℝ} {p : ℋ Coat} {b g : ℋ Met}

lemma flash_tone (a : Crest I k b g p) (i j : Fin 4) :
    Tone k 1 1 (flash p i j) := by
  have h := hess_tone (k := k) i j
  have x := h.sym.mul a.melody.sym
  rw [one_mul, show (2 : ℝ) + -1 = 1 by norm_num] at x
  refine ⟨x, ?_, h.nn⟩
  evt [h.reality, a.melody.reality] with u v
  exact ⟨u.1.mul v.1, u.2.mul v.2⟩

def spike (p : Coat) (f : Met) : Tay.Dr → Met
  | .two i j => DSS.op (flash p i j) f
  | _ => 0

/-- Leading part of `atx (High k p f)`. -/
def spikes (p : Coat) (f : Met) : Stack :=
  fun x z => spike p f z.1 x z.2.1 z.2.2

/-- Leading part of `run A (High k p f)`. -/
def strike (p : Coat) (A : Array4) (f : Met) : Met := press A (spikes p f)

variable {B : Bool} {c : ℋ ℝ} {f : ℋ Met} {t : ℝ}

lemma comp_hess (a : Crest I k b g p) (hf : Ev (Gear.Has k 20 f))
    (y : Pace true B k t f c) (i j : Fin 4) :
    Pace true B k t (DSS.op (hess i j) (DSS.op p.ia f) - DSS.op (flash p i j) f) c := by
  apply y.upgrade
  intro d x
  have m := a.melody
  have h := hess_tone (k := k) i j
  obtain ⟨u, v⟩ := h.sym.comp_bound m.sym
    (h.reality.mono And.left) (m.reality.mono And.left)
    (h.reality.mono And.right) (m.reality.mono And.right)
    h.sym m.sym (ready (by norm_num)) (by unfold Ready; norm_num)
    (hf.mono fun q => q.2) (x.has.mono fun q => q.2)
  rw [show t - (2 + -1 - (std.ρ - std.δ)) = t by norm_num [std, DSS.standard]] at u v
  rw [one_mul] at v
  exact (thru_symbol x m.nn (u.mono fun q =>
    ⟨by rw [Pi.sub_apply, DSS.op_zero, DSS.op_zero, sub_self], q⟩) v).rcongr (Ev.all (one_mul _))

lemma high_has (a : Crest I k b g p) (hf : Ev (Solve.Has k 20 f)) :
    Ev (Gear.Has k 20 (High k p f)) :=
  ((a.high_bound hf (big_norm (hf.mono fun q => q.2))).lower (by norm_num)).has

/-- Can replace the jet on `High f` by just the spikes. -/
lemma spike_cost (a : Crest I k b g p) (hf : Ev (Solve.Has k 20 f))
    (x : Pace true B k t f c) (z : Dr) :
    Pace true B k t (slot z (High k p f) - spike p f z) c := by
  have y := hf.mono fun q => q.2
  have HH := high_has a hf
  have r := pace_slot (t := t) (a.high_bound hf x)
    (HH.mono fun q => c_two q (by norm_num)) z
  cases z with
  | val => simpa [spike] using r (by simp [Dr.word])
  | one i => simpa [spike] using r (by simp [Dr.word])
  | two i j =>
    -- Write the Hessian slot on `High f` as an operator applied to
    -- melody + harmony. Harmony is already lower; on melody apply
    -- the composition rule.
    have h := hess_tone (k := k) i j
    have M := ready (by norm_num : (-1 : ℝ) ≤ 2)
    have T := ready (by norm_num : (-2 : ℝ) ≤ 2)
    have v := (a.melody.bound M y (big_norm y) (u := 20) (by norm_num)).has
    have w := (a.harmony.bound T y (big_norm y) (u := 20) (by norm_num)).has
    have o := a.harmony.bound T y x (u := t + 2) ¤
    refine ((comp_hess a y x i j).add
      (h.bound (ready le_rfl) w o ¤)).congr ?_
    evt [h.temp, v, w, a.high_eq hf, HH] with h v w e HH
    rw [← op_hess i j HH, e, Coat.high, h.choose_spec.op_add (ready le_rfl) v.2 w.2]
    exact sub_add_eq_add_sub ..

lemma Hush.strikes {A : ℋ Array4} (h : D.Hush A)
    (a : Crest I k b g p) (hf : Ev (Solve.Has k 20 f))
    (x : D.Wave true 0 f) :
    D.Wave false 0 (run A (High k p f) - strike p A f) := by
  have u (z) : D.Wave true 0 (slot z (High k p f) - spike p f z) :=
    fun _ _ _ n => spike_cost a hf (x n) z
  have y : D.Wave true 0 (atx (High k p f) - spikes p f) :=
    due_pi fun z => ((u z.1).apply z.2.1).apply z.2.2
  exact (y.press h.small (by norm_num)).congr (Ev.all (press_sub ..))

lemma Due.highPart (x : D.Wave B 0 f) (a : Crest I k b g p) (hf : Ev (Solve.Has k 20 f)) :
    D.Wave B 1 (High k p f) := by
  intro _ _ _ n
  exact (a.high_bound hf (x n)).lower ¤

end Tariff

/-! ## Scalar skew

This is the low-regularity side of the argument. We estimate
`⟨op(a)u, f · op(b)v⟩ + ⟨op(a)v, f · op(b)u⟩`, with `a` real
and `b` pure imaginary. Localize by the sum-of-squares partition
and apply the skew estimate on each patch.

Here we package it in our two-speed budgets. Only `f` (the
coefficient) needs to be rough.
-/

namespace Skew

abbrev Field4 := X 4 → ℝ

open DSS MeasureTheory
open Torus (fcr cube cvol)

def triple (k : ℕ) (u f v : Field4) : ℝ :=
  integrator k (fun x => u x * (f x * v x))

lemma triple_add (k : ℕ) (u f g v : Field4) :
    triple k u (f + g) v = triple k u f v + triple k u g v := by
  unfold triple
  rw [← map_add]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.add_apply, Pi.add_apply, add_mul, mul_add]

def localTriple (u f v : Field4) : ℝ :=
  (Torus.pair (Torus.conjD (fcr u)) (Torus.mulD (fcr f) (fcr v))).re

lemma internal_eq {u f v : Field4} (a : Continuous u) (h : Continuous f) (b : Continuous v) :
    localTriple u f v = cvol 4 * (∫ x in cube 4, u x * (f x * v x)) := by
  rw [localTriple, Torus.conjD_fcr]
  unfold Torus.fcr
  have c {u : Field4} (e : Continuous u) : Continuous (fun x => (u x : ℂ)) :=
    Complex.continuous_ofReal.comp e
  have y : Continuous (fun x => (f x : ℂ) * v x) := (c h).mul (c b)
  rw [← Torus.fc_mul (Torus.memLp_μ (c h) _) (Torus.memLp_μ (c b) _),
    Torus.pair_fc_fc (Torus.memLp_μ (c a) _) (Torus.memLp_μ y _)]
  simp only [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re, Torus.integral_μ, smul_eq_mul]

def density : Field4 := fun x => (len x ^ 4)⁻¹ * χBig x

lemma window : Window density := window_χBig.density

lemma localized {k : ℕ} {u f v : Field4} {s r t : ℝ}
    (a : DSS.Has k s u) (h : DSS.Has k r f) (b : DSS.Has k t v) :
    cvol 4 * triple k u f v =
      ∑ i ∈ Finset.range k, localTriple (loc χ i u) (loc density i f) (loc χ i v) := by
  let F : Field4 := fun x => u x * (f x * v x)
  have per : Per k F := fun x => by dsimp only [F]; rw [a.per x, h.per x, b.per x]
  have cont : ∀ x, x ≠ 0 → ContinuousAt F x :=
    fun x e => (a.cont x e).mul ((h.cont x e).mul (b.cont x e))
  rw [triple, integrator_eq k cont, periodIntegral_partition per cont, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [internal_eq (a.loc window_χ i).cont (h.loc window i).cont (b.loc window_χ i).cont,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube 4)]
  · refine congrArg _ (setIntegral_congr_fun (Torus.measurableSet_cube 4) ?_)
    intro x hx
    beta_reduce
    rw [window_χ.loc_apply _ _ hx, window.loc_apply _ _ hx, window_χ.loc_apply _ _ hx]
    by_cases e : χ x = 0
    · simp [e]
    have m := tsupport_χ (subset_tsupport _ e)
    have p : χBig x = 1 := (χBig_one
      ⟨(by norm_num : (1 : ℝ) / 3 ≤ 1 / 2).trans m.1.le, m.2.le.trans (by norm_num)⟩).self_of_nhds
    simp only [density, p, mul_one, smul_eq_mul, patch, F]
    ring
  · intro x hx
    have e : χ x = 0 := by
      by_contra e
      exact hx (window_χ.in_cube (subset_tsupport _ e))
    simp [e]

variable {s : ℝ} {a b : ℋ (Loc → ℂ)}

-- Real/pure imaginary survives localization modulo smoothing errors.

lemma real_model (a' : std.S s 1 a) (e : Ev (∀ z, conj (a z) = a z))
    (i : ℋ ℤ) (t : ℝ) :
    std.plan.S t 1 (fun z => model χ i a z - conj (model χ i a z)) := by
  have h := a'.model_sub window_χ i t
  refine (h.sub h.conj).congr ?_
  evt [e]
  funext z
  have l : conj (draw χ i a z) = draw χ i a z := by
    simp [draw, Torus.roll, Complex.conj_tsum, e]
  simp only [Pi.sub_apply, map_sub, l, sub_sub_sub_cancel_right]

lemma imag_model (b' : std.S s 1 b) (e : Ev (∀ z, conj (b z) = -b z))
    (i : ℋ ℤ) (t : ℝ) :
    std.plan.S t 1 (fun z => model χ i b z + conj (model χ i b z)) := by
  have h := b'.model_sub window_χ i t
  refine (h.add h.conj).congr ?_
  evt [e]
  funext z
  have l : conj (draw χ i b z) = -draw χ i b z := by
    simp [draw, Torus.roll, Complex.conj_tsum, e, tsum_neg]
  simp only [Pi.add_apply, Pi.sub_apply, map_sub, l]
  abel

variable {k : ℋ ℕ} {u v f : ℋ Field4}

def Fine (k : ℋ ℕ) (u : ℋ Field4) := ∀ t, Ev (Gear.Has k t u)

lemma fine_op {m : ℝ} (a' : Tone k m 1 a) (hu : Fine k u) :
    Fine k (DSS.op a u) := by
  intro t
  exact (a'.bound (s := 100 + |m|) ¤{Ready} (hu _)
    (Gear.big_norm (hu (t + m))) ¤).has

lemma local_formula {m : ℝ} (a' : Tone k m 1 a) (hu : Fine k u) (i : ℋ ℤ) :
    Ev (PDO.op 0 (model χ i a) (fcr (loc χBig i u)) =
      fcr (loc χ i (DSS.op a u))) := by
  have h : Ready 4 m (100 + |m|) := ¤{Ready}
  evt [a'.sym.loc_χ (E := ℝ) (a'.reality.mono And.left) h, hu (100 + |m|)] with e x
  exact (e i k u Complex.ofRealCLM x.2).symm

-- Local skew cost. Low norm on one of three factors.

def charge (r s t : ℝ) (u f v : Field4) (i : ℤ) :=
  stripNorm density i r f * (stripNorm χBig i s u * stripNorm χBig i t v)

lemma charge_nn (r s t : ℝ) (u f v : Field4) (i : ℤ) :
    0 ≤ charge r s t u f v i :=
  mul_nonneg (stripNorm_nonneg ..) (mul_nonneg (stripNorm_nonneg ..) (stripNorm_nonneg ..))

def tax (s : ℝ) (u f v : Field4) (i : ℤ) : ℝ :=
  charge 12 s s u f v i +
    charge (max 12 s) s (min 12 s) u f v i + charge (max 12 s) s (min 12 s) v f u i

lemma tax_nn (s : ℝ) (u f v : Field4) (i : ℤ) : 0 ≤ tax s u f v i :=
  add_nonneg (add_nonneg (charge_nn ..) (charge_nn ..)) (charge_nn ..)

def slice (a b : Loc → ℂ) (u f v : Field4) (i : ℤ) :=
  localTriple (loc χ i (DSS.op a u)) (loc density i f) (loc χ i (DSS.op b v))

lemma local_skew (hs : 0 ≤ s)
    (a' : Tone k (2 * s) 1 a) (e : Ev (∀ z, conj (a z) = a z))
    (b' : Tone k 1 1 b) (j : Ev (∀ z, conj (b z) = -b z))
    (hu : Fine k u) (hv : Fine k v)
    (hf : Ev (Gear.Has k (max 12 s) f)) (i : ℋ ℤ) :
    ordinary.Dom (slice a b u f v i + slice a b v f u i) (tax s u f v i) := by
  have m := b'.sym.model window_χ i
  have l := Torus.dom_pdo_skew std.plan (Ev.all rfl) (sub_zero 1)
    s 12 hs (by norm_num) 0 0 _ _ _
    (a'.sym.model window_χ i) (real_model a'.sym e i _)
    m m (imag_model b'.sym j i _)
    (fcr (loc density i f)) (fcr (loc χBig i u)) (fcr (loc χBig i v))
    (hf.mono fun h => (h.2.loc window _).fcr)
    (Ev.all (Torus.conjD_fcr _))
    ((hu _).mono fun h => (h.2.loc window_χBig _).fcr)
    ((hv _).mono fun h => (h.2.loc window_χBig _).fcr)
  refine (l.congr ?_).congr_right ?_
  · evt [local_formula a' hu i, local_formula a' hv i,
      local_formula b' hu i, local_formula b' hv i] with au av bu bv
    rw [au, av, bu, bv]; rfl
  · evt [hu s, hv s, hf] with hu hv hf
    have x := hu.2.loc window_χBig i
    have y := hv.2.loc window_χBig i
    have z := hf.2.loc window i
    unfold tax charge stripNorm
    rw [x.hnorm_real, y.hnorm_real, z.hnorm_real,
      (x.lower (min_le_right _ _)).hnorm_real,
      (y.lower (min_le_right _ _)).hnorm_real,
      (z.lower (le_max_left _ _)).hnorm_real]
    ring

open Gear

/-- Cost to sum one charge type. -/
lemma budget {r t : ℝ} {c x y : ℋ ℝ}
    (h : UO k r f c) (a : O k s u x) (l : O k t v y) :
    ordinary.Dom (∑ i ∈ Finset.range k, charge r s t u f v i) (c * (x * y)) := by
  obtain ⟨A, hA, a⟩ := a
  obtain ⟨B, hB, l⟩ := l
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨M, hm, e⟩ := window_χBig.stripNorm_bound ℝ (d := 4) s
  obtain ⟨N, hn, j⟩ := window_χBig.stripNorm_bound ℝ (d := 4) t
  obtain ⟨L, hL, w⟩ := window.loc_ub ℝ r
  refine ⟨L * C * (M * A) * (N * B), ?_⟩
  evt [a, l, h]
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => charge_nn ..)]
  -- Pull out uniform-local bound for `f`.
  refine (Finset.sum_le_sum fun (i : ℕ) _ =>
    mul_le_mul_of_nonneg_right ((w h.uniform i).le)
      (mul_nonneg (stripNorm_nonneg χBig s i u) (stripNorm_nonneg χBig t i v))).trans ?_
  rw [← Finset.mul_sum]
  -- Cauchy–Schwarz for `u` and `v`.
  refine (mul_le_mul_of_nonneg_left ((periodNorm_cauchy k _ _).trans
    (mul_le_mul (e a.dyadic) (j l.dyadic) (periodNorm_nonneg ..)
      (mul_nonneg hm.le a.nonneg))) (mul_nonneg hL.le h.nonneg)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  exact le_of_eq (by ring)

variable {d : ℋ ℝ} {D : Tariff k s d}

lemma soft_budget {r t : ℝ} (pos : Ev (0 < d))
    (h : Uo k r f 1) (a : O k s u d) (l : O k t v d) :
    Soft (∑ i ∈ Finset.range k, charge r s t u f v i) (d ^ 2) := by
  obtain ⟨_, e, _, g⟩ := h.factor
  dominance only [budget (pace_big g) a l, e.soft, pos]

lemma cross (pos : Ev (0 < d))
    (u' : D.Wave true 0 u) (v' : D.Wave true 0 v)
    (f' : D.Layer false 0 f) :
    Soft (∑ i ∈ Finset.range k, charge (max 12 s) s (min 12 s) u f v i) (d ^ 2) := by
  cases D with
  | hot tall =>
    obtain ⟨_, e, _, g⟩ := (v' .low).factor
    have y := budget (f' .top) u'.hi (pace_big g)
    rw [max_eq_right ¤[tall], min_eq_left ¤[tall]]
    rw [add_zero, add_zero] at y
    dominance only [y, e.soft, pos]
  | cold =>
    exact soft_budget pos ((f' .whole).lower ¤) u'.hi (v'.hi.lower (min_le_right ..))

lemma tax_return (pos : Ev (0 < d))
    (u' : D.Wave true 0 u) (v' : D.Wave true 0 v)
    (f' : D.Layer false 0 f) :
    Soft (∑ i ∈ Finset.range k, |tax s u f v i|) (d ^ 2) := by
  simp only [abs_of_nonneg (tax_nn ..)]
  unfold tax
  simp only [Finset.sum_add_distrib]
  exact ((soft_budget pos ((f' .thin).lower ¤) u'.hi v'.hi).add (cross pos u' v' f')).add
    (cross pos v' u' f')

def landed (k : ℕ) (a b : Loc → ℂ) (u f v : Field4) : ℝ :=
  triple k (DSS.op a u) f (DSS.op b v)

lemma skew (pos : Ev (0 < d))
    (a' : Tone k (2 * s) 1 a) (e : Ev (∀ z, conj (a z) = a z))
    (b' : Tone k 1 1 b) (j : Ev (∀ z, conj (b z) = -b z))
    (hu : Fine k u) (hv : Fine k v)
    (u' : D.Wave true 0 u) (v' : D.Wave true 0 v) (f' : D.Layer false 0 f) :
    Soft (landed k a b u f v + landed k a b v f u) (d ^ 2) := by
  have h : Ev (Gear.Has k (max 12 s) f) := by
    cases D with
    | cold => exact ((f' .whole).lower ¤).has
    | hot tall => exact ((f' .top).lower ¤[tall]).has
  have x : ordinary.Dom
      (cvol 4 * (landed k a b u f v + landed k a b v f u))
      (∑ i ∈ Finset.range k, |tax s u f v i|) := by
    refine (Gauge.Dom.hsum (s := Finset.range k)
      (f := fun (i : ℕ) => slice a b u f v i + slice a b v f u i)
      (fun i _ => local_skew D.nn a' e b' j hu hv h (fun [Cur] => (i : ℤ)))).congr ?_
    evt [fine_op a' hu 0, fine_op a' hv 0, fine_op b' hu 0, fine_op b' hv 0, h]
      with au av bu bv h
    rw [mul_add, landed, landed, localized au.2 h.2 bv.2, localized av.2 h.2 bu.2,
      ← Finset.sum_add_distrib]
    rfl
  dominance only [x, Torus.cvol_pos 4, tax_return pos u' v' f', pos]

end Skew

/-! ### Matrix reduction -/

variable {k : ℋ ℕ} {s α : ℝ} {d : ℋ ℝ}

namespace Skew

lemma soft_sym {ι : Type} [Fintype ι] {x : ℋ (ι → ι → ℝ)}
    (pos : Ev (0 < d)) (h : ∀ i j, Soft (x i j + x j i) d) :
    Soft (∑ i, ∑ j, x i j) d := by
  have m {y : ℋ (ι → ℝ)} (a : ∀ i, Soft (y i) d) : Soft (∑ i, y i) d :=
    seq_sum_induction (fun z => Soft z d) Soft.add (soft_zero pos) (fun i _ => a i)
  have u : Soft (2 * (∑ i, ∑ j, x i j)) d := by
    refine (m (fun i => m (h i))).congr ?_
    evt []
    simp only [Finset.sum_add_distrib, two_mul]
    exact congrArg _ Finset.sum_comm
  dominance only [u]

open Tariff

def readout (f : Met) (i : IX) : Field4 := fun x => f x i.1 i.2

def coefficient (A : Array4) (i j : Fin 4) (a b : IX) : Field4 :=
  fun x => A x (.two i j, b) a.1 a.2

lemma strike_pair (k : ℕ) (u : Met) (p : Coat) (A : Array4) (f : Met) :
    pairLin k u (strike p A f) =
      ∑ i, ∑ j, ∑ b, ∑ a, triple k (readout u a) (coefficient A i j a b)
        (readout (DSS.op (flash p i j) f) b) := by
  simp only [triple, ← map_sum, pairLin_apply]
  refine congrArg _ (funext fun x => ?_)
  rw [strike, press, Fintype.sum_prod_type, Tay.sum_dr]
  simp only [spikes, spike, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [frobMet_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => congrArg _ ?_
  exact mul_comm ..

variable {D : Tariff k s d} {I : Set ℝ} {b g f : ℋ Met} {p : ℋ Coat} {A : ℋ Array4}

lemma read_fine (hf : Ev (Test k f)) (i : IX) : Fine k (readout f i) :=
  fun t => ((Gear.big_norm (hf.mono fun h => (h t).2)).clm (Mat.getCLM i)).has

lemma read_op {m : ℝ} {a : ℋ (Loc → ℂ)} (hf : Ev (Test k f))
    (a' : Tone k m 1 a) (i : IX) :
    Ev (readout (DSS.op a f) i = DSS.op a (readout f i)) := by
  evt [a'.temp, hf] with h hf
  exact (h.choose_spec.op_clm le_rfl (hf _).2.2 (Mat.getCLM i)).symm

lemma soft_strike (pos : Ev (0 < d))
    (h : D.Hush A) (c : Crest I k b g p) (hs : s ∈ I)
    (hf : Ev (Test k f)) (x : D.Wave true 0 f) :
    Soft (p.hear k s α f (strike p A f)) (d ^ 2) := by
  have pos' := pos.mono fun h => pow_pos h 2
  simp only [Coat.hear, Coat.lab, strike_pair]
  -- First symmetrize in the derivative indices.
  refine soft_sym pos' fun i j => ?_
  simp only [← Finset.sum_add_distrib, flash_symm _ j i, ← triple_add]
  -- Then in the input/output matrix indices.
  refine soft_sym pos' fun t r => ?_
  have m i j : D.Layer false 0 (coefficient A i j r t) :=
    (h.small.apply (.two i j, t)).clm (Mat.getCLM r)
  have a := c.ink hs α
  have z := flash_tone c i j
  refine (skew pos a (Ev.all fun _ => Complex.conj_ofReal _) z (Ev.all (flash_imag _ _ _))
    (read_fine hf r) (read_fine hf t) (x.clm (Mat.getCLM r)) (x.clm (Mat.getCLM t))
    ((m i j).add (m j i))).congr ?_
  evt [read_op hf a r, read_op hf a t, read_op hf z r, read_op hf z t, h.twin]
    with ar at' zr zt twin
  have e : coefficient A i j r t + coefficient A j i r t =
      coefficient A i j t r + coefficient A j i t r :=
    funext fun w => twin w i j t r
  rw [ar, at', zr, zt, e]
  rfl

end Skew

namespace Tariff

/-! ## The rough estimate -/

variable {D : Tariff k s d} {I : Set ℝ} {b g f : ℋ Met} {p : ℋ Coat} {A : ℋ Array4}

/-- Rough skew estimate. Coefficients (of the differential operator)
small; order-two part has symmetric symbol. After the high right
multiplier we would lose a derivative on the test wave. But when
paired against the boosted energy test, only the skew part is that
bad: the energy cost is small *without* loss. -/
lemma Hush.rough (h : D.Hush A) (pos : Ev (0 < d))
    (c : Crest I k b g p) (hs : s ∈ I)
    (hf : Ev (Test k f)) (x : D.Wave true 0 f) :
    Soft (p.hear k s α f (run A (High k p f))) (d ^ 2) := by
  have a := c.hear_soft (α := α) hs hf x.hi
    (h.strikes c (hf.mono fun e => e 20) x).hi pos
  refine (a.add (Skew.soft_strike (α := α) pos h c hs hf x)).congr ?_
  evt []
  rw [map_sub, sub_add_cancel]

public lemma high_reg (c : Crest I k b g p) (hf : Ev (Test k f)) : Ev (Regular (High k p f)) :=
  (high_has c (hf.mono fun e => e 20)).mono fun e => regular e (by norm_num)

/-- Changing coefficients a little is cheap in energy. -/
lemma Cloth.cost {b' g' : ℋ Met} (a : D.Cloth b) (l : D.Cloth g)
    (a' : D.Cloth b') (l' : D.Cloth g')
    (i : D.Layer false 2 (b' - b)) (j : D.Layer false 2 (g' - g))
    (pos : Ev (0 < d)) (c : Crest I k b g p) (hs : s ∈ I)
    (hf : Ev (Test k f)) (x : D.Wave true 0 f) :
    Soft (p.hear k s α f (Tay.L b' g' (High k p f)) -
      p.hear k s α f (Tay.L b g (High k p f))) (d ^ 2) := by
  have h := a'.jet.hush l'.jet a.jet l.jet (a'.jet_gap a i) (l'.jet_gap l j)
  refine (h.rough (α := α) pos c hs hf x).congr ?_
  evt [high_reg c hf] with u
  rw [run_sub, run_L u, run_L u, map_sub]

/-- Can replace the secant by the linearization in energy when
the rough part of the gap between metrics comes from the high
multiplier applied to the test wave. Precisely: two outputs give
the same test up to o(d²), if they differ by this secant error
up to o(d) in norm.

Indeed `secant` already estimates the error except for an order-two
operator `A`; that one lands on `High f` modulo a smoother input. -/
public lemma Cloth.elastic {u v : ℋ Met} (a : D.Cloth g)
    (pos : Ev (0 < d)) (c : Crest I k b g p) (hs : s ∈ I)
    (hf : Ev (Test k f)) (x : D.Wave true 0 f)
    (u' : Red.Based k 6 u) (v' : Red.Based k 6 v)
    (i : D.Layer false 2 (u - g)) (j : D.Layer false 1 (v - u))
    (y : D.Wave true 2 (v - u - High k p f)) {l t : ℋ Met}
    (w : Gear.o k s (t - l - (Red.E v - Red.E u - Red.dE g (v - u))) d) :
    Soft (p.hear k s α f l - p.hear k s α f t) (d ^ 2) := by
  obtain ⟨reg, A, h, q⟩ := a.secant u' v' i j
    ((y.lower ¤).lhs (x.highPart c (hf.mono fun e => e 20)))
  have r := high_reg c hf
  have z : D.Wave false 0 (run A (v - u - High k p f)) :=
    (y.lower (by norm_num)).run h.small (by evt [reg, r]; exact reg.sub r) (by norm_num)
  have m := c.hear_soft (α := α) hs hf x.hi (w.add (q.add z).hi) pos
  refine (m.add (h.rough (α := α) pos c hs hf x)).neg.congr ?_
  evt [reg, r]
  rw [← map_add, run_right reg r, add_assoc, add_assoc,
    sub_add_cancel, sub_add_cancel, sub_add_cancel, map_sub, neg_sub]

end Tariff

/-! ## Smooth proxies

We can now restrict symbol compositions for high testing to the case
where the background coefficients are smoothed. Separate the
zero-order coefficient (irrelevant to the positive sheet).
-/

namespace SmoothTest

open Tariff Gear Tay

def Silky (k : ℋ ℕ) (g : ℋ Met) :=
  Red.Based k 6 g ∧ ∀ t, Bounded k t g

lemma slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℋ (X 4 → E)} (h : ∀ t, Bounded k t f) :
    std.S 0 1 (fun z => f z.1) := by
  intro z hz
  apply std.lift_x_slow
  simp only [Real.rpow_zero, one_mul]
  refine .of_fin fun n _ => ?_
  obtain ⟨_, _, a⟩ := h (n + 10)
  exact (Red.Sheath.solid_of_ub ¤ (a.mono fun u => u.uniform) _ hz).mono (by dominance only)

variable {b g : ℋ Met}

lemma Silky.basic (h : Silky k g) : Ev (Basic g) := Tariff.basic h.1

lemma Silky.cloth (h : Silky k g) (D : Tariff k s d) : D.Cloth g :=
  ⟨h.1, layer_bound (h.2 _)⟩

/-- A real coefficient matrix (before powers of iξ). -/
abbrev mark (b g : Met) (d : Dr) (x : X 4) :=
  row (Tay.l (atx b x) (atx g x)) d

lemma marked (a : Silky k b) (c : Silky k g) (d : Dr) :
    std.S 0 1 (fun z => mark b g d z.1) := by
  have h t : Bounded k t (page (atx b) (atx g)) :=
    let D : Tariff k (max 0 t) 1 := Tariff.cold (le_max_left ..) (Ev.all zero_le_one)
    ((a.cloth D).jet.layer (c.cloth D).jet .whole).lower ¤
  refine ((slow h).clm (rowCLM d)).congr ?_
  evt []
  intro z hz
  rw [page, Red.Tide.post_eq hz]
  rfl

lemma principal_chord (c : Silky k g) : Chord k 2 1 (piField g) := by
  refine ⟨?_, (c.2 0).has.mono (fun h => piField_reality h.2.per), Ev.all zero_le_one⟩
  have l i j : std.S 2 1 (fun z => (z.2 i * z.2 j) • mark g g (.two i j) z.1) := by
    simpa only [one_mul, add_zero, one_add_one_eq_two]
      using! ((std.xi.apply i).mul (std.xi.apply j)).smul (marked c c (.two i j))
  refine (DSS.Regime.S.sum Finset.univ fun i _ =>
    DSS.Regime.S.sum Finset.univ fun j _ => l i j).neg.congr ?_
  evt [c.basic] with c
  intro z hz
  have h := (c.temp _ hz).lorentz.isMetric
  rw [piField, ← atx_met h.symm]
  exact (principal_row _ _ (atx_nondeg h) _).symm

lemma Silky.per (a : Silky k g) : Ev (DSS.Per k (atx g)) :=
  let D : Tariff k 0 1 := Tariff.cold le_rfl (Ev.all zero_le_one)
  ((a.cloth D).jet.size .thin).has.mono fun e => e.2.per

lemma zero_chord (a : Silky k b) (c : Silky k g) :
    Chord k 0 1 (leftZero b g) := by
  refine ⟨marked a c .val, ?_, Ev.all zero_le_one⟩
  evt [a.per, c.per] with x y
  exact leftZero_reality x y

lemma sub_chord (a : Silky k b) (c : Silky k g) :
    Chord k 1 1 (leftSub b g) := by
  have l i : std.S 1 1 (fun z => z.2 i • mark b g (.one i) z.1) := by
    simpa only [add_zero, one_mul] using! (std.xi.apply i).smul (marked a c (.one i))
  have h := (DSS.Regime.S.fixed Complex.I).smul (DSS.Regime.S.sum Finset.univ (fun i _ => l i))
  rw [zero_add, one_mul] at h
  refine ⟨h, ?_, Ev.all zero_le_one⟩
  evt [a.per, c.per] with x y
  exact leftSub_reality x y

section

variable (k : ℕ) (s : ℝ) (b g : Met) (p : Coat)

/-- Terms of order two and one. -/
def front (u : Met) := op (piField g) u + op (leftSub b g) u

def testForm (f : Met) := pair k (p.lab s 0 f) (front b g (p.high f))

def highSheet (p : Coat) (z : Loc) :=
  scalar p.ia z + Sheet.sub (p.tail z)

def testSheet (z : Loc) :=
  Sheet.test z.1 (scalar (p.ink s 0) z) (Sheet.hash (linSheet b g z) (highSheet p z))

lemma test_skew (c : Basic g) {z : Loc} (hz : z.1 ≠ 0) :
    star (testSheet s b g p z).a = -(testSheet s b g p z).a := by
  have e : (linSheet b g z).a = principal (g z.1) z.2 := add_zero _
  rw [testSheet, Sheet.test_a, Sheet.hash_a, e]
  have h : (highSheet p z).a = p.ia z • 1 := add_zero _
  have l : (scalar (p.ink s 0) z).a = p.ink s 0 z • (1 : Staff) := rfl
  rw [h, l, star_smul, star_one, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    star_smul, star_smul, star_star, principal_star _ (c.temp _ hz)]
  rw [Complex.star_def, Coat.ia_imag, Coat.ink, Complex.conj_ofReal, neg_smul, smul_neg]

open Filter
open scoped Topology

lemma scalar_congr {a b : Loc → ℂ} {z : Loc} (h : a =ᶠ[𝓝 z] b) :
    scalar a z = scalar b z := by
  have e i : nx i a =ᶠ[𝓝 z] nx i b :=
    h.eventuallyEq_nhds.mono fun y hy => by simp only [nx, pd_congr _ hy]
  simp only [scalar, nk, h.eq_of_nhds, (e _).eq_of_nhds, pd_congr _ h, pd_congr _ (e _)]

lemma test_q (z : Loc) (hz : 2 < len z.2) :
    (testSheet s b g p z).q = p.target b g s z := by
  have h : ∀ᶠ y in 𝓝 z, Coat.cut y = 1 :=
    (((continuous_len.comp continuous_snd).continuousAt).eventually (le_mem_nhds hz)).mono
      (fun _ l => Coat.cut_one l)
  have a : p.ink s 0 =ᶠ[𝓝 z] fun y => (p.S s y : ℂ) :=
    h.mono fun y e => by simp [Coat.ink, Coat.bar, Coat.key, e]
  have l : p.ia =ᶠ[𝓝 z] fun y => Complex.I * p.a y :=
    h.mono fun y e => by simp [Coat.ia, Coat.pole, e, Coat.a]
  rw [testSheet, highSheet, scalar_congr a, scalar_congr l, Coat.tail, h.self_of_nhds, one_smul]
  rfl

end

variable {I : Set ℝ} {b₀ g₀ : ℋ Met} {p : ℋ Coat}

lemma cal (c : Crest I k b₀ g₀ p) (hs : s ∈ I) (a : Silky k b) (l : Silky k g) :
    Form std k (2 * s + 1) 1 (testForm k s b g p) (testSheet s b g p) := by
  have r := principal_chord l
  have t := sub_chord a l
  have hi : Cal std k 1 (-1) 1 p.high (highSheet p) := by
    have e := c.harmony
    rw [show (-2 : ℝ) = -1 - 1 by norm_num] at e
    exact c.melody.cal.add (cal_sub e.sym e.reality)
  have v := ((Sharp.of_standard r.sym).cal_op r.reality).add
    (cal_sub (by rw [show (2 : ℝ) - 1 = 1 by norm_num]; exact t.sym) t.reality)
  change Cal std k 1 2 1 (front b g) (linSheet b g) at v
  have m := ((c.ink hs 0).cal).form (v.comp hi)
  rw [one_mul, one_mul, show (2 : ℝ) + -1 = 1 by norm_num] at m
  exact m

/-- Uniform coercivity on defects, with the local operator at any
smooth-proxy metrics retaining a given margin. -/
theorem gain (c : Crest I k b₀ g₀ p) (hs : s ∈ I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ b g : ℋ Met, Silky k b → Silky k g → Ev (Margin p b g s δ) →
      ∀ (f : ℋ Met) (d : ℋ ℝ), Ev (Test k f) → Ev (0 < d) →
        Gear.O k s f d → Gear.o k (s - 0.5) f d →
        Below (η * Mn k s f ^ 2) (p.hear k s 0 f (Tay.L b g (High k p f))) (d ^ 2) := by
  obtain ⟨η, hη, w⟩ := form_positive s δ hδ
  refine ⟨_, hη, ?_⟩
  intro b g a l m f d hf pos x y
  obtain ⟨C, e⟩ := w k _ _ a.1.pos (cal c hs a l)
    (l.basic.mono fun q z hz => test_skew _ _ _ _ q hz)
    ⟨4, m.mono fun q z hz hi => by
      rw [test_q (hz := ¤[Torus.br_le z.2, hi])]
      exact q z hz ¤[Torus.br_le z.2, hi]⟩
  have z : Below (η * Mn k s f ^ 2) (testForm k s b g p f) (d ^ 2) := by
    refine Below.penalty (C := C) (y.norm_soft pos) ?_
    evt [e, hf]; exact e _ hf
  -- Restore the zero-order term in `front`; on the defect it's cheap.
  -- At the same time convert the pairing to our linear extension.
  have u := c.high_bound (hf.mono fun h => h 20) y
  have h := high_has c (hf.mono fun h => h 20)
  have r := ready (by norm_num : (0 : ℝ) ≤ 2)
  have hp := ((principal_chord l).bound (ready le_rfl) h u
    (u := s - 2) ¤).has
  have hq := ((sub_chord a l).bound (ready (by norm_num)) h u
    (u := s - 2) ¤).has
  have lab := (c.lab_O (α := 0) hs hf x (u := -s) ¤).has
  refine z.adjust ((c.hear_soft (α := 0) hs hf x
    ((zero_chord a l).bound r h u ¤).neg pos).congr ?_)
  evt [hp, hq, h, lab, l.basic, c.high_eq (hf.mono fun x => x 20)] with hp hq h lab l eh
  unfold testForm front
  rw [← eh, ← pairLin_eq lab (hp.add hq), L_eq_op l.temp h, map_neg]
  unfold Coat.hear piField
  simp only [map_add, sub_add_cancel_left]

end SmoothTest

/-! ## High-frequency coercivity

Approximate just the two background metrics at fixed frequency.
As the proxy cutoff is sent to infinity the margin persists uniformly:
`Crest` was formulated on pointed limits. Thus we may use
the qualitative defect estimate at *fixed* cutoff (with the lower-order
error as bad as needed). Then saturation allows use of a slowly increasing
cutoff on that specific defect. Finally, move from proxy to actual
by rough skew.
-/

open Gear Red Tariff

variable {I : Set ℝ} {p : ℋ Coat} {b g f : ℋ Met} {j : ℋ ℝ}

lemma fog_sym (a : Based k 16 g) (e : Ev (1 ≤ j)) :
    Ev (Met.Symm (DSS.low j g)) := by
  have h := basic (a.lower (by norm_num : (6 : ℝ) ≤ 16))
  evt [e, h, a.bounded.has] with e h q
  exact scalar_symm (DSS.low_temp j e) (by unfold DSS.Ready; norm_num) ⟨h.sym, q⟩

lemma fog_pass {T : Met → Met} {s t C : ℝ} (h : DSS.PassCost s s t T C)
    {k : ℕ} {g : Met} {r : ℝ} (a : Level false k s g r) (z : T g 0 = 0) :
    Level false k t (T g) (C * r) :=
  let v := a.has.2
  ⟨⟨z, (h.bd v v.bd).has⟩, z, h.ub v a.uniform⟩

lemma fog_gap (h : UO k (s + 1) g d) (hs : 10 ≤ s) (l : Huge j) :
    Uo k s (DSS.low j g - g) d := by
  suffices z : UO k s (g - DSS.low j g) (j⁻¹ * d) from
    (z.tiny_mul l.inv_cv h.nn).flip
  have r : DSS.Ready 4 0 (s + 1) := ¤{DSS.Ready}[hs]
  obtain ⟨M, m, a⟩ := h
  obtain ⟨C, hc, _, hi, _⟩ := DSS.uniform_pass (Mat 4) r (s + 1) s
  refine ⟨C * M, by positivity, ?_⟩
  evt [a, l 1] with a e
  have h := hi ¤ _ e
  rw [show s - (s + 1) = -1 by ring, Real.rpow_neg (zero_le_one.trans e), Real.rpow_one] at h
  rw [mul_mul_mul_comm C]
  exact fog_pass h a (sub_eq_zero.mpr (a.has.1.trans (DSS.op_zero ..).symm))

lemma fog_fixed (a : Based k 16 g) {j : ℝ} (l : 1 ≤ j) (t : ℝ) :
    Bounded k t (DSS.low j g) := by
  have r : DSS.Ready 4 0 16 := by unfold DSS.Ready; norm_num
  obtain ⟨M, m, a⟩ := a.bounded
  obtain ⟨C, hc, lo, _⟩ := DSS.uniform_pass (Mat 4) r 16 (max 16 t)
  refine ⟨C * j ^ (max 16 t - 16) * M, by positivity, ?_⟩
  evt [a]
  rw [mul_assoc]
  exact (fog_pass (lo (le_max_left ..) j l) a (DSS.op_zero ..)).lower (le_max_right ..)

lemma fog_small (a : Based k 16 g) (l : Huge j) :
    Uo k 15 (DSS.low j g - g) 1 :=
  fog_gap (a.bounded.lower (by norm_num)) (by norm_num) l

lemma fog_base (a : Based k 16 g) (l : Huge j) :
    Based k 6 (DSS.low j g) :=
  (a.lower (by norm_num)).stable le_rfl (fog_sym a (l 1)) ((fog_small a l).lower (by norm_num))

lemma fog_frost (a : Based k 16 g) (l : Huge j) {t : ℋ ℝ} (pos : Ev (0 < t))
    {g₀ : Met} (h : Frost 10 (Gear.scale t g) g₀) :
    Frost 10 (Gear.scale t (DSS.low j g)) g₀ := by
  have y : Uo k 15 (Gear.scale t (DSS.low j g) - Gear.scale t g) 1 :=
    (fog_small a l).scale pos
  have e : StripLim 15 (Gear.scale t (DSS.low j g) - Gear.scale t g) 0 :=
    Pace.stripLim (by simpa only [sub_zero] using y)
  have f := e.frost (n := 10) y.has (Gear.has_zero (k := 0)) (by norm_num)
  intro x hx z c
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add]
    using! (f x hx z c).add (h x hx z c)

lemma Crest.fog (c : Crest I k b g p) (a : Based k 16 b) (h : Based k 16 g)
    (l : Huge j) : Crest I k (DSS.low j b) (DSS.low j g) p := by
  refine { c with probe := fun x hx => ?_ }
  obtain ⟨_, _, e, n, u, _, _, _, tb, tg, v, z⟩ := c.probe x hx
  exact ⟨_, _, e, n, u, _, _, _, tb, tg,
    { v with bg := fog_frost a l e v.bg, met := fog_frost h l e v.met }, z⟩

lemma fog_huge (a : Based k 16 g) (l : Huge j) {x : ℋ ℝ} (hx : Huge x) :
    Ev (Base k 6 (DSS.low j g) x) := by
  obtain ⟨K, b⟩ := fog_base a l
  evt [b, hx K] with b e
  exact b.weaken e

/-- At all sufficiently high fixed cutoffs, retain a common positive margin. -/
lemma Crest.fog_margin (c : Crest I k b g p) (hs : s ∈ I)
    (a : Based k 16 b) (h : Based k 16 g) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, ∀ j : ℝ, M ≤ j →
      SmoothTest.Silky k (DSS.low j b) ∧ SmoothTest.Silky k (DSS.low j g) ∧
      Ev (Margin p (DSS.low j b) (DSS.low j g) s δ) := by
  obtain ⟨M, m, v⟩ := uniform_cost (P := fun x => ∀ j : ℝ, x ≤ j →
      Base k 6 (DSS.low j b) x ∧ Base k 6 (DSS.low j g) x ∧
        Margin p (DSS.low j b) (DSS.low j g) s x⁻¹) (by
      refine fun x hx => Ev.forall_imp.mpr fun j l => ?_
      have y := hx.mono l
      exact (fog_huge a y hx).and ((fog_huge h y hx).and
        ((c.fog a h y).margin hs hx.inv_cv)))
  refine ⟨_, inv_pos.mpr m, max 1 M, fun j l => ?_⟩
  obtain ⟨u, l⟩ := max_le_iff.mp l
  exact ⟨⟨⟨_, v.mono fun e => (e j l).1⟩, fog_fixed a u⟩,
    ⟨⟨_, v.mono fun e => (e j l).2.1⟩, fog_fixed h u⟩, v.mono fun e => (e j l).2.2⟩

/-- Can choose a diverging cutoff and keep the defect estimate. -/
lemma below_some {x : ℋ ℝ} (y : ℋ (ℝ → ℝ)) (hd : Ev (0 < d)) (M : ℝ)
    (h : ∀ j : ℝ, M ≤ j → Below x (y j) d) :
    ∃ j : ℋ ℝ, Huge j ∧ Below x (y j) d := by
  obtain ⟨t, c, pos, e⟩ := Spillover.tiny_pos (fun t => x ≤ y (max M t⁻¹) + t * d)
    (fun _ hr => (h _ (le_max_left ..)).eps (hd.mono le_of_lt) hr)
  exact ⟨_, (huge_inv c pos).mono (Ev.all (le_max_right ..)), _, soft_times c hd, e⟩

lemma fog_near {D : Tariff k s d} (a : Based k 16 g) (l : Huge j)
    (x : D.Layer true 3 g) :
    D.Cloth g ∧ D.Cloth (DSS.low j g) ∧ D.Layer false 2 (DSS.low j g - g) := by
  have z : D.Layer false 2 (DSS.low j g - g) := by
    intro _ _ _ n
    cases n with
    | thin => exact (fog_small a l).lower ¤
    | whole => exact fog_gap ((x .whole).lower ¤) ¤ l
    | @top tall _ => exact (fog_gap ((x .top).lower ¤) ¤[tall] l).big
  have y := x.lower (show (2 : ℝ) ≤ 3 by norm_num)
  exact ⟨⟨a.lower (by norm_num), y⟩,
    ⟨fog_base a l, z.big.lhs y⟩, z⟩

/-- High-frequency coercivity of the metric prescription for the local
linearization. In hot tests the background can be arbitrarily large
at high order if we let the high-frequency budget be comparably large. -/
public theorem Crest.defect (c : Crest I k b g p) (hs : s ∈ I)
    (a : Based k 16 b) (h : Based k 16 g) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (d : ℋ ℝ) (D : Tariff k s d), D.Layer true 3 b → D.Layer true 3 g →
        ∀ f : ℋ Met, Ev (Test k f) → Ev (0 < d) →
        D.Wave true 0 f → Gear.o k (s - 0.5) f d →
        Below (η * Mn k s f ^ 2) (p.hear k s 0 f (Tay.L b g (High k p f))) (d ^ 2) := by
  obtain ⟨δ, pos, M, e⟩ := c.fog_margin hs a h
  obtain ⟨η, q, t⟩ := SmoothTest.gain c hs pos
  refine ⟨η, q, ?_⟩
  intro d D u v f hf hd x y
  obtain ⟨j, l, z⟩ := below_some
    (fun j => p.hear k s 0 f (Tay.L (DSS.low j b) (DSS.low j g) (High k p f)))
    (hd.mono fun a => pow_pos a 2) M (x := η * Mn k s f ^ 2) (by
      intro j l
      obtain ⟨i, j, w⟩ := e j l
      exact t _ _ i j w f d hf hd x.hi y)
  obtain ⟨b₀, b', i⟩ := fog_near a l u
  obtain ⟨g₀, g', o⟩ := fog_near h l v
  exact z.adjust (b₀.cost g₀ b' g' i o hd c hs hf x)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
