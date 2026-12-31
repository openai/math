module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden.Cloud
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gaussian calculus, on normalized variables

Internal. Underlies the left symbol calculus in `Fifth.Stencil.API`.

1. Test functions (`Slow`).
2. Stein's identity, by Taylor expansion in one coordinate at a time.
3. Deformation formulas. These will yield constant and affine symbol
   rules, product expansion, associativity, and plane-wave testing.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions

variable {K : Scale}

/-! We repeatedly use the mean value bound (on the external range of subpower `t`). -/

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {f : ℋ (ℝ → A)}

public theorem mvt_bd {d : ℝ} (h0 : K.Bd d (f 0))
    (hd : ∀ t : ℋ ℝ, K.Bd 0 t → ∃ v : ℋ A, Ev (HasDerivAt f v t) ∧ K.Bd d v)
    {x : ℋ ℝ} (hx : K.Bd 0 x) :
    K.Bd d (f x) :=
  ((hx.mvt_unit hd).add h0).congr (Ev.all (sub_add_cancel ..))

theorem mvt_negl
    (hd : ∀ t : ℋ ℝ, K.Bd 0 t → ∃ v : ℋ A, Ev (HasDerivAt f v t) ∧ K.Negl v)
    {x : ℋ ℝ} (hx : K.Bd 0 x) :
    K.Negl (f x - f 0) :=
  fun d => hx.mvt_unit fun t ht =>
    let ⟨v, he, h⟩ := hd t ht
    ⟨v, he, h d⟩

end

/-! ## Tests -/

section

variable {E F ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

@[expose] public def Quiet (K : Scale) (d m : ℝ) (f : ℋ (E → A)) : Prop :=
  ∀ x : ℋ E, K.Bd 0 x →
    K.g.Sym ⊤ f x (fun _ => K.val ^ d) (K.val ^ m)

/-- Test functions: on the subpower inputs, symbol estimates of every fixed
order, with an arbitrary finite power cost at order zero but *strictly negative* slope. -/
@[expose] public def Slow (K : Scale) (f : ℋ (E → A)) : Prop :=
  ∃ d m, d < 0 ∧ Quiet K d m f

variable {d m : ℝ} {f : ℋ (E → A)} {x : ℋ E}

theorem Quiet.mono (h : Quiet K d m f) {d' : ℝ} (hd : d ≤ d') : Quiet K d' m f :=
  fun x hx => (h x hx).cost fun _ => ((K.pow_mag d).bd.mono hd).dom

theorem Quiet.bd (h : Quiet K d m f) (hx : K.Bd 0 x) :
    K.Bd m (f x) :=
  .of_dom (h x hx).val

theorem Quiet.pd (h : Quiet K d m f) (i : ι) :
    Quiet K d (m + d) (pd i f) := by
  intro x hx
  simp only [fun [Cur] => Real.rpow_add K.pos]
  exact (h x hx).pd i le_top

theorem Slow.pd (h : Slow K f) (i : ι) : Slow K (pd i f) :=
  let ⟨_, _, hd, h⟩ := h; ⟨_, _, hd, h.pd i⟩

theorem Slow.uc (h : Slow K f) (hx : K.Bd 0 x) : UCAt ⊤ f x :=
  let ⟨_, _, _, h⟩ := h; (h x hx).uc

theorem Slow.diff (h : Slow K f) (hx : K.Bd 0 x) :
    Ev (DifferentiableAt ℝ f x) :=
  (h.uc hx).diff le_top

theorem Slow.slide (h : Slow K f) (hx : K.Bd 0 x) :
    Slow K (fun y => f (y + x)) := by
  obtain ⟨d, m, hd, h⟩ := h
  refine ⟨d, m, hd, fun y hy => ?_⟩
  have h := h _ (hy.add hx)
  constructor
  · exact fun n hn => (h.uc n hn).mono fun h => h.comp y (by fun_prop)
  · intro word hn _
    simpa only [pds_comp_add_right] using h.bound word hn

theorem Slow.linear [Fintype ι] (h : Slow K f) (L : ℋ (F →L[ℝ] E))
    (hL : ∀ y : ℋ F, K.Bd 0 y → K.Bd 0 (L y)) :
    Slow K (fun y => f (L y)) := by
  obtain ⟨d, m, hd, h⟩ := h
  refine ⟨d, m, hd, fun y hy => ?_⟩
  refine (h _ (hL y hy)).comp (f := fun x => L x) (x := y) (.of_linear L ?_)
  intro i j
  have u := (Scale.Bd.zero_iff.mp (hL _ (K.const_bd (axis F i)))).clm (Axes.coord j)
  exact (Gauge.Dom.refl.mul u).congr_right (Ev.all (mul_one _))

public theorem Slow.fixed [Fintype ι] (h : Slow K f) (L : F →L[ℝ] E) :
    Slow K (fun y => f (L y)) :=
  h.linear _ fun _ hy => hy.fixL L

theorem Slow.scale [Fintype ι] (h : Slow K f) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Slow K (fun y => f (t • y)) :=
  h.linear (t • ContinuousLinearMap.id ℝ E) fun _ hy =>
    (ht.smul hy).mono (zero_add _).le

public theorem slow_const {v : ℋ A} (hv : K.Modt v) :
    Slow K (fun _ : E => v) :=
  let ⟨m, h⟩ := hv
  ⟨-1, m, by norm_num, fun _ _ => Gauge.Sym.const h.dom⟩

variable {B C : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

public theorem Slow.join {g : ℋ (E → B)} (h : Slow K f) (hg : Slow K g) :
    Slow K (fun y => Join.m (f y) (g y)) := by
  obtain ⟨d, m, hd, h⟩ := h
  obtain ⟨e, n, he, hg⟩ := hg
  refine ⟨_, m + n, max_lt hd he, fun y hy => ?_⟩
  simp only [← Join.mapReal_apply, fun [Cur] => Real.rpow_add K.pos]
  exact (h.mono (le_max_left ..) y hy).bilinear (hg.mono (le_max_right ..) y hy) Join.mapReal

end

/-! ## One-dimensional quadrature

Exact Stein identity on fixed-order polynomials (by moments);
hence Stein to negligible error on slow tests by Taylor.
-/

open Finset

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

def series (N : ℕ) (c : ℕ → A) (t : ℝ) : A :=
  ∑ n ∈ range N, ((t : ℂ) ^ n / n.factorial) • c n

theorem div_factorial_succ (n : ℕ) (a : ℂ) :
    ((n : ℂ) + 1) * a / (n + 1).factorial = a / n.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_mul_left]
  exact_mod_cast Nat.succ_ne_zero n

public theorem div_power_deriv (n : ℕ) {f : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (h : HasDerivAt f d t) :
    HasDerivAt (fun r => f r ^ (n + 1) / (n + 1).factorial)
      (d * (f t ^ n / n.factorial)) t := by
  refine ((h.pow (n + 1)).div_const _).congr_deriv ?_
  rw [mul_comm _ d, Nat.cast_add, Nat.cast_one, mul_div_assoc, div_factorial_succ]
  rfl

theorem series_zero (N : ℕ) (c : ℕ → A) : series (N + 1) c 0 = c 0 := by
  simp [series, sum_range_succ']

theorem series_deriv (N : ℕ) (c : ℕ → A) (t : ℝ) :
    HasDerivAt (series (N + 1) c) (series N (fun n => c (n + 1)) t) t := by
  unfold series
  simp only [sum_range_succ', pow_zero]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro n _
  refine HasDerivAt.smul_const ?_ _
  exact (div_power_deriv n Complex.ofRealCLM.hasDerivAt).congr_deriv (one_mul _)

/-- Derivatives at zero. -/
def table (f : ℝ → A) : ℕ → A
  | 0 => f 0
  | n + 1 => table (pd () f) n

theorem taylor {f : ℋ (ℝ → A)} {d m : ℝ} (hf : Quiet K d m f)
    (N : ℕ) {x : ℋ ℝ} (hx : K.Bd 0 x) :
    K.Bd (m + N * d) (f x - series N (table f) x) := by
  induction N generalizing f m x with
  | zero => simpa [series] using hf.bd hx
  | succ N ih =>
    refine mvt_bd (f := fun y => f y - series (N + 1) (table f) y) ?_ ?_ hx
    · simpa [series_zero, table] using Scale.Bd.zero
    · intro t ht
      have h := ih (hf.pd ()) ht
      rw [show m + d + N * d = m + (N + 1 : ℕ) * d by push_cast; ring] at h
      refine ⟨_, ?_, h⟩
      evt [(hf t ht).uc.diff le_top] with hd
      simpa only [table] using! hd.hasDerivAt.sub (series_deriv N (table f) t)

theorem series_moment (m : ℕ) (a : Axis) (k N : ℕ) (c : ℕ → A) (h : N + k ≤ m + 1) :
    ∑ i, weight m a i • (i.val : ℂ) ^ k • series N c i.val =
      ∑ n ∈ range N, (moment (variance a) (n + k) / n.factorial) • c n := by
  unfold series
  simp only [smul_sum, smul_smul, ← mul_div_assoc, Complex.ofReal_natCast, ← pow_add]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_smul, ← sum_div]
  have := mem_range.mp hn
  rw [add_comm k n, weight_spec m a ⟨n + k, by omega⟩]

def diff (a : Axis) (f g : ℝ → A) (x : ℝ) : A :=
  (x : ℂ) • f x - variance a • g x

theorem series_stein (a : Axis) (m N : ℕ) (h : N + 1 ≤ m) (f : ℝ → A) :
    ∑ i, weight m a i •
      diff a (series (N + 1) (table f)) (series N (table (pd () f))) i.val = 0 := by
  have h1 := series_moment m a 1 (N + 1) (table f) (by omega)
  have h0 := series_moment m a 0 N (table (pd () f)) (by omega)
  simp only [pow_one] at h1
  simp only [pow_zero, one_smul, add_zero] at h0
  simp only [diff, smul_sub, ← smul_comm (variance a), sum_sub_distrib,
    ← smul_sum, Complex.ofReal_natCast]
  rw [h1, h0, sum_range_succ', smul_sum, sub_eq_zero]
  simp only [moment, table, zero_div, zero_smul, add_zero, smul_smul]
  refine sum_congr rfl fun n _ => ?_
  congr 1
  rw [mul_assoc, mul_div_assoc, div_factorial_succ]

theorem bd_smul {d : ℝ} {x : ℋ ℂ} {v : ℋ A} (hx : K.Bd 0 x) (hv : K.Bd d v) :
    K.Bd d (x • v) :=
  (hx.smul hv).mono (zero_add _).le

theorem stein_line (a : Axis) {f : ℋ (ℝ → A)} (hf : Slow K f) :
    K.Negl (∑ i, weight (level K) a i • diff a f (pd () f) i.val) := by
  obtain ⟨d, m, hd, hf⟩ := hf
  intro e
  obtain ⟨N, hN⟩ := exists_nat_gt ((e - m) / d)
  rw [div_lt_iff_of_neg hd] at hN
  -- Subtract zero in the form of a high-order polynomial test.
  refine Scale.Bd.congr ?_ (((stage_spec K).1 (N + 1)).mono fun hh =>
    sub_eq_self.mpr (series_stein a _ N hh f))
  simp only [← sum_sub_distrib, ← smul_sub]
  apply bd_sum
  · simpa using (bd_level K).add (K.const_bd (1 : ℝ))
  intro i
  apply bd_smul (bd_weight K a i)
  simp only [diff, sub_sub_sub_comm (_ • _) (variance a • _), ← smul_sub]
  have hx := bd_node K i
  apply Scale.Bd.sub
  · exact bd_smul hx.ofReal ((taylor hf (N + 1) hx).mono (by push_cast; linarith only [hN, hd]))
  · exact bd_smul (K.const_bd _) ((taylor (hf.pd ()) N hx).mono (by linarith only [hN, hd]))

/-! ## Stein for the stencil

Lift the identity to tensor quadrature one coordinate at a time.
-/

/-- Resample one coordinate independently. -/
theorem resample (m : ℕ) (a : Axis) (f : Batch m → A) :
    ∑ w, mass w • f w =
      ∑ w, mass w • ∑ i, weight m a i • f (Function.update w a i) := by
  have h (w : Batch m) (i : Fin (m + 1)) :
      mass (Function.update w a i) * weight m a (w a) = mass w * weight m a i := by
    unfold mass
    rw [← mul_prod_erase _ _ (mem_univ a)]
    conv_rhs => rw [← mul_prod_erase _ _ (mem_univ a)]
    rw [Function.update_self, prod_congr (g := fun b => weight m b (w b)) rfl]
    · ring
    intro b hb
    rw [Function.update_of_ne (mem_erase.mp hb).1]
  let S (p : Batch m × Fin (m + 1)) := (Function.update p.1 a p.2, p.1 a)
  have hi : Function.Involutive S := by rintro ⟨w, i⟩; simp [S]
  have e := Equiv.sum_comp (hi.toPerm S) (fun p => mass p.1 • weight m a p.2 • f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  change (∑ w, ∑ i, mass (Function.update w a i) • weight m a (w a) •
    f (Function.update w a i)) = _ at e
  simp only [smul_smul, h] at e
  simp only [← smul_smul, ← smul_sum, ← sum_smul, weight_sum, one_smul] at e
  exact e.symm

/-- Row varying one coordinate: an affine line in direction
`(eᵢ,eᵢ)` or `(eᵢ,−eᵢ)`. -/
def dir (a : Axis) : Pair := pair (Pi.single a 1)

theorem dir_false (i) : dir (i, false) = axis Pair (.inl i) + axis Pair (.inr i) := by
  change _ = (Pi.single i 1, 0) + (0, Pi.single i 1)
  ext <;> simp [dir, pair, Pi.single_apply]

theorem dir_true (i) : dir (i, true) = axis Pair (.inl i) - axis Pair (.inr i) := by
  change _ = (Pi.single i 1, 0) - (0, Pi.single i 1)
  ext <;> simp [dir, pair, Pi.single_apply]

def base {m : ℕ} (w : Batch m) (a : Axis) : Pair :=
  pair (vector (Function.update w a 0))

theorem row {m : ℕ} (w : Batch m) (a : Axis) (j : Fin (m + 1)) :
    pair (vector (Function.update w a j)) =
      (j.val : ℝ) • dir a + base w a := by
  have he : vector (Function.update w a j) =
      (j.val : ℝ) • Pi.single a 1 + vector (Function.update w a 0) := by
    ext b
    by_cases h : b = a <;> simp [vector, h]
  rw [he]
  suffices ∀ (t : ℝ) u v, pair (t • u + v) = t • pair u + pair v from this ..
  intros
  ext <;> simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd] <;> ring

theorem line_pd (f : Pair → A) (u v : Pair) (t : ℝ)
    (h : DifferentiableAt ℝ f (t • u + v)) :
    pd () (fun x : ℝ => f (x • u + v)) t = fderiv ℝ f (t • u + v) u := by
  simp only [add_comm (_ • _) v] at h ⊢
  exact (h.along_path (hasDerivAt_affine v u t) rfl).deriv

def flaw (a : Axis) (f : Pair → A) {m : ℕ} (w : Batch m) : A :=
  (vector w a : ℂ) • f (pair (vector w)) -
    variance a • fderiv ℝ f (pair (vector w)) (dir a)

theorem stein_coord {f : ℋ (Pair → A)} (h : Slow K f) (a : Axis) :
    K.Negl (∑ w : Batch (level K), mass w • flaw a f w) := by
  intro e
  refine (Scale.Bd.congr ?_ (Ev.all (resample _ a (flaw a f)).symm))
  apply bd_sum (bd_batch K)
  intro w
  apply bd_smul (bd_mass K w)
  have hf : Slow K (fun x : ℝ => f (x • dir a + base w a)) :=
    (h.slide (bd_pair K (Function.update w a 0))).fixed
      (ContinuousLinearMap.toSpanSingleton ℝ (dir a))
  have hd : Ev (∀ p : Batch (level K), DifferentiableAt ℝ f (pair (vector p))) :=
    Ev.forall_dep.mpr fun p => h.diff (bd_pair K p)
  refine (stein_line a hf e).congr ?_
  evt [hd]
  refine sum_congr rfl fun j _ => ?_
  rw [flaw, diff, line_pd, ← row]
  · simp [vector]
  · rw [← row]; apply hd

/- Combine the identities for the two directions in each `(sᵢ,tᵢ)` plane.
The variances give exactly the cross terms. -/

/-- The Stein identities, one per `s` or `t` index. -/
theorem stein {f : ℋ (Pair → A)} (h : Slow K f) (j : Fin 3 ⊕ Fin 3) :
    K.Negl (expect K (fun w =>
      (Axes.coord j w : ℂ) • f w + Complex.I • pd j.swap f w)) := by
  let i := j.elim id id
  let sign : ℂ := j.elim (fun _ => 1) (fun _ => -1)
  have hs := (Scale.const_m sign).smul_negl (stein_coord h (i, true))
  refine ((stein_coord h (i, false)).add hs).congr (Ev.all ?_)
  intro
  rw [smul_sum, expect_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [smul_comm sign, ← smul_add]
  congr 1
  simp only [flaw, dir_false, dir_true, variance, Bool.false_eq_true, ↓reduceIte, map_add, map_sub]
  cases j <;>
    simp only [sign, i, pair, pd, Sum.elim_inl, Sum.elim_inr, id_eq, Sum.swap_inl, Sum.swap_inr,
      Axes.coord_inl, Axes.coord_inr, Axes.coord_pi, Complex.ofReal_add, Complex.ofReal_sub] <;>
    module

/-! ## Expectation rules -/

section

variable (K) [Cur] (f g : Pair → A)

theorem E_const (v : A) : expect K (fun _ => v) = v := by
  rw [expect_sum, ← sum_smul, mass_sum, one_smul]

theorem E_add :
    expect K (fun x => f x + g x) = expect K f + expect K g := by
  simp [expect, sum_add_distrib]

theorem E_sub :
    expect K (fun x => f x - g x) = expect K f - expect K g := by
  simp [expect, smul_sub, sum_sub_distrib]

public theorem E_smul (c : ℂ) :
    expect K (fun x => c • f x) = c • expect K f := by
  simp only [expect, smul_sum, smul_comm c]

theorem E_sum {ι : Type} [Fintype ι] (f : ι → Pair → A) :
    expect K (fun x => ∑ i, f i x) = ∑ i, expect K (f i) := by
  simp only [expect, smul_sum]; rw [sum_comm]

public theorem E_comm (f : Pair → Pair → A) :
    expect K (fun x => expect K (f x)) = expect K (fun y => expect K (fun x => f x y)) := by
  simp only [expect, smul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm ..

end

theorem E_negl {f : ℋ (Pair → A)} (h : ∀ x : ℋ Pair, K.Bd 0 x → K.Negl (f x)) :
    K.Negl (expect K f) := fun e => bd_expect K fun x hx => h x hx e

public theorem E_congr {f g : ℋ (Pair → A)} (h : ∀ x : ℋ Pair, K.Bd 0 x → Ev (f x = g x)) :
    Ev (expect K f = expect K g) := by
  have e : Ev (∀ w : Batch (level K), f (pair (vector w)) = g (pair (vector w))) :=
    Ev.forall_dep.mpr fun w => h _ (bd_pair K w)
  evt [e]
  simp only [expect_sum, e]

theorem E_deriv {f : ℋ (ℝ → Pair → A)} {g : ℋ (Pair → A)} {t : ℋ ℝ}
    (h : ∀ x : ℋ Pair, K.Bd 0 x → Ev (HasDerivAt (fun r => f r x) (g x) t)) :
    Ev (HasDerivAt (fun r => expect K (f r)) (expect K g) t) := by
  have e : Ev (∀ w : Batch (level K),
      HasDerivAt (fun r => f r (pair (vector w))) (g (pair (vector w))) t) :=
    Ev.forall_dep.mpr fun w => h _ (bd_pair K w)
  evt [e]
  simp only [expect_sum]
  exact HasDerivAt.fun_sum fun w _ => (e w).const_smul _

section
variable {B C : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]

public theorem join_E_left [Cur] (a : Pair → A) (b : B) :
    Join.m (expect K a) b = expect K (fun w => Join.m (a w) b) := by
  simp [expect, ← Join.map_apply]

public theorem join_E_right [Cur] (a : A) (b : Pair → B) :
    Join.m a (expect K b) = expect K (fun w => Join.m a (b w)) := by
  simp [expect, ← Join.map_apply]

end

/-! ## Marginals and affine response -/

/-- Differentiate radially. -/
theorem radial {t : ℋ ℝ} {v : ℋ (X 3)} {f : ℋ (X 3 → A)}
    (h : Slow K f) (ht : K.Bd 0 t) (hv : K.Bd 0 v) :
    Ev (HasDerivAt (fun r : ℝ => f (r • v))
      (∑ i, v i • pd i f (t • v)) t) := by
  evt [h.diff ((ht.smul hv).mono (zero_add _).le)] with hd
  have he : HasDerivAt (fun r : ℝ => r • v) v t :=
    ((hasDerivAt_id' t).smul_const v).congr_deriv (one_smul ..)
  simpa only [fderiv_eq_sum, Axes.coord_pi] using hd.along_path he rfl

/-- For working in either triple of coordinates. -/
public structure Side where
  L : Pair →L[ℝ] X 3
  j : Fin 3 → (Fin 3 ⊕ Fin 3)
  read (i w) : Axes.coord (j i) w = L w i
  same (i) : L (axis Pair (j i)) = axis (X 3) i
  cross (i) : L (axis Pair (j i).swap) = 0

@[expose] public def spatial : Side :=
  ⟨.fst ℝ _ _, .inl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

@[expose] public def frequency : Side :=
  ⟨.snd ℝ _ _, .inr, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace Side
variable (p : Side) {f : ℋ (X 3 → A)}

/-- Stein against a test on one side. -/
theorem test (h : Slow K f) (j : Fin 3 ⊕ Fin 3) :
    K.Negl (expect K (fun w => (Axes.coord j w : ℂ) • f (p.L w) +
      Complex.I • fderiv ℝ f (p.L w) (p.L (axis Pair j.swap)))) := by
  refine (stein (h.fixed p.L) j).congr (E_congr fun w hw => ?_)
  evt [h.diff (hw.fixL p.L)] with hd
  rw [pd_chain _ hd p.L.differentiableAt, pd_of _ p.L.hasFDerivAt]

/-- Each single marginal acts like delta. Scale up `p.L w` from zero;
the derivative of the expectation is negligible since the cross
derivatives in Stein vanish. -/
public theorem marginal (h : Slow K f) :
    K.Negl (expect K (fun w => f (p.L w)) - f 0) := by
  refine (mvt_negl (f := fun t => expect K (fun w => f (t • p.L w))) ?_ (K.const_bd 1)).congr
    (Ev.all (by intro; simp only [one_smul, zero_smul, E_const]))
  intro t ht
  refine ⟨expect K (fun w => ∑ i, p.L w i • pd i f (t • p.L w)),
    E_deriv (fun _ hw => radial h ht (hw.fixL p.L)), ?_⟩
  simp only [E_sum]
  refine Scale.Negl.fsum fun i => ?_
  simpa only [p.read, p.cross, map_zero, smul_zero, add_zero, Complex.coe_smul] using
    p.test ((h.pd i).scale ht) (p.j i)

/-- First moment with the opposite side. -/
theorem first (h : Slow K f) (i : Fin 3) :
    K.Negl (expect K (fun w => (Axes.coord (p.j i).swap w : ℂ) • f (p.L w)) -
      -Complex.I • pd i f 0) := by
  refine Scale.Negl.trans ?_
    ((Scale.const_m _).smul_negl_sub (p.marginal (h.pd i)))
  simpa only [Sum.swap_swap, p.same, E_add, E_smul, neg_smul, sub_neg_eq_add, pd] using
    p.test h (p.j i).swap

/-- Consequently, affine test on the opposite side. -/
public theorem response (h : Slow K f) (i : Fin 3) {a b : ℋ ℂ}
    (ha : K.Modt a) (hb : K.Modt b) :
    K.Negl (expect K (fun w => (a + b * Axes.coord (p.j i).swap w) • f (p.L w)) -
      (a • f 0 - (Complex.I * b) • pd i f 0)) := by
  have h₀ := p.marginal h
  have h₁ := p.first h i
  refine ((ha.smul_negl_sub h₀).add (hb.smul_negl_sub h₁)).congr (Ev.all ?_)
  intro
  simp only [add_smul, mul_smul, E_add, E_smul]
  rw [sub_add_sub_comm, neg_smul, smul_neg, smul_comm b Complex.I, ← sub_eq_add_neg]

end Side

/-! ## Deformation of the pairing

Here `r` scales the input on the `t` side. Used for expansion.
-/

section
variable {B C : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]
variable {u : ℋ (X 3 → A)} {v : ℋ (X 3 → B)}

public theorem evolve (hu : Slow K u) (hv : Slow K v)
    {t : ℋ ℝ} (ht : K.Bd 0 t) :
    ∃ d : ℋ C, Ev (HasDerivAt (fun r => expect K (fun w => Join.m (u (r • w.2)) (v w.1))) d t) ∧
      K.Negl (d - ∑ i, expect K (fun w => -Complex.I • Join.m (pd i u (t • w.2)) (pd i v w.1))) := by
  -- Exact derivative: sum with factors `w.2 i`.
  let F : ℋ (Fin 3 → Pair → C) := fun i w => Join.m (pd i u (t • w.2)) (v w.1)
  refine ⟨expect K (fun w => ∑ i, (w.2 i : ℂ) • F i w), E_deriv ?_, ?_⟩
  · intro w hw
    evt [radial hu ht hw.snd] with hd
    let L := (Join.mapReal (A := A)).flip (v w.1)
    simp only [F, ← Join.mapReal_apply]
    refine (L.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp [L]
  · simp only [E_sum, ← sum_sub_distrib, ← E_sub]
    -- Stein trades each `w.2 i` for a derivative in `w.1`, as desired.
    refine Scale.Negl.fsum fun i => ?_
    have hf : Slow K (F i) :=
      (((hu.pd i).scale ht).fixed (.snd ℝ (X 3) (X 3))).join (hv.fixed (.fst ℝ (X 3) (X 3)))
    refine (stein hf (.inr i)).congr (E_congr fun w hw => ?_)
    evt [hf.diff hw, hv.diff hw.fst] with hd hv
    have hs : pd (.inl i) (F i) w = Join.m (pd i u (t • w.2)) (pd i v w.1) := by
      refine (pd_inl (x := w.1) (y := w.2) i hd).trans ?_
      simp only [F, ← Join.mapReal_apply]
      exact pd_clm i (Join.mapReal _) hv
    simp [hs]

end

/-! ## Symmetries by deformation

To prove invariance (up to negligible errors) along a flow, check the
infinitesimal version on slow tests.
-/

theorem invariant {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    (G : ℋ ((E → A) → A)) (S : ℋ (ℝ → (E → A) → E → A))
    {f : ℋ (E → A)}
    (zero : ∀ [Cur] f, S 0 f = f)
    (add : ∀ [Cur] s t f, S (s + t) f = S s (S t f))
    (slow : ∀ t : ℋ ℝ, K.Bd 0 t → Slow K (S t f))
    (init : ∀ g : ℋ (E → A), Slow K g →
      ∃ v : ℋ A, Ev (HasDerivAt (fun t => G (S t g)) v 0) ∧ K.Negl v) :
    K.Negl (G (S 1 f) - G f) := by
  refine (mvt_negl (f := fun t => G (S t f)) ?_ (K.const_bd 1)).congr
    (Ev.all (by intro; rw [zero]))
  intro t ht
  obtain ⟨v, hd, h⟩ := init _ (slow t ht)
  refine ⟨v, ?_, h⟩
  evt [hd]
  rw [← sub_self t] at hd
  simpa only [← add, sub_add_cancel] using hd.comp_sub_const t t

/-! ### Shear

Two pairs of variables with independent Gaussians. `slip` generates
the shear preserving their joint law; `it` and `iS` are indices for
`t` in the first pair and `s` in the second pair, respectively.
-/

public abbrev Duo := Pair × Pair

@[expose] public def avg (K : Scale) [Cur] (f : Duo → A) : A :=
  expect K fun w => expect K fun v => f (w, v)

section
variable {f : ℋ (Duo → A)}

abbrev DI := (Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)
def it (i : Fin 3) : DI := .inl (.inr i)
def iS (i : Fin 3) : DI := .inr (.inl i)

theorem stein_first (h : Slow K f) (i : Fin 3) :
    K.Negl (avg K fun p =>
      (p.1.1 i : ℂ) • f p + Complex.I • pd (it i) f p) := by
  simp only [avg]
  conv => arg 2; ext; rw [E_comm]
  refine E_negl fun v hv => ?_
  have hs : Slow K (fun w => f (w, v)) := by
    simpa using (h.slide (Scale.Bd.zero.prodMk hv)).fixed (.inl ℝ Pair Pair)
  refine (stein hs (.inl i)).congr (E_congr fun w hw => ?_)
  evt [h.diff (hw.prodMk hv)] with hd
  simp only [Axes.coord_inl, Axes.coord_pi, Sum.swap_inl]
  rw [it, pd_inl _ hd]

theorem stein_second (h : Slow K f) (i : Fin 3) :
    K.Negl (avg K fun p =>
      (p.2.2 i : ℂ) • f p + Complex.I • pd (iS i) f p) := by
  refine E_negl fun w hw => ?_
  have hs : Slow K (fun v => f (w, v)) := by
    simpa using (h.slide (hw.prodMk .zero)).fixed (.inr ℝ Pair Pair)
  refine (stein hs (.inr i)).congr (E_congr fun v hv => ?_)
  evt [h.diff (hw.prodMk hv)] with hd
  simp only [Axes.coord_inr, Axes.coord_pi, Sum.swap_inr]
  rw [iS, pd_inr _ hd]

/-- Infinitesimal generator. -/
def slip : Duo →L[ℝ] Duo :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ((0, p.2.2), (-p.1.1, 0))
      map_add' := by intros; simp [add_comm]
      map_smul' := by intros; simp }

theorem slip_apply (p : Duo) : slip p = ((0, p.2.2), (-p.1.1, 0)) := rfl

theorem slip_zero (h : Slow K f) :
    K.Negl (avg K fun p => fderiv ℝ f p (slip p)) := by
  have e (g : Duo → A) (p : Duo) : fderiv ℝ g p (slip p) =
      ∑ i : Fin 3, ((p.2.2 i : ℂ) • pd (it i) g p - (p.1.1 i : ℂ) • pd (iS i) g p) := by
    simp [fderiv_eq_sum, slip_apply, Fintype.sum_sum_type, it, iS, sum_add_distrib, sub_eq_add_neg]
  simp only [e, avg, E_sum]
  refine Scale.Negl.fsum fun i => ?_
  -- Two Stein identities cancel the mixed partials.
  have hs := (stein_second (h.pd (it i)) i).sub (stein_first (h.pd (iS i)) i)
  simp only [avg, ← E_sub] at hs
  refine hs.congr (E_congr fun w hw => E_congr fun v hv => ?_)
  evt [h.uc (hw.prodMk hv) 2 le_top] with hc
  rw [pd_comm _ _ hc, add_sub_add_right_eq_sub]

def shear (r : ℝ) : Duo →L[ℝ] Duo :=
  .id ℝ Duo + r • slip

public theorem avg_shear (h : Slow K f) :
    K.Negl (avg K (fun p =>
      f ((p.1.1, p.1.2 + p.2.2), (p.2.1 - p.1.1, p.2.2))) - avg K f) := by
  have one (p : Duo) :
      shear 1 p = ((p.1.1, p.1.2 + p.2.2), (p.2.1 - p.1.1, p.2.2)) := by
    rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp [shear, slip_apply, sub_eq_add_neg]
  simp only [← one]
  apply invariant (avg K) (fun r g p => g (shear r p))
  · intros; simp [shear]
  · intro _ r t g; funext p
    have e : slip (slip p) = 0 := by simp [slip_apply]
    simp [shear, e, add_smul, add_assoc]
  · intro r hr
    refine h.linear _ fun p hp => ?_
    exact hp.add ((hr.smul (hp.fixL slip)).mono (zero_add _).le)
  · intro g hg
    refine ⟨_, ?_, slip_zero hg⟩
    refine E_deriv fun w hw => E_deriv fun v hv => ?_
    exact (hg.diff (hw.prodMk hv)).mono fun hd => hd.along_line _

end

/-! ### Phase translation -/

@[expose] public def tone (η s : X 3) : ℂ :=
  Complex.exp ((s ⬝ᵥ η : ℝ) * Complex.I)

theorem slow_tone {d : ℝ} {η : ℋ (X 3)} (hη : K.Bd d η) (hd : d < 0) :
    Slow K (tone η) := by
  refine ⟨d, 0, hd, fun s _ => ?_⟩
  simp only [Real.rpow_zero]
  refine (Gauge.Drift.of_linear ((dotCLM _).flip η) ?_).phase
  intro i
  change K.g.Dom ((Pi.single i 1 : X 3) ⬝ᵥ η) _
  simp only [single_dotProduct, one_mul]
  exact (hη.coord i).dom

theorem tone_deriv (η s : X 3) :
    HasDerivAt (fun r : ℝ => tone (r • η) s)
      ((s ⬝ᵥ η : ℝ) * Complex.I) 0 := by
  simp only [tone, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
  simpa using
    (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (s ⬝ᵥ η : ℝ)).mul_const Complex.I).cexp

/-- Modulate in `s` and translate in `t`; along rays this is a flow. -/
@[expose] public def shift (η : X 3) (f : Pair → A) (w : Pair) : A :=
  tone η w.1 • f (w + (0, -η))

theorem shift_add (η η' : X 3) (f : Pair → A) :
    shift (η + η') f = shift η (shift η' f) := by
  funext w
  simp [shift, tone, dotProduct_add, add_mul, Complex.exp_add, mul_smul, add_assoc,
    add_comm (-η') (-η)]

/-- The infinitesimal generator is a combination of Stein expressions! -/
theorem shift_deriv (η : X 3) (f : Pair → A) (w : Pair)
    (h : DifferentiableAt ℝ f w) :
    HasDerivAt (fun r : ℝ => shift (r • η) f w)
      (∑ i, (Complex.I * (η i : ℂ)) •
        ((w.1 i : ℂ) • f w + Complex.I • pd (.inr i) f w)) 0 := by
  have hd : HasDerivAt (fun r : ℝ => f (w + (0, -(r • η))))
      (∑ i, (-(η i) : ℂ) • pd (.inr i) f w) 0 := by
    simpa [fderiv_eq_sum, Fintype.sum_sum_type] using h.along_line (0, -η)
  refine ((tone_deriv η w.1).smul hd).congr_deriv ?_
  rw [zero_smul, neg_zero, show tone 0 w.1 = 1 by simp [tone], one_smul, Prod.mk_zero_zero, add_zero,
    dotProduct, Complex.ofReal_sum, sum_mul, sum_smul, add_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, smul_add, smul_smul, smul_smul]
  congr 2
  · ring
  · linear_combination -(η i : ℂ) * Complex.I_mul_I

public theorem expect_shift {f : ℋ (Pair → A)} (hf : Slow K f)
    {η : ℋ (X 3)} {d : ℝ} (hη : K.Bd d η) (hd : d < 0) :
    K.Negl (expect K (shift η f) - expect K f) := by
  refine (invariant (expect K) (fun r => shift (r • η)) ?_ ?_ ?_ ?_).congr
    (Ev.all (by intro; rw [one_smul]))
  · intro _ g; funext; simp [shift, tone, Prod.mk_zero_zero]
  · intros; rw [add_smul, shift_add]
  · intro r hr
    have h := (hr.smul hη).mono (zero_add _).le
    exact ((slow_tone h hd).fixed (.fst ℝ (X 3) (X 3))).join
      (hf.slide (.prodMk .zero (h.neg.mono hd.le)))
  · intro g hg
    refine ⟨expect K (fun w => ∑ i, (Complex.I * (η i : ℂ)) •
          ((w.1 i : ℂ) • g w + Complex.I • pd (.inr i) g w)),
      E_deriv (fun w hw => (hg.diff hw).mono (shift_deriv η g w)), ?_⟩
    simp only [E_sum, E_smul]
    refine Scale.Negl.fsum fun i => ?_
    exact ((K.const_bd Complex.I).mul (hη.coord i).ofReal).modt.smul_negl (stein hg (.inl i))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden
