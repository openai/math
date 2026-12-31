module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Matrix

/-!
# Stocks of catalysts

Real-variable constructions for finite test levels. Includes mirror
moments at launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Stock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Filter Topology
open scoped Matrix

variable {m n : ℕ}

def rack (m : ℕ) : Finset ℤ := Finset.Icc 0 (m-1)

theorem rack_sum (f : ℤ → ℝ) : ∑ i ∈ rack m, f i = ∑ j : Fin m, f j.val := by
  symm
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ => Finset.mem_Icc.mpr (by constructor <;> omega)
  · intros
    ext
    omega
  · intro i hi
    obtain ⟨l, u⟩ := Finset.mem_Icc.mp hi
    exact ⟨⟨i.toNat, by omega⟩, Finset.mem_univ _, Int.toNat_of_nonneg l⟩

/-! ### Interpolating weights -/

def span (n : ℕ) : ℕ := 2*n+1

def factor (n m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1 + x / (4 * (m+1) * span n))

theorem factor_mem {i} (hi : i ∈ rack (span n)) (m) :
    factor n m i ∈ Set.Icc 1 2 ∧ (factor n m i)^2 = 1 + i / (4*(m+1)*span n) := by
  have hp : 0 < span n := Nat.succ_pos _
  obtain ⟨l, u⟩ := Finset.mem_Icc.mp hi
  have lo : 0 ≤ (i : ℝ) := by exact_mod_cast l
  have hi' : (i : ℝ) ≤ span n := by exact_mod_cast (show i ≤ span n by omega)
  have b : (i : ℝ) / (4*(m+1)*span n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact hi'.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have a : 0 ≤ (i : ℝ) / (4*(m+1)*span n) := by positivity
  exact ⟨⟨(Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith),
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩⟩, Real.sq_sqrt (by positivity)⟩

def FitsInterp (n m : ℕ) (w : ℝ → ℝ) : Prop :=
  ∀ p : ℤ, p.natAbs ≤ n → ∑ i ∈ rack (span n), w i * factor n m i ^ p =
    (if p = -2 then 1 else 0)

theorem interp (n m) : ∃ w, FitsInterp n m w := by
  let q (i : Fin (span n)) : ℝ := ((i.val : ℤ) : ℝ)
  have qr (i : Fin (span n)) : (i.val : ℤ) ∈ rack (span n) :=
    Finset.mem_Icc.mpr (by constructor <;> omega)
  have qi : Function.Injective q :=
    fun i j e => Fin.ext (by exact_mod_cast (show (((i.val:ℤ)):ℝ) = ((j.val:ℤ):ℝ) from e))
  let f i := factor n m (q i)
  have nz (i) : f i ≠ 0 := (zero_lt_one.trans_le (factor_mem (qr i) m).1.1).ne'
  let V := (Matrix.vandermonde f).transpose
  have det : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    have e := congrArg (· ^ 2) h
    change (factor n m ((i.val:ℤ):ℝ))^2 = (factor n m ((j.val:ℤ):ℝ))^2 at e
    rw [(factor_mem (qr i) m).2, (factor_mem (qr j) m).2] at e
    have hp : 0 < span n := Nat.succ_pos _
    exact qi (div_left_inj' (by positivity) |>.mp (add_left_cancel e))
  let b (j : Fin (span n)) : ℝ := if (j.val:ℤ)-n = -2 then 1 else 0
  let z := V⁻¹ *ᵥ b
  let w := Function.extend q (fun i => z i * (f i) ^ n) 0
  refine ⟨w, fun p hp => ?_⟩
  let j : Fin (span n) := ⟨((n : ℤ)+p).toNat, by unfold span; omega⟩
  have e : (j.val : ℤ) = n+p := Int.toNat_of_nonneg (by omega)
  rw [rack_sum]
  calc _ = (V *ᵥ z) j := by
           refine Finset.sum_congr rfl (fun i _ => ?_)
           change w (q i) * (f i) ^ p = (f i) ^ j.val * z i
           unfold w
           rw [qi.extend_apply, ← zpow_natCast _ j.val, e, zpow_add₀ (nz i), zpow_natCast]
           ring
       _ = b j := by
           unfold z
           rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V det,
             Matrix.one_mulVec]
       _ = _ := by simp [b, e]

/-! ### Stock -/

def band (F : ℝ) : ℤ := ⌈F ^ (1/1000 : ℝ)⌉

/-- Dilation and row parameters n m. -/
def raw (n m : ℕ) (F δ : ℝ) (a : ℝ → Fin 3 → ℝ) : Catalyst ℝ where
  offset := δ
  count := span n
  mirrors := m
  cap := ⌈F ^ (3*σG)⌉
  band := band F
  factor := factor n m
  weight := (interp n m).choose
  amp := a

variable {F δ s : ℝ} {a : ℝ → Fin 3 → ℝ}

theorem dils : (raw n m F δ a).dilationsR = rack (span n) := by
  simp [dilationsR, raw, rack]

theorem rows : (raw n m F δ a).rowsR = rack m := by
  simp [rowsR, raw, rack]

/-- Spectral lines, fixed slope/intercept. -/
structure Line (n m : ℕ) where
  i : {i // i ∈ rack m}
  j : {j // j ∈ rack (span n)}
  c : {c : ℤ // c ∈ Finset.Icc (-(n:ℤ)) n}
  d : {d : ℤ // d ∈ Finset.Icc (-(n:ℤ)) n}

instance : Finite (Line n m) :=
  Finite.of_injective (fun L => (L.i, L.j, L.c, L.d))
    (by rintro ⟨⟩ ⟨⟩; simp; rintro rfl rfl rfl rfl; rfl)

namespace Line
variable (l : Line n m)

def mode := (l.c.val : ℝ) + l.d.val * Real.sqrt 2
def a₀ := l.mode / factor n m l.j.val ^ 2

def z (p : Bool) : ℤ := 2*l.i.val + (if p then 1 else 0)
def ratio (p : Bool) : ℝ := l.z p * factor n m l.j.val ^ 2

def eval (p : Bool) (δ : ℝ) : ℝ := l.a₀ + δ * (l.a₀ * l.ratio p)

theorem range (p) : l.ratio p ∈ Set.Icc (l.z p : ℝ) (l.z p + 1/2) := by
  obtain ⟨hi, ki⟩ := Finset.mem_Icc.mp l.i.property
  obtain ⟨hj, kj⟩ := Finset.mem_Icc.mp l.j.property
  have zl : (0:ℝ) ≤ l.z p := by exact_mod_cast (show 0 ≤ l.z p by cases p <;> simp [z] <;> omega)
  have zu : (l.z p : ℝ) ≤ 2*(m+1) := by
    exact_mod_cast (show l.z p ≤ 2*((m:ℤ)+1) by cases p <;> simp [z] <;> omega)
  have jl : 0 ≤ (l.j.val:ℝ) := by exact_mod_cast hj
  have ju : (l.j.val:ℝ) ≤ span n := by exact_mod_cast (show l.j.val ≤ span n by omega)
  have t : 0 < span n := Nat.succ_pos _
  rw [ratio, (factor_mem l.j.property m).2, mul_add, mul_one, ← mul_div_assoc]
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl
    ((div_le_iff₀ (by positivity)).mpr (by linarith [mul_le_mul zu ju jl (by positivity)]))⟩

theorem ratio_ne (k : Line n m) : l.ratio false ≠ k.ratio true := by
  rcases lt_or_gt_of_ne (show l.z false ≠ k.z true by simp [z]; omega) with h|h
  · have : (l.z false : ℝ)+1 ≤ k.z true := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [(l.range false).2, (k.range true).1]
  · have : (k.z true : ℝ)+1 ≤ l.z false := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [(k.range true).2, (l.range false).1]

theorem formula (p : Bool) :
    l.eval p δ = l.mode * (raw n m F δ a).rate (mirrorID p (l.i.val:ℝ)) l.j.val := by
  have e : (l.z p : ℝ) = mirrorID p (l.i.val:ℝ) := by cases p <;> simp [z, mirrorID]
  have nz := (zero_lt_one.trans_le (factor_mem l.j.property m).1.1).ne'
  simp only [eval, a₀, ratio, rate, raw, e]
  field_simp

theorem spectral {p x} (h : x ∈ (raw n m F δ a).spectrumR n p) :
    ∃ k : Line n m, x = k.eval p δ := by
  obtain ⟨i, hi, j, hj, c, d, hc, hd, rfl⟩ := h
  rw [rows] at hi
  rw [dils] at hj
  exact ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨c, Finset.mem_Icc.mpr (by omega)⟩, ⟨d, Finset.mem_Icc.mpr (by omega)⟩⟩,
    by rw [formula (F := F) (a := a)]; rfl⟩

end Line

def Sep (s x y : ℝ) := 2*s*(|x|+|y|) ≤ |x+y|

theorem Sep.symm {s x y} (h : Sep s x y) : Sep s y x := by
  rwa [Sep, add_comm y x, add_comm |y|]

def Clear (n m : ℕ) (δ s : ℝ) :=
  ∀ l k : Line n m, Sep s (l.eval false δ) (k.eval true δ)

theorem clear_small (n m : ℕ) : ∀ᶠ δ in 𝓝 0, Clear n m δ (δ^2) := by
  simp only [Clear, eventually_all]
  intro l k
  let x := l.eval false
  let y := k.eval true
  have xc : Continuous x := by unfold x Line.eval; fun_prop
  have yc : Continuous y := by unfold y Line.eval; fun_prop
  by_cases t : l.a₀ + k.a₀ = 0
  swap
  · have h : ∀ᶠ δ in 𝓝 0, 2*δ^2*(|x δ|+|y δ|) < |x δ+y δ| := by
      refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      simpa [x, y, Line.eval] using abs_pos.mpr t
    exact h.mono fun _ e => e.le
  by_cases lz : l.a₀ = 0
  · have kz : k.a₀ = 0 := by linarith
    exact .of_forall fun _ => by simp [Sep, Line.eval, lz, kz]
  let b := l.a₀ * (l.ratio false - k.ratio true)
  have nz : b ≠ 0 := mul_ne_zero lz (sub_ne_zero.mpr (l.ratio_ne k))
  have h : ∀ᶠ δ in 𝓝 0, 2*|δ| *(|x δ|+|y δ|) < |b| := by
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    simpa using abs_pos.mpr nz
  filter_upwards [h] with δ hd
  have xy : x δ + y δ = δ * b := by
    unfold x y Line.eval b
    rw [show k.a₀ = -l.a₀ by linarith]
    ring
  change 2*δ^2*(|x δ|+|y δ|) ≤ |x δ+y δ|
  rw [xy, abs_mul, ← sq_abs]
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left hd.le (abs_nonneg δ))

theorem clear_big (n : ℕ) : ∀ᶠ δ in atTop, Clear n 1 δ (1/100) := by
  simp only [Clear, eventually_all]
  intro l k
  have lz : l.ratio false = 0 := by
    have := Finset.mem_Icc.mp l.i.property
    simp [Line.ratio, Line.z, show l.i.val = 0 by omega]
  have kne := (l.ratio_ne k).symm
  rw [lz] at kne
  simp only [Line.eval, lz, mul_zero, add_zero]
  by_cases kz : k.a₀ = 0
  · refine .of_forall fun δ => ?_
    simp only [Sep, kz, zero_mul, mul_zero, add_zero, abs_zero]
    linarith [abs_nonneg l.a₀]
  let b := k.a₀ * k.ratio true
  have bp : 0 < |b| := abs_pos.mpr (mul_ne_zero kz kne)
  filter_upwards [eventually_ge_atTop ((2*|l.a₀|+|k.a₀|)/|b|)] with δ hd
  have e : 2*|l.a₀| + |k.a₀| ≤ |δ*b| := by
    rw [abs_mul]
    exact (div_le_iff₀ bp).mp (hd.trans (le_abs_self _))
  have tri (u v : ℝ) : |v| ≤ |u+v|+|u| :=
    (show |v| = |(u+v)-u| by congr 1; ring).trans_le (abs_sub _ _)
  change 2*(1/100)*(|l.a₀|+|k.a₀+δ*b|) ≤ |l.a₀+(k.a₀+δ*b)|
  linarith [tri k.a₀ (δ*b), tri l.a₀ (k.a₀+δ*b), abs_nonneg l.a₀]

def Soft (a : ℝ → Fin 3 → ℝ) : Prop :=
  (∀ i, a 0 i = 1) ∧ ∀ z i, |a z i| ≤ 2

theorem bound (n m : ℕ) (A : ℝ) :
    ∀ᶠ b in atTop, ∀ F δ, δ ≤ A → ∀ a, Soft a → (raw n m F δ a).BoundR b := by
  have w : ∀ᶠ b in atTop, ∀ j : ↥(rack (span n)), |(interp n m).choose j.val| ≤ b :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (span n : ℝ), eventually_ge_atTop (m : ℝ), w]
    with b hA h2 hn hm hw F δ hd a ha
  exact ⟨hd.trans hA, hn, hm, fun j hj => hw ⟨j, dils ▸ hj⟩,
    fun z _ i => (ha.2 z i).trans h2⟩

theorem ceiling (hF : 1 ≤ F) {p : ℝ} (hp : 0 ≤ p) :
    (⌈F ^ p⌉ : ℝ) ∈ Set.Icc (F ^ p) (2*F ^ p) :=
  ⟨Int.le_ceil _, by linarith [Real.one_le_rpow hF hp, Int.ceil_lt_add_one (F ^ p)]⟩

/-- Uniform threshold for stocks using this row count and bounded offsets. -/
theorem supply (n m : ℕ) (hm : 1 ≤ m) (A : ℝ) :
    ∀ᶠ F in atTop, ∀ δ ∈ Set.Icc 0 A, ∀ a, Soft a →
      ∀ s S, s ≤ S → Clear n m δ S →
        (raw n m F δ a).GoodR F ∧ (raw n m F δ a).FineR n F s := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop tau_pos).eventually (bound n m A),
    (tendsto_rpow_atTop (show 0 < 1/(n+1:ℝ) by positivity)).eventually (bound n m A)]
    with F hf bg bf δ hd a ha s S hs hc
  constructor
  · refine ⟨hd.1, ?_, ?_, ?_, ?_, ⟨_, rfl⟩, ceiling hf (by positivity),
      ⟨_, rfl⟩, ceiling hf (by positivity), ?_, ha.1, bg F δ hd.2 a ha⟩
    · change 1 ≤ (span n : ℝ)
      exact_mod_cast Nat.succ_pos _
    · exact ⟨span n, Int.cast_natCast _⟩
    · change 1 ≤ (m : ℝ)
      exact_mod_cast hm
    · exact ⟨m, Int.cast_natCast _⟩
    · rw [dils]
      exact fun _ hi => (factor_mem hi m).1
  · refine ⟨bf F δ hd.2 a ha, ?_, ?_⟩
    · rw [dils]
      exact (interp n m).choose_spec
    intro p x hx y hy
    obtain ⟨l, rfl⟩ := Line.spectral hx
    obtain ⟨k, rfl⟩ := Line.spectral hy
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)).trans ?_
    cases p
    · exact hc l k
    · exact (hc k l).symm

theorem stock (n : ℕ) :
    ∀ᶠ F in atTop, ∀ s : ℝ, s ≤ 1/100 →
    ∃ c : Catalyst ℝ, c.GoodR F ∧ c.FineR n F s := by
  obtain ⟨δ, hd, h⟩ := ((eventually_ge_atTop (0:ℝ)).and (clear_big n)).exists
  filter_upwards [supply n 1 le_rfl δ] with F tab s hs
  exact ⟨_, tab δ ⟨hd, le_rfl⟩ (fun _ _ => 1)
    ⟨fun _ => rfl, fun _ _ => by norm_num⟩ s _ hs h⟩

theorem fine_anti {c : Catalyst ℝ} (hF : 1 ≤ F) (le : m ≤ n) (h : c.FineR n F s) :
    c.FineR m F s := by
  have b : F ^ (1/(n+1:ℝ)) ≤ F ^ (1/(m+1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hF (by gcongr)
  have sub (p) : c.spectrumR m p ⊆ c.spectrumR n p := by
    rintro _ ⟨i, hi, j, hj, x, y, hx, hy, rfl⟩
    exact ⟨i, hi, j, hj, x, y, hx.trans le, hy.trans le, rfl⟩
  obtain ⟨o, a, d, w, t⟩ := h.bound
  exact ⟨⟨o.trans b, a.trans b, d.trans b, fun _ hj => (w _ hj).trans b,
    fun _ hz i => (t _ hz i).trans b⟩, fun p hp => h.interp p (hp.trans le),
    fun p x hx y hy => h.gap p x (sub _ hx) y (sub _ hy)⟩

/-! ### Mirror matching

Suppose we have fixed a finite grid and want moments through degree n.
After normalization and padding the mirror axis, we can concentrate
amplitudes on n+1 rows so widely spaced that the two colors see almost
the same Vandermonde matrix. (There are sideband offsets too, but
these are uniformly small and their squared weights don't depend
on color.) So we can fix unit mass on each selected row in the first
color and choose masses in the second color still close to 1.

This is a variant of positive Vandermonde matching in the manuscript.
-/

namespace Mirror

theorem stability (m : ℕ) :
    ∃ ε > (0:ℝ), ∀ A : Bool → Fin m → Fin m → ℝ,
      (∀ p h i, |A p h i - (i.val:ℝ)^h.val| < ε) →
      ∃ w : Fin m → ℝ, (∀ i, w i ∈ Set.Icc 0 2) ∧
        ∀ h, ∑ i, A true h i * w i = ∑ i, A false h i := by
  let X := Bool → Fin m → Fin m → ℝ
  let M (p : Bool) (x : X) : Matrix (Fin m) (Fin m) ℝ := Matrix.of (x p)
  let V := (Matrix.vandermonde (fun i : Fin m => (i.val:ℝ))).transpose
  have det : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact fun i j e => Fin.ext (Nat.cast_injective e)
  let v : X := fun _ h i => V h i
  have mc (p) : Continuous (M p) := continuous_apply p
  have ic : ContinuousAt (fun x => (M true x)⁻¹) v := by
    refine (continuousAt_matrix_inv V ?_).comp (mc true).continuousAt
    rw [show (Ring.inverse : ℝ → ℝ) = _ from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ det
  let w x := (M true x)⁻¹ *ᵥ M false x *ᵥ 1
  have pair : Continuous (fun z : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have wc : ContinuousAt w v :=
    pair.continuousAt.comp (ic.prodMk ((mc false).matrix_mulVec continuous_const).continuousAt)
  have wv : w v = 1 := by
    change V⁻¹ *ᵥ V *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),
      Matrix.one_mulVec]
  rw [ContinuousAt, wv] at wc
  have both := ((mc true).matrix_det.continuousAt.eventually_ne det).and
    (wc.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨ε, he, g⟩ := Metric.eventually_nhds_iff.mp both
  refine ⟨ε, he, fun A hA => ?_⟩
  have d : dist A v < ε := by
    simp only [dist_pi_lt_iff he, Real.dist_eq]
    exact hA
  obtain ⟨nz, b⟩ := g d
  refine ⟨w A, fun i => ?_, fun h => ?_⟩
  · have t := (dist_pi_lt_iff zero_lt_one).mp b i
    rw [Real.dist_eq, abs_lt, Pi.one_apply] at t
    constructor <;> linarith
  · change (M true A *ᵥ w A) h = _
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),
      Matrix.one_mulVec]
    change ∑ i, A false h i * 1 = _
    simp

variable {S : Finset ℤ} {P : ℤ → ℝ}

theorem mean (hp : ∀ j, 0 ≤ P j) (t : 0 < ∑ j ∈ S, P j)
    {f : ℤ → ℝ} {x r : ℝ} (h : ∀ j ∈ S, |f j - x| ≤ r) :
    |(∑ j ∈ S, P j * f j) / (∑ j ∈ S, P j) - x| ≤ r := by
  rw [div_sub' t.ne', abs_div, abs_of_pos t, div_le_iff₀ t]
  rw [mul_comm r, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_left (h j hj) (hp _))

def col (S : Finset ℤ) (P Y : ℤ → ℝ) (h : ℕ) : ℝ :=
  ∑ j ∈ S, P j * (Y j)^h

theorem stencil (m : ℕ) :
    ∃ η > (0:ℝ), ∀ (S : Finset ℤ) (P : ℤ → ℝ) (Y : Bool → Fin m → ℤ → ℝ),
    (∀ j, 0 ≤ P j) → (∀ p i, ∀ j ∈ S, |Y p i j - i.val| < η) →
    ∃ w : Bool → Fin m → ℝ, (∀ p i, w p i ∈ Set.Icc 0 2) ∧ (∀ i, w false i = 1) ∧
      ∀ h < m, ∑ i, col S P (Y true i) h * w true i =
               ∑ i, col S P (Y false i) h * w false i := by
  obtain ⟨ε, he, f⟩ := stability m
  have hb : ∀ᶠ x : ℝ in 𝓝 0, ∀ i h : Fin m,
      |(x+i.val)^h.val - (i.val:ℝ)^h.val| ≤ ε/2 := by
    simp only [eventually_all]
    intro i h
    exact (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      (by simpa using half_pos he)).mono fun _ e => e.le
  obtain ⟨η, hη, g⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨η, hη, fun S P Y hp hy => ?_⟩
  let T := ∑ j ∈ S, P j
  rcases (show 0 ≤ T from Finset.sum_nonneg fun _ _ => hp _).lt_or_eq with t|t
  · let A p (h : Fin m) i := col S P (Y p i) h.val / T
    have d p h i : |A p h i - (i.val:ℝ)^h.val| < ε := by
      refine lt_of_le_of_lt (mean hp t ?_) (half_lt_self he)
      intro j hj
      have r : dist (Y p i j - i.val) 0 < η := by simpa [Real.dist_eq] using hy p i j hj
      simpa using g r i h
    obtain ⟨w, hw, k⟩ := f A d
    refine ⟨fun p i => bif p then w i else 1, ?_, fun _ => rfl, ?_⟩
    · rintro (_|_) i
      · constructor <;> norm_num
      · exact hw _
    intro h hh
    have u := k ⟨h, hh⟩
    simp only [A, div_mul_eq_mul_div] at u
    apply (div_left_inj' t.ne').mp
    simpa [div_eq_mul_inv, Finset.sum_mul] using u
  · have pz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hp _)).mp t.symm
    have z (y) (h) : col S P y h = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [pz j hj, zero_mul]
    exact ⟨fun _ _ => 1, fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ => rfl,
      fun h _ => by simp [z]⟩

theorem inj {p q : Bool} {i j : ℤ} (h : mirrorID p (i:ℝ) = mirrorID q (j:ℝ)) :
    p = q ∧ i = j := by
  cases p <;> cases q <;> simp [mirrorID] at * <;> norm_cast at h <;> omega

theorem pack (b : Fin (n+1) → ℤ) (bi : Function.Injective b)
    (bz : b 0 = 0) (br : ∀ i, b i ∈ rack m)
    (w : Bool → Fin (n+1) → ℝ) (hw : ∀ p i, w p i ∈ Set.Icc 0 2) (hz : w false 0 = 1) :
    ∃ a : ℝ → ℝ, a 0 = 1 ∧ (∀ z, |a z| ≤ 2) ∧
      ∀ p (f : ℤ → ℝ), ∑ j ∈ rack m, f j * a (mirrorID p (j:ℝ))^2 =
                       ∑ i, f (b i) * w p i := by
  let e (x : Bool × Fin (n+1)) := mirrorID x.1 (b x.2:ℝ)
  have ei : Function.Injective e := fun _ _ h => Prod.ext (inj h).1 (bi (inj h).2)
  let a := Function.extend e (fun x => Real.sqrt (w x.1 x.2)) 0
  have ac (p i) : a (e (p, i)) = Real.sqrt (w p i) := ei.extend_apply _ _ (p, i)
  have ax (z) (h : ¬∃ x, e x = z) : a z = 0 := Function.extend_apply' _ _ _ h
  refine ⟨a, by simpa [e, bz, mirrorID, hz] using ac false 0, ?_, ?_⟩
  · intro z
    by_cases h : ∃ x, e x = z
    · obtain ⟨⟨p, i⟩, rfl⟩ := h
      rw [ac, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, (hw p i).2.trans (by norm_num)⟩
    · rw [ax z h]
      norm_num
  intro p f
  have sub : Finset.univ.image b ⊆ rack m := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact br i
  rw [← Finset.sum_subset sub, Finset.sum_image bi.injOn]
  · exact Finset.sum_congr rfl fun i _ => by
      change _ * a (e (p, i))^2 = _
      rw [ac, Real.sq_sqrt (hw p i).1]
  · intro j _ hj
    rw [ax]
    · ring
    · rintro ⟨⟨q, i⟩, h⟩
      exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (inj h).2⟩)

def node (C : ℝ) (noise : Bool → ℤ → ℝ) (p : Bool) (i j : ℤ) :=
  C * mirrorID p (i:ℝ) + noise p j

def moment (S : Finset ℤ) (P : ℤ → ℝ) (T : Finset ℤ)
    (a : ℝ → ℝ) (x : Bool → ℤ → ℤ → ℝ) (p : Bool) (h : ℕ) :=
  ∑ i ∈ T, col S P (x p i) h * a (mirrorID p (i:ℝ))^2

theorem pad (n : ℕ) :
    ∃ m ≥ 1, ∀ (S : Finset ℤ) (P : ℤ → ℝ) (C : ℝ) (noise : Bool → ℤ → ℝ),
    (∀ j, 0 ≤ P j) → C ≠ 0 → (∀ p, ∀ j ∈ S, |noise p j| ≤ |C|) →
    ∃ a : ℝ → ℝ, a 0 = 1 ∧ (∀ z, |a z| ≤ 2) ∧ ∀ h ≤ n,
      moment S P (rack m) a (node C noise) true h =
        moment S P (rack m) a (node C noise) false h := by
  obtain ⟨η, hη, g⟩ := stencil (n+1)
  obtain ⟨B, hB⟩ := exists_nat_gt (1/η)
  have brp := lt_trans (one_div_pos.mpr hη) hB
  have bp : 0 < B := by exact_mod_cast brp
  let b (i : Fin (n+1)) : ℤ := (B*i.val:ℕ)
  have bi : Function.Injective b := fun _ _ h =>
    Fin.ext (Nat.eq_of_mul_eq_mul_left bp (Int.ofNat_inj.mp h))
  have br (i) : b i ∈ rack (B*n+1) := by
    have := Nat.mul_le_mul_left B (show i.val ≤ n by omega)
    exact Finset.mem_Icc.mpr (by unfold b; omega)
  refine ⟨B*n+1, by omega, fun S P C noise hp hn hd => ?_⟩
  let D := 2*B*C
  have dn : D ≠ 0 := mul_ne_zero (by positivity) hn
  let Y p i j := node C noise p (b i) j / D
  have y p i : ∀ j ∈ S, |Y p i j - i.val| < η := by
    intro j hj
    rw [show Y p i j - i.val = ((if p then C else 0) + noise p j) / D by
          unfold Y
          rw [div_sub' dn]
          congr 1
          cases p <;> simp [node, mirrorID, b, D] <;> ring]
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr dn)]
    dsimp only [D]
    rw [abs_mul, abs_of_pos (show 0 < (2*B:ℝ) by positivity)]
    have u : |if p then C else 0| ≤ |C| := by cases p <;> simp
    have t := mul_lt_mul_of_pos_right ((div_lt_iff₀ hη).mp hB) (abs_pos.mpr hn)
    exact (abs_add_le _ _).trans_lt (by linarith [hd p j hj])
  obtain ⟨w, hw, hz, r⟩ := g S P Y hp y
  obtain ⟨a, az, ha, eq⟩ := pack b bi (by simp [b]) br w hw (hz _)
  refine ⟨a, az, ha, fun h hh => ?_⟩
  have e p : moment S P (rack (B*n+1)) a (node C noise) p h =
      (∑ i, col S P (Y p i) h * w p i) * D^h := by
    rw [moment, eq p (fun i => col S P (node C noise p i) h), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm (col _ _ (Y p i) h)]
    congr 1
    rw [col, col, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      unfold Y
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ dn]
  rw [e, e, r h (by omega)]

end Mirror

/-! ### Launch stocks -/

def lambdaR (i : Fin 3) : ℝ :=
  if i = 0 then 1 else if i = 1 then Real.sqrt 2 else -(1+Real.sqrt 2)

theorem lambda_ge (i) : 1 ≤ |lambdaR i| := by
  have h : 1 ≤ Real.sqrt 2 := by simp
  unfold lambdaR
  split
  · simp
  · split
    · exact h.trans (le_abs_self _)
    rw [abs_neg]
    exact le_trans (by linarith) (le_abs_self _)

/-- Net rate converting a harmonic index to a frequency normalized to F. -/
def net (p : Bool) : ℝ := 1 + (if p then (-102/1000) else (-1/10))

def noise (F : ℝ) (p : Bool) (j : ℤ) : ℝ := F ^ (-net p) * j

def side (c : Catalyst ℝ) : Finset ℤ := Finset.Icc (-⌊c.band⌋) ⌊c.band⌋

/-- Squared mass moment for a leaf, by color. -/
def mass (F : ℝ) (P : ℤ → ℝ) (c : Catalyst ℝ) (i : Fin 3) (p : Bool) (h : ℕ) :=
  Mirror.moment (side c) P c.rowsR (fun z => c.amp z i)
    (Mirror.node (lambdaR i * c.offset) (noise F)) p h

def Stocked (F s δ : ℝ) (P : ℤ → ℝ) (n : ℕ) (c : Catalyst ℝ) : Prop :=
  c.GoodR F ∧ c.FineR n F s ∧ c.offset = δ ∧
  ∀ i, ∀ h ≤ n, mass F P c i true h = mass F P c i false h

theorem quiet (hf : 1 ≤ F) (p : Bool) {j : ℤ}
    (hj : j ∈ Finset.Icc (-band F) (band F)) :
    |noise F p j| ≤ 2 * F ^ (-(1/2:ℝ)) := by
  have hj' : |j| ≤ band F := abs_le.mpr (Finset.mem_Icc.mp hj)
  have hj'' : |(j:ℝ)| ≤ 2 * F ^ (1/1000:ℝ) :=
    le_trans (show |(j:ℝ)| ≤ band F by exact_mod_cast hj') (ceiling hf (by norm_num)).2
  have fp := zero_lt_one.trans_le hf
  rw [noise, abs_mul, abs_of_pos (Real.rpow_pos_of_pos fp _)]
  refine (mul_le_mul_of_nonneg_left hj'' (Real.rpow_pos_of_pos fp _).le).trans ?_
  rw [mul_left_comm, ← Real.rpow_add fp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf
    (by cases p <;> norm_num [net])) (by norm_num)

theorem quiet_radius {B r : ℝ} (hb : 2 ≤ B) (hr : 10 ≤ r) :
    2 * (B ^ r) ^ (-(1/2:ℝ)) ≤ B ^ (-(1/2:ℝ)) := by
  have h1 : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le h1
  rw [← Real.rpow_mul bp.le]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  nth_rw 1 [← Real.rpow_one B]
  rw [← Real.rpow_add bp]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem campaign (n : ℕ) {r : ℝ} (hr : 10 ≤ r) :
    ∀ᶠ B : ℝ in atTop,
      let F := B ^ r
      let δ := B ^ (-(1/2:ℝ))
      ∀ (P : ℤ → ℝ), (∀ j, 0 ≤ P j) → ∀ s ≤ δ^2, ∃ c, Stocked F s δ P n c := by
  obtain ⟨m, hm, g⟩ := Mirror.pad n
  have rp : 0 < r := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop rp).eventually (supply n m hm 1),
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2:ℝ))).eventually (clear_small n m)]
    with B hb form hc
  intro F δ P hp s hs
  have h1 : 1 ≤ B := by linarith
  have dp : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) _
  have d1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  let S := Finset.Icc (-band F) (band F)
  have lb (i) : δ ≤ |lambdaR i * δ| := by
    rw [abs_mul, abs_of_pos dp]
    exact le_mul_of_one_le_left dp.le (lambda_ge _)
  choose a az ha k using fun i => g S P (lambdaR i * δ) (noise F) hp
    (abs_pos.mp (dp.trans_le (lb i)))
    (fun p j hj => (quiet (Real.one_le_rpow h1 rp.le) p hj).trans
      ((quiet_radius hb hr).trans (lb i)))
  let a' z i := a i z
  obtain ⟨good, fine⟩ := form δ ⟨dp.le, d1⟩ a' ⟨az, fun z i => ha i z⟩ s _ hs hc
  refine ⟨raw n m F δ a', good, fine, rfl, fun i h hn => ?_⟩
  have e : side (raw n m F δ a') = S := by simp [S, side, raw]
  rw [mass, mass, e, rows]
  exact k i h hn

/-- Saturated stocks at launch. -/
theorem full [Zoom] (P : Hy (ℤ → ℝ)) (hp : Ev (∀ j, 0 ≤ P j))
    {r : ℝ} (hr : 10 ≤ r)
    {slack : K} {sr : Hy ℝ} (hs : Reads slack sr) (high : High 1 slack) :
    ∃ c : Hy (Catalyst ℝ), ∀ n, Ev (Stocked (freqR r) sr (stepR (1/2)) P n c) := by
  apply sat (Stocked (freqR r) sr (stepR (1/2)) P)
  have le := hs.ev_lt (.mon 1) ((le_abs_self _).trans_lt high.abs_lt_mon)
  intro n
  obtain ⟨b, hb⟩ := eventually_atTop.mp (campaign n hr)
  filter_upwards [Zoom.huge.const_lt b, hp, le, freqR_gt_one (show 0 < r by linarith)]
    with i hi hP h f
  have bound : sr ≤ (stepR (1/2))^2 := by
    rw [sq, ← stepR_add, show (1/2+1/2:ℝ) = 1 by norm_num]
    exact h.le
  obtain ⟨c, g, k, o, m⟩ := hb _ hi.le P hP sr bound
  exact ⟨c, fun j hj => ⟨g, fine_anti f.le hj k, o, fun t l hl => m t l (hl.trans hj)⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Stock
