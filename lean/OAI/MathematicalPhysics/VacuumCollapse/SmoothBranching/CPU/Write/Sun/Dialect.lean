module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Vertical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.DualRat

/-! # Pulse extraction: vertical dictionary and angular stencil (Cs)

In `Dict`: for replay we will have to invert partial Fourier expressions to read off
the word by which an instruction acts on packets. The input is polynomial
in position, ramp time and vertical frequency (allowing negative powers
in the latter). We also allow derivatives of the packet's transform.

* `script d m p`: the resulting Weyl word, itself polynomial in time.
* `integral_kernel`: exact vertical inversion after a frequency factor,
  on packets with all moments. The dictionary has an extra primitive,
  so the word acts with a derivative on the left, as desired in a launch.
* `ok_script`: if the polynomial passes a graded test (see `Tagged`), so do
  all word coefficients at the same grade.

In `Stamp`: an interpolation variant of changing the angular variables in
the replay formula. Incident light will carry time profiles `B` indexed by
angular harmonics. The outgoing expression has polynomials in angular frequency
and tags (time derivatives of `B`). We turn them into values of `B` itself
(small shifts in time and angle) so that pure synthesis applies.

* `press d n a p`: weight at node `a`. Take polynomials through degree `d`;
  the stencil uses a higher degree `n`.
* `approx`: recover the *evaluated* polynomial as approximately the weighted
  sum of waves. A wave carries just the original time profile.
* `ok_press`, `good_press`: propagation through this calculation.

Indeed, on a tagged monomial (angular power m, tag l) we look at mixed
derivative (l,m) of

  cis(k⋅y) B(t + w x)

at the origin in (x,y). This produces the desired value (up to phase).
By smoothness, a high Taylor cut is good even on a large standard stencil;
the polynomial analogue recovers the derivative exactly via node weights.

Both tools are universal; e.g., no special scales or launch rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun

set_option autoImplicit false

@[expose] public section

noncomputable section

open Tagged Ultra

/-! ## Monomial extraction

We use an operator linear on all inputs. -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def factor (d : ℕ) (j a : Multiset ι) : ℂ :=
  (Taylor.dual d j a : ℂ) / Taylor.fact j

def pick (d : ℕ) (j : Multiset ι) (f : (ι → ℝ) → ℂ) : ℂ :=
  ∑ a ∈ Taylor.through ι d, factor d j a * f (Taylor.node a)

variable {d : ℕ} {j : Multiset ι} {f g : (ι → ℝ) → ℂ}

lemma pick_sub : pick d j (f - g) = pick d j f - pick d j g := by
  simp [pick, mul_sub, Finset.sum_sub_distrib]

lemma pick_eq (h : Taylor.IsPoly d f) : pick d j f = Taylor.coeff f j / Taylor.fact j := by
  rw [h.coeff_eq_sum j, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [factor, Complex.real_smul, div_mul_eq_mul_div]

lemma pick_const (c : ℂ) : pick d j (fun _ => c) = if j = 0 then c else 0 := by
  rw [pick_eq (.const c), Taylor.coeff_const]
  split
  · subst j; simp
  · exact zero_div _

lemma expand (h : Taylor.IsPoly d f) (x) :
    f x = ∑ j ∈ Taylor.through ι d, pick d j f * Taylor.powMon j x := by
  refine (h.eq_sum x).trans (Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.real_smul, Taylor.mon, pick_eq h]
  push_cast; rw [div_eq_mul_inv]; ac_rfl

variable {l : ℕ} {T : Test l} {d : Hy ℕ} {j : Hy (Multiset ι)}

lemma ok_factor {a : Hy (Multiset ι)} (hd : Std l d) (hj : Std l j)
    (ha : Ev (a ∈ Taylor.through ι d)) :
    T.ok 0 (factor d j a) := by
  have sa := std_mem (hd.map (Taylor.through ι)) ha
  have h : T.ok 0 (Taylor.dual d j a) := .rational (by ustd [hd, hj, sa])
    (ha.mono fun ha => Taylor.dual_rat (Taylor.mem_through.mp ha) j)
  exact (h.div_rat (hj.map (fun j => (Taylor.fact j : ℚ)))).cong
    (.of_forall (by simp [factor]))

lemma ok_pick {r : Hy ℝ} {f : TV ((ι → ℝ) → ℂ)} (hd : Std l d) (hj : Std l j)
    (h : ∀ a : Hy (Multiset ι), Std l a → T.ok r (f (Taylor.node a))) :
    T.ok r (pick d j f) :=
  Test.ok.sum (by ustd [hd]) (fun a ha => (ok_factor hd hj ha).unit_mul
    (h a (std_mem (hd.map (Taylor.through ι)) ha)))

end

namespace Dict

open Weyl MeasureTheory
open scoped FastInstances FastInstances.Normed Weyl.Fast

/-! ## Dictionary -/

/-- Laurent variables. -/
inductive Var
  | ξ | recip | time | space (i : Fin 3)
deriving DecidableEq, Fintype

def args (s : ℝ) (z : V 3) (ξ : ℝ) : Var → ℝ
  | .ξ => ξ
  | .recip => ξ⁻¹
  | .time => s
  | .space i => z i

def space (j : Multiset Var) : Multi := fun i => j.count (.space i)

abbrev Line := WOp Unit Unit

/-- Derivatives on the vertical transform correspond (up to powers of
`-i`) to position and angular derivative letters. -/
def read : List (Fin 3) → Line
  | [] => 1
  | i :: r => WOp.letter Unit (if i = 0 then Mono.X 0 else Mono.D i) * read r

def freq (j : Multiset Var) (r : List (Fin 3)) : Line :=
  WOp.letter Unit (Mono.long ((j.count .ξ + 1 : ℕ) : ℤ)) *
    (WOp.letter Unit (Mono.long (-(j.count .recip : ℤ))) * read r)

def line (j : Multiset Var) (r : List (Fin 3)) : Line :=
  WOp.letter Unit (Mono.long (-1)) * (WOp.letter Unit (Mono.poly (space j)) * freq j r)

def twist (j : Multiset Var) (r : List (Fin 3)) : ℂ :=
  (-Complex.I) ^ j.count .ξ * Complex.I ^ j.count .recip *
    (-Complex.I) ^ r.count 0

abbrev Input (α : Type) := Multiset (Fin 3) → α → (Var → ℝ) → ℂ

variable {α : Type}

/-- Coefficient transforming one Laurent monomial. -/
def ink (d : ℕ) (p : Input α) (r : Multiset (Fin 3)) (j : Multiset Var) :
    Matrix α Unit ℝ :=
  fun c _ => 2 * (pick d j (p r c) * twist j r.toList).re

/-- The word in time degrees `0,...,d`. Use derivatives through order
`m`, polynomial degree through `d`. -/
def script (d m : ℕ) (p : Input α) (n : ℕ) : WOp α Unit :=
  ∑ r ∈ Taylor.through (Fin 3) m, ∑ j ∈ Taylor.through Var d,
    if j.count .time = n then WOp.C (ink d p r j) * line j r.toList else 0

def say (d : ℕ) (w : ℕ → WOp α Unit) (s : ℝ) : WOp α Unit :=
  ∑ n ∈ Finset.range (d+1), s ^ n • w n

lemma say_script (d m : ℕ) (p : Input α) (s : ℝ) :
    say d (script d m p) s =
      ∑ r ∈ Taylor.through (Fin 3) m, ∑ j ∈ Taylor.through Var d,
        s ^ j.count .time • (WOp.C (ink d p r j) * line j r.toList) := by
  simp only [say, script, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h : j.count .time ≤ d := (Multiset.count_le_card ..).trans (Taylor.mem_through.mp hj)
  simp [smul_ite, Nat.lt_succ_of_le h]

def Dz (β : Type) [DecidableEq β] : WOp β β :=
  WOp.letter β (Mono.D 0)

def ker (z : V 3) (ξ : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * Micro.cis (z 0 * ξ)

def band (f : Profile Unit) : V 3 → ℂ := fun x => vertHat f x ()

def kernel (m : ℕ) (p : Input α) (s : ℝ) (f : Profile Unit)
    (z : V 3) (c : α) (ξ : ℝ) : ℂ :=
  ker z ξ * (Complex.I * ξ) *
    ∑ r ∈ Taylor.through (Fin 3) m,
      p r c (args s z ξ) * pds r.toList (band f) (putV z ξ)

@[to_additive]
lemma prod_var {M : Type} [CommMonoid M] (a : Var → M) :
    (∏ i, a i) = a .time * (∏ i, a (.space i)) * a .ξ * a .recip := by
  have h : Finset.univ = insert Var.recip
      (insert Var.ξ (insert Var.time (Finset.univ.image Var.space))) := by
    ext i
    cases i <;> simp
  rw [h, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_image (by intro i _ j _ h; cases h; rfl)]
  ac_rfl

lemma powMon_args (j : Multiset Var) (s z ξ) :
    Taylor.powMon j (args s z ξ) =
      s ^ j.count .time * Multi.eval (space j) z * ξ ^ j.count .ξ * ξ⁻¹ ^ j.count .recip := by
  rw [Taylor.powMon_eq_prod, prod_var]
  rfl

/-! ## Depth and leading constant -/

lemma depth_read (r : List (Fin 3)) : (read r).depth ≤ r.length := by
  induction r with
  | nil => simp [read]
  | cons i r ih =>
    rw [read, List.length_cons, Nat.add_comm]
    refine (WOp.depth_mul_le ..).trans (add_le_add ((WOp.depth_letter _).trans ?_) ih)
    split <;> simp

lemma depth_line (j : Multiset Var) (r : List (Fin 3)) :
    (line j r).depth ≤ j.card + r.length + 2 := by
  have step {w : Line} {n} (hw : w.depth ≤ n) (a : Mono) :
      (WOp.letter Unit a * w).depth ≤ a.depth + n :=
    (WOp.depth_mul_le ..).trans (add_le_add (WOp.depth_letter _) hw)
  unfold line freq
  refine (step (step (step (step (depth_read _) _) _) _) _).trans ?_
  simp only [Mono.depth_long, Mono.depth_poly]
  have h : j.card = j.count .time + (space j).size + j.count .ξ + j.count .recip :=
    (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).symm.trans (sum_var _)
  omega

lemma depth_script (d m : ℕ) (p : Input α) (n) :
    (script d m p n).depth ≤ d + m + 2 := by
  refine WOp.depth_sum_le (fun r hr => WOp.depth_sum_le (fun j hj => ?_))
  split
  · refine (WOp.depth_mul_le ..).trans ?_
    rw [WOp.depth_C, zero_add]
    refine (depth_line ..).trans ?_
    rw [Multiset.length_toList]
    exact Nat.add_le_add_right
      (add_le_add (Taylor.mem_through.mp hj) (Taylor.mem_through.mp hr)) _
  · simp

lemma depth_say {d D : ℕ} {w : ℕ → WOp α Unit} (h : ∀ n, (w n).depth ≤ D) (s : ℝ) :
    (say d w s).depth ≤ D :=
  WOp.depth_sum_le (fun n _ => (WOp.depth_smul ..).trans (h n))

lemma script_sub (d m : ℕ) (p q : Input α) (n) :
    script d m (p - q) n = script d m p n - script d m q n := by
  have e (r j) : ink d (p - q) r j = ink d p r j - ink d q r j := by
    ext c u
    simp only [ink, Matrix.sub_apply, Pi.sub_apply, pick_sub, sub_mul,
      Complex.sub_re, mul_sub]
  simp only [script, ← Finset.sum_sub_distrib, e, map_sub, WOp.sub_mul]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => ?_))
  split
  · rfl
  · exact (sub_zero _).symm

lemma line_zero : line 0 [] = 1 := by
  have h : Mono.poly (space 0) = 0 := by ext <;> simp [space]
  simp [line, h, freq, read]
  rw [WOp.letter_mul_deriv _ rfl, ← Mono.long_add]
  simp

def head (v : α → ℂ) : Input α :=
  fun r c _ => if r = 0 then v c else 0

def column (v : α → ℂ) : Matrix α Unit ℝ :=
  fun c _ => 2 * (v c).re

lemma script_head [Fintype α] (d m : ℕ) (v : α → ℂ) (n) :
    script d m (head v) n = if n = 0 then WOp.C (column v) else 0 := by
  have h (r j) : ink d (head v) r j =
      if r = 0 then if j = 0 then column v else 0 else 0 := by
    ext c u
    unfold ink head
    rw [pick_const]
    by_cases hr : r = 0
    · by_cases hj : j = 0
      · simp [hr, hj, twist, column]
      · simp [hr, hj]
    · simp [hr]
  unfold script
  rw [Finset.sum_eq_single_of_mem 0 (by simp [Taylor.mem_through])]
  · rw [Finset.sum_eq_single_of_mem 0 (by simp [Taylor.mem_through])]
    · simp [h, line_zero, eq_comm]
    · intro j _ hj; simp [h, hj]
  · intro r _ hr; simp [h, hr]

/-! ## Test on coefficients -/

def RationalLine (w : Line) : Prop :=
  ∀ b, w.coeff b () () ∈ (algebraMap ℚ ℝ).range

lemma RationalLine.letter (a : Mono) : RationalLine (WOp.letter Unit a) := by
  intro b
  simp only [WOp.letter, WOp.coeff_single]
  split
  · exact one_mem _
  · exact zero_mem _

lemma RationalLine.mul {v w : Line} (hv : RationalLine v) (hw : RationalLine w) :
    RationalLine (v * w) := by
  intro b
  rw [WOp.coeff_mul_box le_rfl le_rfl]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fintype.sum_unique, smul_eq_mul]
  refine sum_mem (fun a _ => sum_mem (fun c _ => mul_mem ?_ (mul_mem (hv a) (hw c))))
  obtain ⟨n, e⟩ := a.prod_integer c b
  rw [e]
  exact intCast_mem _ _

lemma rational_line (j : Multiset Var) (r : List (Fin 3)) : RationalLine (line j r) := by
  unfold line freq
  refine .mul (.letter _) (.mul (.letter _) (.mul (.letter _) (.mul (.letter _) ?_)))
  induction r with
  | nil => exact RationalLine.letter 0
  | cons i r ih => exact RationalLine.mul (.letter _) ih

section

variable {l : ℕ} {T : Test l}

lemma ok_line {j : Hy (Multiset Var)} {r : Hy (List (Fin 3))}
    (hj : Std l j) (hr : Std l r) (b : Hy Mono) :
    T.ok 0 ((line j r).coeff b () ()) := by
  by_cases h : Ev ((line j r).coeff b = 0)
  · refine .cong_real .zero_real (.of_ev ?_)
    filter_upwards [h] with i h
    rw [h, Matrix.zero_apply]
  · have hb : Std l b := std_mem (s := (line j r).support) (by ustd [hj, hr])
      ((ev_not.mpr h).mono fun hh => WOp.mem_support.mpr hh)
    refine .rational (by ustd [hj, hr, hb]) (.of_forall ?_)
    intro i
    obtain ⟨q, eq⟩ := rational_line j r b
    exact ⟨q, by simpa using eq⟩

lemma ok_script [Fintype α]
    {d m : Hy ℕ} {p : TV (Input α)} {price : Hy ℝ}
    (hd : Std l d) (hm : Std l m)
    (hp : ∀ r : Hy (Multiset (Fin 3)), Ev (r.card ≤ m) →
      ∀ c : Hy α, ∀ a : Hy (Multiset Var), Std l a → T.ok price (p r c (Taylor.node a)))
    (n : Hy ℕ) (b : Hy Mono) (c : Hy α) :
    T.ok price ((script d m p n).coeff b c ()) := by
  simp only [script, WOp.coeff_sum, Matrix.sum_apply]
  refine Test.ok.sum_real (by ustd [hm]) (fun r hr =>
    Test.ok.sum_real (by ustd [hd]) (fun j hj => ?_))
  have sr := std_mem (hm.map (Taylor.through _)) hr
  have sj := std_mem (hd.map (Taylor.through _)) hj
  suffices ht : T.ok price
      ((WOp.C (ink d p r j) * line j r.toList).coeff b c ()) by
    by_cases h : Ev (j.count .time = n)
    · exact ht.cong ((Test.On.of_ev h).mono fun h => by rw [ite_eq_left h])
    · refine Test.ok.cong_real Test.ok.zero_real
        ((Test.On.of_ev (ev_not.mpr h)).mono fun h => by rw [ite_eq_right h]; rfl)
  simp only [WOp.coeff_C_mul, Matrix.mul_apply, ink, Fintype.sum_unique]
  refine Test.ok.mul_unit_real ?_ (ok_line sj (sr.map _) b)
  have two : T.ok 0 (Complex.ofReal 2) := by
    simpa using Test.ok.natCast_real (T := T) (Std.const 2)
  refine two.unit_mul_real (Test.ok.re (.mul_unit ?_ ?_))
  · exact ok_pick hd sj (hp r (hr.mono fun h => Taylor.mem_through.mp h) c)
  · exact .mul_unit
      (.mul_unit (.pow_unit (.neg .I) (by ustd [sj])) (.pow_unit .I (by ustd [sj])))
      (.pow_unit (.neg .I) (by ustd [sr]))

end

/-! ## Vertical inversion -/

open Complex (I)

variable {f : Profile Unit}

lemma pd_band (i : Fin 3) (c : ℂ) (f : Profile Unit) (x) :
    pd i (fun y => c * band f y) x = c * D1 i (vertHat f) x () := by
  let L : (Unit → ℂ) →L[ℝ] ℂ := c • ContinuousLinearMap.proj ()
  rw [D1_apply]
  exact pd_clm_comp L ((vertHat f).differentiable x)

lemma band_read (hf : ∀ n, Mom n f) (r : List (Fin 3)) :
    pds r (band f) = fun y => (-I) ^ r.count 0 * band ((read r).act f) y := by
  induction r with
  | nil => simp [read]
  | cons i r ih =>
    rw [pds_cons, ih, read, WOp.act_mul (hf _), WOp.act_letter]
    funext y
    rw [pd_band, band]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl, Mono.act_X, vertHat_X1_zero, _root_.smul_apply,
        Pi.smul_apply, smul_eq_mul, List.count_cons_self, pow_succ, mul_assoc,
        ← mul_assoc (-I)]
      simp
    · rw [ite_eq_right hi, Mono.act_D, vertHat_D1 hi, List.count_cons_of_ne hi]

lemma band_freq (hf : ∀ n, Mom n f) (j : Multiset Var) (r : List (Fin 3)) (y) :
    I * ↑(y 0) * (y 0 : ℂ) ^ j.count .ξ * (y 0 : ℂ)⁻¹ ^ j.count .recip *
      pds r (band f) y =
    twist j r * band ((freq j r).act f) y := by
  rw [band_read hf r, freq, WOp.act_mul (hf _), WOp.act_mul (hf _),
    WOp.act_letter, WOp.act_letter, Mono.act_long_nat, Mono.act_long_neg]
  unfold band twist
  rw [vertHat_Dv_apply, Mom.vertHat_primitive_all ((read r).mom_act (hf _))]
  simp only [Pi.smul_apply, smul_eq_mul]
  have pos (x : ℂ) (n : ℕ) : x ^ n = (-I) ^ n * (I * x) ^ n := by
    rw [← mul_pow, ← mul_assoc]; simp
  have neg (x : ℂ) (n : ℕ) : x⁻¹ ^ n = I ^ n * ((I * x) ^ n)⁻¹ := by
    rw [← inv_pow, ← mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero,
      one_mul]
  rw [pos ↑(y 0), neg, pow_succ]
  ac_rfl

lemma invert (g : Profile Unit) (z : V 3) :
    (Integrable fun ξ => ker z ξ * band g (putV z ξ)) ∧
    (∫ ξ, ker z ξ * band g (putV z ξ)) = ↑(g z ()) := by
  simp only [ker, mul_assoc, Micro.cis]
  constructor
  · refine Integrable.const_mul ?_ _
    have h : Continuous (putV z) := continuous_iff_continuousAt.mpr
      (fun t => (putV_hasDerivAt z t).continuousAt)
    have h' : Continuous (fun ξ => band g (putV z ξ)) :=
      (continuous_apply _).comp ((vertHat g).continuous.comp h)
    refine (putV_integrable (vertHat g) z).norm.mono' ?_ (Filter.Eventually.of_forall ?_)
    · exact Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop) h')
    · intro ξ
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_le_pi_norm (vertHat g (putV z ξ)) ()
  · rw [vertInversion, integral_const_mul]
    simp [mul_comm I, band]

variable [Fintype α] [DecidableEq α]

lemma Dz_act_line (hf : ∀ n, Mom n f)
    (j : Multiset Var) (r : List (Fin 3)) (A : Matrix α Unit ℝ) (z c) :
    (Dz α * (WOp.C A * line j r)).act f z c =
      A c () * ((space j).eval z * (freq j r).act f z ()) := by
  have cancel : Dz Unit * line j r =
      WOp.letter Unit (Mono.poly (space j)) * freq j r := by
    rw [Dz, line, ← WOp.mul_assoc, WOp.letter_mul_deriv _ rfl,
      ← Mono.long_one, ← Mono.long_add]
    simp
  have cross : Dz α * WOp.C A = WOp.C A * Dz Unit := by simp [Dz]
  rw [← WOp.mul_assoc, cross, WOp.mul_assoc, cancel, WOp.act_mul (hf _), WOp.act_mul (hf _),
    WOp.act_C, WOp.act_letter, Mono.act_poly, mat_apply, Xp_apply]
  simp [Matrix.mulVec, dotProduct]

def Spells (f : Profile Unit) (z : V 3) (c : α) (w : WOp α Unit) (k : ℝ → ℂ) : Prop :=
  Integrable k ∧ 2 * (∫ ξ, k ξ).re = (Dz α * w).act f z c

lemma Spells.sum {z : V 3} {c : α} {ι : Type*} {s : Finset ι}
    {w : ι → WOp α Unit} {k : ι → ℝ → ℂ} (h : ∀ i ∈ s, Spells f z c (w i) (k i)) :
    Spells f z c (∑ i ∈ s, w i) (fun ξ => ∑ i ∈ s, k i ξ) := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1), ?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).1), Complex.re_sum, Finset.mul_sum,
    WOp.mul_sum, WOp.act_sum, LinearMap.sum_apply, _root_.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).2)

lemma spells_line (hf : ∀ n, Mom n f)
    (d : ℕ) (p : Input α) (j : Multiset Var) (r : Multiset (Fin 3)) (s : ℝ) (z c) :
    Spells f z c
      (s ^ j.count .time • (WOp.C (ink d p r j) * line j r.toList))
      (fun ξ => ker z ξ * (Complex.I * ξ) *
        (pick d j (p r c) * Taylor.powMon j (args s z ξ) *
          pds r.toList (band f) (putV z ξ))) := by
  let g := (freq j r.toList).act f
  let a : ℂ := pick d j (p r c) * twist j r.toList
  let b := s ^ j.count .time * (space j).eval z
  have e (ξ) : ker z ξ * (Complex.I * ξ) *
      (pick d j (p r c) * Taylor.powMon j (args s z ξ) *
        pds r.toList (band f) (putV z ξ)) =
      (a * b) * (ker z ξ * band g (putV z ξ)) := by
    have h := band_freq hf j r.toList (putV z ξ)
    rw [putV_zero] at h
    rw [powMon_args]
    unfold a b g
    push_cast
    calc
      _ = (ker z ξ * pick d j (p r c) * (s ^ j.count .time * ↑((space j).eval z))) *
            (twist j r.toList * band ((freq j r.toList).act f) (putV z ξ)) := by
        rw [← h]
        ac_rfl
      _ = _ := by ac_rfl
  rw [funext e]
  obtain ⟨h, e⟩ := invert g z
  refine ⟨h.const_mul _, ?_⟩
  rw [integral_const_mul, e, WOp.mul_smul, WOp.act_smul, LinearMap.smul_apply,
    _root_.smul_apply, Pi.smul_apply, smul_eq_mul, Dz_act_line hf]
  change 2 * (a * b * (g z () : ℂ)).re =
    s ^ j.count .time * (2 * a.re * (_ * g z ()))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold b
  ac_rfl

theorem integral_kernel {d m : ℕ} {p : Input α}
    (hp : ∀ r : Multiset (Fin 3), r.card ≤ m → ∀ c, Taylor.IsPoly d (p r c))
    (hf : ∀ n, Mom n f) (s : ℝ) (z c) :
    Integrable (kernel m p s f z c) ∧
    2 * (∫ ξ, kernel m p s f z c ξ).re =
      (Dz α * say d (script d m p) s).act f z c := by
  rw [say_script]
  change Spells ..
  unfold kernel
  simp only [Finset.mul_sum]
  refine Spells.sum (fun r hr => ?_)
  conv =>
    arg 5; ext ξ
    rw [expand (hp r (Taylor.mem_through.mp hr) c), Finset.sum_mul, Finset.mul_sum]
  exact Spells.sum (fun j _ => spells_line hf d p j r s z c)

end Dict

namespace Stamp

open Micro (cis)
open Complex (I)

/-! ## Angular stencil -/

abbrev J := Multiset (Fin 2)
abbrev Node := Multiset (Fin 3)

def index (m : J) (l : ℕ) : Node :=
  m.map Fin.succ + Multiset.replicate l 0

def delta (l : ℕ) : ℕ → ℂ := Pi.single l 1

def weight (n : ℕ) (m : J) (l : ℕ) (a : Node) : ℂ :=
  (-I) ^ m.card * Taylor.dual n (index m l) a

abbrev Input := V 2 → (ℕ → ℂ) → ℂ

def press (d n : ℕ) (a : Node) (p : Input) : ℂ :=
  ∑ m ∈ Taylor.through (Fin 2) d, ∑ l ∈ Finset.range d,
    pick d m (fun k => p k (delta l)) * weight n m l a

lemma press_sub (d n : ℕ) (a : Node) (p q : Input) :
    press d n a (p - q) = press d n a p - press d n a q := by
  simp only [press, pick, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]

lemma press_constant {d : ℕ} (hd : 0 < d) (n : ℕ) (a : Node) (v : ℂ) :
    press d n a (fun _ b => v * b 0) = if a = 0 then v else 0 := by
  unfold press
  simp only [pick_const]
  rw [Finset.sum_eq_single_of_mem 0 (by simp [Taylor.mem_through])]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · have hw : weight n 0 0 a = if a = 0 then 1 else 0 := by
        have h := Taylor.lagrange_node (n := n) (s := a) (t := 0) (by simp)
        rw [Taylor.node_empty] at h
        simp [weight, index, Taylor.dual, h, apply_ite Complex.ofReal]
      simp [hw, delta]
    · intro l _ hl; simp [delta, Pi.single_eq_of_ne hl.symm]
  · intro m _ hm; simp [hm]

section

variable {L : ℕ} {T : Test L} {r : Hy ℝ}
  {d n : Hy ℕ} {a : Hy Node}

lemma ok_weight {m : Hy J} {l : Hy ℕ} (hn : Std L n)
    (hm : Std L m) (hl : Std L l)
    (ha : Ev (a ∈ Taylor.through (Fin 3) n)) :
    T.ok 0 (weight n m l a) :=
  .unit_mul (.pow_unit (.neg .I) (by ustd [hm]))
    (.rational (by ustd [hn, hm, hl, std_mem (hn.map (Taylor.through _)) ha])
      (ha.mono fun h => Taylor.dual_rat (Taylor.mem_through.mp h) _))

lemma ok_press {p : TV Input} (hd : Std L d) (hn : Std L n)
    (ha : Ev (a ∈ Taylor.through (Fin 3) n))
    (hp : ∀ i : Hy J, Std L i → ∀ l : Hy ℕ, T.ok r (p (Taylor.node i) (delta l))) :
    T.ok r (press d n a p) := by
  refine Test.ok.sum (by ustd [hd]) (fun m hm =>
    Test.ok.sum (by ustd [hd]) (fun l hl => ?_))
  have sm := std_mem (hd.map (Taylor.through _)) hm
  exact .mul_unit (ok_pick hd sm (fun i hi => hp i hi l))
    (ok_weight hn sm (std_mem (hd.map Finset.range) hl) ha)

lemma good_press {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset (Fin 4)}
    {p : TV ((ι → ℝ) → Tags → Input)} (hd : Std L d) (hn : Std L n)
    (ha : Ev (a ∈ Taylor.through (Fin 3) n))
    (hp : ∀ i : Hy J, Std L i → ∀ l : Hy ℕ,
      Good T s r (fun x b => p x b (Taylor.node i) (delta l))) :
    Good T s r (fun x b => press d n a (p x b)) := by
  unfold press pick
  refine Good.sum (by ustd [hd]) (fun m hm =>
    Good.sum (by ustd [hd]) (fun l hl => ?_))
  have sm := std_mem (hd.map (Taylor.through _)) hm
  refine Good.mul_unit ?_ (.const (ok_weight hn sm (std_mem (hd.map Finset.range) hl) ha))
  exact Good.sum (by ustd [hd]) (fun i hi =>
    (Good.const (ok_factor hd sm hi)).unit_mul
      (hp i (std_mem (hd.map (Taylor.through _)) hi) l))

end

/-- Fix all tags except in slot 0. -/
def slice (p : P (Fin 2)) (t : Tags) : Input :=
  fun k b => p k (Function.update t 0 b)

lemma slice_sum {p : P (Fin 2)} {s : Finset (Fin 4)} {d : ℕ}
    (hp : Shape d s p) (hs : 0 ∈ s)
    (k) (t : Tags) (b : ℕ → ℂ) :
    slice p t k b = ∑ l ∈ Finset.range d, b l * slice p t k (delta l) := by
  let f : (ℕ → ℂ) →ₗ[ℂ] ℂ := {
    toFun := slice p t k
    map_add' := hp.map_add k t hs
    map_smul' := hp.map_smul k t hs }
  calc
    _ = f (∑ l ∈ Finset.range d, b l • delta l) := by
      refine hp.low k (fun i _ n hn => ?_)
      by_cases hi : i = 0
      · simp [hi, delta, Pi.single_apply, hn]
      · simp [hi]
    _ = _ := by rw [map_sum]; simp only [map_smul]; rfl

def part (d : ℕ) (p : Input) (m : J) (l : ℕ) : ℂ :=
  pick d m (fun k => p k (delta l))

lemma slice_expand {p : P (Fin 2)} {s : Finset (Fin 4)} {d : ℕ}
    (hp : Shape d s p) (hs : 0 ∈ s)
    (k) (t : Tags) (b : ℕ → ℂ) :
    slice p t k b =
      ∑ m ∈ Taylor.through (Fin 2) d, ∑ l ∈ Finset.range d,
        part d (slice p t) m l * (Taylor.powMon m k * b l) := by
  rw [Finset.sum_comm, slice_sum hp hs]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show slice p t k (delta l) = p k (Function.update t 0 (delta l)) from rfl,
    expand (hp.poly _) k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by unfold part slice; ac_rfl

/-! ### Stencil identity -/

def tail (y : V 3) : V 2 := fun i => y i.succ

def wave (k : V 2) (t w : ℝ) (B : ℝ → ℂ) (y : V 3) : ℂ :=
  cis (k ⬝ᵥ tail y) * B (t + w * y 0)

open scoped ContDiff

lemma cis_cd : ContDiff ℝ ∞ cis := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

section

variable {B : ℝ → ℂ}

lemma wave_cd (k t w) (h : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (wave k t w B) := by
  unfold wave dotProduct tail
  refine (cis_cd.comp (by fun_prop)).mul (h.comp (by fun_prop))

lemma deriv_cis (x) : deriv cis x = cis x * I := by
  unfold cis
  simpa using (((hasDerivAt_id' (x : ℂ)).const_mul I).cexp.comp_ofReal).deriv

lemma pd_wave (k t w) (h : ContDiff ℝ ∞ B) (j : Fin 3) (y : V 3) :
    pd j (wave k t w B) y =
      (∑ i : Fin 2, k i * if i.succ = j then (1:ℝ) else 0 : ℝ) * (cis (k ⬝ᵥ tail y) * I) *
        B (t + w * y 0) +
      cis (k ⬝ᵥ tail y) *
        ((w * if 0 = j then (1:ℝ) else 0 : ℝ) * deriv B (t + w * y 0)) := by
  have h₁ : DifferentiableAt ℝ (fun y => k ⬝ᵥ tail y) y := by
    unfold tail dotProduct
    fun_prop
  have h₂ : DifferentiableAt ℝ (fun y => t + w * y 0) y := by fun_prop
  have hc := cis_cd.differentiable (by simp) (k ⬝ᵥ tail y)
  have hb := h.differentiable (by simp) (t + w * y 0)
  unfold wave
  rw [pd_fun_mul, pd_fun_comp (f := fun y => k ⬝ᵥ tail y) hc h₁,
    pd_fun_comp (f := fun y => t + w * y 0) hb h₂,
    fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, deriv_cis]
  · rw [pd_const_add, pd_const_mul, pd_proj]
    unfold tail dotProduct
    rw [pd_fun_sum]
    · simp only [pd_const_mul, pd_proj, Complex.real_smul]
    · intros; fun_prop
  · exact hc.comp (g := cis) y h₁
  · exact hb.comp y h₂

def tag (B : ℝ → ℂ) (t w : ℝ) (l : ℕ) : ℂ :=
  ↑(w ^ l : ℝ) * iteratedDeriv l B t

lemma wave_coeff (k t w) (h : ContDiff ℝ ∞ B) (m : J) (l : ℕ) :
    (-I) ^ m.card * Taylor.coeff (wave k t w B) (index m l) =
      Taylor.powMon m k * tag B t w l := by
  have smooth {B : ℝ → ℂ} (h : ContDiff ℝ ∞ B) (n : ℕ) :
      ContDiffAt ℝ n (wave k t w B) 0 :=
    (wave_cd k t w h).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  induction m using Multiset.induction_on with
  | empty =>
    simp only [index, Multiset.map_zero, zero_add, Multiset.card_zero, pow_zero,
      one_mul, Taylor.powMon_empty, Complex.ofReal_one]
    induction l generalizing B with
    | zero => simp [tag, wave, tail, dotProduct, cis]
    | succ l ih =>
      have e : pd 0 (wave k t w B) = (fun y => w • wave k t w (deriv B) y) := by
        funext y
        rw [pd_wave _ _ _ h]
        simp [wave, Complex.real_smul, mul_left_comm]
      rw [Multiset.replicate_succ, ← Taylor.coeff_pd, e, Taylor.coeff_const_smul,
        ih (contDiff_infty_iff_deriv.mp h).2]
      · simp [tag, iteratedDeriv_succ', pow_succ', Complex.real_smul, mul_assoc]
      · rw [← Nat.cast_add_one]
        exact smooth h _
  | @cons i m ih =>
    let L : ℂ →L[ℝ] ℂ := (↑(k i) * I) • ContinuousLinearMap.id ℝ ℂ
    have e : pd i.succ (wave k t w B) = (fun y => L (wave k t w B y)) := by
      funext y
      rw [pd_wave _ _ _ h]
      simp [L, wave, (Fin.succ_ne_zero i).symm]
      ac_rfl
    rw [show index (i ::ₘ m) l = i.succ ::ₘ index m l by simp [index],
      ← Taylor.coeff_pd, e, Taylor.coeff_clm L (smooth h _),
      Multiset.card_cons, pow_succ, Taylor.powMon_cons, Complex.ofReal_mul]
    · rw [mul_assoc (↑(k i) : ℂ), ← ih]
      change _ * ((↑(k i) * I) * Taylor.coeff (wave k t w B) (index m l)) = _
      conv_rhs => rw [← one_mul (↑(k i) : ℂ), show (1:ℂ) = -I * I by simp]
      ac_rfl
    · rw [← Nat.cast_add_one]
      exact smooth h _

lemma press_wave_cut {d n : ℕ} (hn : d + d ≤ n) {p : P (Fin 2)} {s : Finset (Fin 4)}
    (hp : Shape d s p) (hs : 0 ∈ s) (τ : Tags)
    (hB : ContDiff ℝ ∞ B) (k t w) :
    slice p τ k (tag B t w) =
      ∑ a ∈ Taylor.through (Fin 3) n, press d n a (slice p τ) *
        Taylor.cut n (wave k t w B) (Taylor.node a) := by
  simp only [press, weight, Finset.sum_mul]
  rw [Finset.sum_comm, slice_expand hp hs]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hi : (index m l).card ≤ n := by
    have := Taylor.mem_through.mp hm
    have := Finset.mem_range.mp hl
    simp [index]; omega
  rw [← wave_coeff k t w hB m l]
  have hc := Taylor.isPoly_cut (n := n) (f := wave k t w B)
  have e := hc.coeff_eq_sum (index m l)
  rw [Taylor.coeff_cut, ite_eq_left hi] at e
  rw [e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.real_smul]; unfold part; ac_rfl

end

end Stamp

open Param

lemma cost_cut [Scale] [Fact Scale.Ok]
    {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Hy ℕ} {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}
    {r q b : Hy ℝ}
    (hn : Std YY n) (hx : Cost b x)
    (hf : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0:ℝ) 1) → Jet (n+1) q r f (t • x)) :
    Cost (r + (n+1) * (b-q)) (f x - Taylor.cut n f x) := by
  let e : Hy ℝ := r - ((n+1 : ℕ) : ℝ) * q
  obtain ⟨C, hC, _, hg⟩ := sub.uniform (· ∈ Set.Icc (0:ℝ) 1)
    (fun t => ‖iteratedFDeriv ℝ (n+1) f (t • x)‖)
    (fun _ => hh ^ e)
    (fun t ht => (hf t ht).iter (.of_forall le_rfl))
  have cd : Ev (∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ (n+1 : ℕ) f (t • x)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (hf t ht).cd
  have ht : Cost (r + (n+1) * (b-q))
      (C * |hh ^ e| * ‖x‖ ^ (n+1) / (n+1).factorial) := by
    have c : Cost 0 C := .of_real_one (sub.bound_one.mpr hC)
    simp only [div_eq_mul_inv]
    refine Cost.mul_right ?_ (.std (by ustd [hn]))
    refine ((c.mul_left (ExactCost.base e).cost.abs).mul
      (hx.norm.pow (by ustd [hn]))).mono (.of_forall ?_)
    intro i
    unfold e
    push_cast
    exact le_of_eq (by ring)
  refine ht.of_le ?_
  filter_upwards [cd, hg] with i cd hg
  exact Taylor.norm_sub_cut_le cd (fun t ht => (le_abs_self _).trans (hg t ht))

namespace Stamp

open Micro (cis)
open scoped ContDiff

variable [Scale] [Fact Scale.Ok]

/-- Typedness of the stencil wave assuming typedness of cis
(to decouple from detailed packet calculus here). -/
lemma typed_wave (hcis : ∀ x : Hy ℝ, Typed 0 0 cis x)
    {B : Hy (ℝ → ℂ)} {r q g : Hy ℝ}
    (hB : ∀ t : Hy ℝ, Typed q r B t)
    {k : Hy (V 2)} (hk : ∀ i : Fin 2, Cost g (k i))
    {w : Hy ℝ} (hw : Cost (q + g) w)
    (t : Hy ℝ) (y : Hy (V 3)) :
    Typed (-g) r (wave k t w B) y := by
  have hc (i : Fin 3) : Typed (-g) (-g) (fun x => x i - y i) y :=
    Typed.id_sub.apply i
  have hdot (i : Fin 2) : Typed (-g) 0 (fun x => k i * (tail x i - tail y i)) y :=
    ((Typed.const (hk i)).mul (hc i.succ)).congr_cost (.of_forall (add_neg_cancel ..))
  have hphi : Typed (-g) 0 (fun x => cis (k ⬝ᵥ tail x)) y := by
    refine Typed.comp_centered (g := cis) (hcis _) (((hdot 0).add (hdot 1)).congr ?_)
    exact .of_forall (Filter.Eventually.of_forall (fun x => by
      simp only [dotProduct, Fin.sum_univ_two, mul_sub]; abel))
  have ht : Typed (-g) r (fun x => B (t + w * x 0)) y := by
    refine Typed.comp_centered (g := B) (hB _) ?_
    refine (((Typed.const hw).mul (hc 0)).congr_cost ?_).congr ?_
    · exact .of_forall (add_neg_cancel_right ..)
    · exact .of_forall (Filter.Eventually.of_forall (fun x => by simp [mul_sub]))
  exact (hphi.mul ht).congr_cost (.of_forall (zero_add _))

theorem approx {n d : Hy ℕ} (hn : Std YY n) (hd : Ev (d + d ≤ n))
    {p : Hy (P (Fin 2))} {s : Finset (Fin 4)}
    (hp : Ev (Shape d s p)) (hs : 0 ∈ s)
    {τ : Hy Tags} {c : Hy ℝ}
    (hc : ∀ a : Hy Node, Ev (a ∈ Taylor.through (Fin 3) n) →
      Cost c (press d n a (slice p τ)))
    {k : Hy (V 2)} {t w r g : Hy ℝ} {B : Hy (ℝ → ℂ)}
    (hB : Ev (ContDiff ℝ ∞ B))
    (hw : ∀ y : Hy (V 3), Typed (-g) r (wave k t w B) y) :
    Cost (c + (r + (n + 1) * g))
      (slice p τ k (tag B t w) -
        ∑ a ∈ Taylor.through (Fin 3) n, press d n a (slice p τ) *
          wave k t w B (Taylor.node a)) := by
  let u : Hy (Node → ℂ) := fun a =>
    press d n a (slice p τ) * Taylor.cut n (wave k t w B) (Taylor.node a)
  have e : Ev (slice p τ k (tag B t w) = ∑ a ∈ Taylor.through (Fin 3) n, u a) := by
    filter_upwards [hd, hp, hB] with i hd hp hB
    exact press_wave_cut hd hp hs τ hB k t w
  refine Cost.of_eq ?_ (e.mono fun e => congrArg (· - _) e)
  unfold u
  refine Cost.sum_diff (hn.map _) ?_
  intro a ha
  have hx : Cost 0 (Taylor.node a) :=
    .std ((std_mem (hn.map (Taylor.through _)) ha).map _)
  have hb := cost_cut hn hx (fun _ _ => (hw _).jet (by ustd [hn]))
  simp only [zero_sub, neg_neg] at hb
  exact ((hc a ha).mul hb.symm).congr (.of_forall (mul_sub ..))

end Stamp

attribute [irreducible] Dict.script Stamp.press

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun
