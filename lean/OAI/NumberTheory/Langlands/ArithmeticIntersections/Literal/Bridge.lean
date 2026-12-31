module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Stages
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PolyBound

/-!
# Transfer of integral coordinates and equations at a tilt stage

`Bridge N x y`: x integral in tilt, y in Cp within 1/2 of its Nth sample.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {N : ℕ}

lemma sheetScale_val (x : Tilt p (Cp p)) :
    sheetScale p N ‖x‖ = ‖x.val N‖ := by
  rw [sheetScale, ← x.norm_val_pow_eq_norm N, ← Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

omit [Fact p.Prime] in
@[simp] lemma scale_one : sheetScale p N 1 = 1 := Real.one_rpow _

lemma scale_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sheetScale p N x ≤ sheetScale p N y ↔ x ≤ y := by
  have := (Fact.out : p.Prime).pos
  exact Real.rpow_le_rpow_iff hx hy (by positivity)

lemma scale_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sheetScale p N x < sheetScale p N y ↔ x < y := by
  rw [← not_le, scale_le hy hx, not_le]

lemma tendsto_sheetScale {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N => sheetScale p N x) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have := (tendsto_const_nhds (x := x)).rpow h.inv_tendsto_atTop (Or.inl hx.ne')
  rw [Real.rpow_zero] at this
  exact this

lemma val_one {x : Tilt p (Cp p)} :
    ‖x.val N‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa [sheetScale_val] using scale_le (p := p) (N := N) (norm_nonneg x) zero_le_one

variable {x y : Tilt p (Cp p)} {a b : Cp p}
local notation "K" => Tilt p (Cp p)

lemma val_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (x.val N + y.val N) ((x+y).val N) ≤ 1 / 2 := by
  rw [dist_comm, dist_eq_norm]
  refine (x.norm_val_add_sub_le y N).trans ?_
  rw [one_div, ← mul_one (2 : ℝ)⁻¹]
  exact mul_le_mul (inv_anti₀ (by norm_num)
    (show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le))
    (max_le (val_one.mpr hx) (val_one.mpr hy)) (by positivity) (by positivity)

lemma dist_capped (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ha : dist a (x.val N) ≤ 3 / 4) (hb : dist b (y.val N) ≤ 3 / 4) :
    max (dist a b) (3 / 4) = max (sheetScale p N (dist x y)) (3 / 4) := by
  have hd : dist (a-b) ((x-y).val N) ≤ 3/4 := by
    rw [dist_eq_norm, show a-b-(x-y).val N = (a-x.val N) - (b-y.val N) -
      ((x-y).val N + y.val N - x.val N) by ring]
    have h := val_add (N := N) (Ultra.sub hx hy) hy
    rw [sub_add_cancel, dist_eq_norm] at h
    rw [dist_eq_norm] at ha hb
    exact Ultra.sub (Ultra.sub ha hb) (h.trans (by norm_num))
  rw [dist_eq_norm, dist_eq_norm, sheetScale_val]
  refine le_antisymm (max_le (Ultra.via (hd.trans (le_max_right ..)) (le_max_left ..))
    (le_max_right ..)) ?_
  rw [dist_comm] at hd
  exact max_le (Ultra.via (hd.trans (le_max_right ..)) (le_max_left ..)) (le_max_right ..)

structure Bridge (N : ℕ) (x : K) (a : Cp p) : Prop where
  norm : ‖x‖ ≤ 1
  dist : dist a (x.val N) ≤ 1 / 2

namespace Bridge

lemma val (hx : ‖x‖ ≤ 1) : Bridge N x (x.val N) :=
  ⟨hx, by rw [dist_self]; norm_num⟩

lemma norm' (h : Bridge N x a) : ‖a‖ ≤ 1 :=
  Ultra.via (h.dist.trans (by norm_num)) (val_one.mpr h.norm)

lemma zero : Bridge N (0 : K) 0 := by simpa using val (x := (0 : K)) (N := N) (by simp)

lemma one : Bridge N (1 : K) 1 := by simpa using val (x := (1 : K)) (N := N) (by simp)

lemma add (h : Bridge N x a) (h' : Bridge N y b) : Bridge N (x+y) (a+b) := by
  refine ⟨Ultra.add h.norm h'.norm, Ultra.trans ?_ (val_add h.norm h'.norm)⟩
  have ha := h.dist
  have hb := h'.dist
  rw [dist_eq_norm] at ha hb ⊢
  rw [add_sub_add_comm]
  exact Ultra.add ha hb

lemma mul (h : Bridge N x a) (h' : Bridge N y b) : Bridge N (x*y) (a*b) := by
  refine ⟨Ultra.left h.norm h'.norm, ?_⟩
  have ha := h.dist
  have hb := h'.dist
  rw [dist_eq_norm] at ha hb ⊢
  rw [Tilt.val_mul]
  change ‖a * b - x.val N * y.val N‖ ≤ _
  rw [show a*b - x.val N * y.val N = (a-x.val N)*b + x.val N*(b-y.val N) by ring]
  exact Ultra.add (Ultra.right ha h'.norm') (Ultra.left (val_one.mpr h.norm) hb)

lemma pow (h : Bridge N x a) (n : ℕ) : Bridge N (x^n) (a^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma natCast (n : ℕ) : Bridge N (n : K) (n : Cp p) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa using ih.add one

open Polynomial

lemma eval {P : K[X]} {Q : (Cp p)[X]} (h : Bridge N x a)
    (hp : ∀ i, Bridge N (P.coeff i) (Q.coeff i)) :
    Bridge N (P.eval x) (Q.eval a) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ Q.natDegree)),
    eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right P.natDegree _))]
  generalize (max P.natDegree Q.natDegree).succ = n
  induction n with
  | zero => simpa using zero
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact ih.add ((hp n).mul (h.pow _))

end Bridge

open Polynomial Study

structure Bridge₂ (N : ℕ) (F : Polynomial K[X]) (G : Polynomial (Cp p)[X]) : Prop where
  coeff (i j) : Bridge N ((F.coeff i).coeff j) ((G.coeff i).coeff j)
  alg (i j) : (G.coeff i).coeff j ∈ algField p

namespace Bridge₂

variable {F : Polynomial (Tilt p (Cp p))[X]} {G : Polynomial (Cp p)[X]}

lemma base (h : Bridge₂ N F G) (hx : Bridge N x a) (i) :
    Bridge N ((baseEval F x).coeff i) ((baseEval G a).coeff i) := by
  simpa [baseEval] using hx.eval (h.coeff i)

lemma deriv (h : Bridge₂ N F G) (hx : Bridge N x a) (hy : Bridge N y b) :
    Bridge N ((derivative (baseEval F x)).eval y) ((derivative (baseEval G a)).eval b) := by
  apply hy.eval
  intro i
  rw [coeff_derivative, coeff_derivative]
  exact (h.base hx _).mul ((Bridge.natCast i).add Bridge.one)

private lemma poly_lift {R T : Type*} [Semiring R] [Semiring T]
    {f : R → T} (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∃ g : R[X] → T[X], g 0 = 0 ∧ g 1 = 1 ∧ ∀ P i, (g P).coeff i = f (P.coeff i) := by
  classical
  let g (P : R[X]) := ∑ i ∈ P.support, monomial i (f (P.coeff i))
  have e P i : (g P).coeff i = f (P.coeff i) := by
    by_cases hi : P.coeff i = 0 <;>
      simp [g, coeff_monomial, hi, h0]
  refine ⟨g, by simp [g], ?_, e⟩
  ext i
  rw [e, coeff_one, coeff_one]
  split <;> assumption

lemma lift (N : ℕ) (h : ∀ i j, ‖(F.coeff i).coeff j‖ ≤ 1) :
    ∃ G, Bridge₂ N F G ∧ (F.Monic → G.Monic ∧ G.natDegree = F.natDegree) := by
  classical
  choose a ha hd using fun x : K => exists_alg (x.val N) (show (0:ℝ) < 1/2 by norm_num)
  let f (x : K) := if x = 0 then 0 else if x = 1 then 1 else a x
  obtain ⟨g, g0, g1, ge⟩ := poly_lift (f := f) (by simp [f]) (by simp [f])
  obtain ⟨l, -, -, le⟩ := poly_lift g0 g1
  refine ⟨l F, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rw [le, ge]
    unfold f
    split
    · rename_i hz; rw [hz]; exact Bridge.zero
    split
    · rename_i hz; rw [hz]; exact Bridge.one
    exact ⟨h _ _, (dist_comm ..).trans_le (hd _).le⟩
  · intro i j
    rw [le, ge]
    unfold f
    split
    · exact zero_mem _
    split
    · exact one_mem _
    exact ha _
  · intro hm
    have hle : (l F).natDegree ≤ F.natDegree :=
      natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [le, coeff_eq_zero_of_natDegree_lt hi, g0]
    have hone : (l F).coeff F.natDegree = 1 := by rw [le, hm.coeff_natDegree, g1]
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hone,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hone]; exact one_ne_zero)⟩

end Bridge₂

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
