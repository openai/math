module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom.Turn

/-!
# Matrix estimates

`Cost` is a bound for the operator norm; this is still logarithmic.
Here we include some bookkeeping specific to our argument. One can
patch rows by paying in ℓ². In a two-sided divisor overlay, we can
instead just pay a divisor bound (cf. Schur test).
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
open Filter
open scoped Topology Real Complex ComplexConjugate Classical
open Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def wt (x : I → ℂ) : ℝ := √(∑ i, ‖x i‖^2)

lemma wt_nonneg (x : I → ℂ) : 0 ≤ wt x := Real.sqrt_nonneg _

lemma wt_sq (x : I → ℂ) : wt x ^ 2 = ∑ i, ‖x i‖^2 :=
  Real.sq_sqrt (by positivity)

lemma wt_conj (x : I → ℂ) : wt (fun i => conj (x i)) = wt x := by simp [wt]

lemma wt_pair (x : I → ℂ) :
    ((wt x ^ 2 : ℝ) : ℂ) = ∑ i, conj (x i) * x i := by
  simp [wt_sq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

lemma wt_cs (x y : I → ℂ) :
    ‖∑ i, x i * y i‖ ≤ wt x * wt y := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt ..

lemma wt_dual (x : I → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y, ‖∑ i, y i * x i‖ ≤ wt y * B) : wt x ≤ B := by
  specialize h (fun i => conj (x i))
  rw [← wt_pair, Complex.norm_of_nonneg (sq_nonneg _),wt_conj] at h
  nlinarith

variable {A B C : ℝ}

lemma wt_mul (x : I → ℂ) {y : I → ℂ} (h : ∀ i, Tab (y i) B) :
    wt (fun i => y i * x i) ≤ rexp B * wt x := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (wt_nonneg x),?_⟩
  rw [mul_pow, wt_sq, mul_sum]
  simp only [norm_mul, mul_pow]
  gcongr with i
  exact h _

def Cost (M : I → J → ℂ) (C : ℝ) :=
  ∀ x, wt (fun i => ∑ j, M i j * x j) ≤ rexp C * wt x

variable {M : I → J → ℂ}

namespace Cost

lemma mono (h : Cost M B) (e : B ≤ C) : Cost M C :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr e) (wt_nonneg x))

lemma congr (h : Cost M C) {M' : I → J → ℂ} (e : ∀ i j, M' i j = M i j) : Cost M' C :=
  (show M' = M from funext (fun i => funext (e i))) ▸ h

lemma test (h : Cost M C) (x : I → ℂ) (y : J → ℂ) :
    ‖∑ i, ∑ j, x i * (M i j * y j)‖ ≤ wt x * (rexp C * wt y) := by
  simp only [← mul_sum]
  exact (wt_cs ..).trans (mul_le_mul_of_nonneg_left (h y) (wt_nonneg x))

lemma testing (h : ∀ x y, ‖∑ i, ∑ j, x i * (M i j * y j)‖ ≤ wt x * (rexp C * wt y)) :
    Cost M C :=
  fun y => wt_dual _ (mul_nonneg (by positivity) (wt_nonneg y))
    (fun x => by simpa only [← mul_sum] using h x y)

lemma zero (C : ℝ) : Cost (fun _ : I => fun _ : J => (0 : ℂ)) C := by
  intro x
  simpa [wt] using mul_nonneg (Real.exp_nonneg C) (wt_nonneg x)

lemma transpose (h : Cost M C) : Cost (fun j i => M i j) C := by
  refine testing (fun x y => ?_)
  rw [sum_comm]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h.test y x

lemma mulLeft (h : Cost M C) {a : I → ℂ} (ha : ∀ i, Tab (a i) A) :
    Cost (fun i j => a i * M i j) (A+C) := by
  intro x
  rw [Real.exp_add, mul_assoc]
  simp only [mul_assoc, ← mul_sum]
  exact (wt_mul _ ha).trans (mul_le_mul_of_nonneg_left (h x) (by positivity))

lemma mulRight (h : Cost M C) {a : J → ℂ} (ha : ∀ j, Tab (a j) A) :
    Cost (fun i j => M i j * a j) (A+C) :=
  (h.transpose.mulLeft ha).transpose.congr (fun _ _ => mul_comm ..)

lemma mul (h : Cost M A) {N : J → K → ℂ} (k : Cost N B) :
    Cost (fun i l => ∑ j, M i j * N j l) (A+B) := by
  intro x
  have e i : (∑ l, (∑ j, M i j * N j l) * x l) =
      ∑ j, M i j * ∑ l, N j l * x l := by
    simp only [sum_mul, mul_assoc, mul_sum]
    rw [sum_comm]
  rw [Real.exp_add, mul_assoc]
  simp only [e]
  exact (h _).trans (mul_le_mul_of_nonneg_left (k x) (by positivity))

lemma trivial (h : ∀ i j, Tab (M i j) C)
    (hi : (Fintype.card I : ℝ) ≤ rexp A) (hj : (Fintype.card J : ℝ) ≤ rexp B) :
    Cost M (C + (A+B)/2) := by
  intro x
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (wt_nonneg _),?_⟩
  have hrow i : wt (M i) ^ 2 ≤ rexp B * rexp C ^ 2 := by
    rw [wt_sq]
    apply le_trans (sum_le_card_nsmul _ _ (rexp C ^ 2)
      (fun j _ => pow_le_pow_left₀ (by positivity) (h i j) _))
    rw [card_univ,nsmul_eq_mul]
    gcongr
  apply le_trans (sum_le_card_nsmul _ _ (rexp B * rexp C ^ 2 * wt x ^ 2) (fun i _ => by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (wt_cs ..) _)
    rw [mul_pow]
    gcongr
    exact hrow i))
  rw [card_univ,nsmul_eq_mul,mul_pow (rexp _)]
  rw [show rexp (C+(A+B)/2) ^ 2 = rexp A * (rexp B * rexp C ^ 2) by
    simp only [sq,← Real.exp_add]; ring_nf]
  rw [mul_assoc (rexp A)]
  gcongr

variable {α : Type}

lemma series {f : α → I → J → ℂ} {p : α → ℝ} (hp : Pays p)
    (hs : ∀ i j, HasSum (fun k => f k i j) (M i j))
    (C : ℝ) (h : ∀ k, Cost (f k) (C+p k)) : Cost M (C+fee p) := by
  refine testing (fun x y => ?_)
  have hx := wt_nonneg x
  have hy := wt_nonneg y
  apply le_trans (b := wt x * (rexp C * fee p * wt y))
  · have e : HasSum (fun k => ∑ i, ∑ j, x i * (f k i j * y j))
        (∑ i, ∑ j, x i * (M i j * y j)) :=
      hasSum_sum (fun _ _ => hasSum_sum (fun _ _ => ((hs ..).mul_right _).mul_left _))
    rw [← e.tsum_eq]
    refine tsum_of_norm_bounded (((hp.hasSum.mul_left _).mul_right _).mul_left _) (fun k => ?_)
    simpa only [Real.exp_add] using (h k).test x y
  rw [Real.exp_add]
  gcongr
  exact le_fee _

lemma line {f : ℂ → I → J → ℂ} {a : ℝ}
    (hs : ∀ i j, Line a (fun z => f z i j) (M i j))
    (h : ∀ z : ℂ, z.re = a → Cost (f z) (C - 2*wind z.im)) :
    Cost M C := by
  refine testing (fun x y => ?_)
  have e : Line a (fun z => ∑ i, ∑ j, x i * (f z i j * y j))
      (∑ i, ∑ j, x i * (M i j * y j)) := by
    refine Line.sum (fun i _ => Line.sum (fun j _ => ?_))
    simpa only [mul_comm (y j)] using ((hs i j).scale (y j)).scale (x i)
  refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
  have rp : 0 < r :=
    lt_of_le_of_lt (mul_nonneg (wt_nonneg _) (mul_nonneg (by positivity) (wt_nonneg _))) hr
  rw [← Real.exp_log rp]
  refine (e.tab _ (fun z hz => le_trans ((h z hz).test x y) ?_)).le
  rw [Real.exp_sub,Real.exp_sub,Real.exp_log rp,div_mul_eq_mul_div,← mul_div_assoc]
  gcongr

private lemma stack (p c x : ℝ) :
    rexp p * (rexp c * x)^2 = (rexp (c+p/2) * x)^2 := by
  rw [mul_pow,mul_pow,← mul_assoc]
  simp only [sq,← Real.exp_add]; ring_nf

lemma patch [DecidableEq α] {p : α → ℝ} (hp : Pays p)
    (label : I → α) (C : ℝ)
    (h : ∀ k, (∃ i, label i = k) →
      Cost (fun i : {i // label i = k} => M i.1) (C+p k/2)) :
    Cost M (C+fee p/2) := by
  intro x
  let out i := ∑ j, M i j * x j
  let bit (k : α) (i : {i // label i = k}) := out i.1
  have hs : HasSum (fun k => wt (bit k) ^ 2) (∑ i, ‖out i‖^2) :=
    ((hasSum_fintype _).tsum_fiberwise label).congr_fun (fun k => by
      rw [wt_sq]; exact (hasSum_fintype (fun i => ‖bit k i‖^2)).tsum_eq.symm)
  have hx := wt_nonneg x
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply le_trans (b := fee p * (rexp C * wt x)^2)
  · refine hasSum_le (fun k => ?_) hs (hp.hasSum.mul_right _)
    rw [stack]
    refine pow_le_pow_left₀ (wt_nonneg _) ?_ _
    by_cases ne : ∃ i, label i = k
    · exact h k ne x
    have : IsEmpty {i // label i = k} := ⟨fun i => ne ⟨_,i.2⟩⟩
    simpa [wt] using mul_nonneg (Real.exp_nonneg (C+p k/2)) hx
  apply le_trans (mul_le_mul_of_nonneg_right (le_fee _) (sq_nonneg _))
  exact (stack ..).le

lemma patches (label : I → Bool)
    (h : ∀ k, (∃ i, label i = k) → Cost (fun i : {i // label i = k} => M i.1) C) :
    Cost M (C+1) := by
  have hp : Pays (fun _ : Bool => (0 : ℝ)) := little
  refine (patch hp label C (fun k ne => (h k ne).mono (by simp))).mono ?_
  simp [fee, tsum_fintype]

end Cost

/-! ## Divisor overlays -/

abbrev Screen (m : I → ℕ+) (d : ℕ+) := {i // d ∣ m i}

lemma sum_if {α : Type} [AddCommMonoid α] (p : I → Prop) [DecidablePred p] (f : I → α) :
    ∑ i, (if p i then f i else 0) = ∑ i : Subtype p, f i.1 := by
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

def Few (m : I → ℕ+) (B : ℝ) :=
  ∀ i, (Fintype.card (Dvs (m i)) : ℝ) ≤ rexp B

variable {m : I → ℕ+}

lemma Few.overlay (h : Few m B) (x : I → ℂ) (T : Finset ℕ+) :
    √(∑ d ∈ T, wt (fun i : Screen m d => x i.1)^2) ≤ √(rexp B) * wt x := by
  rw [wt.eq_def x, ← Real.sqrt_mul (by positivity), mul_sum]
  apply Real.sqrt_le_sqrt
  have hx (d : ℕ+) : wt (fun i : Screen m d => x i.1)^2 =
      ∑ i, if d ∣ m i then ‖x i‖^2 else 0 := by rw [wt_sq,sum_if]
  simp only [hx]
  rw [sum_comm]
  refine sum_le_sum (fun i _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (h i)
  rw [Nat.cast_le, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun d => ⟨_,(mem_filter.mp d.2).2⟩)
    (fun _ _ e => by have := congrArg Subtype.val e; exact Subtype.ext this)

variable {T : I → I → ℂ}

lemma Few.combine (hf : Few m B) (f : ℕ+ → I → I → ℂ)
    (hs : ∀ i j, HasSum (fun d => if d ∣ m i ∧ d ∣ m j then f d i j else 0) (T i j))
    (h : ∀ d, Cost (fun i j : Screen m d => f d i.1 j.1) A) :
    Cost T (A+B) := by
  refine Cost.testing (fun x y => ?_)
  let t d := ∑ i : Screen m d, ∑ j : Screen m d, x i.1 * (f d i.1 j.1 * y j.1)
  have ht : HasSum t (∑ i, ∑ j, x i * (T i j * y j)) := by
    refine (hasSum_sum (fun _ _ => hasSum_sum (fun _ _ =>
      ((hs ..).mul_right _).mul_left _))).congr_fun (fun d => ?_)
    simp only [ite_mul, mul_ite, zero_mul,mul_zero, ite_and, ← ite_sum_zero]
    simp only [sum_if, t]
  refine le_of_tendsto' (Tendsto.norm ht) (fun s => ?_)
  let a (d : ℕ+) := wt (fun i : Screen m d => x i.1)
  let b (d : ℕ+) := wt (fun i : Screen m d => y i.1)
  calc
    ‖∑ d ∈ s, t d‖ ≤ rexp A * ∑ d ∈ s, a d * b d := by
      rw [mul_sum]
      refine (norm_sum_le ..).trans (sum_le_sum (fun d _ => ?_))
      rw [mul_left_comm]
      exact (h d).test (fun i => x i.1) (fun i => y i.1)
    _ ≤ rexp A * ((√(rexp B) * wt x) * (√(rexp B) * wt y)) := by
      refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_)
        (by positivity)
      exact mul_le_mul (hf.overlay x s) (hf.overlay y s) (by positivity)
        (mul_nonneg (by positivity) (wt_nonneg _))
    _ = _ := by
      rw [Real.exp_add, ← Real.sq_sqrt (Real.exp_nonneg B), Real.sqrt_sq (by positivity)]
      ring

lemma Few.gcd (hf : Few m B)
    (h : ∀ d, Cost (fun i j : Screen m d =>
      if (m i.1).gcd (m j.1) = d then T i.1 j.1 else 0) A) :
    Cost T (A+B) := by
  refine hf.combine (fun d i j => if (m i).gcd (m j) = d then T i j else 0) (fun i j => ?_) h
  refine (hasSum_ite_eq ((m i).gcd (m j)) (T i j)).congr_fun (fun d => ?_)
  by_cases e : (m i).gcd (m j) = d
  · subst d; simp [PNat.gcd_dvd_left,PNat.gcd_dvd_right]
  · simp [e,Ne.symm e]

def mask (r s : ℕ+) (z : ℂ) := if r.Coprime s then z else 0

lemma Few.mask (hf : Few m B)
    (h : ∀ d, Cost (fun i j : Screen m d => T i.1 j.1) A) :
    Cost (fun i j => mask (m i) (m j) (T i j)) (A+B) := by
  refine hf.combine (fun d i j => mob d * T i j) (fun i j => ?_)
    (fun d => ((h d).mulLeft (fun _ => tab_mob _)).mono (by simp))
  rw [show Loom.mask (m i) (m j) (T i j) =
    (if (m i).Coprime (m j) then 1 else 0) * T i j by simp [Loom.mask],
    ← mob_dvs]
  refine listVia ((hasSum_fintype _).mul_right _) _ Subtype.val_injective ?_ ?_
  · intro d e
    have hd : d ∣ m i ∧ d ∣ m j := by_contra fun h => e (_root_.ite_eq_right h)
    exact ⟨⟨_,hd.1⟩,rfl⟩
  · intro d; simp [d.2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
