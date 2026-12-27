module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Ridge


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Game

open Complex Finset

abbrev Table := ℕ → ℕ → ℂ
abbrev Action := ℕ → ℂ

def Box (H : ℝ) : Set Action :=
  {x | ∀ i, |(x i).re| ≤ H^2 ∧ |(x i).im| ≤ H^2}

def vec (n : ℕ) (x : Action) (i : ℕ) := if i = n then (1:ℂ) else x i

def row (n : ℕ) (A : Table) (x : Action) (i : ℕ) :=
  ∑ j ∈ range (n+1), A i j * vec n x j

def pay (n : ℕ) (A : Table) (x y : Action) : ℝ :=
  (∑ i ∈ range (n+1), row n A x i * vec n y i).re

def tax (z : ℂ) : ℝ := |z.re| + |z.im|

def spread (H : ℝ) (n : ℕ) (A : Table) (x : Action) : ℝ :=
  H^2 * ∑ i ∈ range n, tax (row n A x i)

def floorPay (H : ℝ) (n : ℕ) (A : Table) (x : Action) : ℝ :=
  (row n A x n).re - spread H n A x

def level (H : ℝ) (n : ℕ) (A : Table) : ℝ :=
  sSup (floorPay H n A '' Box H)

structure MaxMin {α : Type*} (D : Set α) (p : α → α → ℝ) (m : ℝ) : Prop where
  attain : ∃ x ∈ D, ∀ y ∈ D, m ≤ p x y
  upper : ∀ x ∈ D, ∃ y ∈ D, p x y ≤ m

variable {H : ℝ} {n : ℕ} {A B : Table} {x y : Action}

lemma mem_box (h : ∀ i, ‖x i‖ ≤ H^2) : x ∈ Box H :=
  fun i => ⟨(abs_re_le_norm _).trans (h i), (abs_im_le_norm _).trans (h i)⟩

lemma zero_box : 0 ∈ Box H := mem_box (by simp [sq_nonneg])

lemma box_size (hx : x ∈ Box H) (i) : ‖x i‖ ≤ 2 * H^2 :=
  (norm_le_abs_re_add_abs_im _).trans (by linarith [(hx i).1,(hx i).2])

private lemma compact_box : IsCompact (Box H) := by
  have hc : IsClosed {z : ℂ | |z.re| ≤ H^2 ∧ |z.im| ≤ H^2} :=
    (isClosed_le continuous_re.abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const)
  unfold Box
  rw [_root_.Set.ofPred_forall]
  refine (isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) (2*H^2))).of_isClosed_subset
    (isClosed_iInter (fun i => hc.preimage
      (continuous_apply i : Continuous (fun x : Action => x i)))) (fun x hx i _ => ?_)
  rw [Set.mem_iInter] at hx
  exact mem_closedBall_zero_iff.mpr (box_size hx i)

private lemma vec_sum (n : ℕ) (x : Action) (f : ℕ → ℂ) :
    ∑ i ∈ range (n+1), f i * vec n x i =
      (∑ i ∈ range n, f i * x i) + f n := by
  rw [sum_range_succ, vec, _root_.ite_eq_left rfl, mul_one]
  congr 1
  exact sum_congr rfl (fun i hi => by rw [vec, _root_.ite_eq_right (mem_range.mp hi).ne])

lemma symmetric (hs : ∀ i j, A i j = A j i) : pay n A x y = pay n A y x := by
  simp only [pay, row, sum_mul]
  rw [sum_comm]
  exact congrArg re (sum_congr rfl (fun j _ => sum_congr rfl
    (fun i _ => by rw [hs i j]; ring)))

private lemma pay_zero : pay n A x 0 = (row n A x n).re := by
  rw [pay, vec_sum]
  simp

private lemma deviation (hy : y ∈ Box H) :
    |pay n A x y - (row n A x n).re| ≤ spread H n A x := by
  rw [pay, vec_sum, add_re, add_sub_cancel_right, re_sum, spread, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _ => ?_))
  rw [mul_re]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, tax, mul_comm (H^2), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hy i).1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hy i).2 (abs_nonneg _))

lemma floor_le (hy : y ∈ Box H) : floorPay H n A x ≤ pay n A x y := by
  unfold floorPay
  linarith [(abs_le.mp (deviation (n := n) (A := A) (x := x) hy)).1]

lemma pay_high (hy : y ∈ Box H) :
    pay n A x y ≤ floorPay H n A x + 2 * spread H n A x := by
  unfold floorPay
  linarith [(abs_le.mp (deviation (n := n) (A := A) (x := x) hy)).2]

lemma floor_eq : ∃ y ∈ Box H, pay n A x y = floorPay H n A x := by
  let r := row n A x
  let sg (t : ℝ) := if 0 ≤ t then H^2 else -(H^2)
  have eq (t) : t * sg t = H^2 * |t| := by
    unfold sg
    split
    · rw [abs_of_nonneg ‹_›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹_›)]; ring
  have b (t) : |sg t| ≤ H^2 := by unfold sg; split <;> simp [abs_of_nonneg (sq_nonneg H)]
  refine ⟨fun i => ⟨-sg (r i).re, sg (r i).im⟩,
    fun i => ⟨(abs_neg _).trans_le (b _), b _⟩, ?_⟩
  rw [pay, vec_sum, add_re, re_sum, floorPay, sub_eq_neg_add,
    spread, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_re]
  change (r i).re * -sg (r i).re - (r i).im * sg (r i).im = -(H^2 * tax (r i))
  rw [mul_neg, eq, eq, tax]
  ring

theorem maximum : IsGreatest (floorPay H n A '' Box H) (level H n A) := by
  have v (i : ℕ) : Continuous (fun x : Action => vec n x i) := by
    unfold vec; split <;> fun_prop
  have c : Continuous (floorPay H n A) := by
    unfold floorPay spread tax row
    fun_prop
  obtain ⟨u,hu,hm⟩ := compact_box.exists_isMaxOn ⟨0,zero_box⟩ c.continuousOn
  have h : IsGreatest (floorPay H n A '' Box H) (floorPay H n A u) :=
    ⟨⟨u,hu,rfl⟩, by rintro _ ⟨v,hv,rfl⟩; exact hm hv⟩
  rwa [level, h.csSup_eq]

theorem level_value (H : ℝ) (n : ℕ) (A : Table) : MaxMin (Box H) (pay n A) (level H n A) where
  attain := by
    obtain ⟨x,hx,e⟩ := (maximum (H := H) (n := n) (A := A)).1
    exact ⟨x,hx,fun y hy => by rw [← e]; exact floor_le hy⟩
  upper x hx := by
    obtain ⟨y,hy,e⟩ := floor_eq (H := H) (n := n) (A := A) (x := x)
    exact ⟨y,hy,e.trans_le (maximum.2 ⟨x,hx,rfl⟩)⟩

namespace MaxMin

variable {α : Type*} {D : Set α} {p q : α → α → ℝ} {m l e a : ℝ}

private lemma le (hp : MaxMin D p m) (hq : MaxMin D q l)
    (h : ∀ x ∈ D, ∀ y ∈ D, p x y - q x y ≤ e) : m - l ≤ e := by
  obtain ⟨x,hx,i⟩ := hp.attain
  obtain ⟨y,hy,j⟩ := hq.upper x hx
  exact (sub_le_sub (i y hy) j).trans (h x hx y hy)

theorem near (hp : MaxMin D p m) (hq : MaxMin D q l)
    (h : ∀ x ∈ D, ∀ y ∈ D, |p x y - q x y| ≤ e) : |m - l| ≤ e :=
  abs_sub_le_iff.mpr
    ⟨hp.le hq (fun x hx y hy => (abs_sub_le_iff.mp (h x hx y hy)).1),
     hq.le hp (fun x hx y hy => (abs_sub_le_iff.mp (h x hx y hy)).2)⟩

theorem forced (hp : MaxMin D p m) (hs : ∀ x y, p x y = p y x)
    {u : α} (hu : u ∈ D) (h : ∀ y ∈ D, |p u y - a| ≤ e) : |m - a| ≤ e := by
  obtain ⟨x,hx,i⟩ := hp.attain
  obtain ⟨y,hy,j⟩ := hp.upper u hu
  have k := i u hu
  rw [hs] at k
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (h y hy)).1]
  · linarith [(abs_le.mp (h x hx)).2]

/-- Also gives the value for the families game. -/
theorem average {P : ℕ → α → α → ℝ} {M : ℕ → ℝ}
    (h : ∀ i, MaxMin D (P i) (M i)) (N : ℕ) :
    MaxMin {x : ℕ → α | ∀ i, x i ∈ D}
      (fun x y => (∑ i ∈ range N, P i (x i) (y i)) / N)
      ((∑ i ∈ range N, M i) / N) where
  attain := by
    choose x hx g using fun i => (h i).attain
    exact ⟨x,hx,fun y hy => div_le_div_of_nonneg_right
      (sum_le_sum (fun i _ => g i (y i) (hy i))) (by positivity)⟩
  upper x hx := by
    choose y hy g using fun i => (h i).upper (x i) (hx i)
    exact ⟨y,hy,div_le_div_of_nonneg_right (sum_le_sum (fun i _ => g i)) (by positivity)⟩

end MaxMin

lemma vec_size (hH : 2 ≤ H) (hx : x ∈ Box H) (n i : ℕ) :
    ‖vec n x i‖ ≤ H^3 := by
  unfold vec
  split
  · rw [norm_one]; exact one_le_pow₀ (by linarith)
  · rw [pow_succ']
    exact (box_size hx i).trans (mul_le_mul_of_nonneg_right hH (sq_nonneg _))

lemma pay_close (hH : 2 ≤ H) (hn : n+1 ≤ H)
    (h : ∀ i j, ‖A i j - B i j‖ ≤ 1/H^40) (hx : x ∈ Box H) (hy : y ∈ Box H) :
    |pay n A x y - pay n B x y| ≤ 1/H^32 := by
  have hp : 0 < H := by linarith
  simp only [pay, row, sum_mul, ← sub_re, ← sum_sub_distrib, ← sub_mul]
  apply (abs_re_le_norm _).trans
  let M := 1/H^40 * H^3 * H^3
  refine (norm_sum_le_of_le _ (n := fun _ => H * M) (fun i _ => ?_)).trans ?_
  · refine (norm_sum_le_of_le _ (n := fun _ => M) (fun j _ => ?_)).trans ?_
    · rw [norm_mul, norm_mul]
      unfold M
      gcongr
      · exact h i j
      · exact vec_size hH hx ..
      · exact vec_size hH hy ..
    · simpa using mul_le_mul_of_nonneg_right hn (show 0 ≤ M by unfold M; positivity)
  · simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    unfold M
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    exact le_of_eq (by field_simp)

lemma tax_low (z : ℂ) : ‖z‖ ≤ tax z := norm_le_abs_re_add_abs_im _

private lemma tax_high (z : ℂ) : tax z ≤ 2 * ‖z‖ := by
  rw [two_mul]
  exact add_le_add (abs_re_le_norm _) (abs_im_le_norm _)

lemma spread_small {a e : ℝ} (h : ∀ y ∈ Box H, |pay n A x y - a| ≤ e) :
    spread H n A x ≤ 2 * e := by
  obtain ⟨y,hy,i⟩ := floor_eq (H := H) (n := n) (A := A) (x := x)
  have j := (abs_le.mp (h y hy)).1
  rw [i, floorPay] at j
  have k := (abs_le.mp (h 0 zero_box)).2
  rw [pay_zero] at k
  linarith

lemma bracket (hs : ∀ i j, A i j = A j i) (hx : x ∈ Box H) :
    floorPay H n A x ≤ level H n A ∧
      level H n A ≤ floorPay H n A x + 2 * spread H n A x := by
  obtain ⟨y,hy,i⟩ := (level_value H n A).attain
  have h := i x hx
  rw [symmetric hs] at h
  exact ⟨maximum.2 ⟨x,hx,rfl⟩, h.trans (pay_high hy)⟩

open FP

def strategy (H : ℝ) (n : ℕ) (A : Table) (j : ℕ) :=
  if j < n then ridge n n (1/H^20) A (fun i => -A i n) j else 0

def solve (H : ℝ) (n : ℕ) (A : Table) :=
  floorPay H n A (strategy H n A)

theorem strategy_ok (hH : 2 ≤ H) (hn : n ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ H) (hr : spread H n A x ≤ 1/H^19) :
    strategy H n A ∈ Box H ∧ 2 * spread H n A (strategy H n A) ≤ 1/H^13 := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have h (i : ℕ) (hi : i < n) : ‖row n A x i‖ ≤ 1/H^19 := by
    refine le_trans ?_ hr
    rw [spread]
    refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1 (n:=2))).trans ?_
    exact mul_le_mul_of_nonneg_left ((tax_low _).trans
      (single_le_sum (fun j _ => (norm_nonneg _).trans (tax_low _))
        (mem_range.mpr hi))) (sq_nonneg _)
  let b i := -A i n
  obtain ⟨fit,size⟩ := ridge_fits (A := A) (y := b) (v := x) (c := 1/H^20) (b := 1/H^19)
    (n := n) (m := n) (by positivity) (by positivity) hp.le (by nlinarith)
    (fun i hi => by simpa [row, vec_sum, b] using h i hi)
    (fun i _ => (mul_le_mul_of_nonneg_left (hx i) (by positivity)).trans
      (le_of_eq (by field_simp)))
  constructor
  · refine mem_box (fun j => ?_)
    rw [strategy]
    split
    · exact le_of_mul_le_mul_left ((size j ‹_›).trans (le_of_eq (by field_simp)))
        (by positivity)
    rw [norm_zero]
    positivity
  have r (i : ℕ) (hi : i < n) :
      ‖row n A (strategy H n A) i‖ ≤ H * (1 / H^19) := by
    rw [row, vec_sum, sum_congr (g := fun j => A i j * ridge n n (1/H^20) A b j) rfl
      (fun j hj => by rw [strategy, _root_.ite_eq_left (mem_range.mp hj)])]
    simpa [b] using fit i hi
  have t := sum_le_sum (s := range n) (fun i hi => (tax_high _).trans
    (mul_le_mul_of_nonneg_left (r i (mem_range.mp hi)) (by norm_num)))
  rw [sum_const, card_range, nsmul_eq_mul] at t
  have k := t.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [spread, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left k (by positivity)).trans ?_
  field_simp
  nlinarith

/-- Solver error, allowing an entrywise rationalization (A exact, B close). -/
theorem solve_near (hH : 2 ≤ H) (hn : n+1 ≤ H) (hs : ∀ i j, B i j = B j i)
    (h : ∀ i j, ‖B i j - A i j‖ ≤ 1/H^40) {a : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ H) (hr : ∀ y ∈ Box H, |pay n A x y - a| ≤ 1/H^32) :
    |solve H n B - level H n A| ≤ 1/H^12 := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have c {x y} (hx : x ∈ Box H) (hy : y ∈ Box H) := pay_close hH hn h hx hy
  have l := (level_value H n B).near (level_value H n A) (fun _ i _ j => c i j)
  have hv : x ∈ Box H := mem_box (fun i => (hx i).trans (by nlinarith))
  have d := spread_small (fun y hy =>
    (abs_sub_le ..).trans (add_le_add (c hv hy) (hr y hy)))
  have dt : spread H n B x ≤ 1/H^19 := by
    apply d.trans
    field_simp
    exact (show 2*(1+1) ≤ H^2 by nlinarith).trans (pow_le_pow_right₀ h1 (by decide))
  obtain ⟨hb,hf⟩ := strategy_ok hH (by linarith) hx dt
  have err : |solve H n B - level H n B| ≤ 1/H^13 := by
    obtain ⟨u,v⟩ := bracket (n := n) hs hb
    rw [solve, abs_of_nonpos (sub_nonpos.mpr u)]
    linarith
  have ll := l.trans (one_div_le_one_div_of_le (pow_pos hp 13)
    (pow_le_pow_right₀ h1 (by decide)))
  apply (abs_sub_le ..).trans
  refine (add_le_add err ll).trans ?_
  field_simp
  linarith

section

variable {α : Type} [Code α] {N j : α → ℕ} {b : α → Table} {r : α → ℝ}

@[fun_prop] lemma strategy_F (hr : FR r) (hn : F N)
    (hb : FC (fun x : α × ℕ × ℕ => b x.1 x.2.1 x.2.2)) (hj : F j) :
    FC (fun x => strategy (r x) (N x) (b x) (j x)) := by
  unfold strategy
  with_reducible_and_instances fun_prop

@[fun_prop] lemma solve_F (hr : FR r) (hn : F N)
    (hb : FC (fun x : α × ℕ × ℕ => b x.1 x.2.1 x.2.2)) :
    FR (fun x => solve (r x) (N x) (b x)) := by
  unfold solve floorPay spread tax row vec
  with_reducible_and_instances fun_prop

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Game
