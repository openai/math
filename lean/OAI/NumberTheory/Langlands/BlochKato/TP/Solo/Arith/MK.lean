module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Common
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp

/-!
# Solo separation via pigeonhole

Lift many labels of the local projection. Two lifts are close in entries
and after restriction to the real subspace. Use the number field to turn
their difference into a nonsingular square matrix. Concretely:

* Write n=p^h, A the first half of Twin, a=|A|, f=|J|>0,
  X=x restricted to A. Modulo n there are n^f distinct local rows
  uπ by splitness. Lift them to [0,n)^a. For z large and
  n≥z^(3a+2), pigeonhole lifts using bins of width n/z² here, and
  width z^(3a+1) after multiplying by X. Each coordinate's span is
  O(n), so these cost < z^3 and < n/z^(3a) bins per coordinate;
  their product across all coordinates is < n^f. Thus `short`
  gives a nonzero difference v with those bounds.
* Turn v into a matrix with rows v·L(bᵢ), for basis b. Nonzero
  determinant: right-kernel vector y implies v·L(y)=0 identifying y
  in the ring of integers, so L(y) singular, so y=0. Bounds degrade
  at most a factor z (for z large): on X use L(bᵢ)X=XPᵢ with fixed Pᵢ.
  Mod n each row is again in the local span by πL(bᵢ)=Qᵢπ.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith

open Matrix Filter NumberField Module

namespace MK

variable {A J : Type} [Fintype A] [Fintype J]
  {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]

private abbrev d (A : Type) [Fintype A] := 3 * Fintype.card A

/-! ### Pigeonhole -/

private lemma bins {S : Type} {z M n w : ℝ} (hM : 0 ≤ M) (hz : 2*M+1 < z)
    (hw : 0 < w) (hwn : w ≤ n)
    (f : S → ℝ) (hf : ∀ i, |f i| ≤ M*n) :
    ∃ k : ℕ, (k : ℝ) < z*n/w ∧ ∃ c : S → Fin k, ∀ i j, c i = c j → |f i - f j| ≤ w := by
  have hn := hw.trans_le hwn
  refine ⟨⌊2*M*n/w⌋₊ + 1, ?_, ?_⟩
  · push_cast
    calc
      _ ≤ 2*M*n/w + n/w :=
        add_le_add (Nat.floor_le (by positivity)) ((one_le_div hw).2 hwn)
      _ = (2*M+1)*n/w := by ring
      _ < _ := by gcongr
  let g i := (f i + M*n)/w
  have b i : 0 ≤ g i ∧ g i ≤ 2*M*n/w := by
    have H := abs_le.mp (hf i)
    exact ⟨div_nonneg (by linarith) hw.le, div_le_div_of_nonneg_right (by linarith) hw.le⟩
  refine ⟨fun i ↦ ⟨⌊g i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (b i).2)⟩, ?_⟩
  intro i j h
  have e : (⌊g i⌋₊ : ℝ) = ↑⌊g j⌋₊ := congrArg (Nat.cast ∘ Fin.val) h
  rw [← div_le_one hw, ← abs_of_pos hw, ← abs_div]
  have he : (f i - f j)/w = g i - g j := by dsimp [g]; ring
  rw [he, abs_le]
  constructor <;> linarith [Nat.floor_le (b i).1, Nat.floor_le (b j).1,
    Nat.lt_floor_add_one (g i), Nat.lt_floor_add_one (g j)]

private lemma close [Nonempty J] {z M n : ℝ} (hM : 0 ≤ M) (hz : 2*M+1 < z)
    (hn : z^(d A + 1) ≤ n)
    {S : Type} [Fintype S] (hc : (Fintype.card S : ℝ) = n^Fintype.card J)
    (f : S → A → ℝ) (g : S → J → ℝ)
    (hf : ∀ s i, |f s i| ≤ M*n)
    (hg : ∀ s i, |g s i| ≤ M*n) :
    ∃ s t, s ≠ t ∧ (∀ i, |f s i - f t i| ≤ n/z^2) ∧ (∀ i, |g s i - g t i| ≤ z^(d A+1)) := by
  classical
  have z1 : 1 ≤ z := by linarith
  have zp : 0 < z := zero_lt_one.trans_le z1
  have pn : 0 < n := lt_of_lt_of_le (by positivity) hn
  have lw : n/z^2 ≤ n := div_le_self pn.le (one_le_pow₀ z1)
  obtain ⟨k, hk, c, cc⟩ := bins hM hz (by positivity) lw (Function.uncurry f) (fun x ↦ hf _ _)
  obtain ⟨l, hl, r, cr⟩ := bins hM hz (by positivity) hn (Function.uncurry g) (fun x ↦ hg _ _)
  let paint s := (fun i ↦ c (s,i), fun i ↦ r (s,i))
  suffices H : ∃ s t, s ≠ t ∧ paint s = paint t by
    obtain ⟨s,t,h,e⟩ := H
    exact ⟨s,t,h,
      fun i ↦ cc (s,i) (t,i) (congrFun (congrArg Prod.fst e) i),
      fun i ↦ cr (s,i) (t,i) (congrFun (congrArg Prod.snd e) i)⟩
  apply Fintype.exists_ne_map_eq_of_card_lt
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← Nat.cast_lt (α := ℝ)]
  push_cast
  have j1 : 1 ≤ Fintype.card J := Fintype.card_pos
  calc
    _ ≤ (z^(d A))^(Fintype.card J) * (l : ℝ)^Fintype.card J := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (z^3)^Fintype.card A := by
          rw [show z*n/(n/z^2) = z^3 by field_simp] at hk
          gcongr
        _ = (z^(d A))^1 := by rw [pow_one, ← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ z1) j1
    _ < _ := by
      rw [← mul_pow, hc]
      refine pow_lt_pow_left₀ ?_ (by positivity) (Nat.ne_zero_of_lt j1)
      rw [pow_succ, show z*n/(z^(d A)*z) = n/z^(d A) by field_simp, lt_div_iff₀' (by positivity)] at hl
      exact hl

/-! ### Short row -/

private lemma bound (D : Matrix A J ℝ) :
    ∀ᶠ z : ℝ in atTop, ∀ {s : ℝ}, 0 ≤ s → ∀ {v : A → ℝ}, (∀ i, |v i| ≤ s) →
      ∀ j, |(v ᵥ* D) j| ≤ z * s := by
  filter_upwards [eventually_all.mpr (fun j ↦ eventually_ge_atTop (∑ i, |D i j|))]
    with z hz s hs v hv j
  calc
    _ ≤ ∑ i, |v i * D i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, s * |D i j| := Finset.sum_le_sum fun i _ ↦ by rw [abs_mul]; gcongr; apply hv
    _ ≤ _ := by rw [← Finset.mul_sum, mul_comm]; gcongr; apply hz

private def same (h : ℕ) (v w : A → ℤ_[p]) : Prop :=
  ∀ i, PadicInt.toZModPow h (v i) = PadicInt.toZModPow h (w i)

omit [Fintype J] in
private lemma same.vecMul (D : Matrix A J ℤ_[p]) {h : ℕ} {v w : A → ℤ_[p]} (e : same h v w) :
    same h (v ᵥ* D) (w ᵥ* D) := by
  intro i
  rw [RingHom.map_vecMul, RingHom.map_vecMul, show PadicInt.toZModPow h ∘ v = _ from funext e]
  rfl

private lemma short [DecidableEq J] [Nonempty J] (X : Matrix A J ℝ)
    (π : Matrix J A ℤ_[p]) (hr : ∃ B, π * B = (1 : Matrix J J ℤ_[p])) :
    ∀ᶠ z : ℝ in atTop, ∀ h : ℕ, z^(d A+1) ≤ (p:ℝ)^h →
      ∃ v : A → ℤ, ∃ u : J → ℤ_[p], v ≠ 0 ∧
        (∀ i, |(v i : ℝ)| ≤ (p:ℝ)^h / z^2) ∧
        (∀ i, |((Int.cast ∘ v) ᵥ* X) i| ≤ z^(d A+1)) ∧
        same h (Int.cast ∘ v) (u ᵥ* π) := by
  obtain ⟨B, eB⟩ := hr
  obtain ⟨M,hM,b⟩ := ((eventually_ge_atTop 1).and (bound X)).exists
  filter_upwards [eventually_gt_atTop (2*M+1)] with z hz h hn
  let S := J → ZMod (p^h)
  let u (s : S) (j : J) : ℤ_[p] := (s j).val
  let f (s : S) (i : A) : ℤ := (PadicInt.toZModPow h ((u s ᵥ* π) i)).val
  have ef s : same h (Int.cast ∘ f s) (u s ᵥ* π) := by intro; simp [f]
  have hf s i : |(f s i : ℝ)| ≤ (p:ℝ)^h := by
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast ZMod.val_lt _ |>.le
  have card : (Fintype.card S : ℝ) = ((p:ℝ)^h)^Fintype.card J := by simp [S]
  obtain ⟨s,t,ne,small,tiny⟩ := close (by linarith) hz hn card
    (fun s ↦ Int.cast ∘ f s) (fun s ↦ (Int.cast ∘ f s) ᵥ* X)
    (fun s i ↦ (hf s i).trans (le_mul_of_one_le_left (by positivity) hM))
    (fun s ↦ b (by positivity) (hf s))
  refine ⟨f s - f t, u s - u t, sub_ne_zero.mpr ?_, ?_, ?_, ?_⟩
  · intro hst
    have e : same h (u s ᵥ* π) (u t ᵥ* π) := fun i ↦ by rw [← ef s i, ← ef t i, hst]
    have e' := e.vecMul B
    rw [vecMul_vecMul, vecMul_vecMul, eB, vecMul_one, vecMul_one] at e'
    exact ne (funext fun j ↦ by simpa [u] using e' j)
  · simpa using small
  · rw [show (Int.cast ∘ (f s - f t) : A → ℝ) = (Int.cast ∘ f s) - (Int.cast ∘ f t)
      by ext; simp, sub_vecMul]
    exact tiny
  · intro i
    rw [sub_vecMul, Pi.sub_apply, map_sub, ← ef s i, ← ef t i]
    simp

/-! ### Spreading across rows -/

private def spread (v : Line E → ℤ) : Matrix (Line E) (Line E) ℤ :=
  .of fun i ↦ v ᵥ* L (RingOfIntegers.basis E i)

private lemma L_mul (x y : 𝓞 E) :
    L x *ᵥ (RingOfIntegers.basis E).equivFun y =
      (RingOfIntegers.basis E).equivFun (x * y) :=
  Algebra.leftMulMatrix_mulVec_repr (RingOfIntegers.basis E) x y

private lemma spread_det [DecidableEq (Line E)] (v : Line E → ℤ) (hv : v ≠ 0) :
    (spread v).det ≠ 0 := by
  let b := RingOfIntegers.basis E
  let e := b.equivFun
  have mul (x y : 𝓞 E) : L x *ᵥ e y = e (x * y) :=
    L_mul x y
  intro h
  obtain ⟨w,hw,hw'⟩ := exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨x,rfl⟩ := e.surjective w
  have annihilate : v ᵥ* L x = 0 := by
    funext i
    have ei : e (b i) = Pi.single i 1 := by
      ext j
      rw [Basis.equivFun_self, Pi.single_apply]
      simp only [eq_comm]
    rw [vecMul_apply, ← mulVec_single_one, ← ei, mul, mul_comm, ← mul, dotProduct_mulVec]
    exact congrFun hw' i
  have hx := exists_vecMul_eq_zero_iff.mp ⟨v, hv, annihilate⟩
  obtain ⟨w,ne,ker⟩ := exists_mulVec_eq_zero_iff.mpr hx
  obtain ⟨y,rfl⟩ := e.surjective w
  rw [mul, EmbeddingLike.map_eq_zero_iff, mul_eq_zero] at ker
  rcases ker with rfl|rfl
  · exact hw (map_zero _)
  · exact ne (map_zero _)

private lemma spread_map (R : Type) [Ring R] (v : Line E → ℤ) (i : Line E) :
    (spread v).map (Int.cast : ℤ → R) i =
      (Int.cast ∘ v) ᵥ* (L (RingOfIntegers.basis E i)).map Int.cast :=
  funext fun k ↦ (Int.castRingHom R).map_vecMul _ v k

end MK

open MK

public theorem resultMK : MKGoal := by
  intro E _ _ _ J _ _ _ p _ x π hx hp
  let X := pr ℝ E * x
  let b := RingOfIntegers.basis E
  choose P hP using hx.intertwine
  choose Q hQ using hp.intertwine
  refine ⟨Line E, inferInstance, inferInstance, Prod.mk 0, ?_⟩
  have proj : x.submatrix (Prod.mk 0) id = X := by
    ext i j
    simp [X, pr, mul_apply, Matrix.one_apply]
  rw [proj]
  refine ⟨hx.left, d (Line E) + 2, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), short X π hp.right,
    eventually_all.mpr (fun i ↦ bound (P (b i))),
    eventually_all.mpr (fun i ↦ bound ((L (b i)).map Int.cast))] with z z1 find pb lb h hn
  have zp : 0 < z := zero_lt_one.trans_le z1
  obtain ⟨v,u,hv,small,tiny,fit⟩ := find h
    (le_trans (pow_le_pow_right₀ z1 (Nat.le_succ _)) hn)
  refine ⟨spread v, spread_det v hv, fun i k ↦ ?_, fun i k ↦ ?_,
    .of (fun i ↦ u ᵥ* Q (b i)), fun i k ↦ ?_⟩
  · change |((spread v).map Int.cast i k : ℝ)| ≤ _
    rw [spread_map]
    exact (lb i (by positivity) small k).trans_eq (by field_simp)
  · change |(((spread v).map Int.cast i) ᵥ* X) k| ≤ _
    rw [spread_map, vecMul_vecMul, hP, ← vecMul_vecMul, pow_succ']
    exact pb i (by positivity) tiny k
  · rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    have e : same h ((spread v).map Int.cast i) (u ᵥ* Q (b i) ᵥ* π) := by
      rw [spread_map, vecMul_vecMul, ← hQ, ← vecMul_vecMul]
      exact fit.vecMul _
    rw [← Matrix.mul_assoc]
    exact e.vecMul (pr ℤ_[p] E) k

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith
