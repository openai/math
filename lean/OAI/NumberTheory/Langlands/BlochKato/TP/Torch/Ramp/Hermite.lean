module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Fit
import Mathlib.Algebra.Polynomial.Roots

/-!
# Hermite recovery estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Polynomial

variable {K : Type*} [Field K] {p q : K[X]} {d k l : ℕ} {x y : K}

variable {ι : Type*}

/-- List of centers each taken with a uniform multiplicity. -/
def repeatAll (xs : List K) (k : ℕ) : List K :=
  xs.flatMap (fun x => List.replicate k x)

section
omit [Field K]

theorem repeatAll_length (xs : List K) (k) : (repeatAll xs k).length = xs.length*k := by
  unfold repeatAll
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih]; simp [add_mul, add_comm]

theorem of_mem_repeatAll {xs : List K} (hx : x ∈ repeatAll xs k) : x ∈ xs := by
  obtain ⟨_,h,h'⟩ := List.mem_flatMap.mp hx
  exact (List.mem_replicate.mp h').2.symm ▸ h

theorem repeatAll_count [DecidableEq K] {xs : List K} (hx : x ∈ xs) (k) :
    k ≤ (repeatAll xs k).count x := by
  unfold repeatAll
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact (ih h).trans (Nat.le_add_left ..)

end

theorem Vanish.mono (hv : Vanish x k p) (le : d ≤ k) : Vanish x d p :=
  dvd_trans (pow_dvd_pow _ le) hv

theorem short_sum (s : Finset ι) (f : ι → K[X]) (h : ∀ i ∈ s, Short (f i) d) :
    Short (∑ i ∈ s, f i) d :=
  short_iff.mpr (fun n hn => by rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun i hi => (h i hi).coeff hn)

theorem Cost.bound_sum (v : Cost K) (s : Finset ι) (f : ι → K[X]) {a}
    (h : ∀ i ∈ s, v.Bound (f i) a) :
    v.Bound (∑ i ∈ s, f i) (a+s.card*v.w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.sum_empty, coeff_zero]
    exact v.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add_one, add_mul, one_mul,
      ← add_assoc]
    exact ((h _ (Finset.mem_insert_self ..)).mono
      (le_add_of_nonneg_right <| mul_nonneg (Nat.cast_nonneg _) v.w0)).add
      (ih (fun j hj => h j <| Finset.mem_insert_of_mem hj))

theorem Short.zero_of_vanish (s : Finset ι) (f : ι → K) (hf : Function.Injective f)
    (hs : Short p (s.card*k)) (hv : ∀ i ∈ s, Vanish (f i) k p) : p = 0 := by
  have hd : ∏ i ∈ s, (X-C (f i))^k ∣ p :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ ne =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hf.ne ne)).isUnit).pow) hv
  by_contra h
  apply (not_le_of_gt hs)
  simpa [degree_prod, degree_pow, degree_X_sub_C, ← mul_smul] using degree_le_of_dvd hd h

theorem fit_there_repeat (hne : x ≠ y) {ys} (hy : y ∈ ys) (k l) (p : K[X]) :
    Vanish y l (fit x k (repeatAll ys l) p) := by
  classical
  exact (fit_there hne ..).mono (repeatAll_count hy _)

theorem Cost.hermite (v : Cost K) (s : Finset ι) (f : ι → K) (hf : Function.Injective f)
    (hs : Short p (s.card*k)) {a b} (hb : 0 ≤ b)
    (hx : ∀ i ∈ s, v.allows (f i) b)
    (hc : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → v.allows (f i - f j)⁻¹ b)
    (hp : ∀ i ∈ s, ∀ n < k, v.allows ((taylor (f i) p).coeff n) a) :
    v.Bound p (a + (s.card*k)*(b+b+3*v.w) + s.card*v.w) := by
  classical
  let ys i := repeatAll ((s.erase i).toList.map f) k
  have len i (hi : i ∈ s) : k + (ys i).length = s.card*k := by
    rw [repeatAll_length, List.length_map, Finset.length_toList]
    conv_rhs => rw [← Finset.card_erase_add_one hi, add_mul, one_mul]
    exact add_comm ..
  let g i := fit (f i) k (ys i) p
  have eq : p = ∑ i ∈ s, g i := by
    rw [← sub_eq_zero]
    refine Short.zero_of_vanish s f hf (hs.sub (short_sum _ _ (fun i hi => by
      rw [← len i hi]; exact fit_short ..))) (fun i hi => ?_)
    rw [← Finset.add_sum_erase _ _ hi, ← sub_sub]
    refine dvd_sub (fit_here ..) (Finset.dvd_sum ?_)
    intro j hj
    obtain ⟨ne,_⟩ := Finset.mem_erase.mp hj
    exact fit_there_repeat (hf.ne ne)
      (List.mem_map_of_mem <| Finset.mem_toList.mpr <| Finset.mem_erase.mpr ⟨ne.symm,hi⟩) _ _ _
  rw [eq]
  refine v.bound_sum _ _ fun i hi => ?_
  rw [← Nat.cast_mul, ← len i hi, Nat.cast_add]
  refine fit_low (ys i) (hx i hi) hb hb ?_ (hp i hi)
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (of_mem_repeatAll hy)
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hj)
  exact hc i hi j hj ne

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
