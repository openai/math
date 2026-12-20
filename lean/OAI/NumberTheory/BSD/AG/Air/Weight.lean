module
public import OAI.NumberTheory.BSD.AG.Air.Basic
public import OAI.NumberTheory.RankCircuits.EC.Weierstrass

/-!
# Weight filtration on the affine cubic

Weights index the basis x^i y^j (j ≤ 1). On smooth bases, filtration n
will identify sections of nΘ via evaluation on this chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Air
open RankCircuits.EC (Geo xpow ypow weight_eq Weight weights mem_weights card_weights)
open Module

variable {A B : Type*} [CommRing A] [CommRing B] {E : Geo}
local notation "S" => Air E A false

/-- Weight of x^i y^j. -/
def wt (i : ℕ × Bool) : ℕ := 2*i.1 + 3*i.2.toNat

lemma wt_ne_one (i : ℕ × Bool) : wt i ≠ 1 := by unfold wt; omega

def idx (n : ℕ) : ℕ × Bool := (xpow n, decide (ypow n ≠ 0))

lemma idx_eq (n : ℕ) : (idx n).1 = xpow n ∧ (idx n).2.toNat = ypow n := by
  refine ⟨rfl, ?_⟩
  have : ypow n < 2 := by unfold ypow; omega
  interval_cases h : ypow n <;> simp [idx,h]

lemma wt_idx {n : ℕ} (hn : n ≠ 1) : wt (idx n) = n := by
  rw [wt, (idx_eq n).1, (idx_eq n).2, weight_eq hn]

lemma wt_injective : Function.Injective wt := by
  rintro ⟨i, _|_⟩ ⟨j, _|_⟩ h <;> simp [wt] at * <;> omega

lemma idx_wt (i) : idx (wt i) = i :=
  wt_injective (wt_idx (wt_ne_one i))

/-- Weight-n monomial; zero in weight one. -/
def mon (n : ℕ) : S :=
  if n = 1 then 0 else basis (idx n)

lemma mon_eq {n : ℕ} (hn : n ≠ 1) :
    mon n = (x : S)^(xpow n) * y^(ypow n) := by
  rw [mon, ite_eq_right hn, basis_apply, (idx_eq n).1, (idx_eq n).2]

lemma mon_wt (i) : mon (wt i) = (basis i : S) := by
  rw [mon, ite_eq_right (wt_ne_one i), idx_wt]

@[simp] lemma mon_zero : (mon 0 : S) = 1 := by rw [mon_eq] <;> simp [xpow, ypow]
@[simp] lemma mon_one : (mon 1 : S) = 0 := by simp [mon]
lemma mon_two : (mon 2 : S) = x := by rw [mon_eq] <;> norm_num [xpow, ypow]
lemma mon_three : (mon 3 : S) = y := by rw [mon_eq] <;> norm_num [xpow, ypow]

lemma map_mon (f : A →+* B) (n : ℕ) : map f (mon n : S) = mon n := by
  by_cases h : n = 1
  · simp [h]
  · simp [mon_eq h]

def wtCoeff (n : ℕ) : S →ₗ[A] A :=
  if n = 1 then 0 else basis.coord (idx n)

lemma wtCoeff_eq {n : ℕ} (hn : n ≠ 1) (s : S) :
    wtCoeff n s = basis.repr s (idx n) := by
  rw [wtCoeff, ite_eq_right hn]
  rfl

@[simp] lemma wtCoeff_one : (wtCoeff 1 : S →ₗ[A] A) = 0 := by simp [wtCoeff]

lemma wtCoeff_wt (i) (s : S) : wtCoeff (wt i) s = basis.repr s i := by
  rw [wtCoeff_eq (wt_ne_one i), idx_wt]

lemma wt_ext {s t : S} (h : ∀ n, wtCoeff n s = wtCoeff n t) : s = t :=
  basis.repr.injective (Finsupp.ext fun i => by rw [← wtCoeff_wt, ← wtCoeff_wt, h])

lemma wtCoeff_mon {m : ℕ} (hm : m ≠ 1) (n : ℕ) :
    wtCoeff n (mon m : S) = if m = n then 1 else 0 := by
  by_cases hn : n = 1
  · simp [hn, hm]
  · rw [mon, ite_eq_right hm, wtCoeff_eq hn, Basis.repr_self, Finsupp.single_apply]
    have : idx m = idx n ↔ m = n := ⟨fun h => by rw [← wt_idx hm, h, wt_idx hn], by rintro rfl; rfl⟩
    simp only [this]

lemma wtCoeff_mon_of_ne {m n : ℕ} (hne : m ≠ n) : wtCoeff n (mon m : S) = 0 := by
  by_cases hm : m = 1
  · simp [hm]
  · simp [wtCoeff_mon hm, hne]

lemma wtCoeff_map (f : A →+* B) (n : ℕ) (s : S) :
    wtCoeff n (map f s) = f (wtCoeff n s) := by
  by_cases hn : n = 1
  · simp [hn]
  · rw [wtCoeff_eq hn, wtCoeff_eq hn, repr_map]

/-- The submodule of elements with weight at most n. -/
def filtration (E : Geo) (A : Type*) [CommRing A] (n : ℕ) : Submodule A (Air E A false) where
  carrier := {s | ∀ i, n < i → wtCoeff i s = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hs ht i hi := by rw [map_add, hs i hi, ht i hi, add_zero]
  smul_mem' a _ hs i hi := by rw [map_smul, hs i hi, smul_zero]

def Wt (s : S) (n : ℕ) : Prop := s ∈ filtration E A n

variable {s t : Air E A false} {m n : ℕ}

lemma wt_iff : Wt s n ↔ ∀ i, n < i → wtCoeff i s = 0 := Iff.rfl

lemma Wt.coeff (hs : Wt s n) (i) (hi : n < i) : wtCoeff i s = 0 := wt_iff.mp hs i hi

lemma wt_zero : Wt (0 : S) n := Submodule.zero_mem _

lemma Wt.add (hs : Wt s n) (ht : Wt t n) : Wt (s+t) n :=
  (filtration _ _ n).add_mem hs ht

lemma Wt.sub (hs : Wt s n) (ht : Wt t n) : Wt (s-t) n :=
  (filtration _ _ n).sub_mem hs ht

lemma Wt.neg (hs : Wt s n) : Wt (-s) n := (filtration _ _ n).neg_mem hs

lemma Wt.smul (hs : Wt s n) (a : A) : Wt (a • s) n :=
  (filtration _ _ n).smul_mem a hs

lemma Wt.mono (hs : Wt s m) (hle : m ≤ n) : Wt s n :=
  wt_iff.mpr fun i hi => hs.coeff i (hle.trans_lt hi)

lemma filtration_mono (hle : m ≤ n) : filtration E A m ≤ filtration E A n :=
  fun _ hs => Wt.mono hs hle

lemma Wt.map (hs : Wt s n) (f : A →+* B) : Wt (map f s) n :=
  wt_iff.mpr fun i hi => by rw [wtCoeff_map, hs.coeff i hi, map_zero]

lemma wt_sum {ι : Type*} (f : ι → S) (J : Finset ι)
    (hf : ∀ j ∈ J, Wt (f j) n) : Wt (∑ j ∈ J, f j) n :=
  (filtration _ _ n).sum_mem hf

lemma wt_mon (n) : Wt (mon n : S) n :=
  wt_iff.mpr fun _ hi => wtCoeff_mon_of_ne hi.ne

lemma wt_one : Wt (1 : S) 0 := by rw [← mon_zero]; apply wt_mon
lemma wt_x : Wt (x : S) 2 := by rw [← mon_two]; apply wt_mon
lemma wt_y : Wt (y : S) 3 := by rw [← mon_three]; apply wt_mon

lemma wt_algebraMap (a : A) : Wt (algebraMap A S a) 0 := by
  simpa [Algebra.smul_def] using (wt_one (E := E)).smul a

lemma wt_exists (s : S) : ∃ n, Wt s n := by
  induction s using mon_induction with
  | mon m j =>
    use wt (m,j)
    simpa only [mon_wt, basis_apply] using wt_mon (E := E) (A := A) (wt (m,j))
  | add a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨max i j, (hi.mono (le_max_left ..)).add (hj.mono (le_max_right ..))⟩
  | smul a b hb =>
    obtain ⟨i,hi⟩ := hb
    exact ⟨i, hi.smul _⟩

/-- Projection to the filtered piece, regarded as an endomorphism. -/
def trunc (n : ℕ) : S →ₗ[A] S :=
  ∑ i ∈ weights n, (wtCoeff i).smulRight (mon i)

lemma trunc_apply (s : S) (n : ℕ) :
    trunc n s = ∑ i ∈ weights n, wtCoeff i s • mon i := by simp [trunc]

lemma wt_trunc (s : S) (n : ℕ) : Wt (trunc n s) n := by
  rw [trunc_apply]
  exact wt_sum _ _ fun i hi => ((wt_mon i).mono (mem_weights.mp hi).1).smul _

lemma coeff_trunc_le (s : S) {i : ℕ} (hi : i ≤ n) :
    wtCoeff i (trunc n s) = wtCoeff i s := by
  by_cases h : i = 1
  · simp [h]
  rw [trunc_apply, map_sum, Finset.sum_eq_single_of_mem i (mem_weights.mpr ⟨hi,h⟩)]
  · rw [map_smul, wtCoeff_mon h, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hne
    rw [map_smul, wtCoeff_mon_of_ne hne, smul_zero]

lemma coeff_trunc (s : S) (i n : ℕ) :
    wtCoeff i (trunc n s) = if i ≤ n then wtCoeff i s else 0 := by
  split
  · exact coeff_trunc_le s ‹_›
  · exact (wt_trunc s n).coeff _ (by omega)

lemma Wt.trunc (hs : Wt s n) : trunc n s = s := by
  apply wt_ext; intro i
  rw [coeff_trunc]
  split
  · rfl
  · exact (hs.coeff _ (by omega)).symm

lemma map_trunc (f : A →+* B) (s : S) (n : ℕ) :
    map f (trunc n s) = trunc n (map f s) := by
  simp [trunc_apply, map_mon, wtCoeff_map]

/-- Weight-bounded induction through monomials. -/
@[elab_as_elim]
lemma wt_induction {P : S → Prop} {s : S} (hs : Wt s n)
    (zero : P 0)
    (mon : ∀ i, i ≤ n → i ≠ 1 → P (mon i))
    (add : ∀ s t, P s → P t → P (s+t))
    (smul : ∀ (a : A) s, P s → P (a • s)) : P s := by
  rw [← hs.trunc, trunc_apply]
  exact Finset.sum_induction _ _ add zero fun i hi =>
    smul _ _ (mon i (mem_weights.mp hi).1 (mem_weights.mp hi).2)

private lemma mon_mul_high_wt (i j : ℕ × Bool) {k}
    (hk : wt i + wt j ≤ k) :
    wtCoeff k (mon (wt i) * mon (wt j) : S) =
    wtCoeff k (mon (wt i + wt j) : S) := by
  by_cases h : i.2 = true ∧ j.2 = true
  · obtain ⟨i,b⟩ := i
    obtain ⟨j,c⟩ := j
    change b = true ∧ c = true at h
    obtain ⟨rfl,rfl⟩ := h
    rw [show wt (i,true)+wt (j,true) = wt (i+j+3,false) from by simp [wt]; omega] at hk ⊢
    have hm : (mon (wt (i,true)) * mon (wt (j,true)) : S) =
        mon (wt (i+j+3,false)) + (E.a : A) • mon (wt (i+j+1,false)) +
        (E.b : A) • mon (wt (i+j,false)) := by
      simp [mon_wt,basis_apply,Algebra.smul_def]
      linear_combination (norm := (simp only [curve]; ring)) (x^(i+j)) * equation (A := A) (E := E) (r := false)
    have ha : wt (i+j+1,false) ≠ k := by simp [wt] at hk ⊢; omega
    have hb : wt (i+j,false) ≠ k := by simp [wt] at hk ⊢; omega
    rw [hm, map_add, map_add, map_smul, map_smul,
      wtCoeff_mon_of_ne ha, wtCoeff_mon_of_ne hb, smul_zero, smul_zero, add_zero, add_zero]
  have he : (i.2 || j.2).toNat = i.2.toNat + j.2.toNat := by
    rcases i with ⟨_, _|_⟩ <;> rcases j with ⟨_, _|_⟩ <;> simp_all
  rw [show wt i + wt j = wt (i.1+j.1,i.2 || j.2) by simp only [wt,he]; omega]
  congr 1
  rw [mon_wt, mon_wt, mon_wt, basis_apply, basis_apply, basis_apply]
  simp only [he, pow_add]
  ring

lemma Wt.coeff_mul (hs : Wt s m) (ht : Wt t n) :
    wtCoeff (m+n) (s*t) = wtCoeff m s * wtCoeff n t := by
  refine wt_induction hs ?_ ?_ ?_ ?_
  · simp
  · intro i hi hi'
    refine wt_induction ht ?_ ?_ ?_ ?_
    · simp
    · intro j hj hj'
      have hk : wt (idx i) + wt (idx j) ≤ m+n := by
        rw [wt_idx hi', wt_idx hj']
        omega
      have he := mon_mul_high_wt (E := E) (A := A) _ _ hk
      rw [wt_idx hi', wt_idx hj'] at he
      rw [he, wtCoeff_mon hi', wtCoeff_mon hj',
        wtCoeff_mon (show i+j ≠ 1 by omega)]
      split_ifs <;> try omega
      all_goals simp
    · intro a b ha hb
      rw [mul_add, map_add, map_add, ha, hb, mul_add]
    · intro a b hb
      rw [mul_smul_comm, map_smul, map_smul, hb, mul_smul_comm]
  · intro a b ha hb
    rw [add_mul, map_add, map_add, ha, hb, add_mul]
  · intro a b hb
    rw [smul_mul_assoc, map_smul, map_smul, hb, smul_mul_assoc]

lemma Wt.mul (hs : Wt s m) (ht : Wt t n) : Wt (s*t) (m+n) := by
  rw [wt_iff]
  intro i hi
  have hs' := hs.mono (show m ≤ i-n by omega)
  have h := hs'.coeff_mul ht
  rw [Nat.sub_add_cancel (show n ≤ i by omega), hs.coeff (i-n) (by omega), zero_mul] at h
  exact h

lemma Wt.pow (hs : Wt s n) (e : ℕ) : Wt (s^e) (n*e) := by
  induction e with
  | zero => simpa using wt_one (E := E) (A := A)
  | succ e h => rw [pow_succ, Nat.mul_succ]; exact h.mul hs

lemma coeff_zero_one : wtCoeff 0 (1 : S) = 1 := by
  rw [← mon_zero, wtCoeff_mon (by decide), ite_eq_left rfl]

lemma coeff_two_x : wtCoeff 2 (x : S) = 1 := by
  rw [← mon_two, wtCoeff_mon (by decide), ite_eq_left rfl]

lemma coeff_three_y : wtCoeff 3 (y : S) = 1 := by
  rw [← mon_three, wtCoeff_mon (by decide), ite_eq_left rfl]

lemma Wt.coeff_pow (hs : Wt s n) (e : ℕ) :
    wtCoeff (n*e) (s^e) = (wtCoeff n s)^e := by
  induction e with
  | zero => simpa using coeff_zero_one (E := E) (A := A)
  | succ e h => rw [pow_succ, Nat.mul_succ, (hs.pow e).coeff_mul hs, h, pow_succ]

/-! ### Filtered pieces, with finite bases -/

def incl (n : ℕ) (s : S) (hs : Wt s n) : filtration E A n := ⟨s,hs⟩

def coeffEquiv (E : Geo) (A : Type*) [CommRing A] (n : ℕ) :
    filtration E A n ≃ₗ[A] (Weight n → A) where
  toFun s i := wtCoeff i s.val
  map_add' s t := funext fun i => map_add (wtCoeff i.val) _ _
  map_smul' a s := funext fun i => map_smul (wtCoeff i.val) a _
  invFun c := incl n (∑ i, c i • mon i.val)
    (wt_sum _ _ fun i _ => ((wt_mon _).mono (mem_weights.mp i.property).1).smul _)
  left_inv s := by
    apply Subtype.ext
    have hs : Wt s.val n := s.property
    change (∑ i : Weight n, wtCoeff i s.val • mon i.val) = s.val
    have hh := hs.trunc
    rw [trunc_apply, ← Finset.sum_attach] at hh
    exact hh
  right_inv c := by
    funext i
    change wtCoeff i (∑ j, c j • (mon j.val : Air E A false)) = c i
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [map_smul, wtCoeff_mon (mem_weights.mp i.property).2, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j _ hne
      rw [map_smul, wtCoeff_mon_of_ne (fun h => hne (Subtype.ext h)), smul_zero]

def weightBasis (E : Geo) (A : Type*) [CommRing A] (n : ℕ) :
    Basis (Weight n) A (filtration E A n) :=
  Basis.ofEquivFun (coeffEquiv E A n)

lemma weightBasis_repr (s : filtration E A n) (i : Weight n) :
    (weightBasis E A n).repr s i = wtCoeff i s.val := rfl

lemma weightBasis_apply (i : Weight n) :
    (weightBasis E A n i).val = mon i := by
  obtain ⟨hi,hne⟩ := mem_weights.mp i.property
  have he : weightBasis E A n i = incl n (mon i) ((wt_mon _).mono hi) := by
    apply (weightBasis E A n).repr.injective
    rw [Basis.repr_self]
    ext j
    rw [Finsupp.single_apply, weightBasis_repr]
    change (if i = j then 1 else 0) = wtCoeff j (mon i : S)
    rw [wtCoeff_mon hne]
    simp only [Subtype.ext_iff]

  exact congrArg Subtype.val he

instance : Module.Free A (filtration E A n) :=
  Module.Free.of_basis (weightBasis E A n)

instance : Module.Finite A (filtration E A n) :=
  Module.Finite.of_basis (weightBasis E A n)

lemma filtration_finrank [Nontrivial A] (hn : 0 < n) :
    Module.finrank A (filtration E A n) = n := by
  rw [finrank_eq_card_basis (weightBasis E A n)]
  simp [Weight, card_weights hn]

end OAI.NumberTheory.BSD.AG.Air
