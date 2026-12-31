module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Book
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Finite extraction proof
-/

noncomputable section

/-! Splittings of slot products. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Slots
open Tensor

variable {X α β γ δ : Type}

theorem full_single (x : X) (s : α → ℝ) : (single x s).fmt.IsFull := by
  intro y i j
  by_cases h : y = x
  · subst y
    exact ⟨i, Format.eqAt_refl ..,
      fun z hz => (Format.single_eqAt ..).mpr fun he => (hz he).elim⟩
  · exact ⟨j, (Format.single_eqAt ..).mpr (fun he => (h he).elim), fun _ _ => Format.eqAt_refl ..⟩

theorem full_prod {A : Slots X α} {B : Slots X β}
    (ha : A.fmt.IsFull) (hb : B.fmt.IsFull) : (A.prod B).fmt.IsFull := by
  intro y i j
  obtain ⟨a, h₁, h₂⟩ := ha y i.1 j.1
  obtain ⟨b, h₃, h₄⟩ := hb y i.2 j.2
  exact ⟨(a,b), ⟨h₁,h₃⟩, fun z hz => ⟨h₂ z hz, h₄ z hz⟩⟩

theorem full_pi [Fintype α] {τ : α → Type} {A : ∀ i, Slots X (τ i)}
    (ha : ∀ i, (A i).fmt.IsFull) : (pi A).fmt.IsFull := by
  intro y i j
  have h := fun a => ha a y (i a) (j a)
  choose k hk hk' using h
  exact ⟨k, hk, fun z hz a => hk' a z hz⟩

namespace Cut

def first (x : X) (s : γ → ℝ) (B : Slots X β) :
    ((single x s).prod B).Cut x s B where
  eqv := .refl _
  layout _ _ _ := and_congr (Format.single_eqAt ..) Iff.rfl
  score _ := rfl

section
variable {A : Slots X α} {B : Slots X β} {x : X} {s : γ → ℝ}

def right (a : A.Cut x s B) (D : Slots X δ) :
    (A.prod D).Cut x s (B.prod D) where
  eqv := (Equiv.prodAssoc ..).symm.trans (a.eqv.prodCongr (.refl _))
  layout _ _ _ := (and_congr (a.layout ..) Iff.rfl).trans and_assoc
  score _ := (congrArg (· + _) (a.score _)).trans (add_assoc ..)

def left (a : A.Cut x s B) (D : Slots X δ) :
    (D.prod A).Cut x s (D.prod B) where
  eqv := ((Equiv.prodAssoc ..).symm.trans
    ((Equiv.prodComm ..).prodCongr (.refl _))).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr a.eqv))
  layout _ _ _ := (and_congr Iff.rfl (a.layout ..)).trans and_left_comm
  score _ := (congrArg (_ + ·) (a.score _)).trans (add_left_comm ..)

def more (a : A.Cut x s B) (t : δ → ℝ) :
    (A.prod (single x t)).Cut x (fun i : γ × δ => s i.1 + t i.2) B where
  eqv := ((Equiv.prodAssoc ..).trans
    ((Equiv.refl _).prodCongr (Equiv.prodComm ..))).trans
    ((Equiv.prodAssoc ..).symm.trans (a.eqv.prodCongr (.refl _)))
  layout y i j := by
    refine (and_congr (a.layout y (i.1.1,i.2) (j.1.1,j.2))
      (Format.single_eqAt x y i.1.2 j.1.2)).trans ?_
    simp only [Prod.ext_iff, forall_and]
    exact and_right_comm
  score i := (congrArg (· + _) (a.score _)).trans (add_right_comm ..)

end

def atPi [Fintype α] [DecidableEq α] {τ : α → Type}
    (x : α → X) (s t : ∀ i, τ i → ℝ)
    (k : α) (h : ∀ i, i ≠ k → s i = t i) :
    (pi (fun i => single (x i) (s i))).Cut (x k) (s k)
      (pi (fun i : {i // i ≠ k} => single (x i) (t i))) where
  eqv := (Equiv.piSplitAt k τ).symm
  layout y i j := by
    simp only [pi, single, Format.pi_eqAt, Format.single_eqAt,
      Equiv.piSplitAt_symm_apply]
    constructor
    · intro e
      exact ⟨by simpa using e k, fun ⟨l,hl⟩ => by simpa [hl] using e l⟩
    · rintro ⟨e₁,e₂⟩ l
      by_cases hl : l = k
      · subst l; simpa
      · simpa [hl] using e₂ ⟨l,hl⟩
  score i := by
    simp only [pi, single]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl ?_)
    rintro ⟨l,hl⟩ _
    simp [Equiv.piSplitAt_symm_apply, hl, h l hl]

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Slots

/-!
## Binomial matrices used in increment

`x` is the polynomial being priced. At any stage of the restriction a
monomial `Xᵐ (X+x)ⁿ` occurs: `m` is the total exponent on the legs already
restored, `n` is the total remaining (including one leg we never restore).

The lemmas here express row translation and single-leg restoration as
explicit finite matrices over the integers, consuming one request each.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

open Polynomial Finset

variable {R : Type*} [CommRing R]

def entry (x : R) (m n i : ℕ) : R :=
  (X ^ m * (X + C x) ^ n).coeff i

lemma entry_eq (x : R) (m n i : ℕ) :
    entry x m n i =
    if m ≤ i then x ^ (n - (i - m)) * n.choose (i - m) else 0 := by
  simp only [entry, coeff_X_pow_mul', coeff_X_add_C_pow]

lemma entry_lt (x : R) {m n i : ℕ} (h : i < m) :
    entry x m n i = 0 := by rw [entry_eq, ite_eq_right h.not_ge]

lemma entry_same (x : R) (m n : ℕ) : entry x m n m = x ^ n := by
  simp [entry_eq]

/-- Row translation. Arguments: output row index, input row index, input request index. -/
def translate (i j q : ℕ) : ℤ :=
  if j = i + q then j.choose i else 0

lemma translate_support {i j q : ℕ} (h : translate i j q ≠ 0) :
    j = i + q := by
  by_contra hn
  exact h (ite_eq_right hn)

lemma translate_sum (x : R) (n i : ℕ) {J Q : ℕ} (hj : n < J) (hq : n < Q) :
    entry x 0 n i =
    ∑ j : Fin J, ∑ q : Fin Q,
      ↑(translate i j q) * ((if (j:ℕ) = n then 1 else 0) * x ^ (q:ℕ)) := by
  simp only [entry_eq, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [sum_eq_single (⟨n, hj⟩ : Fin J)]
  · rw [sum_eq_single (⟨n - i, lt_of_le_of_lt (Nat.sub_le ..) hq⟩ : Fin Q)]
    · rcases le_or_gt i n with h|h
      · simp [translate, Nat.add_sub_of_le h, mul_comm]
      · simp [translate, Nat.choose_eq_zero_of_lt h]
    · intro q _ h
      have : n ≠ i + (q:ℕ) := by
        intro he
        apply h
        apply Fin.ext
        exact (show n - i = q by omega).symm
      simp [translate, this]
    · simp
  · intro j _ h
    have : (j:ℕ) ≠ n := fun he => h (Fin.ext he)
    simp [this]
  · simp

/-- Restore a power leg. Same argument order. -/
def restore (z j q : ℕ) : ℤ :=
  if z = j + q then (-1)^q * z.choose j else 0

lemma restore_support {z j q : ℕ} (h : restore z j q ≠ 0) :
    z = j + q := by
  by_contra hn
  exact h (ite_eq_right hn)

private lemma restore_aux (x : R) (m n i z : ℕ) :
    entry x (m + z) n i =
    ∑ j ∈ range (z+1), entry x m (n+j) i * ((-x)^(z-j) * z.choose j) := by
  have h : X ^ (m+z) * (X + C x)^n =
      X ^ m * (X + C x)^n * ((X + C x) + C (-x))^z := by
    rw [map_neg, add_neg_cancel_right, pow_add]
    ac_rfl
  unfold entry
  rw [h, add_pow (_ + _) _, mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [← coeff_mul_C, map_mul, map_pow, map_natCast, pow_add]
  simp only [mul_assoc]

lemma restore_sum (x : R) (m n i z : ℕ) {J Q : ℕ} (hj : z < J) (hq : z < Q) :
    entry x (m+z) n i =
    ∑ j : Fin J, ∑ q : Fin Q,
      ↑(restore z j q) * (entry x m (n+(j:ℕ)) i * x ^ (q:ℕ)) := by
  let a j := ∑ q : Fin Q, ↑(restore z j q) * (entry x m (n+j) i * x ^ (q:ℕ))
  rw [restore_aux, Fin.sum_univ_eq_sum_range a J, ← sum_subset (range_mono hj)]
  · refine sum_congr rfl fun j hj' => ?_
    have hj' : j ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hj')
    dsimp [a]
    rw [sum_eq_single (⟨z-j, lt_of_le_of_lt (Nat.sub_le ..) hq⟩ : Fin Q)]
    · simp [restore, Nat.add_sub_of_le hj']
      rw [neg_pow x]
      ac_rfl
    · intro q _ h
      have : z ≠ j + q.val := fun he => h (Fin.ext (show q.val = z-j by omega))
      simp [restore, this]
    · simp
  · intro j _ h
    simp only [mem_range] at h
    simp [a, restore, show ∀ q : Fin Q, z ≠ j + q.val by omega]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment

/-!
## Restoration stages
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan
open Finset

variable {X ι R : Type} [CommRing R] {M : Submonoid R}

abbrev Idx (n : ℕ) (c : ι → ℕ) (d : ℕ) :=
  (Fin (n+1) × Degree c) × Fin (d+1)

def extra (p : Plan X ι) (d : ℕ) : Slots X (Fin (d+1)) :=
  .single (p.site p.last) (fun i => p.ask p.last i)

variable [Fintype ι] (p : Plan X ι) (hz : ∀ z : ℤ, (z:R) ∈ M)

/-- Before translating. Duplicate the last leg. -/
def start (n : ℕ) (c : ι → ℕ) (d : ℕ) : Table X M (Idx n c d) where
  toSlots := (p.slots p.ask n c).prod (p.extra d)
  val b := if (b.1.1:ℕ) = total b.1.2 + (b.2:ℕ) then 1 else 0
  legal _ := by split; exact M.one_mem; simpa using hz 0

variable [DecidableEq ι]

/-- Restored and unrestored degrees. -/
def doneDeg (s : Finset ι) {c : ι → ℕ} (z : Degree c) : ℕ :=
  ∑ i, if i ∈ s then (z i:ℕ) else 0

def waiting (s : Finset ι) {c : ι → ℕ} (z : Degree c) (e : ℕ) : ℕ :=
  (∑ i, if i ∈ s then 0 else (z i:ℕ)) + e

def current (s : Finset ι) (i : ι) :=
  if i ∈ s then p.bid i else p.ask i

variable (u : M) (n : ℕ) (c : ι → ℕ) (d : ℕ)

def stage (s : Finset ι) : Table X M (Idx n c d) where
  toSlots := (p.slots (p.current s) n c).prod (p.extra d)
  val b := entry (u:R) (doneDeg s b.1.2) (waiting s b.1.2 b.2) b.1.1
  legal _ := by
    have hn (j : ℕ) : (j:R) ∈ M := by simpa using hz (j:ℤ)
    rw [entry_eq]
    split
    · exact M.mul_mem (M.pow_mem u.property _) (hn _)
    · simpa using hn 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan

/-! Single-leg restoration step. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan
open Finset

variable {X ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {M : Submonoid R}
variable (p : Plan X ι) (hz : ∀ z : ℤ, (z:R) ∈ M)
  (m : Market X M) (u : M) (n : ℕ) (c : ι → ℕ) (d : ℕ)

private def join (i : ι) (z : Degree (fun j : {j // j ≠ i} => c j))
    (a : Fin (c i + 1)) : Degree c :=
  (Equiv.piSplitAt i (fun j => Fin (c j + 1))).symm (a,z)

private lemma entry_join (i : ι) (s : Finset ι) (hi : i ∉ s)
    (z : Degree (fun j : {j // j ≠ i} => c j))
    (x : R) (a : Fin (c i + 1)) (e k : ℕ) :
    entry x (doneDeg (insert i s) (join c i z a))
        (waiting (insert i s) (join c i z a) e) k =
      ∑ r : Fin (c i+1) × Fin (c i+1), ↑(restore a r.1 r.2) *
        (entry x (doneDeg s (join c i z r.1))
          (waiting s (join c i z r.1) e) k * x ^ (r.2:ℕ)) := by
  let b₁ := ∑ j : {j // j ≠ i}, if j.val ∈ s then (z j:ℕ) else 0
  let b₂ := ∑ j : {j // j ≠ i}, if j.val ∈ s then 0 else (z j:ℕ)
  have hj (j : {j // j ≠ i}) : j.val ≠ i := j.property
  have hd : doneDeg (insert i s) (join c i z a) = b₁ + (a:ℕ) := by
    rw [doneDeg, Fintype.sum_eq_add_sum_subtype_ne _ i, add_comm b₁]
    simp [join, Equiv.piSplitAt_symm_apply, hj, b₁]
  have hw : waiting (insert i s) (join c i z a) e = b₂ + e := by
    rw [waiting, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp [join, Equiv.piSplitAt_symm_apply, hj, b₂]
  have hd' r : doneDeg s (join c i z r) = b₁ := by
    rw [doneDeg, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp [join, Equiv.piSplitAt_symm_apply, hj, hi, b₁]
  have hw' r : waiting s (join c i z r) e = b₂ + e + (r:ℕ) := by
    rw [waiting, Fintype.sum_eq_add_sum_subtype_ne _ i, add_comm _ r.val]
    simp [join, Equiv.piSplitAt_symm_apply, hj, hi, b₂, add_assoc]
  simp_rw [hd, hw, hd', hw', Fintype.sum_prod_type]
  exact restore_sum x b₁ (b₂ + e) k a a.isLt a.isLt

lemma restore_stage (v : p.Valid) (i : ι) (s : Finset ι) (hi : i ∉ s) :
    m.le (p.stage hz u n c d (insert i s))
      ((p.stage hz u n c d s).prod (req u (p.site i) (p.bid i) (c i))) := by
  let charge (s : Finset ι) (j : ι) (a : Fin (c j + 1)) :=
    p.current s j a
  let cut (s' : Finset ι) (h : ∀ j, j ≠ i → charge s' j = charge s j) :=
    ((Slots.Cut.atPi p.site (charge s') (charge s) i h).left
      (.single p.row (p.rowScore n))).right (p.extra d)
  refine m.matrix (cut (insert i s) ?_) ((cut s (fun _ _ => rfl)).more
    (fun r : Fin (c i+1) => p.bid i r)) (fun a r => restore a r.1 r.2) ?_ ?_
  · intro j hj
    funext _
    simp [charge, current, hj]
  · intro a r hr
    have he := restore_support hr
    change charge (insert i s) i a ≤ charge s i r.1 + p.bid i r.2
    simpa [charge, current, hi, he] using v i r.1 r.2
  · rintro a ⟨⟨k,z⟩,e⟩
    exact entry_join c i s hi z u.val a e k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan

/-! Row translation. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan
open Finset

variable {X ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {M : Submonoid R}
variable (p : Plan X ι) (hz : ∀ z : ℤ, (z:R) ∈ M)
  (m : Market X M) (u : M) (n : ℕ) (c : ι → ℕ) (d : ℕ)

private lemma trans_val (x : R) (i : ℕ) (z : Degree c)
    (e : Fin (d+1)) (N : ℕ) (h : (∑ i, c i) + d ≤ N) :
    entry x (doneDeg ∅ z) (waiting ∅ z e) i =
      ∑ r : Fin (N+1) × Fin (N+1), ↑(translate i r.1 r.2) *
        ((if (r.1:ℕ) = total z + (e:ℕ) then 1 else 0) * x ^ (r.2:ℕ)) := by
  have ht : total z + (e:ℕ) < N+1 :=
    Nat.lt_succ_of_le ((Nat.add_le_add
      (Finset.sum_le_sum (fun i _ => Nat.lt_succ_iff.mp (z i).isLt))
      (Nat.lt_succ_iff.mp e.isLt)).trans h)
  rw [show doneDeg ∅ z = 0 by simp [doneDeg],
      show waiting ∅ z e = total z + e.val by simp [waiting, total]]
  rw [Fintype.sum_prod_type]
  exact translate_sum x _ i ht ht

lemma translate_stage (N : ℕ) (h : (∑ i, c i) + d ≤ N) :
    m.le (p.stage hz u n c d ∅)
      ((p.start hz N c d).prod (req u p.row p.up N)) := by
  have he : p.current ∅ = p.ask := by funext; simp [current]
  rw [stage, he]
  let cut (n) := (Slots.Cut.first p.row (p.rowScore n) (p.columns p.ask c)).right (p.extra d)
  refine m.matrix (cut n) ((cut N).more (fun r : Fin (N+1) => p.up r))
    (fun i r => translate i r.1 r.2) ?_ ?_
  · intro i r hr
    have he' := translate_support hr
    change p.rowScore n i ≤ p.rowScore N r.1 + p.up r.2
    simp [rowScore, up, he', add_mul]
  · rintro i ⟨z,e⟩
    exact trans_val c d u.val i z e N h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan

/-! Duplicate a leg and take a face. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan
open Finset

variable {X ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {M : Submonoid R}
variable (p : Plan X ι) (hz : ∀ z : ℤ, (z:R) ∈ M)
  (m : Market X M) (u : M) (n : ℕ) (c : ι → ℕ) (d : ℕ)

private def merge (N : ℕ) (h : (∑ i, c i) + d ≤ N)
    (z : Degree c) (e : Fin (d+1)) : Degree (fun _ : ι => N) :=
  fun i => ⟨(z i:ℕ) + if i = p.last then (e:ℕ) else 0, by
    apply Nat.lt_succ_of_le
    refine (Nat.add_le_add ?_ ?_).trans h
    · refine (Nat.lt_succ_iff.mp (z i).isLt).trans ?_
      exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
    · split
      · exact Nat.lt_succ_iff.mp e.isLt
      · exact Nat.zero_le _⟩

lemma start_le (N : ℕ) (h : (∑ i, c i) + d ≤ N) :
    m.le (p.start hz N c d) (p.model hz p.ask N (fun _ => N)) := by
  refine m.pull (fun b => (b.1.1, p.merge c d N h b.1.2 b.2)) ?_ ?_ ?_ ?_
  · exact Slots.full_prod (Slots.full_prod (Slots.full_single _ _)
      (Slots.full_pi (fun _ => Slots.full_single _ _))) (Slots.full_single _ _)
  · rintro x ⟨⟨i,z⟩,e⟩ ⟨⟨i',z'⟩,e'⟩ ⟨⟨hi,hz⟩,he⟩
    refine ⟨hi, fun a => ?_⟩
    refine (Tensor.Format.single_eqAt ..).mpr ?_
    intro ha
    have hz' : z a = z' a := (Tensor.Format.single_eqAt ..).mp (hz a) ha
    apply Fin.ext
    dsimp [merge]
    by_cases h' : a = p.last
    · have he' : e = e' := (Tensor.Format.single_eqAt ..).mp he (h' ▸ ha)
      rw [hz', he']
    · rw [hz', ite_eq_right h', ite_eq_right h']
  · rintro ⟨⟨i,z⟩,e⟩
    change p.rowScore N i + (∑ a, p.ask a (z a)) + (p.ask p.last e) =
      p.rowScore N i + ∑ a, p.ask a (p.merge c d N h z e a)
    simp [merge, ask, add_mul, ite_mul, sum_add_distrib, add_assoc]
  · rintro ⟨⟨i,z⟩,e⟩
    have he : total (p.merge c d N h z e) = total z + e.val := by
      simp [total, merge, sum_add_distrib]
    simp [start, model, he]

lemma min_face :
    m.le ((p.model hz p.bid n c).prod (req u (p.site p.last) (p.ask p.last) d))
      (p.stage hz u n c d univ) := by
  have he : p.current univ = p.bid := by funext; simp [current]
  rw [stage, he]
  refine m.face (fun b => ↑(b.1.1:ℕ) - ↑(total b.1.2)) rfl ?_ ?_ ?_
  · -- Auxiliary grades are also sums of local grades.
    let a (i : ι) : Slots X (Fin (c i + 1)) :=
      .single (p.site i) (fun j => -(↑(j:ℕ):ℝ))
    let r : Slots X (Fin (n+1)) := .single p.row (fun j => ↑(j:ℕ))
    let t : Slots X (Idx n c d) := (r.prod (.pi a)).prod
      (.single (p.site p.last) (fun _ => 0))
    exact t.good.congr fun b => by
      simp [t, r, a, Slots.prod, Slots.single, Slots.pi, total, sub_eq_add_neg]
  · rintro ⟨⟨i,z⟩,e⟩ h
    have : total z ≤ i := by
      by_contra! hlt
      apply h
      exact entry_lt _ (by simpa [doneDeg, total] using hlt)
    exact sub_nonneg.mpr (Nat.cast_le.mpr this)
  · rintro ⟨⟨i,z⟩,e⟩
    by_cases hi : (i:ℕ) = total z
    · simp [Table.prod, req, model, doneDeg, waiting, hi, total, entry_same]
    · simp [Table.prod, model, hi, sub_eq_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan

/-! Finite extraction. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan
open Finset

variable {X ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {M : Submonoid R}
variable (p : Plan X ι) (hz : ∀ z : ℤ, (z:R) ∈ M)
  (m : Market X M) (u : M) (n : ℕ) (c : ι → ℕ) (d : ℕ)

private lemma via_stage (v : p.Valid) (a : p.Available m u)
    (N : ℕ) (h : (∑ i, c i) + d ≤ N)
    (s : Finset ι) (hs : p.last ∉ s) :
    m.le (p.stage hz u n c d s)
      (p.model hz p.ask N (fun _ => N)) := by
  induction s using Finset.induction_on with
  | empty =>
    exact m.trans (p.translate_stage hz m u n c d N h)
      (m.trans (a.1 N _) (p.start_le hz m c d N h))
  | @insert i s hi ih =>
    simp only [mem_insert, not_or] at hs
    exact m.trans (p.restore_stage hz m u n c d v i s hi)
      (m.trans (a.2 i (Ne.symm hs.1) _ _) (ih hs.2))

omit [DecidableEq ι] in
/-- Scalar extraction. On the left is the desired (last) powers
request scored at the ask (through arbitrary cap `d`), paired with
a model at bid prices. To cover it one needs a model at ask prices,
and that powers request through just the **left model** cap, scored at
the bid.

This asymmetric comparison is useful even when *nothing* is originally
to be assumed available at the last site: set its model cap to zero.
-/
public theorem extraction (v : p.Valid) (a : p.Available m u)
    (N : ℕ) (h : (∑ i, c i) + d ≤ N) :
    m.le
      ((p.model hz p.bid n c).prod (req u (p.site p.last) (p.ask p.last) d))
      ((p.model hz p.ask N (fun _ => N)).prod
        (req u (p.site p.last) (p.bid p.last) (c p.last))) := by
  classical
  refine m.trans (p.min_face hz m u n c d) ?_
  have hrest := p.restore_stage hz m u n c d v p.last (univ.erase p.last)
    (notMem_erase _ _)
  rw [insert_erase (mem_univ _)] at hrest
  exact m.trans hrest (m.prod (p.via_stage hz m u n c d v a N h _
    (notMem_erase _ _)) _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Increment.Plan
