module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Box
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Triangulating score chambers

For the proximal pullback HS estimate (SW:X7, SR:19).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS.Tri

open Set
@[expose] public section

/-- Dithered rounding at step `δ`. -/
def rnd (δ θ x : ℝ) : ℝ := δ * ⌊x / δ + θ⌋

lemma rnd_mono {δ : ℝ} (hδ : 0 < δ) (θ) : Monotone (rnd δ θ) := by
  intro x y h
  unfold rnd
  gcongr

/-- Base address and a permutation specifying an order of coordinates. -/
@[ext]
structure Code (m : ℕ) where
  b : Fin m → ℤ
  /-- Cell raised at a given step -/
  π : Equiv.Perm (Fin m)

namespace Code

variable {m : ℕ} (k : Code m)

/-- Scores on the simplex have the form `score q` for some `q ∈ weights`. -/
def score (δ : ℝ) (q : Fin m → ℝ) (i : Fin m) : ℝ := δ * (k.b i + q i)

lemma continuous_score (δ) : Continuous (k.score δ) := by
  unfold score
  fun_prop

def weights : Set (Fin m → ℝ) := {q | InCube q ∧ Antitone (q ∘ k.π)}

lemma compact_weights : IsCompact k.weights := by
  have e : k.weights =
      univ.pi (fun _ => Icc 0 1) ∩ ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {q | q (k.π j) ≤ q (k.π i)} := by
    ext q
    simp only [weights, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_univ_pi,
      Antitone, InCube, Function.comp_apply]
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _))

/-- Good codes have their simplex inside the chamber. -/
def Good : Prop := Antitone k.b ∧ ∀ ⦃i j⦄, i ≤ j → k.b i = k.b j → k.π.symm i ≤ k.π.symm j

variable {k} {δ : ℝ} {q : Fin m → ℝ}

lemma anti (hk : k.Good) (hδ : 0 < δ) (hq : q ∈ k.weights) :
    Antitone (k.score δ q) := by
  intro i j hij
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  obtain h | h := (hk.1 hij).eq_or_lt
  · have u : q j ≤ q i := by simpa using hq.2 (hk.2 hij h.symm)
    rw [h]; exact add_le_add le_rfl u
  have h' : (k.b j : ℝ) + 1 ≤ k.b i := by exact_mod_cast h
  linarith only [h', (hq.1 i).1, (hq.1 j).2]

variable (k)

/-- Weights for vertex s (number of coordinates raised so far). -/
def corner (s : Fin (m+1)) (i : Fin m) : ℝ := if (k.π.symm i).val < s.val then 1 else 0
lemma corner_mem (s) : k.corner s ∈ k.weights := by
  constructor
  · intro i
    unfold corner
    split <;> simp
  · intro i j hij
    simp only [Function.comp_apply, corner, Equiv.symm_apply_apply]
    split_ifs <;> first | omega | norm_num

def vertex (δ : ℝ) (s : Fin (m+1)) := k.score δ (k.corner s)

lemma vertex_succ (δ) (s i : Fin m) :
    k.vertex δ s.succ i =
    k.vertex δ s.castSucc i + (if i = k.π s then δ else 0) := by
  obtain ⟨i, rfl⟩ := k.π.surjective i
  simp only [vertex, score, corner, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
    Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | ring

lemma vertex_last (δ) (i : Fin m) :
    k.vertex δ (Fin.last _) i = k.vertex δ 0 i + δ := by
  simp [vertex, score, corner, mul_add]

variable {k}

lemma exists_code (hδ : 0 < δ) (y : Fin m → ℝ) (hy : Antitone y) :
    ∃ k : Code m, k.b = (fun i => ⌊y i / δ⌋) ∧ k.Good ∧ y ∈ k.score δ '' k.weights := by
  let q i := Int.fract (y i / δ)
  let z i := -q i
  let k : Code m := ⟨fun i => ⌊y i / δ⌋, Tuple.sort z⟩
  obtain ⟨hπ, stable⟩ := Tuple.eq_sort_iff.mp (rfl : k.π = Tuple.sort z)
  have hq : Antitone (q ∘ k.π) := fun _ _ h => neg_le_neg_iff.mp (hπ h)

  have hs (i) : (k.b i : ℝ) + q i = y i / δ := Int.floor_add_fract _
  refine ⟨k, rfl, ⟨?_, ?_⟩, q, ⟨fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq⟩, ?_⟩
  · exact fun i j h => Int.floor_mono (div_le_div_of_nonneg_right (hy h) hδ.le)
  · intro i j hij eqb
    by_contra! h
    have e : q i = q j := by
      apply le_antisymm
      · simpa using hq h.le
      have : (k.b j : ℝ) + q j ≤ k.b i + q i := by
        rw [hs, hs]
        exact div_le_div_of_nonneg_right (hy hij) hδ.le
      rw [eqb] at this
      linarith only [this]
    have : j < i := by simpa using stable _ _ h (by simpa [z] using e.symm)
    exact this.not_ge hij
  · funext i
    rw [score, hs, mul_div_cancel₀ _ hδ.ne']

lemma finite_codes (hδ : 0 < δ) (m : ℕ) (R : ℝ) :
    ∃ S : Set (Code m), S.Finite ∧ (∀ k ∈ S, k.Good) ∧
      ∀ y, Antitone y → (∀ i, |y i| ≤ R) → ∃ k ∈ S, y ∈ k.score δ '' k.weights := by
  let B : Set (Fin m → ℤ) := univ.pi (fun _ => Icc ⌊-R / δ⌋ ⌊R / δ⌋)
  refine ⟨{k | k.Good ∧ k.b ∈ B}, ?_, fun k h => h.1, ?_⟩
  · have b : B.Finite := .pi fun _ => finite_Icc _ _
    apply ((b.prod (finite_univ : (univ : Set (Equiv.Perm (Fin m))).Finite)).image
      (fun p => Code.mk p.1 p.2)).subset
    exact fun k h => ⟨(k.b, k.π), ⟨h.2, trivial⟩, rfl⟩
  · intro y hy h
    obtain ⟨k, r, hk, hky⟩ := exists_code hδ y hy
    refine ⟨k, ⟨hk, ?_⟩, hky⟩
    rw [r]
    exact fun i _ => ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (h i)).1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (h i)).2 hδ.le)⟩
end Code
end

public section

open MeasureTheory

/-- Mean on [0,1). -/
def mean (f : ℝ → ℝ) : ℝ := ∫ t in Ico (0:ℝ) 1, f t

namespace Code

variable {m : ℕ} {δ : ℝ} {k : Code m} {q : Fin m → ℝ}

lemma rnd_score (hδ : 0 < δ) (hq : q ∈ k.weights) (t) (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ s, rnd δ t ∘ k.score δ q = k.vertex δ s ∧
      ∀ i, i.val < s.val ↔ 1 - t ≤ q (k.π i) := by
  open Finset in
  let s : Fin (m+1) := ⟨#{i | 1 - t ≤ q (k.π i)}, Nat.lt_succ_of_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
  have hs (i : Fin m) : i.val < s.val ↔ 1 - t ≤ q (k.π i) :=
    Tuple.lt_card_ge_iff_apply_ge_of_antitone hq.2
  refine ⟨s, ?_, hs⟩
  funext j
  obtain ⟨i, rfl⟩ := k.π.surjective j
  simp only [Function.comp_apply, rnd, score, vertex, corner, Equiv.symm_apply_apply,
    mul_div_cancel_left₀ _ hδ.ne', add_assoc, Int.floor_intCast_add, Int.cast_add, hs]
  obtain ⟨h0, h1⟩ := hq.1 (k.π i)
  obtain ⟨t0, t1⟩ := ht
  split
  · have : ⌊q (k.π i) + t⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [this, Int.cast_one]
  · have : ⌊q (k.π i) + t⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [this, Int.cast_zero]

private lemma telescope (g : Fin (m+1) → ℝ) (s) :
    g s = g 0 + ∑ i : Fin m, if i.val < s.val then g i.succ - g i.castSucc else 0 := by
  induction s using Fin.induction with
  | zero => simp
  | succ j ih =>
    let D (i : Fin m) := g i.succ - g i.castSucc
    have eq (i : Fin m) :
        (if i.val < j.succ.val then D i else 0) =
        (if i.val < j.castSucc.val then D i else 0) + (if i = j then D i else 0) := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | omega | ring
    change g j.succ = g 0 + ∑ i, (if i.val < j.succ.val then D i else 0)
    simp_rw [eq, Finset.sum_add_distrib]
    rw [← add_assoc, ← ih]
    simp [D]

lemma mean_eq (hδ : 0 < δ) (hq : q ∈ k.weights)
    (v : Fin (m+1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ t s, rnd δ t ∘ k.score δ q = k.vertex δ s → f t = v s) :
    mean f = v 0 + ∑ i, q (k.π i) * (v i.succ - v i.castSucc) := by
  let J (i : Fin m) := Ico (1 - q (k.π i)) 1
  let F (i : Fin m) := (J i).indicator (fun _ => v i.succ - v i.castSucc)
  have hi (i) : Integrable (F i) (volume.restrict (Ico 0 1)) :=
    (integrable_const _).indicator measurableSet_Ico
  have eq : EqOn f (fun t => v 0 + ∑ i, F i t) (Ico 0 1) := by
    intro t ht
    obtain ⟨s, hs, iff⟩ := rnd_score hδ hq t ht
    rw [hf t s hs, telescope v s]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      simp [F, indicator, J, ht.2, iff, add_comm]
  rw [mean, setIntegral_congr_fun measurableSet_Ico eq,
    integral_add (integrable_const _)
      (integrable_finsetSum _ (fun i _ => hi i)),
    setIntegral_const, integral_finsetSum _ (fun i _ => hi i)]
  simp only [Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one, one_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    unfold F J
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right
      (Ico_subset_Ico (sub_nonneg.mpr (hq.1 _).2) le_rfl), setIntegral_const]
    simp [Real.volume_real_Ico, (hq.1 _).1]

end Code
end
end OAI.NumberTheory.Langlands.BlochKato.HS.Tri
