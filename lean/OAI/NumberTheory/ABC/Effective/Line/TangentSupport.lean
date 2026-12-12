module

public import OAI.NumberTheory.ABC.Zero.Tangent
import Mathlib.Data.Set.Finite.List
import OAI.NumberTheory.ABC.Effective.Line.Tangent
import OAI.NumberTheory.ABC.Witt.Bounds

public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero

variable {σ K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
variable {a f : WP σ s K} {k : Fin s}

variable (p) in
/-- Lower element at level `k`. -/
@[expose] def Lower (k : Fin s) (a : WP σ s K) : Prop :=
  ∀ i, D p i k a = 0

theorem Lower.zero : Lower (σ := σ) (K := K) p k 0 := fun _ => map_zero _

theorem Lower.one : Lower (σ := σ) (K := K) p k 1 := fun _ => Derivation.map_one_eq_zero _

theorem Lower.neg (ha : Lower p k a) : Lower p k (-a) :=
  fun i => by rw [map_neg, ha, neg_zero]

theorem Lower.tangent (ha : Lower p k a) (i : σ) (j : Fin s) :
    Lower p k (D p i j a) :=
  fun i' => by rw [commute_D, ha, map_zero]

variable (p) in
/-- Compose tangent derivatives at a fixed level. -/
def word (k : Fin s) : List σ → (WP σ s K →ₗ[K] WP σ s K)
  | [] => LinearMap.id
  | i :: w => (D p i k).toLinearMap.comp (word k w)

theorem word_nil : word p k [] f = f := by rw [word]; rfl

theorem word_cons (i : σ) (w : List σ) :
    word p k (i :: w) f = D p i k (word p k w f) := by rw [word]; rfl

theorem Lower.word_mul (ha : Lower p k a) (w : List σ) :
    word p k w (a * f) = a * word p k w f := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i w ih =>
    rw [word_cons, word_cons, ih, Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

theorem word_tangent (i : σ) (j : Fin s) (w : List σ) :
    word p k w (D p i j f) = D p i j (word p k w f) := by
  induction w with
  | nil => rw [word_nil, word_nil]
  | cons i' w ih => rw [word_cons, word_cons, ih, commute_D]

variable (p) in
/-- Support bound for tangent derivatives at a fixed level. -/
@[expose] def Supported (k : Fin s) (T : Finset (List σ)) (f : WP σ s K) : Prop :=
  ∀ w ∉ T, word p k w f = 0

theorem Supported.terminal {T : Finset (List σ)} (hs : Supported p k T f)
    (P : WP σ s K → Prop) (h0 : ¬P 0) (hf : P f) :
    ∃ w ∈ T, P (word p k w f) ∧ ∀ i, ¬ P (D p i k (word p k w f)) := by
  classical
  have mem (w : List σ) (hw : P (word p k w f)) : w ∈ T := by
    by_contra hn
    rw [hs w hn] at hw
    exact h0 hw
  let S := T.filter (fun w => P (word p k w f))
  have hS (w : List σ) : w ∈ S ↔ P (word p k w f) :=
    Finset.mem_filter.trans (and_iff_right_of_imp (mem w))
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image List.length
    ⟨[], (hS []).mpr (by rwa [word_nil])⟩
  rw [hS] at hw
  refine ⟨w, mem w hw, hw, fun i => ?_⟩
  rw [← word_cons]
  intro hn
  have := hmax (i :: w) ((hS _).mpr hn)
  simp at this

theorem Supported.top {T : Finset (List σ)} (hs : Supported p k T f) (h : f ≠ 0) :
    ∃ w ∈ T, word p k w f ≠ 0 ∧ Lower p k (word p k w f) := by
  simpa only [not_not, ne_eq, Lower] using hs.terminal (· ≠ 0) (not_not_intro rfl) h

variable {d : ℝ}

theorem deg_tangent' (hd : Deg (wt p) d f) (i : σ) (k : Fin s) :
    Deg (wt p) d (D p i k f) :=
  (D_degree p hd i k).mono (sub_le_self _ (by positivity))

theorem deg_word (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) (d - w.length * (p : ℝ) ^ k.val) (word p k w f) := by
  induction w with
  | nil => simpa [word_nil]
  | cons i w ih =>
    rw [word_cons, List.length_cons, Nat.cast_add_one, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i k

theorem deg_word' (hd : Deg (wt p) d f) (w : List σ) :
    Deg (wt p) d (word p k w f) :=
  (deg_word hd w).mono (sub_le_self _ (by positivity))

/-- Standard support bound at degree `L * p^k`. -/
def words (σ : Type) [Finite σ] (L : ℕ) : Finset (List σ) :=
  (List.finite_length_le σ L).toFinset

theorem mem_words [Finite σ] {L : ℕ} {w : List σ} :
    w ∈ words σ L ↔ w.length ≤ L := by
  simp [words]

theorem supported [Finite σ] {L : ℕ} (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) :
    Supported p k (words σ L) f := by
  intro w hw
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (deg_word hd w)
  rw [sub_neg]
  gcongr
  simpa [mem_words] using hw

end OAI.NumberTheory.ABC.Effective.Line.Valued
