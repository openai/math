module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistForm
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTagPrice

/-!
# Controlled vector tensors and word types

We view a controlled vector as a special case of a tagged tensor.
We describe its powers (vector entries indexed by words, tag words
copied on the controls) and select a type of tag word retaining nearly
the full price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K I X N C : Type} [Field K] (S : Finset Plane)

/-- Controlled-vector tensor: payload vector at the tip, tag on controls. -/
def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom tip X) v

/-- Successive lanes of controlled vectors for a list `w` of tag words. -/
def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))

variable [Finite X] [Nonempty ↥S] (v : I → X → K)

lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv S (expand v (id : (N → I) → (N → I))) = cv S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)

/-- Use the word list in a number of blocks, choosing independently in each. -/
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2

lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv S (expand v (blocksList A w)) = cv S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl

lemma inhabited_of_cv [Finite I] (h : cv S v ≠ 0) : Nonempty I := by
  obtain ⟨i, _⟩ := (tagObj_ne _ _ _).mp h
  exact ⟨i⟩

variable [Finite I]

/-- Type fiber. -/
abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}

/-- The controlled-vector power restricted to one type. -/
def cvType {n : ℕ} (t : I → Fin (n+1)) :=
  cv S (expand v (Subtype.val : WordsOf t → Fin n → I))

open Filter

/-- Select a high-price type. -/
lemma cv_select (h : cv S v ≠ 0) (p : Price K Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (t : I → Fin (n+1)),
      Nonempty (WordsOf t) ∧
      n * (p (cv S v) - ε) ≤ p (cvType S v t) := by
  let sites : Option S → Plane := (Option.elim · tip (ctr S))
  have hw := p.width_nonneg sites
  let δ : ℝ := ε / (1 + p.width sites)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : p.width sites * δ ≤ ε := by
    calc
      _ ≤ (1 + p.width sites) * δ := by linarith
      _ = ε := by unfold δ; field_simp
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop 0).and (eventually_bits_types I hδ)).exists
  let L := Layout.atom tip (Fin n → X)
  let u := expand v (id : (Fin n → I) → _)
  have hu : tagObj (ctr S) L u = cv S v ^ n := by
    simpa only [cv, Fintype.card_fin] using cv_pow S v (Fin n)
  have hs : (L.prod (Layout.shared (ctr S) (Fin n → I))).supp ⊆ Set.range sites := by
    rintro s ⟨_, _, hs⟩
    by_contra h
    exact hs ⟨fun e => (h ⟨none, e.symm⟩).elim, fun i e => (h ⟨some i, e.symm⟩).elim⟩
  obtain ⟨t, hz, ht⟩ := tag_partition p _ _ u wordType _ hs (by rw [hu]; exact pow_ne_zero _ h)
  refine ⟨n, hn, t, inhabited_of_cv S _ hz, ?_⟩
  rw [hu, p.pow] at ht
  have hb' : p.width sites * bits (I → Fin (n+1)) ≤ ε * n := by
    apply (mul_le_mul_of_nonneg_left hb hw).trans
    rw [← mul_assoc]
    gcongr
  change _ ≤ p (cvType S v t) + _ at ht
  linarith only [hb', ht]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
