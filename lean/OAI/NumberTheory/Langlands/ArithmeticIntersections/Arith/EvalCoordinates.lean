module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.EvalMap

/-!
# Small families of coordinates of the evaluation spaces
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Set Topology

variable {R S : Arith}

namespace Place

variable (v : Place R) {A : Type*} [TopologicalSpace A]

lemma continuous_eval_iff {f : A → v.Eval} :
    Continuous f ↔ ∀ X, v.IsLocal X → Continuous fun x => (f x).len X := by
  refine ⟨fun h X _ => (Eval.continuous_len _ X).comp h, fun h => ?_⟩
  let g : v.Eval → {X // v.IsLocal X} → ℝ := fun e X => e.len X.1
  have hc : Continuous g := continuous_pi fun X => Eval.continuous_len _ X.1
  have hi : Function.Injective g :=
    fun _ _ h => Eval.ext fun X hx => congrFun h ⟨X, hx⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr (continuous_pi fun X => h X.1 X.2)

lemma exists_countable_eval {f : v.Eval → A} [TopologicalSpace.MetrizableSpace A]
    (hf : Continuous f) :
    ∃ T : Set R.C, T.Countable ∧ (∀ X ∈ T, v.IsLocal X) ∧
      ∀ e e' : v.Eval, (∀ X ∈ T, e.len X = e'.len X) → f e = f e' := by
  let := TopologicalSpace.metrizableSpaceMetric A
  let U (X : {X // v.IsLocal X}) :=
    {z : v.Eval × v.Eval | z.1.len X ≠ z.2.len X}
  have hu (X) : IsOpen (U X) := isOpen_ne_fun
    ((Eval.continuous_len v X.1).comp continuous_fst)
    ((Eval.continuous_len v X.1).comp continuous_snd)
  let K (n : ℕ) := {z : v.Eval × v.Eval | 1 / ((n:ℝ) + 1) ≤ dist (f z.1) (f z.2)}
  have hk (n) : IsCompact (K n) :=
    (isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd))).isCompact
  have hc (n) : K n ⊆ ⋃ X, U X := by
    rintro ⟨e,e'⟩ h
    simp only [U, mem_iUnion, mem_ofPred_eq]
    by_contra! he
    have := show e = e' from Eval.ext fun X hx => he ⟨X,hx⟩
    subst e'
    exact (show (0:ℝ) < dist (f e) (f e) from lt_of_lt_of_le (by positivity) h).ne
      (dist_self _).symm
  choose t ht using fun n => (hk n).elim_finite_subcover U hu (hc n)
  refine ⟨Subtype.val '' (⋃ n, (t n : Set {X // v.IsLocal X})),
    (countable_iUnion fun n => Finset.countable_toSet (t n)).image _, ?_, ?_⟩
  · rintro _ ⟨X, -, rfl⟩
    exact X.2
  intro e e' he
  by_contra bad
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr bad)
  have h := ht n (show (e,e') ∈ K n from hn.le)
  obtain ⟨X, hx, hx'⟩ := mem_iUnion₂.mp h
  exact hx' (he _ ⟨X, mem_iUnion.mpr ⟨n,hx⟩, rfl⟩)

end Place

namespace Map

variable (m : Map R S) (v : Place R) (w : Place S)

lemma continuous_eval : Continuous (m.eval v w) := by
  rw [Place.continuous_eval_iff]
  intro X hx
  unfold eval
  split
  · rename_i h
    exact (Place.Eval.continuous_len w (m.c X)).congr fun e => ((h e).choose_spec X hx).symm
  · exact continuous_const

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
