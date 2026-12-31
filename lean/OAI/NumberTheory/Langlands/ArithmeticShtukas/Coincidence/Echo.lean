module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Atlas
public import OAI.NumberTheory.Langlands.LabelCoeff

/-!
# Bilateral extension across scopes

Two continuous linear tests possibly defined on different
weight spaces agree on common inputs from a basic form
if they agree on all unit plaques. Both are approximated by
*one* sequence in the algebraic span.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence

open Filter _root_.Topology

private lemma extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : Submodule ℂ E} (f : U →L[ℂ] ℂ) (g : V →L[ℂ] ℂ) {s : Set E}
    (h : ∀ x ∈ s, ∃ (u : U) (v : V), u.val = x ∧ v.val = x ∧ f u = g v)
    (u : U) (v : V) (x : E) (a : u.val = x) (b : v.val = x)
    (hx : x ∈ (Submodule.span ℂ s).topologicalClosure) :
    f u = g v := by
  have h' (y) (hy : y ∈ Submodule.span ℂ s) :
      ∃ (i : U) (j : V), i.val = y ∧ j.val = y ∧ f i = g j := by
    induction hy using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => exact ⟨0, 0, rfl, rfl, by simp⟩
    | add z z' _ _ iz iz' =>
      obtain ⟨i, j, e, d, l⟩ := iz
      obtain ⟨i', j', e', d', l'⟩ := iz'
      exact ⟨i + i', j + j', congrArg₂ (· + ·) e e', congrArg₂ (· + ·) d d',
        by rw [map_add, map_add, l, l']⟩
    | smul c z _ iz =>
      obtain ⟨i, j, e, d, l⟩ := iz
      exact ⟨c • i, c • j, congrArg (c • ·) e, congrArg (c • ·) d,
        by rw [map_smul, map_smul, l]⟩
  change x ∈ closure (Submodule.span ℂ s : Set E) at hx
  obtain ⟨y,m,t⟩ := mem_closure_iff_seq_limit.mp hx
  choose i j e d l using fun n => h' _ (m n)
  have tu : Tendsto i atTop (𝓝 u) := tendsto_subtype_rng.mpr (by rw [funext e, a]; exact t)
  have tv : Tendsto j atTop (𝓝 v) := tendsto_subtype_rng.mpr (by rw [funext d, b]; exact t)
  exact tendsto_nhds_unique ((f.continuous.continuousAt.tendsto.comp tu).congr (fun n => l n))
    (g.continuous.continuousAt.tendsto.comp tv)

open MGL Plaques LatticeModifications FieldSetup

variable {F : Type} [Field F] [NumberField F] [HaveLocale]
variable {S : FieldSetup F} {p q : Nat.Primes} (l : S.Scope p) (k : S.Scope q)

private def bundle (l : S.Scope p) : Submodule ℂ (BFun (AutoSpace S.n F)) :=
  letI := l.action
  l.labels.weights

theorem echo (f : l.Weight →L[ℂ] ℂ) (g : k.Weight →L[ℂ] ℂ)
    (h : ∀ m : S.FanMap, ∃ (u : l.Weight) (v : k.Weight),
      u.val = ind m.land ∧ v.val = ind m.land ∧ f u = g v)
    (b : Basic F S.n S.conductor S.b) :
    f (b.weight l) = g (b.weight k) := by
  have a : (b.weight l).val ∈ S.unramWeights :=
    l.of_unram _ ((l.mem_weightsUnram _).mpr (b.fixed_weight l))
  let x : BFun (AutoSpace S.n F) := mkFun b.Φ _ b.exists_bound.choose_spec
  have hx : x ∈ S.unramWeights := a
  refine extend (U := bundle l) (V := bundle k)
    (s := ind '' {s | S.UnramSmall s}) f g ?_ (b.weight l) (b.weight k) x ?_ ?_ hx
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨m, rfl⟩ := FanMap.exists_of_unram l hs
    exact h m
  · exact bfun_ext (fun d => b.weight_apply l d)
  · exact bfun_ext (fun d => b.weight_apply k d)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence
