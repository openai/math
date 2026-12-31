module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer

/-!
# Transfer existence of a compatible isomorphism
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Filter

namespace Transfer

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]

theorem slip (P : ∀ n, V n → W n → Prop)
    (h : ∀ᶠ n in uf.f, ∃ e : V n ≃ₗ[(src n).R] W n, ∀ x, P n x (e x)) :
    ∃ e : T.Obj V ≃ₗ[T.target.R] T.Obj W,
      (∀ x, ∀ᶠ ω in T.env, P _ (T.rep x ω) (T.rep (e x) ω)) ∧
      (∀ (a : HZ) x, e (T.hz V a x) = T.hz W a (e x)) := by
  let f (n) := Classical.epsilon (fun f : V n →ₗ[(src n).R] W n =>
    Bijective f ∧ ∀ x, P n x (f x))
  have g : ∀ᶠ n in uf.f, Bijective (f n) ∧ ∀ x, P n x (f n x) := by
    filter_upwards [h]
    rintro n ⟨e,he⟩
    exact Classical.epsilon_spec (show ∃ f : V n →ₗ[(src n).R] W n,
      Bijective f ∧ ∀ x, P n x (f x) from ⟨e.toLinearMap,e.bijective,he⟩)
  have s : ∀ᶠ n in uf.ultra, (src n).Equivar (f n) :=
    Eventually.of_forall fun n => (src n).equivar_linearMap _
  have b : Bijective (T.lin f) :=
    ⟨T.injective_map s (g.mono fun _ h => h.1.injective),
      T.surjective_map s (g.mono fun _ h => h.1.surjective)⟩
  refine ⟨LinearEquiv.ofBijective (T.lin f) b, ?_, T.lin_hz f⟩
  intro x
  filter_upwards [T.eventually g, T.rep_lin f x] with ω h e
  change P _ _ (T.rep (T.lin f x) _)
  rw [e]
  exact h.2 _

end Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
