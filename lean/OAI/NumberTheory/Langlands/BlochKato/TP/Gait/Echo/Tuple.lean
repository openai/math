module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ultra

/-!
# Bundling finite tuples through point transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Filter
open scoped ENNReal

variable {N : Type} {src : N → Point} {u : Ultrafilter N} {s : N → ℝ≥0∞} {κ}
  (T : Point.Transfer src u s κ)
  {X : N → Type} [∀ n, MulAction (src n).M (X n)] [∀ n, Nonempty (X n)]
  {J : Type} [Finite J]

lemma collect (x : J → T.Obj X) :
    ∃ y : T.Obj (fun n => J → X n), ∀ᶠ ω in T.env, T.rep y ω = fun j => T.rep (x j) ω := by
  classical
  suffices h : ∀ t : Finset J, ∃ y : T.Obj (fun n => J → X n),
      ∀ᶠ ω in T.env, ∀ j ∈ t, T.rep y ω j = T.rep (x j) ω by
    let := Fintype.ofFinite J
    obtain ⟨y, hy⟩ := h .univ
    exact ⟨y, hy.mono (fun _ g => funext (fun j => g j (Finset.mem_univ _)))⟩
  intro t
  induction t using Finset.induction with
  | empty =>
    exact ⟨Classical.ofNonempty, Eventually.of_forall (by simp)⟩
  | insert j t _ ih =>
    obtain ⟨y, hy⟩ := ih
    let f (n) (p : X n × (J → X n)) (k) := if k = j then p.1 else p.2 k
    have hf : ∀ᶠ n in u, (src n).Equivar (f n) := by
      refine Eventually.of_forall (fun _ _ _ => funext fun k => ?_)
      simp only [Pi.smul_apply, f]
      split <;> rfl
    refine ⟨T.map₂ f (x j) y, ?_⟩
    filter_upwards [T.rep_map₂ hf (x j) y, hy] with ω eq h k hk
    rw [eq]
    by_cases e : k = j
    · simp [f, e]
    · simpa only [f, ite_eq_right e] using h k ((Finset.mem_insert.mp hk).resolve_left e)

lemma scatter (x : T.Obj (fun n => J → X n)) :
    ∃ y : J → T.Obj X, ∀ᶠ ω in T.env, T.rep x ω = fun j => T.rep (y j) ω := by
  let f (j : J) (n) (p : J → X n) := p j
  have hf (j) : ∀ᶠ n in u, (src n).Equivar (f j n) := Eventually.of_forall (fun _ _ _ => rfl)
  exact ⟨fun j => T.map (f j) x, (eventually_all.mpr (fun j => T.rep_map (hf j) x)).mono
    (fun _ e => (funext e).symm)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
