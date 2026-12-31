module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ultra

/-!
# Lifting rowwise existential witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Couple

open Filter
open scoped ENNReal

variable {E : Point} {ul : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (U : Point.Transfer (fun _ => E) ul s κ)
  {I X Y V W : ℕ → Type}
  [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]
  [∀ n, MulAction E.M (Y n)] [∀ n, Nonempty (Y n)]
  [∀ n, MulAction E.M (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MulAction E.M (W n)] [∀ n, Nonempty (W n)]

lemma fetch (R : ∀ n, Set ((X n × Y n) × V n)) (hr : ∀ᶠ n in ul, E.Stable (R n))
    (x : U.Obj (fun n => I n → X n)) (y : U.Obj (fun n => I n → Y n))
    (h : ∀ᶠ ω in U.env, ∀ i, ∃ v, ((U.rep x ω i, U.rep y ω i), v) ∈ R (U.idx ω)) :
    ∃ v : U.Obj (fun n => I n → V n),
      ∀ᶠ ω in U.env, ∀ i, ((U.rep x ω i, U.rep y ω i), U.rep v ω i) ∈ R (U.idx ω) := by
  let S (n) : Set (((I n → X n) × (I n → Y n)) × (I n → V n)) :=
    {p | ∀ i, ((p.1.1 i,p.1.2 i),p.2 i) ∈ R n}
  have st : ∀ᶠ n in ul, E.Stable (S n) := hr.mono fun _ hn m _ hp i => hn m (hp i)
  obtain ⟨v,e⟩ := U.solve S st (U.pair x y) (by
    filter_upwards [U.rep_pair x y,h] with ω eq h
    rw [eq]
    exact Classical.axiomOfChoice h)
  exact ⟨v,by
    filter_upwards [U.rep_pair x y,e] with ω eq e
    rw [eq] at e
    exact e⟩

lemma slice {J : Type} [Finite J] (v : U.Obj (fun n => I n → V n))
    (f : ∀ n, J → V n → W n) (hf : ∀ n j, E.Equivar (f n j)) :
    ∃ w : J → U.Obj (fun n => I n → W n), ∀ᶠ ω in U.env, ∀ j i,
      U.rep (w j) ω i = f (U.idx ω) j (U.rep v ω i) := by
  let g (j : J) (n) (t : I n → V n) i := f n j (t i)
  have eqv (j) : ∀ᶠ n in ul, E.Equivar (g j n) :=
    Eventually.of_forall fun n m _ => funext fun _ => hf n j m _
  exact ⟨fun j => U.map (g j) v,
    eventually_all.mpr fun j => (U.rep_map (eqv j) v).mono fun _ => congrFun⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Couple
