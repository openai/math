module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-!
# Existence of a positive-rank twisted vector bundle

On any Noetherian scheme of finite dimension with ample line bundle, for
a strict torsion cocycle of étale units. (Compare de Jong, "A result of Gabber".)
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

class Gabber : Prop where
  many {X : Scheme.{0}} [IsNoetherian X] (dim : Order.krullDim X < ⊤)
    (ample : ∃ L : X.Line, L.IsAmple) {ι : Type} [Finite ι]
    (g : ι → X.Gerb) (hg : ∀ i, ∃ n : ℕ, 0 < n ∧ (g i)^n = 1) :
    ∃ r : ℕ, 0 < r ∧ ∀ i, ∃ B : X.TB (Fin r), B.Charge (g i)

lemma Gabber.exists_tb [Gabber] {X : Scheme.{0}} [IsNoetherian X] (dim : Order.krullDim X < ⊤)
    (ample : ∃ L : X.Line, L.IsAmple) {g : X.Gerb} {n : ℕ} (hn : 0 < n) (hg : g^n = 1) :
    ∃ r : ℕ, 0 < r ∧ ∃ B : X.TB (Fin r), B.Charge g := by
  obtain ⟨r,h,b⟩ := Gabber.many dim ample (fun _ : Unit => g) fun _ => ⟨n,hn,hg⟩
  exact ⟨r,h,b ()⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD
