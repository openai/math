module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Playback
import OAI.NumberTheory.Langlands.PriceCuts

/-!
One may read the very same result on another presentation
by prefixing also the change of presentation.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open CategoryTheory DG SatakeEq

variable {A B A' : DGCat.{0}} [Stable A] [Stable B] [Stable A'] {Z V : Type*} {n : ℕ}
variable (e : A ⟶ B) [IsIso e] (e' : A' ⟶ B) [IsIso e']
variable {u : (Fin n → Z) → (B ⟶ B)} {y : B.Obj → ℂ}
variable [Group Z] {w : (Fin n → Z) → ℝ}

lemma re_prefix [TopologicalSpace Z] {d : PlacementData Z V} {r}
    (h : (atBase u y).Good) (old : (prefixed e u y).Equations w d r) :
    (prefixed e' u y).Equations w d r := by
  apply prefixed_equations
  have read (X) : (prefixed e u y).m w ((inv e).h.obj X) = (atBase u y).m w X := by
    erw [prefixed_reading _ _ _ _ h]
    funext g
    exact congrArg (_ * ·) (h.charge.iso ((u g).h.mapIso ((DMap.hCounit e).app X)))
  obtain ⟨p,l,s,t⟩ := old.interp
  refine ⟨h,p,l,fun X => ?_,fun X => ?_⟩
  · rw [← read X]
    exact s _
  · rw [← read X]
    exact t _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
