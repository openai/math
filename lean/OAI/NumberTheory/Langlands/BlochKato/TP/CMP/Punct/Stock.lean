module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Return

/-!
# A transfer with splitting
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

structure Stock (E : Point) where
  u : Ultrafilter ℕ
  late : (u : Filter ℕ) ≤ Filter.atTop
  size : Cardinal.{0}
  T : Point.Transfer (fun _ => E) u (fun _ => 1) (fun _ => size)
  split : Return.Split T

abbrev Stock.target {E} (S : Stock E) := S.T.target

theorem Stock.large (api : Point.Completion) (E : Point) (κ) :
    ∃ S : Stock E, κ ≤ S.size := by
  let u : Ultrafilter ℕ := .of Filter.atTop
  obtain ⟨T⟩ := api (fun _ => E) u (fun _ => 1) (fun _ => max κ (Cardinal.mk E.M))
    (by simp) (by simp)
  obtain ⟨s⟩ := Return.split_exists T (.of_forall fun _ => le_max_right ..)
  exact ⟨⟨u,Ultrafilter.of_le _,_,T,s⟩,le_max_left ..⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
