module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.InflationLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LanceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ReroleLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Breeze

/-!
# Role inflation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

section
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {S : Store} {r : S.Routes}
variable {a : Room K r} {s : ℕ → ℕ} {F : Face}

set_option backward.isDefEq.lazyProjDelta false

lemma Room.reroles (h : a.Good s F) :
    (a.years (small r)).Reroles a.U (fun _ => small r) (fun _ => big r) a.btn s F a.recd where
  roles := Eventually.of_forall fun _ => Layout.sub₁
  region := Eventually.of_forall fun _ => le_rfl
  common := ⟨8, Eventually.of_forall fun _ =>
    Layout.frequent₀.mono fun _ hm => ⟨Or.inr hm, hm⟩⟩
  back := Eventually.of_forall fun _ => le_rfl
  src := Years.Grown.resize h (a.plan (small r)) (Eventually.of_forall fun _ => small_valid r)
  tgt := h

end
set_option backward.isDefEq.lazyProjDelta false

lemma inflationLaw [ReroleLaw] [LanceLaw] : InflationLaw where
  iso {K} _ _ {S r} _ _ {a} _ {s F} h t := by
    have e := a.reroles h
    have q : DMap.mk (a.inflate F) = _ :=
      (a.port.lanced a.recd F .direct (small r) (big r)).up e.enlarges Layout.sub₁ le_rfl t
    exact q.symm ▸ e.iso

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
