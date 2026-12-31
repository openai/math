module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Prep
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Galley Galley.Brine Podium

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {z : Bow x} {r : S.Routes} {F G : Face}
  {σ τ : Type} {d : σ → ℕ} {d' : τ → ℕ}

open Tusk

variable {T : Theme I} {p : Port x T} {m : T.Records}
  {s : Lab.Stencil σ F} {c : Cup p m F s d} [Fintype σ]

omit [Fintype σ] in
private theorem stamp (c : Cup p m F s d) :
    c.aperture.stamp.Stays U F.slots := by
  refine .of_forall fun i j => ?_
  let w := m.mark F i
  change Grade.Stays (deg w.word) _
  apply Grade.stays_deg.mpr
  rw [Marker.slots_word]
  exact Finset.Subset.refl _

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Cup.Good.sleek
    (h : c.Good (big r)) : Sleek c.aperture :=
  ⟨stamp _, fun t => offcut _ _ (h.tick t).ok.toParcel (h.width t), h.passive⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
