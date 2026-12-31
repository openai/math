module

public import OAI.NumberTheory.Langlands.Lee

/-! # The running representation on composites -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Bench Filter PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {P : Pier K S}
  {v : Skiff I Idle}

namespace Pier.Live

variable (l : P.Live v) (w : P.Wind)
  (X Y Z : P.wires)
include w

theorem map_seq (f : Thread.Arr X Y) (g : Thread.Arr Y Z) (r : Thread.Arr X Z)
    (hf hg hr) (e : ∀ᶠ i in P.U.f, f i ≫ₐ g i = r i) :
    l.map _ _ f hf ≫ l.map _ _ g hg = l.map _ _ r hr :=
  l.ply_seq (Years.portOpen ..) w X Y Z f g r hf hg hr e

theorem map_iso (f : Thread.Arr X Y) (hf) (h : ∀ i, (f i).IsIso) :
    IsIso (l.map _ _ f hf) := by
  let g : Thread.Arr Y X := fun i => (h i).iso.inv
  have hg : Thread.Supported P.years.portside g :=
    hf.mono fun i a => a.inv (e := (h i).iso)
  let q := l.plyIso (Years.portOpen ..) w X Y f g hf hg
    (.of_forall fun i => ⟨(h i).iso.hom_inv, (h i).iso.inv_hom⟩)
  exact q.isIso_hom

end Pier.Live
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
