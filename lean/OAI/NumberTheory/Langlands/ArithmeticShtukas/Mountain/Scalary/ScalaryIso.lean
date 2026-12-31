module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Clothes

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Bulk
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.IsCharge

/-!
# Transfer scalarity via isomorphism of arrows
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Detect.Signal CategoryTheory

variable {C : TriCat.{0}} {P : ℝ → Price C}
variable {r : ℝ} {F G : C ⥤ C}

lemma Scalary.of_arrows
    (h : Scalary P F r) (e : TriCat.Exact G)
    (sq : ∀ {X Y} (f : X ⟶ Y), ∃ (i : F.obj X ≅ G.obj X) (j : F.obj Y ≅ G.obj Y),
      F.map f ≫ j.hom = i.hom ≫ G.map f) :
    Scalary P G r := by
  let i (X) : F.obj X ≅ G.obj X := Classical.choose (sq (𝟙 X))
  refine ⟨h.pos, e, ?_, ?_, ?_⟩
  · intro u high
    have d := (h.showAt u high).display
    exact ⟨h.pos, e,
      fun X => ((P u).Z_iso (i X).symm).trans (d.charge _),
      fun _ _ x => (P u).high_iso (d.high x) (i _),
      fun _ _ x => (P u).low_iso (d.low x) (i _)⟩
  · intro f hf M hm X
    exact (hf.iso (i X).symm).trans (h.charge hf hm X)
  · intro Q p b X Y f
    have ar : EqArrow (F.map f) (G.map f) := sq f
    exact ((ar.act b).rk Q p).symm.trans (h.rank Q p b f)

lemma Scalary.of_iso (h : Scalary P F r) (e : F ≅ G) : Scalary P G r :=
  h.of_arrows (h.exact.of_iso e) fun f => ⟨e.app _, e.app _, e.hom.naturality f⟩

lemma Scalary.id (P : ℝ → Price C) : Scalary P (𝟭 _) 1 := by
  have e : TriCat.Exact (𝟭 C) := fun _ _ _ _ _ h => h
  refine ⟨zero_lt_one, e, ?_, ?_, ?_⟩
  · intro u _
    refine ⟨zero_lt_one, ?_⟩
    rw [Price.scale_one]
    exact ⟨e, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  · intro _ _ _ _ X; exact (one_mul _).symm
  · intros; exact (one_mul _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
