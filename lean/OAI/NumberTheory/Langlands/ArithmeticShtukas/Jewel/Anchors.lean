module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Rein
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour.Fare

/-! # Visa paid square at any gate fee -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications DG Emission Supply PIT Cuisine Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F G : Face} {m : S.Records} {n : T.Records}
  {H : Heart}

open Bandstand


namespace Anchors
open Rod

variable {Z : DGCat.{0}} {θ : hall U x F m ⟶ Z} {ψ : hall V y F n ⟶ Z}
  {s : Scanner Z} {B : Bandstand s H}
  {a : Flute x U F m s.high H} {b : Flute y V F n s.high H}
  (A : Cache.Tour B θ a) (D : Cache.Tour B ψ b)
  {g : Tube.Gate a.tube b.tube}
  {r : Cache.Row M (hall U x F m).Obj} {u : Cache.Row M (hall V y F n).Obj}
  {p : a.tube.Pier M} {q : b.tube.Pier M}

variable (L : Cache.Tour.Port (s := s) a p r) (R : Cache.Tour.Port (s := s) b q u)

abbrev strum (μ : M) := L.iso.inv ≫ r.cash μ

variable [GeneralizedBooleanAlgebra M]

abbrev Paid (Ω : M) :=
  Pays Ω (r.map θ.h) p (L.line A)

theorem square {Ω : M} (l : Paid A L Ω) (h : Paid D R Ω)
    (t : Tube.Pulse g p q)
    (e : A.obj L.vertex ⟶ D.obj R.vertex)
    (c : (A.line L.vertex).Matches (D.line R.vertex) e t.iso.hom) (μ : M) :
    ∃ z : θ.h.obj r.tgt ≅ ψ.h.obj u.tgt,
      θ.h.map (strum L μ) ≫ z.hom = e ≫ ψ.h.map (strum R μ) := by
  let f := (θ.h.mapIso L.iso).hom ≫ e ≫ (ψ.h.mapIso R.iso).inv
  have m : (L.line A).Matches (R.line D) f t.iso.hom :=
    Line.Matches.of_square
      ((A.line _).match_steps (θ.h.mapIso L.iso))
      ((D.line _).match_steps (ψ.h.mapIso R.iso))
      c (by
        unfold f
        erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  obtain ⟨i, ih⟩ := l.visa h t f m
  have sq : θ.h.map (r.cash μ) ≫ (Cache.Row.tgtIso i).hom = f ≫ ψ.h.map (u.cash μ) := by
    rw [← ih]
    exact i.hom.comm μ
  refine ⟨Cache.Row.tgtIso i, ?_⟩
  rw [strum, Functor.map_comp, Category.assoc, sq, strum, Functor.map_comp]
  change (θ.h.mapIso L.iso).inv ≫ ((θ.h.mapIso L.iso).hom ≫ _) ≫ _ = _
  erw [Category.assoc ((θ.h.mapIso L.iso).hom), Iso.inv_hom_id_assoc, Category.assoc]
  rfl

section

omit [Serre.Available]

variable {X X' W W' : Z.Obj}

theorem closeRight (f : X ⟶ W) (g : X' ⟶ W') (e : X ⟶ X')
    (h : ∃ z : W ≅ (DMap.h (𝟙 Z)).obj W',
      f ≫ z.hom = (e ≫ (DMap.objId _ _).inv) ≫ (DMap.h (𝟙 Z)).map g) :
    ∃ z : W ≅ W', f ≫ z.hom = e ≫ g := by
  obtain ⟨z, eq⟩ := h
  refine ⟨z ≪≫ DMap.objId Z W', ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, eq, Category.assoc e, through_id]
  simp

theorem closeBoth (f : X ⟶ W) (g : X' ⟶ W') (e : X ⟶ X')
    (h : ∃ z : (DMap.h (𝟙 Z)).obj W ≅ (DMap.h (𝟙 Z)).obj W',
      (DMap.h (𝟙 Z)).map f ≫ z.hom =
        (DMap.h (𝟙 Z)).map e ≫ (DMap.h (𝟙 Z)).map g) :
    ∃ z : W ≅ W', f ≫ z.hom = e ≫ g := by
  apply closeRight
  obtain ⟨z, eq⟩ := h
  refine ⟨(DMap.objId Z W).symm ≪≫ z, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← through_id, Category.assoc, eq,
    ← Category.assoc, through_id]

end
end Anchors
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
