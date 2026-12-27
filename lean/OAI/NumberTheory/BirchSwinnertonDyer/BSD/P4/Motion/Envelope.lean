module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Testing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FloorChoice

/-!
# Canvas inputs for packet comparison
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Motion

open Rect SharedCat P3.Global Canvas

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

open Entries
open scoped ZeroObject
open scoped BottomWeight

variable {p : Cfg} {M : Type} [Finite M] {s t : Set ℝ}

section

variable {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]

abbrev outcome (X : Canvas p M s (Env.empty P)) (j : ℤ)
    {C : Type*} [Category* C] [Abelian C] (F : P ⥤ C) [F.Additive] : PIP C :=
  (X.apply F).chain.homology j

variable {I : Type}
universe u v
variable {L : Type u} [Category.{v} L] [Preadditive L] [HasFiniteBiproducts L]
    [HasBinaryBiproducts L]

structure Dyed (G : L ⥤ (I → P)) (X : I → Canvas p M s (Env.empty P)) : Prop where
  uniform : ∃ r, ∀ i, Ready ((X i).ink.post (Env.free P)) r s
  lifts : ∃ Z : Inks p M L, ∀ i : I, Nonempty (Z.post (G ⋙ Pi.eval _ i) ≅ (X i).ink)

variable {G : L ⥤ (I → P)} [G.Additive]

theorem print_packet (sc : Scene G) (X : I → Canvas p M s (Env.empty P)) (h : Dyed G X)
    (j : ℤ) (hj : Large s (j + 1))
    (balanced : L → Prop)
    (reach : ∀ e, ∃ d, balanced d ∧ ∃ i : e ⟶ d, Infl G i)
    (C : Type*) [Category.{max u v} C] [Abelian C] :
    ∃ S : ShortComplex L, balanced S.X₂ ∧ balanced S.X₃ ∧
      ∀ (i : I) (F : P ⥤ C) [F.Additive],
        Nonempty (outcome (X i) j F ≅
          PIP.const.obj ((S.map (G ⋙ (Pi.eval _ i ⋙ F))).homology)) := by
  obtain ⟨⟨r, hr⟩, Z, e⟩ := h
  let Y : Canvas p M s sc.exactData := ⟨Z, r, Ready.reflect (Entries.tests sc)
    (fun i => ⟨Z.obj i, ⟨Iso.refl _⟩⟩)
    (fun i => (hr i).iso
      (asIso (Z.whisker (sc.evalIso (Pi.eval _ i ⋙ Env.free P)).hom) ≪≫
        (View.postFunctor (Env.free P)).mapIso (e i).some).symm)⟩

  obtain ⟨K, hK, cmp⟩ := Y.finite_packet (C := C) j hj balanced fun e => by
    obtain ⟨d, hd, i, hi⟩ := reach e
    exact ⟨d, hd, i, sc.infl_inc hi⟩
  refine ⟨K.sc j, hK j (by omega) (by omega),
    hK ((ComplexShape.up ℤ).next j) (by simp; omega) (by simp), ?_⟩
  intro i F _
  let w : Wash sc.exactData C := ⟨_, sc.mapsSES (Pi.eval _ i ⋙ F)⟩
  let g : ((X i).apply F).ink ≅ (Y.paint w).ink :=
    (View.postFunctor F).mapIso (e i).some.symm
  have := ((X i).apply F).iso_map (Y.paint w) g.hom (Canvas.Clear.of_isIso s _)
  exact ⟨asIso (HomologicalComplex.homologyMap
      (((X i).apply F).map (Y.paint w) g.hom (Set.Subset.refl _)) j) ≪≫ (cmp w).some ≪≫
    ((K.sc j).map w.functor).mapHomologyIso PIP.const⟩

end

namespace PrintKit

variable {C : Type 1} [Category.{1} C] [Abelian C]
  {R : Type} [Ring R] {W : RObj R C} {m : Masks.{1, 0, 0} W.X}
  {r : Len C ℝ} {d : Type} [Fintype d] {b : Station W m r d}
  (k : PrintKit b)

theorem measures
    (X : Cell d → Canvas p M s (Env.empty (MatP R)))
    (hX : Dyed k.toKit.ground X) (j : ℤ) (hj : Large s (j + 1))
    {H : RObj R C → C}
    (ratio : ∀ q (U : RObj R C), Ratio q (outcome (X q) j U.evalP) (PIP.const.obj (H U))) :
    k.Measures H := by
  let K := k.toKit
  have := K.scene.add
  obtain ⟨S, h₂, h₃, hi⟩ := print_packet K.scene X hX j hj (fun x => K.balanced x.obj)
    (fun x => by
      obtain ⟨y, i, hy, h⟩ := K.reaches_balanced x
      exact ⟨y, hy, i, h⟩) C
  exact ⟨S.map K.E.ι, h₂, h₃, fun U q => Ratio.of_map PIP.const
    ((ratio q U).iso (hi q U.evalP).some (Iso.refl _))⟩

end PrintKit

end
end BSD.P4.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
