module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Row
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailDiff

/-!
# Making the fast contraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
universe v
variable {C : Type*} [Category.{v} C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

attribute [local instance]
  Abelian.hasFiniteBiproducts HasFastSums.hasFiniteBiproducts

variable [FDel C]

/-- Conditions on a mixed diagram, with cost `r` and price `B`. -/
structure Gust (e : targetDiag M ⟶ sourceDiag M) (r B : ℝ) : Prop where
  copy : ∀ a, Del 0 (e.app a)
  target : ∀ (x y : Mix J J), x.tgt ≠ ∅ → ∀ f : x ⟶ y, Del (-r) (M.map f)
  leap : ∀ (x y : Mix J J), x.tgt = ∅ → y.tgt ≠ ∅ → ∀ f : x ⟶ y, Del B (M.map f)
  quick : ∀ a ⦃s t⦄ (f : s ⟶ t), Del 0 ((rowDiag M a).map f)
  test : ∀ a (F : Fast C ⥤ AddCommGrpCat.{v}) [F.Additive],
    ∀ i : ℤ, i < (J \ a.1).card →
      ((cubeFr _).cochain (Fast.lift _ (quick a) ⋙ F)).ExactAt i

omit [FDel C] in
/-- Absolute exactness suffices to get a contraction, simultaneously
in all absolutely exact degrees. -/
lemma contraction [IsIdempotentComplete C] (K : CochainComplex C ℤ) :
    ∃ h : ∀ i j, K.X i ⟶ K.X j, ∀ i, AbsoluteExactAt K i →
      h i (i-1) ≫ K.d (i-1) i + K.d i (i+1) ≫ h (i+1) i = 𝟙 _ := by
  obtain ⟨L,e,_,_,z⟩ := exists_trim K
  let p := e.homotopyHomInvId.symm
  refine ⟨p.hom, fun i hi => ?_⟩
  have := p.comm i
  rw [dNext_eq _ (show i+1=i+1 by rfl), prevD_eq _ (show i-1+1=i by omega),
    comp_f, (z i hi).eq_of_tgt (e.hom.f i) 0, zero_comp, add_zero, id_f] at this
  exact (add_comm ..).trans this.symm

namespace Gust

variable [HasFastSums C]
variable {e : targetDiag M ⟶ sourceDiag M} {r B : ℝ} (h : Gust e r B) (d : ℤ)

abbrev fast (a) :=
  (rc a d).cochain (Fast.lift _ (h.quick a))

abbrev slow (a) :=
  ((Fast.forget C).mapHomologicalComplex _).obj (h.fast d a)

def quilt : Quilt M d where
  e := e
  R := h.slow d
  frame a := (Cell.Frame.canonical (rc a d) (Fast.lift _ (h.quick a))).map (Fast.forget C)
  X i := (fastSum (fun a => (h.slow d a).X i)).obj
  p _ := (fastSum _).toParts

lemma breeze : (h.quilt d).Breeze r B where
  quick a := by
    let s := Cell.Frame.canonical (rc a d) (Fast.lift _ (h.quick a))
    exact ⟨fun n i => (s.π n i).fast, fun n i => (s.ι n i).fast⟩
  in_fast i := (fastSum (fun a => (h.slow d a).X i)).ι_del
  out_fast i := (fastSum (fun a => (h.slow d a).X i)).π_del
  copy := h.copy
  target := h.target
  leap := h.leap

lemma abs_fast (a) (i : ℤ) (hi : i - d < J.card) :
    AbsoluteExactAt (h.fast d a) i :=
  (absoluteExactAt_iff_test ..).mpr fun F _ =>
    row_exact (.canonical ..) F hi (h.test a F)

variable [HasFastSplitting C]

lemma brake : Nonempty (h.quilt d).Brake := by
  choose g hg using fun a => contraction (h.fast d a)
  exact ⟨⟨fun a i j => (g a i j).f, fun a i j => (g a i j).fast,
    fun a i hi => congrArg Fast.Hom.f (hg a i (h.abs_fast d a i hi))⟩⟩

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
variable (hr : 0 ≤ r) (pos : J.card * r < B) (hf : Inverting F)
variable (i : ℤ) (hi : i - d < J.card)
include h hr pos hf hi

lemma loop_exact :
    ((F.mapHomologicalComplex _).obj (h.quilt d).loop).ExactAt i :=
  ((h.brake d).some.absolute (h.breeze d) hr pos F hf i hi).exactAt

/-- Factoring through the loop kills realized cohomology. -/
lemma zero
    {A L : Faces J ⥤ D}
    (a : (Quilt.fold J).functor ⋙ A ⟶ M ⋙ F)
    (compat : ∀ x, a.app (Mix.target J J x) ≫ F.map (e.app x) = a.app (source J J x))
    (b : A ⟶ L) (t : targetDiag (M ⋙ F) ⟶ L)
    (w : ∀ x, a.app (Mix.target J J x) ≫ t.app x = b.app x) :
    homologyMap ((sc J d).cochainMap b) i = 0 :=
  (h.quilt d).zero_target F (h.loop_exact d F hr pos hf i hi) a compat b t w

end Gust

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
