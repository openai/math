module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Signal
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ExactColimits

/-!
# Passing to limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Beacon
open SharedCat
variable {J : Finset ℝ}

variable {A : Type*} [Category* A] [Abelian A]

section
variable {I : Type*} [Category* I] {D : I ⥤ Subsets J ⥤ A}

lemma signal_limit {c : Cone D} (t : IsLimit c)
    (h : ∀ i, Signal (D.obj i))
    (p : ∀ n : ℤ, n < J.card → PreservesLimit D (H n)) :
    Signal c.pt := by
  intro n hn
  have := p n hn
  rw [IsZero.iff_id_eq_zero]
  exact (isLimitOfPreserves (H n) t).hom_ext fun i => (h i n hn).eq_of_tgt ..

variable [HasLimitsOfShape I A] [HasExactLimitsOfShape I A]
variable {B : Type*} [Category* B] [Abelian B]
variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfShape I F]

lemma signal_after (h : ∀ i, Signal (D.obj i))
    {c : Cone (D ⋙ (Functor.whiskeringRight _ _ _).obj F)} (t : IsLimit c) :
    Signal c.pt := by
  have x : Signal (limit D) := signal_limit (limit.isLimit D) h (fun n _ => by
    have := HomologyLimit.preserves_of_exact (C := A) (J := I) (c := ComplexShape.up ℤ) n
    infer_instance)
  exact Signal.iso (t.conePointUniqueUpToIso
    (isLimitOfPreserves _ (limit.isLimit D))) (x.map F)

end

lemma signal_replete [HasCountableLimits A] [CountableAB4Star A] [Replete A]
    {D : ℕᵒᵖ ⥤ Subsets J ⥤ A} {c : Cone D} (t : IsLimit c)
    (e : ∀ i, Epi (c.π.app i))
    (h : ∀ i, Signal (D.obj i)) :
    Signal c.pt := by
  have ep {i j} (f : i ⟶ j) : Epi (D.map f) :=
    @epi_of_epi_fac _ _ _ _ _ _ _ _ (e j) (c.w f)
  refine signal_limit t h fun n hn => ?_
  have := HomologyLimit.preserves_of_acyclic n (D ⋙ (cubeFr J).cochainFunctor)
    (j := n - 1) (by change n - 1 + 1 = n; omega)
    (fun n => Tower.acyclic_of_epi fun i =>
      letI := ep (homOfLE (Nat.le_succ i)).op
      Functor.map_epi ((cubeFr J).cochainFunctor ⋙ HomologicalComplex.eval A _ n)
        (D.map (homOfLE (Nat.le_succ i)).op))
    (Tower.acyclic_of_epi fun i => (h _ _ (by omega)).epi _)
  infer_instance

section
variable {I : Type*} [Category* I] [HasColimitsOfShape I A] [HasExactColimitsOfShape I A]
variable {X Y : I → Subsets J ⥤ A} {X' Y' : Subsets J ⥤ A}
variable {a : ∀ i, X i ⟶ X'} {b : ∀ i, Y i ⟶ Y'}

lemma Reach.signal (ha : Reach a) (h : ∀ i, Signal (X i)) :
    Signal X' := by
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  exact (isColimitOfPreserves (H n) ha.result).hom_ext fun i => (h i n hn).eq_of_src ..

lemma Reach.detect (ha : Reach a) (hb : Reach b)
    (f : ∀ i, X i ⟶ Y i) (h : ∀ i, Detect (f i))
    (g : X' ⟶ Y') (w : ∀ i, a i ≫ g = f i ≫ b i) : Detect g := by
  have n {i j} (u : i ⟶ j) : ha.up u ≫ f j = f i ≫ hb.up u := by
    have := hb.mono
    rw [← cancel_mono (b j), Category.assoc, ← w, ← Category.assoc,
      ha.w, w, Category.assoc, hb.w]
  let d : ha.diagram ⟶ hb.diagram := ⟨f,@n⟩
  let ψ := Functor.whiskerRight d (H J.card)
  have := (NatTrans.mono_iff_mono_app ψ).mpr h
  exact colim.map_mono' ψ
    (isColimitOfPreserves _ ha.result)
    (isColimitOfPreserves _ hb.result) _ (fun i =>
      ((H J.card).map_comp ..).symm.trans
        ((H J.card).congr_map (w i) |>.trans ((H J.card).map_comp ..)))

end
end BSD.P3.Raw.Beacon

end OAI.NumberTheory.BirchSwinnertonDyer
