module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange

/-!
# Testing cochain exactness
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

open HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {P : ObjectProperty C} {ι : Type*} {T : ι → C ⥤ D} [∀ i, (T i).Additive]

lemma Tests.first_lift (t : Tests P T) (K : CochainComplex C ℤ)
    (hK : ∀ n, P (K.X n)) (z : IsZero (K.X 0))
    (h : ∀ i, (((T i).mapHomologicalComplex _).obj K).ExactAt 2) : P (K.homology 1) := by
  have hk := (t.lift_reflect (K.sc 2) (hK _) (hK _) (hK _) h).2
  change P (kernel (K.d ((ComplexShape.up ℤ).prev 2) 2)) at hk
  refine t.iso (((K.sc 1).cyclesIsoKernel).symm ≪≫
    K.isoHomologyπ 0 1 (by simp) (z.eq_of_src ..)) ?_
  change P (kernel (K.d 1 ((ComplexShape.up ℤ).next 1)))
  rw [show (ComplexShape.up ℤ).prev 2 = 1 by simp] at hk
  rwa [show (ComplexShape.up ℤ).next 1 = 2 by simp]

lemma Tests.quasiIsoAt_reflect (t : Tests P T)
    [∀ i, PreservesFiniteLimits (T i)] [∀ i, PreservesFiniteColimits (T i)]
    {K L : CochainComplex C ℤ} {f : K ⟶ L} {n : ℤ}
    (hK : P (K.homology n)) (hL : P (L.homology n))
    (h : ∀ i, QuasiIsoAt (((T i).mapHomologicalComplex _).map f) n) :
    QuasiIsoAt f n := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine t.isIso_reflect _ hK hL fun i => ?_
  let g : K.sc n ⟶ L.sc n := (shortComplexFunctor _ _ n).map f
  change IsIso ((T i).map (ShortComplex.homologyMap g))
  rw [← isIso_comp_left_iff ((K.sc n).mapHomologyIso (T i)).hom,
    ← ShortComplex.mapHomologyIso_hom_naturality g (T i), isIso_comp_right_iff]
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (h i)

attribute [local instance] Abelian.hasFiniteBiproducts
variable {α β : Type*} [Finite α] [Finite β] [Preorder α] [Preorder β] {X : α ⥤ C}

lemma SumClosed.cochain (s : SumClosed P) (c : Cell α) (h : ∀ a, P (X.obj a)) (n : ℤ) :
    P ((c.cochain X).X n) := by
  have := s.closedFinite
  exact P.prop_of_isLimit_fan
    (limit.isLimit (Discrete.functor (fun a : {a // c.deg a = n} => X.obj a)))
    (fun a => h a)

lemma Tests.cochain_reflect (t : Tests P T) (c : Cell α) (h : ∀ a, P (X.obj a)) (n : ℤ)
    (he : ∀ i, (c.cochain (X ⋙ T i)).ExactAt n) : (c.cochain X).ExactAt n :=
  t.exactAt_reflect _ (t.toSumClosed.cochain c h) _ (fun i =>
    (exactAt_iff_of_quasiIsoAt (c.cochainIso (T i) X).hom n).mpr (he i))

lemma Cell.exactAt_post (c : Cell α) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (h : (c.cochain X).ExactAt n) : (c.cochain (X ⋙ F)).ExactAt n :=
  (exactAt_iff_of_quasiIsoAt (c.cochainIso F X).hom n).mp (h.map F)

lemma Cell.FaceMap.quasiIsoAt_post {c : Cell β} {d : Cell α} (f : FaceMap c d) {Y : β ⥤ C}
    (a : f.functor ⋙ X ⟶ Y) (F : C ⥤ D) [F.Additive] (n : ℤ) :
    QuasiIsoAt (f.resWith (X := X ⋙ F) (Functor.whiskerRight a F)) n ↔
      QuasiIsoAt ((F.mapHomologicalComplex _).map (f.resWith a)) n := by
  rw [← quasiIsoAt_iff_comp_left (d.cochainComparison F X), ← f.compare_resWith,
    quasiIsoAt_iff_comp_right]

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
