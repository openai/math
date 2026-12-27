module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Limits and homology

`OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit`:
* `cycles_preserves`: cycles commute with limits.
* `preserves_of_exact`: homology commutes with exact limits.
* `preserves_of_acyclic`: homology commutes with tower limits, given Milnor
  acyclicity of terms and of preceding homology.
-/

public section
noncomputable section

universe v u v' u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type u''} {c : ComplexShape ι}
variable {J : Type u'} [Category.{v'} J]


namespace HomologyLimit

variable (X : J ⥤ HomologicalComplex C c)

private def zIn (i : ι) : X ⋙ cyclesFunctor C c i ⟶ X ⋙ eval C c i where
  app n := (X.obj n).iCycles i
  naturality _ _ f := cyclesMap_i (X.map f) i

section
variable [HasLimitsOfShape J C]

set_option backward.isDefEq.respectTransparency false in
theorem cycles_preserves (i : ι) :
    PreservesLimit X (cyclesFunctor C c i) := by
  constructor
  intro t ht
  let H j := isLimitOfPreserves (eval C c j) ht
  let lift (s : Cone (X ⋙ cyclesFunctor C c i)) : s.pt ⟶ t.pt.X i :=
    (H i).lift ((Cone.postcompose (zIn X i)).obj s)
  have fac (s) (n) :
      lift s ≫ (t.π.app n).f i = s.π.app n ≫ (X.obj n).iCycles i := (H i).fac _ _
  have w (s) : lift s ≫ t.pt.d i (c.next i) = 0 := by
    refine (H _).hom_ext fun n => ?_
    change _ ≫ (t.π.app n).f _ = _
    rw [Category.assoc, ← Hom.comm, ← Category.assoc, fac, Category.assoc, iCycles_d,
      comp_zero, zero_comp]
  refine ⟨⟨fun s => t.pt.liftCycles _ _ rfl (w s), ?_, ?_⟩⟩
  · intro s n
    change _ ≫ cyclesMap _ _ = _
    rw [← cancel_mono ((X.obj n).iCycles i), Category.assoc, cyclesMap_i,
      liftCycles_i_assoc, fac]
  · intro s m hm
    rw [← cancel_mono (t.pt.iCycles i), liftCycles_i]
    refine (H i).hom_ext fun n => ?_
    change _ ≫ (t.π.app n).f _ = _ ≫ (t.π.app n).f _
    rw [fac, ← hm, Category.assoc, ← cyclesMap_i, Category.assoc]
    rfl

end

private theorem iso_right {A B D A' B' D' : C}
    {f : A ⟶ B} {g : B ⟶ D} [Epi g] (e : ExactPair f g)
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} (e' : ExactPair f' g') (h : Epi g')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (ha : IsIso a) (hb : IsIso b)
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ d) : IsIso d := by
  have z := ExactPair.cokernel g
  rw [z.epi_iff.mp inferInstance] at z
  have : Mono d := z.four_mono' (k' := 0) e' e.zero a b d (𝟙 _) hf hg (by simp)
    inferInstance inferInstance inferInstance
  have : Epi d := epi_of_epi_fac hg.symm
  exact isIso_of_mono_of_epi d

variable (i : ι)

private lemma d_nat {K L : HomologicalComplex C c} (f : K ⟶ L) (j : ι) :
    f.f j ≫ L.toCycles j i = K.toCycles j i ≫ cyclesMap f i := by
  rw [← cancel_mono (L.iCycles i)]
  simp

private def dIn : X ⋙ eval C c (c.prev i) ⟶ X ⋙ cyclesFunctor C c i where
  app n := (X.obj n).toCycles (c.prev i) i
  naturality _ _ f := d_nat i (X.map f) _

private def π : X ⋙ cyclesFunctor C c i ⟶ X ⋙ homologyFunctor C c i where
  app n := (X.obj n).homologyπ i
  naturality _ _ f := (homologyπ_naturality (X.map f) i).symm

private lemma π_exact' (K : HomologicalComplex C c) :
    ExactPair (K.toCycles (c.prev i) i) (K.homologyπ i) :=
  .of_isCokernel (K.toCycles_comp_homologyπ ..) (K.homologyIsCokernel _ i rfl)

private lemma π_exact : ExactPair (dIn X i) (π X i) :=
  .of_app fun n => π_exact' i (X.obj n)

private local instance : Epi (π X i) :=
  (NatTrans.epi_iff_epi_app _).mpr fun n =>
    inferInstanceAs (Epi ((X.obj n).homologyπ i))

section
variable [HasLimitsOfShape J C]

private theorem preserves_of_lim_exact
    (e : ExactPair (limMap (dIn X i)) (limMap (π X i))) (h : Epi (limMap (π X i))) :
    PreservesLimit X (homologyFunctor C c i) := by
  suffices IsIso (limit.post X (homologyFunctor C c i)) from preservesLimit_of_isIso_post _ _
  have := cycles_preserves X i
  refine iso_right (π_exact' i (limit X)) e h
    (limit.post X (eval C c _)) (limit.post X (cyclesFunctor C c i)) _
    (inferInstanceAs (IsIso (limit.post X (eval C c _))))
    (inferInstanceAs (IsIso (limit.post X (cyclesFunctor C c i)))) ?_ ?_
  · refine limit.hom_ext fun n => ?_
    erw [Category.assoc, limMap_π, limit.post_π_assoc, Category.assoc, limit.post_π]
    exact d_nat i (limit.π X n) _
  · refine limit.hom_ext fun n => ?_
    erw [Category.assoc, limMap_π, limit.post_π_assoc, Category.assoc, limit.post_π]
    exact (homologyπ_naturality (limit.π X n) i).symm

theorem preserves_of_exact [HasExactLimitsOfShape J C] :
    PreservesLimitsOfShape J (homologyFunctor C c i) :=
  ⟨fun {X} => preserves_of_lim_exact X i ((π_exact X i).map lim)
    (inferInstanceAs (Epi (lim.map (π X i))))⟩

end

private lemma ses_right : IsSES (image.ι (dIn X i)) (π X i) := by
  refine ⟨?_, inferInstance, inferInstance⟩
  rw [← exactPair_epi_comp_iff (factorThruImage _), image.fac]
  exact π_exact X i

private lemma ses_left (h : c.next (c.prev i) = i) :
    IsSES (zIn X (c.prev i)) (factorThruImage (dIn X i)) := by
  refine ⟨?_, ?_, inferInstance⟩
  · rw [← exactPair_comp_mono_iff (image.ι _), image.fac]
    refine .of_app fun n => ?_
    change ExactPair ((X.obj n).iCycles _) ((X.obj n).toCycles _ _)
    rw [← exactPair_comp_mono_iff ((X.obj n).iCycles i), toCycles_i]
    exact .of_isKernel ((X.obj n).iCycles_d ..) ((X.obj n).cyclesIsKernel _ i h)
  · exact (NatTrans.mono_iff_mono_app _).mpr fun n =>
      inferInstanceAs (Mono ((X.obj n).iCycles _))

open Tower
variable [HasCountableLimits C] [CountableAB4Star C] (Y : ℕᵒᵖ ⥤ HomologicalComplex C c)

theorem cycles_acyclic
    (h : Acyclic (Y ⋙ eval C c (c.prev i)))
    (h' : Acyclic (Y ⋙ homologyFunctor C c i)) :
    Acyclic (Y ⋙ cyclesFunctor C c i) :=
  acyclic_extension (ses_right Y i).shortExact (h.of_epi (factorThruImage (dIn Y i))) h'


/-- Milnor isomorphism in the case of acyclic complex terms and acyclic preceding homology.
See also `Tower.acyclic_of_epi`. -/
theorem preserves_of_acyclic {j : ι} (rel : c.Rel j i)
    (h : ∀ k, Acyclic (Y ⋙ eval C c k))
    (h' : Acyclic (Y ⋙ homologyFunctor C c j)) :
    PreservesLimit Y (homologyFunctor C c i) := by
  have := c.prev_eq' rel
  subst j
  have epi : Epi (lim.map (factorThruImage (dIn Y i))) :=
    (shortExact_lim (ses_left Y i (c.next_eq' rel)).shortExact
      (cycles_acyclic _ Y (h _) h')).epi_g
  have e : IsSES (lim.map (image.ι (dIn Y i))) (lim.map (π Y i)) :=
    (shortExact_lim (ses_right Y i).shortExact
      ((h _).of_epi (factorThruImage (dIn Y i)))).ses
  refine preserves_of_lim_exact Y i ?_ e.epi
  have := (exactPair_epi_comp_iff (lim.map (factorThruImage (dIn Y i)))).mpr e.toExactPair
  rw [← Functor.map_comp, image.fac] at this
  exact this

end HomologyLimit

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
