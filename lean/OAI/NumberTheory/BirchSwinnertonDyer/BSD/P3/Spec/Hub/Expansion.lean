module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Compact

/-!
# Laurent bridge: expansion diagram
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open _root_.HomologicalComplex HomologicalComplex Raw Common

variable {C : P4.Context} (D : Sheet C)

/-! ## Wiring -/

abbrev wire : Wire (plaza C) where
  F := D.WC .f
  colim := inferInstanceAs (PreservesColimits (D.WC .f))
  exact := inferInstanceAs (PreservesFiniteLimits (D.WC .f))
  additive := inferInstanceAs (D.PWC .f).Additive
  left := inferInstanceAs (PreservesFiniteLimits (D.PWC .f))
  right := inferInstanceAs (PreservesFiniteColimits (D.PWC .f))

def warp : Warp (wire D) D.W where
  turn := inv D.wTag.bf ≫ D.wTag.ba
  turn_iso A _ := by
    have := D.wTag_ba A
    exact inferInstanceAs (IsIso ((inv D.wTag.bf).app A ≫ D.wTag.ba.app A))

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (A : Atlas K S) (J : Finset ℝ)

abbrev mer : Target (wire D) (globalC K S) where
  obj M := A.meroC .f D J (rep M)
  map a := (A.meroFunctorC .f D J).map (arrow a)
  ident M := (A.meroFunctorC .f D J).map_id (rep M)
  comp a b := (A.meroFunctorC .f D J).map_comp (arrow a) (arrow b)
  ses _ _ h := ses_iff.mpr (A.mero_isSESC .f D J (ses_arrow h))
  eval M := A.meroEvalC .f D J (rep M)
  natural a := A.meroEval_naturalityC .f D J (arrow a)

abbrev laur (w : Place K) : Target (wire D) (localC A w) where
  obj M := A.anyC .f D J w (rep M)
  map a := (A.anyFunctorC .f D J w).map (arrow a)
  ident M := (A.anyFunctorC .f D J w).map_id (rep M)
  comp a b := (A.anyFunctorC .f D J w).map_comp (arrow a) (arrow b)
  ses _ _ h := ses_iff.mpr (A.any_isSESC .f D J w (ses_arrow h))
  eval M := A.anyEvalC .f D J w (rep M)
  natural a := A.anyEval_naturalityC .f D J w (arrow a)

/-! ## Expansion with local dial change -/

section
variable (N : FRep (GalS K S))

abbrev expand (w : Place K) :=
  A.locAtC .f D J N w ≫ (A.toAnyC .f D J N w).hom

abbrev parts :=
  changeParts (A.placesPartsC .f D J N) fun w => A.toAnyC .f D J N w.val

lemma expand_natural {N N' : FRep (GalS K S)} (f : N ⟶ N') (w : Place K) :
    (A.meroFunctorC .f D J).map f ≫ expand D A J N' w =
      expand D A J N w ≫
        (A.anyFunctorC .f D J w).map ((FRep.resFunctor (GalS.loc S A.ref w)).map f) := by
  rw [expand, A.locAt_naturalityC_assoc, A.toAny_naturalityC, expand, Category.assoc]

lemma expand_eval (w : Place K) :
    A.meroEvalC .f D J N ≫ expand D A J N w =
      (D.CWC .f).map (N.obj.ambientLocAt A.ref w) ≫
        A.anyEvalC .f D J w (N.res (GalS.loc S A.ref w)) := by
  rw [expand, A.meroEval_locAtC_assoc, A.laurentEval_toAnyC]

lemma expand_π (w : SPlace K S) :
    A.locC .f D J N ≫ (parts D A J N).π w = expand D A J N w.val :=
  A.loc_πC_assoc .f D J N w _

lemma eval_π (w : SPlace K S) :
    A.placesEvalC .f D J N ≫ (parts D A J N).π w =
      (D.CWC .f).map ((A.ambientParts N).π w) ≫
        A.anyEvalC .f D J w.val (N.res (GalS.loc S A.ref w.val)) := by
  dsimp only [parts, changeParts]
  rw [A.placesEval_πC_assoc, A.laurentEval_toAnyC]

end

abbrev diagram : Expansion (wire D) (source A) where
  mer := mer D A J
  laur w := laur D A J w.val
  expand M w := expand D A J (rep M) w.val
  natural a w := expand_natural D A J (arrow a) w.val
  comm M w := expand_eval D A J (rep M) w.val
  compact M := gather (A.locC .f D J (rep M)) (parts D A J (rep M)) _
    (expand_π D A J (rep M))
  onFiber M := gatherOver (hφ := piComplex.lift_π _) (hψ := expand_π D A J (rep M))
    (A.placesEvalC .f D J (rep M)) (A.meroEval_locC .f D J (rep M))
    (eval_π D A J (rep M))

variable (M : Coeff (GalS K S))

lemma comparison (i : ℤ) :
    (diagram D A J).comparison M i =
      (D.PWC .f).map (compactStandard A M i).hom ≫ A.alphaC .f D J (rep M) i :=
  (A.alpha_facC .f D J (rep M) i).symm

lemma global_alpha (i : ℤ) :
    alpha (wire D).W ((mer D A J).eval M) i =
      (D.PWC .f).map (globalStandard M i).hom ≫ A.meroAlphaC .f D J (rep M) i :=
  (A.meroAlpha_facC .f D J (rep M) i).symm

lemma local_alpha (w : Place K) (M : Coeff (GalAbs w.Completion)) (i : ℤ) :
    alpha (wire D).W ((laur D A J w).eval M) i =
      (D.PWC .f).map (localStandard A w M i).hom ≫ A.anyAlphaC .f D J w (rep M) i :=
  (A.anyAlpha_facC .f D J w (rep M) i).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
