module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Classes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp

/-!
# Relative places: basic exact sequences

Functoriality, and strict cocycles identify with relative H¹.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Function
open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {A : Type} [CommRing A] {S : Finset Nat.Primes}
variable (M : CRep A (GalS ℚ S)) {N P : CRep A (GalS ℚ S)}

abbrev leftArch := M.loc (.canon ℚ) (.infinite ratInf)
abbrev toLeft : M.cochains ⟶ M.leftArch.cochains := M.locAt _ _

local notation "α" => GalS.loc S (Ref.canon ℚ) (Place.infinite ratInf)

variable (A S) in
abbrev leftRes :
    cochainsFunctor A (GalS ℚ S) ⟶ resFunctor α ⋙ cochainsFunctor A _ where
  app M := M.toLeft
  naturality _ _ f := (rest_naturality f α).symm

variable (A S) in
abbrev plusFunctor : CRep A (GalS ℚ S) ⥤ CochainComplex (ModuleCat A) ℤ :=
  fiberComplexFunctor (leftRes A S)

section
variable {M}

abbrev Hom.plusComplex (f : M ⟶ N) : M.plusComplex ⟶ N.plusComplex :=
  (plusFunctor A S).map f

abbrev Hom.plusH (f : M ⟶ N) (i : ℤ) : M.plusH i ⟶ N.plusH i :=
  homologyMap f.plusComplex i

lemma StrictSES.plusComplex {f : M ⟶ N} {g : N ⟶ P} (h : StrictSES f g) :
    IsSES f.plusComplex g.plusComplex :=
  mappingFiber.isSES_map h.cochains (h.res α).cochains
    (h := (leftRes A S).naturality f) (h' := (leftRes A S).naturality g)

end

/-! ### Strict cocycle comparison -/

open BirchSwinnertonDyer.CochainComplex.mappingFiber hiding map_zero

def toZ : M.Pr →ₗ[A] M.Z1 where
  toFun z := ⟨z.val,z.prop.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toZ_apply (z : M.Pr) (g) : M.toZ z g = z.val g := rfl

lemma mem_Pr_iff (z : M.Z1) :
    (z : _ → M) ∈ M.Pr ↔ M.toLeft.f 1 (M.to1 z) = 0 := by
  have e : α ratInf.localConj = GalS.proj ℚ S qbarConj :=
    congrArg (GalS.proj ℚ S) IPlace.ratInf_conj
  constructor
  · intro h
    refine ContinuousMap.ext fun g => ?_
    change z (α (g 0)) = 0
    rcases ratInf.local_eq_or (g 0) with i|i
    · rw [i,map_one,z.one]
    · rw [i,e]; exact h.2
  · intro h
    refine ⟨z.prop,?_⟩
    rw [← e]
    exact congrArg (fun c => c (fun _ => ratInf.localConj)) h

def prPair : M.Pr →ₗ[A] M.plusComplex.X 1 :=
  (inl M.toLeft 1).hom.comp (M.to1.comp M.toZ)

lemma prPair_eq (z : M.Pr) :
    M.prPair z = pair M.toLeft 1 0 rfl (M.to1 (M.toZ z)) 0 := by
  apply element_ext M.toLeft 1 0 rfl
  · rw [fst_pair]
    exact fst_inl ..
  · rw [snd_pair]
    exact snd_inl ..

lemma prPair_cycle (z : M.Pr) : M.plusComplex.d 1 (1+1) (M.prPair z) = 0 := by
  rw [prPair_eq]
  refine (cycle_pair_iff M.toLeft 1 0 rfl ..).mpr ⟨M.d_to1 _,?_⟩
  rw [map_zero]
  exact (M.mem_Pr_iff (M.toZ z)).mp z.prop

def prCls : M.Pr →ₗ[A] M.plusH 1 :=
  (M.plusComplex.clsMap 1).comp (M.prPair.codRestrict _ M.prPair_cycle)

lemma prCls_apply (z : M.Pr) :
    M.prCls z = M.plusComplex.cls 1 (M.prPair z) (M.prPair_cycle z) := rfl

lemma toLeft_bijective : Bijective (M.toLeft.f 0) := by
  apply (M.to0.bijective.of_comp_iff (M.toLeft.f 0)).mp
  exact M.leftArch.to0.bijective

lemma injective_prCls : Injective M.prCls := by
  rw [injective_iff_map_eq_zero]
  intro z h
  rw [prCls_apply,cls_eq_zero_iff' _ 1 0 rfl] at h
  obtain ⟨x,h⟩ := h
  rw [prPair_eq] at h
  have s : mappingFiber.snd M.toLeft 0 (-1) rfl x = 0 := by
    have : Subsingleton (M.leftArch.cochains.X (-1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg (by decide))
    exact Subsingleton.elim ..
  have hs := congrArg (mappingFiber.snd M.toLeft 1 0 rfl) h
  rw [snd_pair,snd_d _ 0 1 (-1) rfl rfl, s,map_zero,sub_zero] at hs
  have hz : mappingFiber.fst M.toLeft 0 x = 0 :=
    M.toLeft_bijective.injective (by rw [hs,map_zero])
  have hf := congrArg (mappingFiber.fst M.toLeft 1) h
  rw [fst_d,hz,map_zero,fst_pair] at hf
  have : M.toZ z = 0 := M.to1_injective (by rw [← hf,map_zero])
  exact Subtype.ext (funext fun g => DFunLike.congr_fun this g)

lemma surjective_prCls : Surjective M.prCls := by
  intro c
  obtain ⟨x,hx,rfl⟩ := M.plusComplex.exists_cls 1 c
  obtain ⟨b,hb⟩ := M.toLeft_bijective.surjective (mappingFiber.snd M.toLeft 1 0 rfl x)
  let t := inl M.toLeft 0 b
  let y := x - M.plusComplex.d 0 1 t
  have hy : M.plusComplex.d 1 (1+1) y = 0 := by
    rw [map_sub,hx,d_d_apply,sub_zero]
  have ys : mappingFiber.snd M.toLeft 1 0 rfl y = 0 := by
    dsimp only [y,t]
    rw [map_sub,snd_d _ 0 1 (-1) rfl rfl, fst_inl,snd_inl,map_zero,sub_zero,hb,sub_self]
  have fy := congrArg (mappingFiber.fst M.toLeft (1+1)) hy
  rw [fst_d,map_zero] at fy
  let z := M.from1 _ fy

  have hz : (z : _ → M) ∈ M.Pr := by
    have sy := congrArg (mappingFiber.snd M.toLeft (1+1) 1 rfl) hy
    rw [snd_d _ 1 (1+1) 0 rfl rfl,ys,map_zero,map_zero,sub_zero] at sy
    rw [M.mem_Pr_iff z]
    exact (congrArg _ (M.to1_from1 _ fy)).trans sy
  let z' : M.Pr := ⟨z,hz⟩
  refine ⟨z',?_⟩
  have eq : M.prPair z' = y := by
    rw [prPair_eq]
    apply element_ext _ 1 0 rfl
    · rw [fst_pair]
      exact M.to1_from1 _ fy
    · rw [snd_pair,ys]
  rw [prCls_apply]
  symm
  rw [cls_eq_iff' _ 1 _ _ 0 rfl]
  exact ⟨t,by rw [eq]; dsimp only [y]; rw [sub_sub_cancel]⟩

def prEquiv : M.Pr ≃ₗ[A] M.plusH 1 :=
  .ofBijective M.prCls ⟨M.injective_prCls,M.surjective_prCls⟩

lemma prEquiv_apply (z : M.Pr) :
    M.prEquiv z = M.plusComplex.cls 1 (M.prPair z) (M.prPair_cycle z) := rfl

lemma prEquiv_fst (z : M.Pr) :
    homologyMap (π M.toLeft) 1 (M.prEquiv z) = M.cls1 (M.toZ z) := by
  rw [prEquiv_apply,homologyMap_cls,cls1_apply]
  refine cls_congr _ _ ?_
  rw [prPair_eq]
  exact fst_pair ..

variable {M}

def Hom.pr (f : M ⟶ N) : M.Pr →ₗ[A] N.Pr where
  toFun z := by
    let y := f.Z1 (M.toZ z)
    refine ⟨y, y.prop, ?_⟩
    exact (congrArg f z.prop.2).trans (map_zero _)
  map_add' _ _ := by exact Subtype.ext (funext fun _ => map_add f.hom _ _)
  map_smul' _ _ := by exact Subtype.ext (funext fun _ => map_smul f.hom _ _)

lemma Hom.pr_apply (f : M ⟶ N) (z : M.Pr) (g) : (f.pr z).val g = f (z.val g) := rfl

lemma prEquiv_natural (f : M ⟶ N) (z : M.Pr) :
    f.plusH 1 (M.prEquiv z) = N.prEquiv (f.pr z) := by
  rw [Hom.plusH,prEquiv_apply,prEquiv_apply,homologyMap_cls]
  refine cls_congr _ _ ?_
  rw [prPair_eq,prPair_eq]
  change (mappingFiber.map M.toLeft N.toLeft f.cochains (f.res α).cochains
    ((rest_naturality f α).symm)).f 1 _ = _
  rw [map_f_pair,map_zero]
  rfl

variable (M)

lemma prEquiv_boundary (z : M.Pr) (b : M.leftArch.invariants)
    (h : M.coboundary b.val = M.toZ z) :
    M.prEquiv z = -(δ' M.toLeft 0 1 rfl (M.leftArch.cls0 b)) := by
  rw [prEquiv_apply, ← map_neg, ← map_neg, cls0_apply]
  refine cls_eq_δ'_of_fst M.toLeft 0 1 rfl _ _ (M.to0 b.val) ?_ _ _ ?_
  · rw [prPair_eq,fst_pair]
    exact (M.d_to0 _).trans (congrArg M.to1 h)
  · rw [prPair_eq,snd_pair,zero_sub,Submodule.coe_neg,map_neg]
    rfl

lemma plus_nonpos (i : ℤ) (hi : i ≤ 0) : Subsingleton (M.plusH i) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z,hz,rfl⟩ := M.plusComplex.exists_cls i x
  rw [cls_eq_zero_iff]
  refine ⟨0,?_⟩
  rw [map_zero]
  have : Subsingleton (M.leftArch.cochains.X (i-1)) :=
    ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg (by omega))
  apply element_ext M.toLeft i (i-1) (by omega)
  · have hs := congrArg (mappingFiber.snd M.toLeft _ i rfl) hz
    rw [snd_d _ i (i+1) (i-1) rfl (by omega),
      Subsingleton.elim (mappingFiber.snd M.toLeft i (i-1) (by omega) z) 0,
      map_zero,sub_zero,map_zero] at hs
    rcases hi.lt_or_eq with hi | rfl
    · have : Subsingleton (M.cochains.X i) :=
        ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg hi)
      exact Subsingleton.elim ..
    · apply M.toLeft_bijective.injective
      rw [map_zero,map_zero,hs]
  · exact Subsingleton.elim ..

variable (A S) in
abbrev plusHFunctor (i : ℤ) : CRep A (GalS ℚ S) ⥤ ModuleCat A :=
  plusFunctor A S ⋙ homologyFunctor (ModuleCat A) (.up ℤ) i

variable {M} in
lemma Hom.plusH_comp (f : M ⟶ N) (g : N ⟶ P) (i : ℤ) :
    Hom.plusH (f ≫ g) i = f.plusH i ≫ g.plusH i :=
  (plusHFunctor A S i).map_comp _ _

lemma Hom.plusH_id (i : ℤ) : Hom.plusH (𝟙 M) i = 𝟙 _ :=
  (plusHFunctor A S i).map_id M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
