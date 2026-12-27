module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Descent
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Translated charts are patches

We first transfer the stickiness property. Then we obtain smoothness
because after base change the translated chart has the same local rings as
the original one by stickiness back in the translated chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open scoped TensorProduct
open IsLocalRing

variable {R A B C T S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [CommRing T] [CommRing S]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R S]

/-- Two local maps can be amalgamated into an auxiliary nonzero ring. -/
lemma local_ap [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) [IsLocalHom f] [IsLocalHom g] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (b : B →ₐ[R] T) (c : C →ₐ[R] T),
      Nontrivial T ∧ b.comp f = c.comp g := by
  let k := ResidueField A
  have : IsLocalHom f.toRingHom := ⟨IsLocalHom.map_nonunit (f := f)⟩
  have : IsLocalHom g.toRingHom := ⟨IsLocalHom.map_nonunit (f := g)⟩
  let := (ResidueField.map f.toRingHom).toAlgebra
  let := (ResidueField.map g.toRingHom).toAlgebra
  let F := ResidueField B
  let L := ResidueField C
  let b := (fst k F L).toRingHom.comp (residue B)
  let c := (snd k F L).toRingHom.comp (residue C)
  have e (x : A) : b (f x) = c (g x) := by
    change fst k F L (residue B (f.toRingHom x)) = snd k F L (residue C (g.toRingHom x))
    rw [← ResidueField.map_residue,← ResidueField.map_residue]
    exact ((fst k F L).commutes _).trans ((snd k F L).commutes _).symm
  let alg := (b.comp (algebraMap R B)).toAlgebra
  refine ⟨F ⊗[k] L,inferInstance,alg,{b with commutes' := fun _ => rfl},
    {c with commutes' := fun x => ?_},
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k F L
      (algebraMap k F).injective (algebraMap k L).injective, AlgHom.ext e⟩
  change c (algebraMap R C x) = b (algebraMap R B x)
  rw [← g.commutes,← e,f.commutes]

variable (S) in
lemma hits_right [IsLocalRing A] [IsLocalRing B] [Module.Finite R S]
    (f : A →ₐ[R] B) [IsLocalHom f] : HitsMax (withRight S f) := by
  intro m hm
  have hm' : (m.under A).IsMaximal := by infer_instance
  let := Ideal.Quotient.field m
  let i := Ideal.Quotient.mkₐ R m
  let g := i.comp (fst R A S)
  have : IsLocalHom g := by
    constructor
    intro x hx
    by_contra hn
    have : x ∈ m.under A := (eq_maximalIdeal hm').symm ▸ (show x ∈ maximalIdeal A from hn)
    exact hx.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr this)
  obtain ⟨T,_,_,b,c,_,he⟩ := local_ap f g
  let a := pair b ((c.comp i).comp (snd R A S))
  have : a.comp (withRight S f) = c.comp i := by
    unfold a
    apply tensor_ext
    · rw [AlgHom.comp_assoc,withRight.left,← AlgHom.comp_assoc,pair_fst,he]
      rfl
    · rw [AlgHom.comp_assoc,withRight.right,pair_snd]
  obtain ⟨q,hq⟩ := Ideal.exists_maximal T
  refine ⟨q.comap a.toRingHom,inferInstance,(hm.eq_of_le ?_ ?_).symm⟩
  · exact Ideal.IsPrime.ne_top inferInstance
  intro x hx
  have hx' : i x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  change (a.comp (withRight S f)) x ∈ q
  rw [this,AlgHom.comp_apply,hx',map_zero]
  exact q.zero_mem

/-- Local sections which are unique on torsion-free rings. -/
lemma section_of_local [Algebra A B] [IsScalarTower R A B] [Module.IsTorsionFree R B]
    (loc : ∀ (m : Ideal A) [m.IsMaximal], Nonempty (B →ₐ[A] Localization.AtPrime m))
    (uniq : ∀ {C : Type} [CommRing C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
      [Module.IsTorsionFree R C] (f g : B →ₐ[A] C), f = g) :
    Nonempty (B →ₐ[A] A) := by
  suffices Function.Bijective (alg A A B) from
    ⟨(AlgEquiv.ofBijective _ this).symm.toAlgHom⟩
  constructor
  · intro a b e
    refine Module.eq_of_localization_maximal
      (fun m : Ideal A => Localization.AtPrime m) (fun m _ => Algebra.linearMap A _) a b ?_
    intro m _
    obtain ⟨f⟩ := loc m
    exact (f.commutes a).symm.trans ((congrArg f e).trans (f.commutes b))
  intro x
  let M := LinearMap.range (Algebra.linearMap A B)
  change x ∈ M
  suffices M.colon {x} = ⊤ by
    have := Submodule.mem_colon_singleton.mp (this.symm ▸ (show (1 : A) ∈ (⊤ : Ideal A) from trivial))
    rwa [one_smul] at this
  by_contra h
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨f⟩ := loc m
  let S := m.primeCompl
  let T := S.map (algebraMap A B)
  let C := Localization T
  have : IsScalarTower R A C :=
    .of_algebraMap_eq (fun z => by
      rw [IsScalarTower.algebraMap_apply R B C,IsScalarTower.algebraMap_apply A B C,
        IsScalarTower.algebraMap_apply R A B])
  have : Module.IsTorsionFree R C := tf_localization _
  let i := alg A B C
  let u : Localization.AtPrime m →ₐ[A] C :=
    IsLocalization.liftAlgHom (f := alg A A C) (fun s : S => by
      change IsUnit (algebraMap A C s)
      rw [← i.commutes]
      exact IsLocalization.map_units C (⟨_,s,s.prop,rfl⟩ : T))
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj S (f x)
  dsimp at e
  apply_fun u at e
  rw [map_mul,← AlgHom.comp_apply,uniq (u.comp f) i,u.commutes,u.commutes,← i.commutes,
    ← i.commutes,← map_mul] at e
  obtain ⟨⟨_,b,hb,rfl⟩,hb'⟩ := IsLocalization.exists_of_eq (M := T) (S := C) e
  have hn : b * s ∉ m := S.mul_mem hb s.prop
  refine hn (hle (Submodule.mem_colon_singleton.mpr ⟨b*a,?_⟩))
  change algebraMap A B _ = _
  rw [Algebra.smul_def,map_mul,map_mul,mul_assoc,mul_comm _ x]
  exact hb'.symm

variable {K : Type} [Field K] [Algebra R K] {G : GS K}

namespace J

/-- Stickiness in a convenient form. -/
lemma Sticky.detect [Algebra.Smooth R A] [IsLocalRing C] [IsLocalRing T]
    [Module.IsTorsionFree R T] {w : J R G B} (hw : w.Sticky)
    (x : J R G A) (f : A →ₐ[R] C) (g : A →ₐ[R] T) (he : center g = center f)
    (h : (map g x).Fits w) : (map f x).Fits w := by
  have := hw x (center f) (atLift _ _ he) (by rwa [extend,← map_comp,atLift_comp])
  rw [← atLift_comp (center f) f rfl]
  exact this.map (atLift _ f rfl)

variable [IsFractionRing R K] [G.Separated]

lemma Thin.fits [Module.IsTorsionFree R A] {w : J R G B} (hw : w.Thin) {x : J R G A}
    (h : ∀ (m : Ideal A) [m.IsMaximal], (x.extend (Localization.AtPrime m)).Fits w) :
    x.Fits w := by
  let H := x.graph w
  have loc (m : Ideal A) [m.IsMaximal] :=
    letI := tf_at (R := R) m
    H.section_of_fits (C := Localization.AtPrime m) (h m)
  obtain ⟨f⟩ := section_of_local loc (R := R) (fun _ _ => H.ext_of_thin hw _ _)
  exact H.fits f

lemma Sticky.detect_all [Algebra.Smooth R A] [Module.IsTorsionFree R C]
    [Module.IsTorsionFree R T] {w : J R G B} (hw : w.Sticky) (ht : w.Thin)
    (x : J R G A) (f : A →ₐ[R] C) (i : C →ₐ[R] T) (hi : HitsMax i)
    (h : (map i (map f x)).Fits w) : (map f x).Fits w := by
  refine ht.fits ?_
  intro m hm
  obtain ⟨q,hq,e⟩ := hi m hm
  have := tf_at (R := R) q
  let u := alg R C (Localization.AtPrime m)
  let v := alg R T (Localization.AtPrime q)
  refine hw.detect x (u.comp f) ((v.comp i).comp f) ?_ (h.map v)
  change ((center v).comap i.toRingHom).comap f.toRingHom = (center u).comap f.toRingHom
  rw [center_at,e,center_at]

variable [Algebra.Smooth R S] [Module.Finite R S]

lemma ShiftRep.sticky {w : J R G A} (hw : w.Sticky) (ht : w.Thin)
    {s : J R G S} {n : J R G B} (hn : ShiftRep w s n) : n.Sticky := by
  intro C _ _ _ x p _ T _ _ _ _ g _ h
  let D := Localization.AtPrime p
  have := tf_at (R := R) p
  have := tf_tensor R D S
  have := tf_tensor R T S
  have : Algebra.Smooth R (C ⊗[R] S) := .comp R C _
  rw [hn,extend,shift_map]
  exact hw.detect_all ht _ _ _ (hits_right S g) (by
    rw [hn,shift_map,extend,shift_map] at h
    exact h)

end J

lemma smooth_at_retract [Algebra S A] [IsScalarTower R S A]
    [Algebra S B] [IsScalarTower R S B] [Algebra.FormallySmooth S B] [IsLocalRing B]
    (p : Ideal A) [p.IsPrime] (i : B →ₐ[R] Localization.AtPrime p) [IsLocalHom i]
    (f : A →ₐ[R] B) (hf : f.comp (alg R S A) = alg R S B)
    (he : i.comp f = alg R A (Localization.AtPrime p)) :
    Algebra.IsSmoothAt S p := by
  let T := Localization.AtPrime p
  have : IsScalarTower R S T := .of_algebraMap_eq (fun z => by
    rw [IsScalarTower.algebraMap_apply R A T,IsScalarTower.algebraMap_apply S A T,
      IsScalarTower.algebraMap_apply R S A])
  let g := overAlg f hf
  have hg : center g = p := by
    change center f = p
    rw [← center_comp _ i,he,center_at]
  let j := overAlg i (A := S) (by
    rw [← hf,← AlgHom.comp_assoc,he]
    exact AlgHom.ext (fun z => (IsScalarTower.algebraMap_apply S A T z).symm))
  have e : j.comp (atLift p g hg) = AlgHom.id S T := by
    apply IsLocalization.algHom_ext p.primeCompl
    change (j.comp _).comp (alg S A T) = alg S A T
    rw [AlgHom.comp_assoc,atLift_comp]
    exact AlgHom.ext (fun x => by exact DFunLike.congr_fun he x)
  exact Algebra.FormallySmooth.of_split j
    ((Ideal.Quotient.mkₐ _ _).comp (atLift p g hg)) e

variable [Algebra.Smooth R S]

namespace J

/-- Smoothness after base change, assuming the translation identity. -/
lemma smooth_shift [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra.Smooth R A] [Algebra.FiniteType R B] [Module.IsTorsionFree R B]
    (w : J R G A) (s : J R G S) (n : J R G B) (h : (n.shift s).Fits w)
    (ht : n.Thin) (hs : n.Sticky) :
    Algebra.Smooth S (S ⊗[R] B) := by
  have : Algebra.FinitePresentation R B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr ?_),inferInstance⟩
  rintro ⟨p,hp⟩
  let T := Localization.AtPrime p
  have : Module.IsTorsionFree R (S ⊗[R] B) := by
    apply tf_tensor
  have := tf_at (R := R) p
  let l := alg R (S ⊗[R] B) T
  let b := l.comp (snd R S B)
  let c := l.comp (fst R S B)
  obtain ⟨a,ha⟩ := h.map (pair b c)
  rw [shift,map_add,← map_comp,← map_comp,pair_fst,pair_snd] at ha
  let U := S ⊗[R] A
  have : Algebra.Smooth R U := .comp R S U
  let x := map (snd R S A) w - map (fst R S A) s
  have e : map (pair c a) x = map b n := by
    unfold x
    rw [map_sub,← map_comp,← map_comp,pair_fst,pair_snd,ha,add_sub_cancel_right]
  let q := center (pair c a)
  let D := Localization.AtPrime q
  let i := atLift q (pair c a) rfl
  have e' : map i (x.extend D) = map b n := by rw [extend,← map_comp,atLift_comp,e]
  obtain ⟨b',hb'⟩ := hs x q i ⟨b,e'.symm⟩
  have : IsScalarTower R S D := by infer_instance
  let c' := (alg R U D).comp (fst R S A)
  refine smooth_at_retract p i (pair c' b') ?_ ?_
  · exact pair_fst ..
  · apply tensor_ext
    · unfold c'
      rw [AlgHom.comp_assoc,pair_fst,← AlgHom.comp_assoc,atLift_comp,pair_fst]
    · rw [AlgHom.comp_assoc,pair_snd]
      exact ht (by rw [map_comp,hb',e'])

end J

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [G.Separated]

lemma Patch.translate [Module.Finite R S] [Module.Free R S] [Module.FaithfullyFlat R S]
    (W : Patch R G) (s : J R G S) :
    ∃ P : Patch R G, W.pt.ShiftRep s P.pt := by
  obtain ⟨N,_,_,n,_,_,ht,hn⟩ := J.exists_shift W.thin s
  have hs : n.Sticky := J.ShiftRep.sticky W.sticky W.thin hn
  have := J.smooth_shift W.pt s n ((hn n).mp (.refl _)) ht hs
  exact ⟨⟨N,.of_smooth_tensorProduct_of_faithfullyFlat S,n,ht,hs⟩,hn⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
