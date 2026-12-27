module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField

/-!
# Generic smoothness in characteristic zero
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {K L : Type} [Field K] [Field L]

namespace Sch

variable {ι κ : Type} {X Y : Sch R}

open Function Module

lemma augment_coordinates {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (p : V →ₗ[K] W)
    (q : ι → V →ₗ[K] K) (hp : Surjective p)
    (hq : ∀ x : V, (∀ i, q i x = 0) → x = 0) {n : ℕ}
    (hn : finrank K W + n = finrank K V) :
    ∃ t : Fin n → ι, Bijective (p.prod (LinearMap.pi (q ∘ t))) := by
  suffices h : ∀ m, m ≤ n → ∃ t : Fin m → ι,
      Surjective (p.prod (LinearMap.pi (q ∘ t))) by
    obtain ⟨t,ht⟩ := h n le_rfl
    exact ⟨t,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [finrank_prod, hn])).mpr ht,ht⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun y =>
      let ⟨x,hx⟩ := hp y.1
      ⟨x, Prod.ext hx (funext fun i => Fin.elim0 i)⟩⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    have : ¬Injective (p.prod (LinearMap.pi (q ∘ t))) := fun h => by
      have := LinearMap.finrank_le_finrank_of_injective h
      simp [finrank_prod] at this
      omega
    rw [injective_iff_map_eq_zero] at this
    push Not at this
    obtain ⟨x,hx,hx'⟩ := this
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hq x) hx')
    refine ⟨Fin.cons i t, ?_⟩
    rintro ⟨w,f⟩
    obtain ⟨v,hv⟩ := ht (w, fun j => f j.succ)
    let y := v + ((f 0 - q i v) / q i x) • x
    have hy : (p.prod (LinearMap.pi (q ∘ t))) y = (w, fun j => f j.succ) := by
      simp only [y,map_add,map_smul,hx,smul_zero,add_zero,hv]
    have hfst := congrArg Prod.fst hy
    refine ⟨y,Prod.ext hfst (funext fun j => ?_)⟩
    change q (Fin.cons (α := fun _ => ι) i t j) y = f j
    induction j using Fin.cases with
    | zero => simp [y, div_mul_cancel₀ _ hi]
    | succ j => rw [Fin.cons_succ]; exact congrFun (congrArg Prod.snd hy) j

variable {a : R →+* K}

/-- Coordinate projection. -/
@[instance_reducible]
def affineCoord (t : κ → ι) : affineSpace R ι ⟶ affineSpace R κ where
  app _ x := x ∘ t
  naturality _ _ _ := rfl

lemma NatHom.augment_relative (u : X ⟶ Y) (q : X ⟶ affineSpace R ι)
    [Smooth X.scheme.hom] [Smooth Y.scheme.hom] (x : X.pt a)
    (hu : Surjective (u.tangent x)) (hq : Injective (q.tangent x)) :
    ∃ (n : ℕ) (t : Fin n → ι), Bijective ((prodLift u (q ≫ affineCoord t)).tangent x) := by
  have := X.tangent_finite_local x
  have := Y.tangent_finite_local (u.app _ x)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (LinearMap.finrank_le_finrank_of_surjective hu)
  let e := AffineSpace.splitEquiv (q.app _ x) K
  obtain ⟨t,ht⟩ := augment_coordinates (p := u.tangent x)
    (q := fun i => (LinearMap.proj i) ∘ₗ e.toLinearMap ∘ₗ q.tangent x)
    hu (fun v hv => hq (by
      rw [map_zero]; apply e.injective; rw [map_zero]; exact funext hv))
    hn.symm
  refine ⟨n,t,?_⟩

  let z := (prodLift u (q ≫ affineCoord t)).app _ x
  let h := AffineSpace.splitEquiv z.2 K
  let f := ((prodFst Y _).tangent z).prod (h.toLinearMap ∘ₗ (prodSnd Y _).tangent z)
  have hf : Injective f := by
    intro v w hv
    have h₁ := congrArg Prod.fst hv
    have h₂ := h.injective (congrArg Prod.snd hv)
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  have hb : Bijective (f ∘ ((prodLift u (q ≫ affineCoord t)).tangent x)) := ht
  exact ⟨hb.1.of_comp,fun y => let ⟨v,hv⟩ := hb.2 (f y); ⟨v,hf hv⟩⟩

lemma NatHom.exists_affineCoord (q : X ⟶ affineSpace R ι)
    [Smooth X.scheme.hom] (x : X.pt a) (hq : Injective (q.tangent x))
    {n} (hn : finrank K (X.Tangent x) = n) :
    ∃ t : Fin n → ι, Bijective ((q ≫ affineCoord t).tangent x) := by
  have := X.tangent_finite_local x
  let e := AffineSpace.splitEquiv (q.app _ x) K
  obtain ⟨t,ht⟩ := augment_coordinates (p := (0 : _ →ₗ[K] (Fin 0 → K))) (n := n)
    (q := fun i => (LinearMap.proj i) ∘ₗ e.toLinearMap ∘ₗ q.tangent x)
    (fun _ => ⟨0, Subsingleton.elim ..⟩) (fun v hv => hq (by
      rw [map_zero]; apply e.injective; rw [map_zero]; exact funext hv))
    (by simp [hn])
  refine ⟨t,?_⟩
  let e' := AffineSpace.splitEquiv ((q ≫ affineCoord t).app _ x) K
  have hs : Bijective (Prod.snd : (Fin 0 → K) × (Fin n → K) → _) :=
    ⟨fun _ _ => Prod.ext (Subsingleton.elim ..), fun y => ⟨(0,y),rfl⟩⟩
  exact (Bijective.of_comp_iff' e'.bijective _).mp (hs.comp ht)

lemma NatHom.exists_smooth_open (u : X ⟶ Y)
    [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
    (x : X.pt a) (h : Surjective (u.tangent x)) :
    ∃ (Z : Sch R) (j : Z ⟶ X), x ∈ Set.range (j.app a) ∧ IsOpenImmersion j.scheme.left ∧
      Smooth (j ≫ u).scheme.left := by
  obtain ⟨c,n,v,hc,_⟩ := X.exists_etale_chart x
  obtain ⟨x,rfl⟩ := (c.contains_iff_range _).mp hc
  have : Smooth (spec c.a).scheme.hom := by rw [← Over.w c.hom.scheme]; infer_instance
  obtain ⟨m,t,ht⟩ := NatHom.augment_relative (c.hom ≫ u) (c.toAffine v) x
    (h.comp (c.hom.bijective_tangent _).surjective) ((c.toAffine v).bijective_tangent x).injective
  let P := affineSpace R (Fin m)
  have : Smooth (prodFst Y P).scheme.left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod Y P).flip inferInstance
  have : Smooth (Y.prod P).scheme.hom := by rw [← Over.w (prodFst Y P).scheme]; infer_instance
  let w := prodLift (c.hom ≫ u) (c.toAffine v ≫ affineCoord t)
  obtain ⟨d,hd,_⟩ := (w.bijective_tangent_iff_chart x).mp ht
  obtain ⟨y,rfl⟩ := (d.contains_iff_range _).mp hd
  refine ⟨_,d.hom ≫ c.hom,⟨y,rfl⟩,?_,?_⟩
  · rw [scheme_comp, Over.comp_left]; infer_instance
  · change Smooth ((d.hom ≫ w) ≫ prodFst Y P).scheme.left
    rw [scheme_comp, Over.comp_left]; infer_instance

lemma NatHom.mem_smoothLocus (u : X ⟶ Y)
    [Smooth X.scheme.hom] [Smooth Y.scheme.hom] [LocallyOfFinitePresentation u.scheme.left]
    (x : X.pt a) (h : Surjective (u.tangent x)) :
    X.support x ∈ u.scheme.left.smoothLocus := by
  obtain ⟨Z,j,⟨y,rfl⟩,_,hj⟩ := u.exists_smooth_open x h
  rw [scheme_comp, Over.comp_left] at hj
  rw [support_app, ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
    Scheme.Hom.smoothLocus_eq_top]
  trivial

open SplitSq (incl proj)

lemma exists_splitting [CharZero K] (p : S →+* K) (hp : SqZero p)
    (i : L →+* S) :
    ∃ j : K →+* S, j.comp (p.comp i) = i ∧ p.comp j = .id K := by
  let := i.toAlgebra
  let := (p.comp i).toAlgebra
  have : Algebra.FormallySmooth L K := by
    obtain ⟨s,h⟩ := exists_isTranscendenceBasis L K
    have := h.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable h.1
  let p' : S →ₐ[L] K := ⟨p, fun _ => rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, p'.comp j = .id L K := Exists.intro _
    (Algebra.FormallySmooth.comp_liftOfSurjective (.id L K) p' hp.surj ⟨2,hp.ker_sq⟩)
  exact ⟨j.toRingHom,j.comp_algebraMap, congrArg AlgHom.toRingHom hj⟩

lemma NatHom.surjective_tangent_generic [CharZero K]
    (u : X ⟶ Y) [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (x : X.pt a) (hx : Y.Generic (u.app _ x)) :
    Surjective (u.tangent x) := by
  intro v
  have hg : Y.Generic v.val := by
    intro p
    obtain ⟨q,rfl⟩ := (SplitSq.nilSurj_proj K K).spec p
    change (spMap (proj K K) ≫ Y.probe v.val) q = _
    rw [← probe_map (proj K K) (g := a) rfl, v.reduce]
    exact hx q
  obtain ⟨i,w,e⟩ := hg.exists_map_eta
  obtain ⟨j,hj,hpj⟩ := exists_splitting _ (SqZero.proj K K) i
  have ej : j.comp a = (incl K K).comp a := by
    calc
      _ = j.comp ((proj K K).comp ((incl K K).comp a)) := rfl
      _ = _ := by rw [← w]; exact congrArg (·.comp (algebraMap R Y.ff)) hj
  have ej' : (j.comp (proj K K)).comp i = i := hj
  refine ⟨⟨X.map j ej x,(X.map_map_eq (hij := rfl) hpj x).trans (X.map_id x)⟩,Subtype.ext ?_⟩
  change u.app _ (X.map j ej x) = v.val
  rw [u.naturality]
  refine (congrArg _ v.reduce.symm).trans ?_
  rw [Y.map_map, ← e]
  exact Y.map_map_eq ej' _

open TopologicalSpace

lemma specializes_of_closure_image {X Y : Scheme}
    [NoetherianSpace X] (f : X ⟶ Y) {s : Set X} (hs : IsClosed s)
    (y : Y) (hy : y ∈ closure (f '' s)) :
    ∃ x ∈ s, f x ⤳ y := by
  obtain ⟨D,hf,hc,hi,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [Set.image_sUnion, Set.sUnion_image, hf.closure_biUnion] at hy
  obtain ⟨d,hd,h⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨x,hx⟩ := QuasiSober.sober (hi d hd) (hc d hd)
  refine ⟨x, ⟨d,hd,hx.mem⟩, specializes_iff_mem_closure.mpr ?_⟩
  refine closure_minimal ?_ isClosed_closure h
  rintro _ ⟨z,hz,rfl⟩
  exact specializes_iff_mem_closure.mp ((hx.specializes hz).map f.continuous)

namespace NatHom

variable [CharZero K] {X Y : Sch K} [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
    [AlgebraicGeometry.IsIntegral Y.scheme.left] [QuasiCompact X.scheme.hom]

omit [Smooth Y.scheme.hom] in
lemma exists_open_good (u : X ⟶ Y) (V : X.scheme.left.Opens)
    (hV : ∀ (L : Type) [Field L] (a : K →+* L) (x : X.pt a),
      Surjective (u.tangent x) → X.support x ∈ V) :
    ∃ W : Y.scheme.left.Opens, genericPoint Y.scheme.left ∈ W ∧ u.scheme.left ⁻¹ᵁ W ≤ V := by
  refine ⟨⟨_,isClosed_closure (s := u.scheme.left '' (V : Set _)ᶜ) |>.isOpen_compl⟩,
    ?_, fun _ hx => by_contra fun hn => hx (subset_closure ⟨_,hn,rfl⟩)⟩
  intro bad
  have : AlgebraicGeometry.IsNoetherian X.scheme.left := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
    have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
    exact ⟨⟩
  obtain ⟨p,hp,e⟩ := specializes_of_closure_image _ V.isOpen.isClosed_compl _ bad
  obtain ⟨L,_,a,x,rfl⟩ := exists_support_field p
  let := a.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K L)
  refine hp (hV L a x (u.surjective_tangent_generic x ?_))
  intro q
  have : q = IsLocalRing.closedPoint L := Subsingleton.elim ..
  subst q
  exact (support_app u x).trans (e.antisymm (genericPoint_specializes _)).eq

/-- Generic smoothness. Return a smooth open over a dense open of the target. -/
lemma exists_open_smooth (u : X ⟶ Y) :
    ∃ (P : X.OpenSub) (W : Y.scheme.left.Opens), genericPoint Y.scheme.left ∈ W ∧
      u.scheme.left ⁻¹ᵁ W ≤ P.opens ∧ Smooth (P.ι ≫ u).scheme.left := by
  have : LocallyOfFinitePresentation u.scheme.left := by
    have := LocallyOfFiniteType.isLocallyNoetherian Y.scheme.hom
    have : LocallyOfFiniteType (u.scheme.left ≫ Y.scheme.hom) := by rw [Over.w]; infer_instance
    have := locallyOfFiniteType_of_comp u.scheme.left Y.scheme.hom
    infer_instance
  let P := OpenSub.ofOpens u.scheme.left.smoothLocus
  obtain ⟨W,hw,h⟩ := u.exists_open_good P.opens (by
    intro _ _ _ _ hx
    rw [OpenSub.opens_ofOpens]
    exact mem_smoothLocus _ _ hx)
  refine ⟨P,W,hw,h,?_⟩
  rw [scheme_comp, Over.comp_left, ← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq]
  have e : P.opens = u.scheme.left.smoothLocus := OpenSub.opens_ofOpens _
  apply top_unique
  intro p _
  rw [Scheme.Hom.mem_preimage, ← e]
  exact (Set.ext_iff.mp P.range_ι _).mp (Set.mem_range_self _)

lemma exists_open_etale (u : X ⟶ Y) (n : ℕ)
    [SmoothOfRelativeDimension n X.scheme.hom] [SmoothOfRelativeDimension n Y.scheme.hom] :
    ∃ (P : X.OpenSub) (W : Y.scheme.left.Opens), genericPoint Y.scheme.left ∈ W ∧
      u.scheme.left ⁻¹ᵁ W ≤ P.opens ∧ Etale (P.ι ≫ u).scheme.left := by
  obtain ⟨W,hw,h⟩ := u.exists_open_good u.tangentLocus.opens (by
    intro L _ a x hx
    rw [← OpenSub.contains_local,u.tangentLocus_contains]
    have := X.tangent_finite_local x
    have := Y.tangent_finite_local (u.app _ x)
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((X.finrank_tangent n _).trans (Y.finrank_tangent n _).symm)).mpr hx,hx⟩)
  exact ⟨u.tangentLocus,W,hw,h,u.etale_tangentLocus⟩

end NatHom
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
