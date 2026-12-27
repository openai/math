module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Dimension and the Lie algebra
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Order

namespace BSD.Common

namespace Krull

variable {X Y : Scheme.{0}}

lemma topologicalKrullDim_eq_krullDim (X : Scheme.{0}) :
    topologicalKrullDim X = krullDim X :=
  krullDim_eq_of_orderIso irreducibleSetEquivPoints


lemma strictMono_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] :
    StrictMono f := by
  intro x y h
  have s : y ⤳ x := h.le
  let := specializationOrder Y
  exact lt_of_le_of_ne (show f x ≤ f y from s.map f.continuous) (fun e =>
    h.ne' ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes s rfl e))

lemma coheight_eq (f : X ⟶ Y) [Flat f] [LocallyQuasiFinite f] (x : X) :
    coheight x = coheight (f x) := by
  apply coheight_eq_of_strictMono f (strictMono_of_locallyQuasiFinite f)
  intro x y h
  obtain ⟨z,s,hz⟩ := Flat.generalizingMap f (show y ⤳ f x from h.le)
  let := specializationOrder X
  exact ⟨z,lt_of_le_of_ne (show x ≤ z from s) (fun e => h.ne (e.symm ▸ hz)),hz⟩

lemma topologicalKrullDim_eq_iSup_closedPoints (X : Scheme.{0}) [JacobsonSpace X] :
    topologicalKrullDim X = ⨆ x : closedPoints X, (coheight x.val : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_krullDim, krullDim_eq_iSup_coheight]
  refine le_antisymm ?_ (iSup_mono' fun x => ⟨x.val,le_rfl⟩)
  apply iSup_mono'
  intro x
  obtain ⟨y,s,h⟩ := nonempty_inter_closedPoints
    ((Set.singleton_nonempty x).mono subset_closure) isClosed_closure.isLocallyClosed
  exact ⟨⟨y,h⟩, WithBot.coe_le_coe.mpr
    (coheight_anti (show y ≤ x from specializes_iff_mem_closure.mpr s))⟩

variable {K : Type} [Field K]

lemma height_polynomial (n : ℕ) (p : _root_.Ideal (MvPolynomial (Fin n) K)) [p.IsMaximal] :
    p.height = n := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
    have : (p.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    rw [← e.height_map]
    rw [(eq_bot_or_eq_top (p.map e)).resolve_right this.ne_top]; simp
  | succ n ih =>
    let R := MvPolynomial (Fin n) K
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let q := p.map e
    have : q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : (q.under R).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing q
    rw [← e.height_map p, Polynomial.height_eq_height_add_one (q.under R) q,
      ih (q.under R), Nat.cast_succ]


lemma lqf_unramified (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f] :
    LocallyQuasiFinite f where
  quasiFinite_appLE {U} hU {V} hV e := by
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.FormallyUnramified Γ(Y,U) Γ(X,V) :=
      FormallyUnramified.formallyUnramified_appLE f hU hV e
    have : Algebra.FiniteType Γ(Y,U) Γ(X,V) :=
      HasRingHomProperty.appLE (@LocallyOfFiniteType) f inferInstance ⟨U,hU⟩ ⟨V,hV⟩ e
    apply RingHom.quasiFinite_algebraMap.mpr
    infer_instance

lemma coheight_map_polynomial (n : ℕ) (f : X ⟶ Spec (.of (MvPolynomial (Fin n) K)))
    [Etale f] {x : X} (hx : IsClosed ({x} : Set X)) : coheight x = n := by
  have := lqf_unramified f
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (f x)).mp
    (f.closePoints_subset_preimage_closedPoints hx)
  rw [coheight_eq f, ← idealHeight_eq_coheight]
  exact height_polynomial n _

end Krull

variable {K : Type} [Field K]

namespace Sch

variable {X : Sch K}

lemma coheight_support [Smooth X.scheme.hom]
    {A : Type} [CommRing A] [IsLocalRing A] {f : K →+* A} (x : X.pt f)
    (hx : IsClosed ({X.support x} : Set X.scheme.left)) :
    coheight (X.support x) = Module.finrank A (X.Tangent x) := by
  obtain ⟨c,n,v,hc,het⟩ := X.exists_etale_chart x
  let j := X.probe c.pt
  obtain ⟨y,hy⟩ : X.support x ∈ Set.range j := (c.contains_iff x).mp hc
  have h : IsClosed ({y} : Set _) := preimage_closedPoints_subset
    j.isOpenEmbedding.injective j.continuous (show j y ∈ closedPoints _ from hy.symm ▸ hx)
  let i := spMap (MvPolynomial.eval₂Hom c.a v)
  have : Etale i :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ((c.etale_toAffine_iff v).mp het)
  rw [← hy, ← Krull.coheight_eq j, Krull.coheight_map_polynomial n i h,
    c.finrank_tangent hc v het]
  simp


lemma topologicalKrullDim_eq (X : Sch K) [Nonempty X.scheme.left] (n : ℕ)
    [SmoothOfRelativeDimension n X.scheme.hom] :
    topologicalKrullDim X.scheme.left = (n : WithBot ℕ∞) := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  have : Nonempty (closedPoints X.scheme.left) :=
    (dense_iff_closure_eq.mpr closure_closedPoints).nonempty.to_subtype
  rw [Krull.topologicalKrullDim_eq_iSup_closedPoints,
    ← iSup_const (ι := closedPoints X.scheme.left) (a := (n : WithBot ℕ∞))]
  refine iSup_congr ?_
  rintro ⟨p,hp⟩
  obtain ⟨L,_,f,x,rfl⟩ := exists_support_field p
  rw [coheight_support x hp, X.finrank_tangent n, WithBot.coe_natCast]

lemma dim_eq (X : Sch K) [Nonempty X.scheme.left] (n : ℕ)
    [SmoothOfRelativeDimension n X.scheme.hom] : X.dim = n := by
  simp [dim, X.topologicalKrullDim_eq n]

end Sch

namespace GS

variable {R A : Type} [CommRing R] [CommRing A] {G H : GS R}

lemma finrank_tangent (G : GS R) [G.IsSmooth] [Module.Free R G.Lie]
    [Nontrivial A] {f : R →+* A} (x : G.pt f) :
    Module.finrank A (G.space.Tangent x) = Module.finrank R G.Lie := by
  have : Nontrivial R := f.domain_nontrivial
  rw [(G.tangentLie x).finrank_eq, G.finrank_lie_bc]

lemma smooth_dim_lie (G : GS R) [G.IsSmooth] [Module.Free R G.Lie] :
    SmoothOfRelativeDimension (Module.finrank R G.Lie) G.space.scheme.hom := by
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  apply Sch.smooth_dim_of_finrank_tangent
  intro K _ f x
  exact G.finrank_tangent x

lemma smooth_dim (G : GS K) [G.IsSmooth] :
    SmoothOfRelativeDimension G.dim G.scheme.hom := by
  have : Nonempty G.space.scheme.left := ⟨G.space.support (0 : G.pt (.id K))⟩
  have := G.smooth_dim_lie
  rw [dim, G.space.dim_eq (Module.finrank K G.Lie)]
  exact this

lemma Impl.topologicalKrullDim_eq (G : GS K) [G.IsSmooth] (m : G.Model) :
    topologicalKrullDim m.obj.left = (Module.finrank K G.Lie : WithBot ℕ∞) := by
  have : Nonempty G.space.scheme.left := ⟨G.space.support (0 : G.pt (.id K))⟩
  have := G.smooth_dim_lie
  let e := Sch.compareModel m G.space.model
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.left.homeomorph.isHomeomorph).trans
    (G.space.topologicalKrullDim_eq _)

namespace NatHom

variable (u : G ⟶ H)

lemma bijective_tangent_iff {f : R →+* A} (x : G.pt f) :
    Function.Bijective (u.space.tangent x) ↔ Function.Bijective (u.bc f).lie := by
  have he : H.tangentLie _ ∘ u.space.tangent x = (u.bc f).lie ∘ G.tangentLie x :=
    funext (u.tangentLie rfl)
  rw [← Function.Bijective.of_comp_iff' (H.tangentLie _).bijective _, he]
  exact Function.Bijective.of_comp_iff _ (G.tangentLie x).bijective

lemma bijective_lie_of_etale [Etale u.scheme.left] : Function.Bijective u.lie := by
  have : Etale u.space.scheme.left := inferInstanceAs (Etale u.scheme.left)
  exact (u.bijective_tangent_iff (0 : G.pt (.id R))).mp (u.space.bijective_tangent _)

lemma etale_iff_lie [G.IsSmooth] [H.IsSmooth] :
    Etale u.scheme.left ↔ Function.Bijective u.lie := by
  refine ⟨fun _ => u.bijective_lie_of_etale, fun h => ?_⟩
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  have : Smooth H.space.scheme.hom := inferInstanceAs (Smooth H.scheme.hom)
  have ht := (u.bijective_tangent_iff (0 : G.pt (.id R))).mpr h
  apply u.space.etale_iff_tangent.mpr
  intro K _ f x
  rw [u.bijective_tangent_iff]
  exact (u.bijective_tangent_iff _).mp (u.space.bijective_tangent_map ht f rfl)

end NatHom

lemma nsmul_etale (G : GS R) [G.IsSmooth] (n : ℕ) (h : IsUnit (n : R)) :
    Etale (n • 𝟙 G).scheme.left := by
  rw [NatHom.etale_iff_lie, nsmul_lie, id_lie, ← Nat.cast_smul_eq_nsmul R]
  exact h.smul_bijective

lemma zsmul_etale (G : GS R) [G.IsSmooth] (n : ℤ) (h : IsUnit (n : R)) :
    Etale (n • 𝟙 G).scheme.left := by
  rw [NatHom.etale_iff_lie, zsmul_lie, id_lie, ← Int.cast_smul_eq_zsmul R]
  exact h.smul_bijective

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
