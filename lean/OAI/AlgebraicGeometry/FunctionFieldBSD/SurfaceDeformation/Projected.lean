module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sheet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.LocalIso
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Functor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open Plane

variable {S X Y : Scheme.{0}} {k : Type} [Field k] {d : ℕ}

private lemma integral_of_iso [IsIntegral S] [IsNoetherian S]
    [IsIntegral X] (ν : X ⟶ Y) (q : Y ⟶ S) [Flat q] [Surjective q]
    (U : S.Opens) (ne : (U : Set S).Nonempty) (iso : IsIso (ν ∣_ (q ⁻¹ᵁ U))) :
    IsIntegral Y := by
  let V := q ⁻¹ᵁ U
  have : Nonempty V.toScheme := by
    obtain ⟨s,hs⟩ := ne
    obtain ⟨y,rfl⟩ := q.surjective s
    exact ⟨⟨y,hs⟩⟩
  have : IsIntegral V.toScheme :=
    isIntegral_of_isOpenImmersion (inv (ν ∣_ V) ≫ (ν ⁻¹ᵁ V).ι)
  have : IsDominant U.ι := by
    rw [isDominant_iff, DenseRange, U.range_ι]; exact U.isOpen.dense ne
  have := IsSchemeTheoreticallyDominant.of_isDominant U.ι
  have : IsSchemeTheoreticallyDominant V.ι :=
    .of_isPullback (isPullback_morphismRestrict q U)
  have : QuasiCompact V.ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict q U) inferInstance
  rw [isIntegral_iff_irreducibleSpace_and_isReduced, irreducibleSpace_def]
  refine ⟨?_, IsSchemeTheoreticallyDominant.isReduced V.ι⟩
  rw [Set.top_eq_univ, ← V.ι.denseRange.closure_range, ← Set.image_univ]
  exact (((irreducibleSpace_def V.toScheme).mp inferInstance).image _ V.ι.continuous.continuousOn).closure

lemma integral_cover (s : S ⟶ Sp k) [Smooth s] [QuasiCompact s]
    [IsIntegral X] (ν : X ⟶ Y) {p : X ⟶ S} {q : Y ⟶ S}
    (w : ν ≫ q = p) (hp : IsCover d p) (hq : IsCover d q) (hd : 0 < d)
    {L : S.Line} {u} (hu : (q.lineMap L).Reg u)
    (c : Sp k ⟶ S) (a : Fin d → k) (ha : Function.Injective a)
    (roots : ∀ i, ∃ σ, σ ≫ p = c ∧ σ.rawMap (ν.rawMap u) = Sp.raw (a i)) :
    IsIntegral Y ∧
      ∃ U : S.Opens, c (IsLocalRing.closedPoint k) ∈ U ∧ IsIso (ν ∣_ (q ⁻¹ᵁ U)) := by
  have := s.noetherian_dom
  have := hp.surjective hd
  have := hq.surjective hd
  have := hq.flat
  have := p.surjective.irreducibleSpace p.continuous
  have := s.isIntegral_of_smooth
  subst p
  obtain ⟨U,h,iso⟩ := LocalIso.iso_cover ν q hp hq hu ⟨c⟩ a ha (fun i => by
    obtain ⟨σ,h,e⟩ := roots i
    let x : X.pt k := ⟨σ⟩
    refine ⟨x, Scheme.pt.ext h, ?_⟩
    change x.hom.rawMap _ = _ at e
    rw [← x.pt_hom_id, Scheme.pt.eval_pt, e, Sp.eval_raw, Sp.toRingHom_pt]
    rfl)
  exact ⟨integral_of_iso ν q U ⟨_,h⟩ iso,U,h,iso⟩

namespace Sheet

open BFlag

lemma integral_projected_D (U : Sheet k d) (ν : U.X ⟶ Y)
    {q : Y ⟶ Plane (Sp k)} (w : ν ≫ q = U.p) (hq : IsCover d q)
    {u} (hu : (q.lineMap (Plane.F (Sp k)).H).Reg u) (e : ν.rawMap u = U.u) :
    IsIntegral ((flag q).D 1) := by
  obtain ⟨g,hgi,hg⟩ := (sq_line q).exists_lift (U.i ≫ ν) (side U.p)
    (by rw [Category.assoc, w, (sq_line U.p).w])
  have hu' := hu.pull ((flag q).ι 1)
  rw [← line_comp, (sq_line q).w, line_comp] at hu'
  refine (integral_cover prod.fst g hg U.cover.side hq.side U.pos hu'
    (Side.Y.origin _) _ (U.inj .Y) ?_).1
  intro i
  obtain ⟨σ,hσ,h⟩ := U.roots .Y i
  obtain ⟨τ,hi,hτ⟩ := (sq_line U.p).exists_lift σ _ hσ
  exact ⟨τ,hτ,by
    rw [← raw_comp, ← raw_comp,
      Category.assoc, hgi, ← Category.assoc, hi, raw_comp, e, h]⟩

/-- Project the sheet to its characteristic equation. -/
theorem projected [Spectral] (U : Sheet k d) :
    ∃ (A : Sheet k d) (P : Polynomial (Plane (Sp k)).Raw),
      Book d (Plane.F (Sp k)).H P ∧ Casts (Plane.F (Sp k)).H P A.p A.u ∧ A.a = U.a ∧
      ∃ ν : U.X ⟶ A.X, ν ≫ A.p = U.p ∧ ν.rawMap A.u = U.u := by
  have := (π (Sp k)).noetherian_dom
  have := U.cover.finite
  obtain ⟨P,hP,root⟩ := U.cover.book U.reg
  obtain ⟨Y,q,u,h,hq⟩ := Spectral.realize hP
  obtain ⟨ν,w,e⟩ := h.lift U.p U.reg root
  obtain ⟨iY,_⟩ := integral_cover (π _) ν w U.cover hq U.pos h.reg _
    _ (U.inj .Y) (by rw [e]; exact U.roots .Y)
  refine ⟨⟨Y,q,hq,U.two,iY,U.integral_projected_D ν w hq h.reg e,u,h.reg,
    U.a,U.inj,?_⟩, P,hP,h,rfl,ν,w,e⟩
  intro b i
  obtain ⟨σ,h1,h2⟩ := U.roots b i
  exact ⟨σ ≫ ν, by rw [Category.assoc, w, h1], by rw [raw_comp, e, h2]⟩

lemma iso_corner {U A : Sheet k d} (ν : U.X ⟶ A.X)
    (w : ν ≫ A.p = U.p) (e : ν.rawMap A.u = U.u) (b)
    (σ : Sp k ⟶ U.X) (h : σ ≫ U.p = corner (Sp k) b) :
    ∃ V : A.X.Opens, IsIso (ν ∣_ V) ∧ ν (σ (IsLocalRing.closedPoint k)) ∈ V := by
  obtain ⟨_,W,hW,iso⟩ := integral_cover (π _) ν w U.cover A.cover U.pos A.reg _
    _ (U.inj b) (by rw [e]; exact U.roots b)
  refine ⟨_,iso,?_⟩
  change A.p (ν _) ∈ W
  have hw := congrArg (fun f : U.X ⟶ Plane (Sp k) => f (σ (IsLocalRing.closedPoint k))) w
  have hp := congrArg (fun f : Sp k ⟶ Plane (Sp k) => f (IsLocalRing.closedPoint k)) h
  exact (hw.trans hp).symm ▸ hW

end Sheet
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
