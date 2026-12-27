module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Punctured
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.AdjoinRoot

/-!
# The affine puncture as a pool, and the finite‐flat criterion

Prerequisites for PathMark's extension realization.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Plate CategoryTheory Limits AlgebraicGeometry

noncomputable section

variable {K : Type} [Field K]
open Polynomial

/-!
We prove the little miracle needed for finite-flatness:
a locally quasi-finite arrow between smooth curves is flat.
On simultaneous étale charts, consider the two maps
`K[X] → A` provided by domain and target respectively. The
first is flat, the second is quasi-finite.
If the second has polynomial torsion, any torsion element is
torsion also for the first: take a nonzero annihilating polynomial,
giving a closed subscheme with finite coordinate ring.
Thus no torsion; the second map is flat too.
-/

variable {A : Type} [CommRing A]

private lemma kernel_poly (f : K[X] →+* A) (hf : (f.comp C).QuasiFinite) :
    ∃ q, q ≠ 0 ∧ f q = 0 := by
  by_contra! h
  have : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun q hq =>
    by_contra fun h' => h q h' hq
  let := (f.comp C).toAlgebra
  have : Algebra.QuasiFinite K A := hf
  have : Module.Finite K A := Module.Finite.of_quasiFinite
  let g : K[X] →ₐ[K] A := { f with commutes' := fun _ => rfl }
  exact Polynomial.not_finite (Module.Finite.of_injective g.toLinearMap ‹Function.Injective f›)

private lemma vertical (f : K[X] →+* A) (hf : f.QuasiFinite)
    {p} (hp : p ≠ 0) (h : f p = 0) : (f.comp C).QuasiFinite := by
  classical
  let I := Ideal.span {normalize p}
  have hk : I ≤ RingHom.ker f := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_of_dvd _ (show p ∣ normalize p by rw [normalize_apply]; exact dvd_mul_right ..) h
  let g := Ideal.Quotient.lift I f hk
  let i := Ideal.Quotient.mk I
  have e : g.comp i = f := rfl
  have hg : g.QuasiFinite := .of_comp (e.symm ▸ hf)
  have hi : (i.comp C).Finite :=
    (RingHom.finite_algebraMap (A := K) (B := K[X] ⧸ I)).mpr
      (monic_normalize hp).finite_quotient
  rw [← e, RingHom.comp_assoc]
  exact hg.comp (.of_finite hi)

private lemma torsion_free (f : K[X] →+* A) (hf : f.Flat)
    {q} (hq : q ≠ 0) {x : A} (hx : f q * x = 0) : x = 0 := by
  let := f.toAlgebra
  have : Module.Flat K[X] A := hf
  change q • x = 0 at hx
  exact (smul_eq_zero.mp hx).resolve_left hq

private lemma transfer_flat (f g : K[X] →+* A)
    (hf : f.Flat) (hg : g.QuasiFinite) (eq : f.comp C = g.comp C) :
    g.Flat := by
  have ht (p) (hp : p ≠ 0) (x) (hx : g p * x = 0) : x = 0 := by
    let I := Ideal.span {g p}
    let i := Ideal.Quotient.mk I
    have hi : i.QuasiFinite :=
      .of_finite (.of_surjective _ Ideal.Quotient.mk_surjective)
    obtain ⟨q,hq,h0⟩ := kernel_poly (i.comp f) (by
      rw [RingHom.comp_assoc, eq, ← RingHom.comp_assoc]
      exact vertical _ (hi.comp hg) hp (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self _)))
    have hd : g p ∣ f q :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    obtain ⟨b,hb⟩ := hd
    exact torsion_free f hf hq (by rw [hb, mul_comm (g p), mul_assoc, hx, mul_zero])
  let := g.toAlgebra
  change Module.Flat K[X] A
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  apply eq_bot_iff.mpr
  rintro x ⟨⟨p,hp⟩,hx⟩
  exact ht p (nonZeroDivisors.ne_zero hp) x hx

private lemma x_coord {a : K →+* A} (ha : a.IsStandardSmoothOfRelativeDimension 1) :
    ∃ f : K[X] →+* A, f.comp C = a ∧ f.Etale := by
  obtain ⟨g,e,hg⟩ := ha.exists_etale_mvPolynomial
  let E := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  let i := E.toRingEquiv.toRingHom
  have hi : i.comp C = MvPolynomial.C := RingHom.ext (E.commutes ·)
  exact ⟨g.comp i, by rw [RingHom.comp_assoc, hi, e],
    RingHom.Etale.stableUnderComposition _ _ (.of_bijective E.bijective) hg⟩

private lemma chart_flat {B : Type} [CommRing B] {a : K →+* A} {b : K →+* B}
    (ha : a.IsStandardSmoothOfRelativeDimension 1)
    (hb : b.IsStandardSmoothOfRelativeDimension 1)
    {u : B →+* A} (e : u.comp b = a) (hu : u.QuasiFinite) :
    Flat (spMap u) := by
  obtain ⟨f,ef,hf⟩ := x_coord ha
  obtain ⟨g,eg,hg⟩ := x_coord hb
  have qg : g.QuasiFinite := by
    let := g.toAlgebra
    have : Algebra.Etale K[X] B := hg
    exact inferInstanceAs (Algebra.QuasiFinite K[X] B)
  have ht := transfer_flat f (u.comp g)
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).1 (hu.comp qg)
    (by rw [RingHom.comp_assoc, ef, eg, e])
  have : MorphismProperty.HasOfPostcompProperty (@Flat) (@Etale.{0}) := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro X Y f hf
    exact inferInstanceAs (Flat (pullback.diagonal f))
  apply MorphismProperty.of_postcomp _ (spMap u) (spMap g)
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr hg)
  rw [← spMap_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr ht

private lemma miracle {X Y : QP K} (hx : X.Dim 1) (hy : Y.Dim 1)
    (f : X ⟶ Y) [h : LocallyQuasiFinite f.hom.scheme.left] :
    Flat f.hom.scheme.left := by
  apply Sch.prop_of_charts (@Flat)
  intro L _ a x
  obtain ⟨d,hd⟩ := Y.space.exists_affChart_contains (f.hom.app a x)
  obtain ⟨d',hd',-,sd'⟩ := Sch.AffChart.exists_standard_dim 1 hd
  obtain ⟨c,hc,Y⟩ := Sch.AffChart.exists_mapsTo hd'
  obtain ⟨c',hc',k,sc'⟩ := Sch.AffChart.exists_standard_dim 1 hc
  have v := Y.shrink k
  refine ⟨c', hc', ?_⟩
  rw [← v.square]
  have := chart_flat sc' sd' v.triangle (v.ringProp (@LocallyQuasiFinite) h)
  infer_instance

/-! ## The affine puncture as a pool -/

private lemma exists_sap (E : EC K) :
    ∃ c : E.qp.Pool, ∀ {L : Type} [Field L] (a : K →+* L),
      Set.range (c.ι.hom.app a) = {x : E.pt a | x ≠ 0} := by
  obtain ⟨X,j,hc,hj,r⟩ := E.exists_punctured
  have : IsAffineHom X.scheme.hom := hc.affine
  have : GeometricallyConnected X.scheme.hom := hc.connected
  have := isAffine_of_isAffineHom X.scheme.hom
  have := GeometricallyConnected.connectedSpace_of_subsingleton X.scheme.hom
  obtain ⟨d,hd⟩ := Sch.exists_affChart_opens (X := E.qp.space) _
    (isAffineOpen_opensRange j.scheme.left)
  let t : X.scheme.left := Classical.ofNonempty
  have nt := d.nontrivial (show j.scheme.left t ∈ d.opens by rw [hd]; exact ⟨t,rfl⟩)
  let c : E.qp.Pool := ⟨d,nt⟩
  use c
  intro L _ a
  rw [← r]
  ext x
  rw [c.ι.hom.range_app_local, j.range_app_local]
  change E.qp.space.support x ∈ Set.range c.ι.hom.scheme.left ↔ _
  rw [c.range_ι]
  change E.qp.space.support x ∈ d.opens ↔ _
  rw [hd]
  rfl

/-- The canonical punctured open, chosen affine coordinates. -/
public noncomputable def sap (E : EC K) : E.qp.Pool :=
  (exists_sap E).choose

public lemma sap_range (E : EC K) {L : Type} [Field L] (a : K →+* L) :
    Set.range (E.sap.ι.hom.app a) = {x : E.pt a | x ≠ 0} :=
  (exists_sap E).choose_spec a

/-!
## Finite-flat over the puncture

It suffices to extend the map from the affine curve to a compactification
such that all omitted points map to zero. Then the pullback over
the puncture is unchanged, so proper over the puncture. It's affine too.
-/

variable {L : Type} [Field L] [IsAlgClosed L]

private lemma open_surj {X Y : QP L} (f : X ⟶ Y) [IsOpenImmersion f.hom.scheme.left]
    (h : Function.Surjective (f.hom.app (.id L))) : Surjective f.hom.scheme.left where
  surj y := by
    have := LocallyOfFiniteType.jacobsonSpace Y.space.scheme.hom
    by_contra hy
    obtain ⟨t,hout,ht⟩ := nonempty_inter_closedPoints ⟨y,hy⟩
      f.hom.scheme.left.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
    rw [← Sch.range_support] at ht
    obtain ⟨z,rfl⟩ := ht
    obtain ⟨w,rfl⟩ := h z
    exact hout ⟨_, (Sch.support_app _ _).symm⟩

private lemma open_iso (a : K →+* L) {X Y : QP K} (f : X ⟶ Y)
    [IsOpenImmersion f.hom.scheme.left] (h : Function.Surjective (f.hom.app a)) :
    IsIso f.hom.scheme.left := by
  have := f.prop_bc (@IsOpenImmersion) inferInstance a
  have : Surjective (f.hom.bc a).scheme.left := open_surj (f.bc a) h
  have : Surjective (spMap a) := ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim ..⟩⟩
  have : Surjective (Y.space.bcProj a) := MorphismProperty.of_isPullback
    (Y.space.isPullback_bc a).flip this
  rw [isIso_iff_isOpenImmersion_and_surjective]
  have : Surjective (X.space.bcProj a ≫ f.hom.scheme.left) := by
    rw [← Sch.bcProj_naturality]
    infer_instance
  exact ⟨inferInstance, Surjective.of_comp (X.space.bcProj a) _⟩

private lemma arrow_comp {X Y Z : QP K} (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).hom.scheme.left = u.hom.scheme.left ≫ v.hom.scheme.left := by
  rw [QP.comp_hom, Sch.scheme_comp]; rfl

/-- Given an affine smooth curve mapping to E, a compactification mapping
the boundary to zero ensures finite‐flatness over the puncture. -/
public lemma sap_target (E : EC K) (a : K →+* L)
    {Y B W : QP K} [IsAffine Y.space.scheme.left]
    (hy : Y.Dim 1) {f : Y ⟶ E.qp}
    (hb : B.Proj) (j : Y ⟶ B) [IsOpenImmersion j.hom.scheme.left]
    (g : B ⟶ E.qp) (hg : j ≫ g = f)
    (hz : ∀ x, x ∉ Set.range (j.hom.app a) → g.hom.app a x = (0 : E.pt a))
    {i : W ⟶ Y} {p : W ⟶ E.sap.obj}
    (h : QP.PB i p f E.sap.ι) :
    IsFinite p.hom.scheme.left ∧ Flat p.hom.scheme.left := by
  have := (QP.PB.flip h).prop (@IsOpenImmersion) inferInstance
  suffices hfin : IsFinite p.hom.scheme.left from
    ⟨hfin, miracle (hy.of_etale i) (E.qp_dim.of_etale E.sap.ι) p⟩
  have haff : IsAffineHom f.hom.scheme.left := by
    have : IsAffineHom (f.hom.scheme.left ≫ E.qp.space.scheme.hom) := by
      rw [Over.w]
      infer_instance
    exact IsAffineHom.of_comp _ E.qp.space.scheme.hom
  refine IsFinite.iff_isProper_and_isAffineHom.mpr ⟨?_, h.prop _ haff⟩
  subst f
  have s := QP.fiberSmooth' g E.sap.ι inferInstance
  let z := QP.fiberLift s (i ≫ j) p (by rw [Category.assoc, QP.PB.comm h])
  have z1 : z ≫ QP.fiberFst s = i ≫ j := rfl
  have z2 : z ≫ QP.fiberSnd s = p := rfl
  have q := QP.fiberSquare s
  have := q.prop _ (hb.proper g)
  suffices IsIso z.hom.scheme.left by rw [← z2, arrow_comp]; infer_instance
  have := (QP.PB.flip q).prop (@IsOpenImmersion) inferInstance
  have : IsOpenImmersion (z.hom.scheme.left ≫ (QP.fiberFst s).hom.scheme.left) := by
    rw [← arrow_comp, z1, arrow_comp]; infer_instance
  have := IsOpenImmersion.of_comp z.hom.scheme.left (QP.fiberFst s).hom.scheme.left
  apply open_iso a
  intro x
  let x₁ := (QP.fiberFst s).hom.app a x
  let x₂ := (QP.fiberSnd s).hom.app a x
  have e : g.hom.app a x₁ = E.sap.ι.hom.app a x₂ :=
    congrArg (fun u => u.app a x) q.w
  have hx : g.hom.app a x₁ ∈ Set.range (E.sap.ι.hom.app a) := ⟨_,e.symm⟩
  rw [sap_range] at hx
  have : x₁ ∈ Set.range (j.hom.app a) := by_contra fun hn => hx (hz x₁ hn)
  obtain ⟨y,hey⟩ := this
  obtain ⟨w,hw,hw'⟩ := h.lift y x₂ ((congrArg (g.hom.app a) hey).trans e)
  exact ⟨w, q.ext ((congrArg (j.hom.app a) hw).trans hey) hw'⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
