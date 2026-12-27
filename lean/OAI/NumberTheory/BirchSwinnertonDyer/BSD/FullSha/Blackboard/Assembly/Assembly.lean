module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Scan.Scanner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Project.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Projection

/-!
# Spreading out the fixed geometry

Work over finite stages (finite type ℤ-subalgebras of Qbar). Spread the
projective abelian variety and the homogeneous polynomials. At a later
stage the polynomials have the desired duplication property, by
ultralimit transfer on local points. Construct pins on the geometric
generic fibre of this model. Finally descend the pins (again using
transfer).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter
open BSD.Common

namespace BSD.FullSha.Blackboard.Assembly

open P2 RingNet Scan

abbrev Stage := FinStage ℤ Qbar

abbrev stages := finStageNet ℤ Qbar

abbrev ι := stages.ι

variable {t : Stage} {X : Surface}

lemma inj_ι (t) : Function.Injective (ι t) := fun _ _ => Subtype.ext

def Goal (X : Surface) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (M : Sketch O X.n),
    Nonempty (Bridge X M) ∧ Nonempty (M.Pins X.g)

/-- Once a sketch is available with the right dimensions and
Qbar comparison, it just remains to form the pins. -/
lemma finish (M : Sketch (stages.obj t) X.n)
    (h : M.G.AbDim X.g)
    (e : M.G.pt (ι t) ≃+ X.Pt) (he : ∀ x, X.image (e x) = M.ps x) :
    Goal X := by
  have hd : AllDim M X.g := fun i => (h.bc i).dim
  have hd' : (M.bc (ι t)).G.dim = X.g := hd (ι t)
  obtain ⟨P⟩ : Nonempty ((M.bc (ι t)).Pins X.g) := hd' ▸ Project.exists_pins_ac (M.bc (ι t))
  obtain ⟨u,hp⟩ := spread_pins (stages.tailBase t) hd P
  refine ⟨_,_,M.bc (stages.map u.le),⟨?_⟩,hp⟩
  exact {
    base := ι u.val
    inj := inj_ι _
    finite := u.val.subalg.fg_iff_finiteType.mp u.val.fg
    equiv := e
    ps := he }

open MvPolynomial

/-- Given quartics at a stage where the desired duplication law holds
in characteristic zero (and all local algebras over Qbar). -/
lemma finish_dup (G : GS (stages.obj t)) (h : G.AbDim X.g)
    (σ : G.space ⟶ PS (stages.obj t) (Fin X.n)) [IsClosedImmersion σ.scheme.left]
    (e : G.pt (ι t) ≃+ X.Pt) (he : ∀ x, X.image (e x) = σ.app (ι t) x)
    (un : IsUnit (2 : stages.obj t))
    (d : Fin X.n → MvPolynomial (Fin X.n) (stages.obj t))
    (quartic : ∀ k, (d k).IsHomogeneous 4)
    (hv : (duplication σ d).Valid (ι t)) :
    Goal X := by
  have := h.proper
  obtain ⟨u,hu⟩ := Test.spread _ (duplication_stable _ _) (stages.tailBase t) hv
  let f := stages.map u.le
  have h' := h.bc f
  let M : Sketch (stages.obj u.val) X.n := {
    G := G.bc f
    proper := h'.proper
    smooth := h'.isSmooth
    conn := h'.connected
    un := by simpa only [map_ofNat] using un.map f
    σ := σ.bc f
    sep := fun i => σ.app_injective_of_mono (i.comp f)
    D := fun k => (d k).map f
    quartic := fun k => (quartic k).map _
    dup := fun i x a ha => by
      simp only [eval₂_map]
      exact hu i x a ha }
  exact finish M h' e he

abbrev base (X : Surface) := algebraMap X.K Qbar
abbrev geom (X : Surface) := X.A.toGS.bc (base X)
abbrev embed (X : Surface) : (geom X).space ⟶ PS Qbar (Fin X.n) :=
  X.emb.bc (base X)
abbrev dup (X : Surface) (k) := (X.dup k).map (base X)

lemma from_generic (G : GS (stages.obj t)) (h : G.AbDim X.g)
    (σ : G.space ⟶ PS (stages.obj t) (Fin X.n)) [IsClosedImmersion σ.scheme.left]
    (e : G.bc (ι t) ≅ geom X)
    (he : e.hom.space ≫ embed X = σ.bc (ι t))
    (un : IsUnit (2 : stages.obj t))
    (d : Fin X.n → MvPolynomial (Fin X.n) (stages.obj t))
    (hd : ∀ k, (d k).map (ι t) = dup X k) :
    Goal X := by
  have comp {R : Type} [CommRing R] (i : Qbar →+* R) (x : G.pt (i.comp (ι t))) :
      X.emb.app (i.comp (base X)) (e.hom.app i x) = σ.app _ x := by
    change (embed X).app i (e.hom.space.app i x) = _
    rw [← Sch.comp_app,he]
    rfl
  refine finish_dup G h σ (GS.isoPt e (.id Qbar)) (comp (.id Qbar)) un d ?_ ?_
  · intro k m hm
    have : ((d k).map (ι t)).IsHomogeneous 4 := by
      rw [hd]
      exact (X.dup_degree k).map _
    apply this
    rw [coeff_map]
    exact (map_ne_zero_iff _ (inj_ι t)).mpr hm
  · intro R _ _ i x a ha
    have rr (k) :
        eval₂ (i.comp (ι t)) a (d k) = eval₂ (i.comp (base X)) a (X.dup k) := by
      rw [← eval₂_map, hd]
      exact eval₂_map ..
    rw [← comp, map_nsmul, funext rr]
    apply X.dup_coords
    rwa [comp]

lemma eventually_unit : ∀ᶠ t in atTop, IsUnit (2 : stages.obj t) := by
  filter_upwards [eventually_descends stages 2⁻¹] with t ht
  obtain ⟨y,hy⟩ := ht
  rw [isUnit_iff_dvd_one]
  refine ⟨y,inj_ι t ?_⟩
  change ι t y = _ at hy
  rw [map_one,map_mul,map_ofNat,hy,mul_inv_cancel₀ (by norm_num)]

lemma eventually_poly {J : Type} (p : MvPolynomial J Qbar) :
    ∀ᶠ t in atTop, ∃ q, MvPolynomial.map (ι t) q = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_descends stages a]
    rintro t ⟨b,rfl⟩
    exact ⟨C b,map_C ..⟩
  | add p r hp hr =>
    filter_upwards [hp,hr]
    rintro t ⟨q,rfl⟩ ⟨s,rfl⟩
    exact ⟨_,map_add _ q s⟩
  | mul_X p j hp =>
    filter_upwards [hp]
    rintro t ⟨q,rfl⟩
    exact ⟨q * MvPolynomial.X j,by rw [map_mul,map_X]⟩

public theorem main (X : Surface) :
    ∃ (O : Type) (_ : CommRing O) (M : Sketch O X.n),
      Nonempty (Bridge X M) ∧ Nonempty (M.Pins X.g) := by
  have hd : (geom X).AbDim X.g := X.A.abDim.bc (base X)
  have := hd.isAV
  have : IsClosedImmersion (embed X).scheme.left :=
    Sch.prop_bc (@IsClosedImmersion) X.emb X.closed _
  obtain ⟨t,un,hpoly,G,e,σ,h,hσ,he⟩ := (eventually_unit.and
    ((eventually_all.mpr fun k => eventually_poly (dup X k)).and
      (stages.eventually_projective (geom X) (embed X)))).exists
  rw [hd.dim] at h
  choose d hd using hpoly
  exact from_generic G h σ e he un d hd

end BSD.FullSha.Blackboard.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
