module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientCharts

/-!
# Smoothness and density for transverse cuts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {k : Type} [Field k]
variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T} {e : R →+* k}
variable {c d : Cut X} {C : I → Cut X}


open Sch Cut

namespace GeoOps

lemma surjective_tangent [IsLocalRing S] (u : X ⟶ Y) [sm : Smooth u.scheme.left] (x : X.pt a) :
    Function.Surjective (u.tangent x) := by
  intro v
  obtain ⟨A,B,hx,h⟩ := exists_pair_charts u (X.support x)
  have hs : h.map.Smooth := h.ringProp (@Smooth) sm
  obtain ⟨y,hy,he⟩ := h.exists_lift_sq (f := (SplitSq.incl S S).comp a) hs (SqZero.proj S S) rfl x v.val
    ((A.contains_iff _).mpr hx) v.reduce.symm
  exact ⟨⟨y,hy⟩,Split.ext he⟩

end GeoOps

lemma Cross.pull (h : Cross C) (u : Y ⟶ X) [Smooth u.scheme.left] :
    Cross (fun i => (C i).pull u) :=
  ⟨fun y => (h.atPt _).pull u y (GeoOps.surjective_tangent u y)⟩

lemma Cut.Regular.pull (h : c.Regular) (u : Y ⟶ X) [Smooth u.scheme.left] :
    (c.pull u).Regular := single_cross.mp ((single_cross.mpr h).pull u)


namespace GeoOps

lemma source (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P] {Y : Scheme}
    (u : X.scheme.left ⟶ Y)
    (h : ∀ {K} [Field K] {e : R →+* K} (x : X.pt e), ∃ (W : Sch R) (j : W ⟶ X),
      x ∈ Set.range (j.app e) ∧ IsOpenImmersion j.scheme.left ∧ P (j.scheme.left ≫ u)) :
    P u := by
  apply prop_of_charts
  intro K _ e x
  obtain ⟨W,j,⟨w,rfl⟩,_,hp⟩ := h x
  obtain ⟨A,ha⟩ := W.exists_affChart_contains w
  let B : X.AffChart := ⟨A.S,A.a,j.app _ A.pt, by rw [probe_app]; infer_instance⟩
  refine ⟨B,?_,?_⟩
  · obtain ⟨i,hi,rfl⟩ := A.exists_lift ha
    rw [j.naturality]
    exact B.contains_map_pt i hi
  · change P (X.probe (j.app _ A.pt) ≫ u)
    rw [probe_app, Category.assoc]
    exact IsZariskiLocalAtSource.comp hp _

@[instance_reducible]
def insertZero (R : Type) [CommRing R] (I J : Type) :
    affineSpace R J ⟶ affineSpace R (I ⊕ J) where
  app _ := Sum.elim 0
  naturality i _ x := funext fun t => by
    cases t
    · exact (map_zero i).symm
    · rfl

end GeoOps


namespace Cut.Chart

variable {s : Set I} (c : Chart C s)

lemma zero_iff (x : (spec c.A.a).pt a) (i : I) :
    (C i).Zero (c.A.hom.app a x) ↔ x.val ((C i).equation (c.frame i)) = 0 := by
  have hx := (c.A.contains_iff_range _).mpr ⟨x,rfl⟩
  rw [(C i).zero_coord (c.frame i) hx, c.A.coord_app]

lemma pb {w : Y ⟶ spec c.A.a}
    (h : CutBy (fun i : s => (C i).pull c.A.hom) w) :
    PtPullback w (w ≫ c.A.toAffine c.extra) (c.A.toAffine c.t)
      (GeoOps.insertZero R s (Fin c.n)) where
  w := by
    apply hom_ext
    intro S _ a y
    funext t
    cases t with
    | inl i => exact (c.zero_iff _ i).mp (h.zero y i)
    | inr => rfl
  ext e _ := (mono_iff_app _).mp h.mono _ e
  lift x y e := by
    obtain ⟨z,rfl⟩ := (h.range x).mpr (fun i => (c.zero_iff x i).mpr (congrFun e (.inl i)))
    exact ⟨z,rfl,funext fun t => congrFun e (.inr t)⟩

end Cut.Chart


namespace Cut.CutBy

variable [Finite I] {u : Y ⟶ X}

lemma smooth_of_at [Smooth X.scheme.hom] (h : CutBy C u)
    (hc : ∀ {k} [Field k] {e : R →+* k} (y : Y.pt e), CrossAt C (u.app e y)) :
    Smooth Y.scheme.hom := by
  apply GeoOps.source
  intro k _ e y
  obtain ⟨c,hx⟩ := (hc y).exists_etale_chart
  let v := c.A.hom
  have H := fiberSquare u v
  refine ⟨_,fiberFst u v,?_,MorphismProperty.of_isPullback H.scheme.flip inferInstance,?_⟩
  · obtain ⟨z,hz⟩ := (c.A.contains_iff_range _).mp hx
    obtain ⟨w,hw,_⟩ := H.lift y z hz.symm
    exact ⟨w,hw⟩
  · have g := h.of_pb H
    let p := fiberSnd u v ≫ c.A.toAffine c.extra
    have : Etale p.scheme.left := MorphismProperty.of_isPullback
      (c.pb (w := fiberSnd u v)
        ⟨g.mono, fun w => (g.range w).trans ⟨fun t i => t i,fun t i => t ⟨i,h.zero y i⟩⟩⟩).scheme
      c.etale
    rw [Over.w, ← Over.w p.scheme]
    infer_instance

lemma smooth [Smooth X.scheme.hom] (h : CutBy C u) (hc : Cross C) :
    Smooth Y.scheme.hom := h.smooth_of_at (fun _ => hc.atPt _)


open Module

lemma crossAt_iff [Smooth X.scheme.hom] (h : CutBy C u) (y : Y.pt e) :
    CrossAt C (u.app e y) ↔
      finrank k (X.Tangent (u.app e y)) = finrank k (Y.Tangent y) + Nat.card I := by
  let := Fintype.ofFinite I
  have := X.tangent_finite_local (u.app e y)
  let f := diffsAll C (h.zero y)
  have hk : LinearMap.ker f = (u.tangent y).range := Submodule.ext (h.tangent_exact y)
  have hr := (LinearEquiv.ofInjective _ (h.tangent_injective y)).finrank_eq
  rw [CrossAt.iff_all (h.zero y), ← LinearMap.range_eq_top, ← f.finrank_range_add_finrank_ker,
    hk, ← hr, add_comm, add_right_inj, Submodule.eq_top_iff_finrank_eq, finrank_pi_fintype]
  simp [Invertible.finrank_eq_one,f,Nat.card_eq_fintype_card]

lemma dim (h : CutBy C u) (hc : Cross C) (n : ℕ)
    [SmoothOfRelativeDimension n X.scheme.hom] :
    SmoothOfRelativeDimension (n - Nat.card I) Y.scheme.hom := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  have := h.smooth hc
  apply smooth_dim_of_finrank_tangent
  intro k _ e y
  have eq := (h.crossAt_iff y).mp (hc.atPt _)
  rw [X.finrank_tangent n] at eq
  omega

end Cut.CutBy


variable [Finite I]

lemma Cross.smooth (h : Cross C) [Smooth X.scheme.hom] : Smooth (meet C).scheme.hom :=
  (cutBy_meet C).smooth h

lemma Cross.dim (h : Cross C) (n : ℕ) [SmoothOfRelativeDimension n X.scheme.hom] :
    SmoothOfRelativeDimension (n - Nat.card I) (meet C).scheme.hom :=
  (cutBy_meet C).dim h n

lemma Cut.Regular.smooth (h : c.Regular) [Smooth X.scheme.hom] :
    Smooth c.zero.scheme.hom := (cutBy_ι c).smooth (single_cross.mpr h)

lemma Cut.Regular.dim (h : c.Regular) (n : ℕ) [SmoothOfRelativeDimension n X.scheme.hom] :
    SmoothOfRelativeDimension (n - 1) c.zero.scheme.hom := by
  simpa using (cutBy_ι c).dim (single_cross.mpr h) n


namespace Cut.Chart

omit [Finite I] in
lemma regular_equation {s : Set I} (c : Chart C s) (i : I) :
    IsRegular ((C i).equation (c.frame i)) := by
  by_cases hi : i ∈ s
  · let P := MvPolynomial (s ⊕ Fin c.n) R
    let f : P →+* c.A.S := MvPolynomial.eval₂Hom c.A.a c.t
    let := f.toAlgebra
    have : Algebra.Etale P c.A.S := (c.A.etale_toAffine_iff _).mp c.etale
    have h : IsRegular (MvPolynomial.X (.inl ⟨i,hi⟩) : P) := MvPolynomial.isRegular_X
    have he : algebraMap P c.A.S (MvPolynomial.X (.inl ⟨i,hi⟩)) =
        (C i).equation (c.frame i) := MvPolynomial.eval₂Hom_X' ..
    rw [← he, ← isLeftRegular_iff_isRegular]
    exact IsSMulRegular.of_flat h.left
  · exact (c.isUnit i hi).isRegular

end Cut.Chart

lemma GeoOps.closed_local (j : Y ⟶ X) [IsClosedImmersion j.scheme.left] (x : X.pt a)
    (h : ∀ {T} [CommRing T] [IsLocalRing T] (i : S →+* T),
      X.map i rfl x ∈ Set.range (j.app _)) : x ∈ Set.range (j.app a) := by
  obtain ⟨I,hI⟩ := closed_ideal j x
  rw [← X.map_id x]
  apply (hI _ _).mpr
  intro z hz
  exact eq_zero_of_localization z fun _ _ => (hI _ _).mp (h _) hz


lemma Cross.exists_chart [Smooth X.scheme.hom] (h : Cross C) (p : X.scheme.left) :
    ∃ (s : Set I) (c : Chart C s), p ∈ c.A.opens := by
  obtain ⟨_,_,_,x,rfl⟩ := exists_support_field p
  obtain ⟨c,hc⟩ := (h.atPt x).exists_etale_chart
  exact ⟨_,c,(c.A.contains_iff x).mp hc⟩

lemma Cross.dense [Smooth X.scheme.hom] (h : Cross C) :
    IsSchemeTheoreticallyDominant (away C).ι.scheme.left := by
  obtain ⟨Z,q,j,_,_,e⟩ := exists_image (away C).ι
  rw [← e, scheme_comp, Over.comp_left]
  suffices IsIso j.scheme.left by infer_instance
  exact (isIso_scheme_iff _).mpr ((isIso_iff_app _).mpr fun {S} _ a =>
    ⟨j.app_injective_of_mono a, fun x => GeoOps.closed_local j x (by
      intro T _ _ i
      generalize X.map i rfl x = y
      obtain ⟨s,c,hc⟩ := h.exists_chart (X.support y)
      have hj : c.A.pt ∈ Set.range (j.app _) := by
        let f := algebraMap c.A.S (FractionRing c.A.S)
        apply range_of_injective _ _ f rfl (IsFractionRing.injective ..)
        have hpt : (away C).contains (X.map f rfl c.A.pt) := by
          intro k
          rw [(C k).good_coord (c.frame k) (c.A.contains_map_pt f rfl),
            c.A.coord_map c.A.contains_pt, AffChart.coord_pt]
          exact IsLocalization.map_units _ ⟨_,isRegular_iff_mem_nonZeroDivisors.mp
            (c.regular_equation k)⟩
        exact ⟨q.app _ ⟨_,hpt⟩, congr($(e).app _ ⟨_,hpt⟩)⟩
      obtain ⟨z,hz⟩ := hj
      have hy := (c.A.contains_iff y).mpr hc
      exact ⟨Z.map _ (c.A.lift_a hy) z, by rw [j.naturality,hz,c.A.map_lift]⟩)⟩)

lemma Cut.Regular.dense [Smooth X.scheme.hom] (h : c.Regular) :
    IsSchemeTheoreticallyDominant c.basic.ι.scheme.left := by
  rw [← away_single]
  exact (single_cross.mpr h).dense

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
