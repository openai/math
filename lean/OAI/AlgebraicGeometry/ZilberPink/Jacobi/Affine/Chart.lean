module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Basic
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
import OAI.AlgebraicGeometry.ZilberPink.AG.QSch
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison

/-!
# Chart test for smooth affines
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence AG PeriodBounds.MarkedSystems

open _root_.AlgebraicGeometry CategoryTheory Analytic

/-- Over a Hall, even the generic point has analytic points. -/
lemma support_hall (H : Hall) :
    Function.Surjective (fun p : H.Pt => p.pt.support) := by
  let h := hallQCart H
  have hsur : Surjective h.hom :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @Surjective) h.pb.flip
      ⟨fun _ => ⟨Classical.ofNonempty,Subsingleton.elim ..⟩⟩
  intro x
  obtain ⟨y,rfl⟩ := hsur.1 x
  obtain ⟨p,rfl⟩ := qsupp_surjective (X := H.Pt) y
  exact ⟨p,by dsimp only; rw [← hall_qpoints]; rfl⟩

variable (E : Type) [CommRing E] {A : Type} [CommRing A] [Algebra E A]
variable {ι : Type}

open MvPolynomial

def Charted (z : ι → A) : Prop :=
  (aeval (R := E) z).toRingHom.Etale

variable {E} [Finite ι]

private lemma test [Algebra.Smooth E A] (z : ι → A) {σ : E →+* ℂ} (p : Sol σ A) :
    (Sp.map (aeval (R := E) z).toRingHom).EtaleAt p.pt.support ↔
      HolIsoAt (fun x : Sol σ A => x ∘ z) p := by
  let f := Sp.map (aeval (R := E) z).toRingHom
  let π := Sp.map (algebraMap E A)
  let q := Sp.map (algebraMap E (MvPolynomial ι E))
  have w : f ≫ q = π := (Sp.map_comp ..).symm.trans
    (congrArg Sp.map (RingHom.ext (aeval z).commutes))
  have : Smooth π := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  let i := Sol.ptEquiv σ A
  have iso : HolIsoAt i p :=
    ⟨Sol.regAt_ptEquiv _, i.symm, Sol.regAt_ptEquiv_symm _, .of_forall i.left_inv,
      .of_forall i.right_inv⟩
  let y := f.an w (i p)
  have chart := Sp.chart_mvPolynomial y.val.support
  refine (f.etaleAt_iff_holIsoAt w (x := i p) (π.smoothAt _) chart.smoothAt).trans ?_

  let c := fun x : q.An (Sp.pt σ) => fun j : ι => x.val.eval (Sp.raw (X j))
  have hc : HolIsoAt c y := chart.holIsoAt_an (fun j => Sp.raw (X j))
    fun _ => Sp.regAt_raw ..
  have e : (c ∘ f.an w) ∘ i = fun x : Sol σ A => x ∘ z := by
    funext x j
    change (f.pt x.pt).eval _ = x (z j)
    dsimp only [f]
    rw [Sp.eval_raw,Sp.map_pt,Sp.toRingHom_pt,Sol.toRingHom_pt,RingHom.comp_apply]
    change x (aeval (R := E) z (X j)) = _
    rw [aeval_X]
  exact (hc.postcomp_iff (f.regAt_an (k := .hol) _ _).continuousAt).symm.trans
    (iso.comp_iff.symm.trans (by rw [e]))

omit [Finite ι] in
lemma Charted.map {B : Type} [CommRing B] [Algebra E B] {z : ι → A}
    (h : Charted E z) (f : A →ₐ[E] B) (hf : f.toRingHom.Etale) :
    Charted E (f ∘ z) := by
  rw [Charted,Function.comp_def, ← comp_aeval]
  exact RingHom.Etale.stableUnderComposition _ _ h hf

lemma Charted.smooth {z : ι → A} (h : Charted E z) : Algebra.Smooth E A := by
  have : Algebra.Smooth E (MvPolynomial ι E) := .mk
  rw [← RingHom.smooth_algebraMap, ← (aeval (R := E) z).comp_algebraMap]
  apply (RingHom.smooth_algebraMap.mpr this).comp
  let := (aeval (R := E) z).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial ι E) A := h
  exact inferInstanceAs (Algebra.Smooth _ _)

lemma Charted.iso {z : ι → A} (h : Charted E z) {σ : E →+* ℂ} (p : Sol σ A) :
    HolIsoAt (fun x : Sol σ A => x ∘ z) p := by
  have := h.smooth
  have : Etale (Sp.map (aeval (R := E) z).toRingHom) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h
  exact (test z p).mp (Scheme.Hom.etale_iff_forall_etaleAt.mp this _)

lemma charted_hall (H : Hall) {z : ι → H.A}
    (h : ∀ p : H.Pt, HolIsoAt (fun x : H.Pt => x ∘ z) p) : Charted H.E z := by
  have : Etale (Sp.map (aeval (R := H.E) z).toRingHom) :=
    Scheme.Hom.etale_iff_forall_etaleAt.mpr fun x => by
      obtain ⟨p,rfl⟩ := support_hall H x
      exact (test z p).mpr (h p)
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
