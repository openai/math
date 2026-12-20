module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Lift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Pair.AffineLift

/-!
# Smooth lifting of points
-/

@[expose] public section
noncomputable section

open Function _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
    {X : Scheme.{0}}

lemma WC.smooth_lift_point (h : WC p R) (φ : R →+* S) (sur : Surjective φ)
    (ker : RingHom.ker φ ≤ (powerIdeal p R).radical)
    (f : X ⟶ Sp k) [Smooth f] [IsQuasiProjective f]
    (s : k →+* R) (x : X.pt S) (e : f.pt x = Sp.pt (φ.comp s)) :
    ∃ y : X.pt R, f.pt y = Sp.pt s ∧ y.map φ = x := by
  obtain ⟨B,i,a,g,sm,hx⟩ :
      ∃ (B : Type) (_ : CommRing B) (a : B →+* S) (g : Sp B ⟶ X),
        Smooth g ∧ Sp.map a ≫ g = x.hom := by
    obtain ⟨L,amp⟩ := IsQuasiProjective.exists_isAmple f
    obtain ⟨Y,j,aff,sj,-,split⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.exists_space amp
    obtain ⟨z,hz⟩ := split _ x.hom
    exact ⟨Γ(Y, ⊤),_,Sp.pre (z ≫ Y.isoSpec.hom),Y.isoSpec.inv ≫ j,inferInstance,
      by rw [Sp.map_pre,Category.assoc,Iso.hom_inv_id_assoc,hz]⟩
  let b := Sp.pre (g ≫ f)
  have sb : b.Smooth := by
    rw [← Sp.smooth_map_iff, Sp.map_pre]; infer_instance
  have ee : φ.comp s = a.comp b := by
    rw [← Sp.pre_map (φ.comp s), ← Sp.pre_map (a.comp b)]
    rw [Sp.map_comp a, Sp.map_pre, ← Category.assoc,hx]
    exact congrArg Sp.pre (congrArg Scheme.pt.hom e.symm)
  obtain ⟨c,hc,hφ⟩ := h.smooth_lift φ sur ker b sb s a ee
  refine ⟨⟨Sp.map c ≫ g⟩, ?_, ?_⟩
  · apply Scheme.pt.ext
    change (Sp.map c ≫ g) ≫ f = Sp.map s
    rw [← hc,Sp.map_comp,Sp.map_pre,Category.assoc]
  · apply Scheme.pt.ext
    change Sp.map φ ≫ Sp.map c ≫ g = _
    rw [← Category.assoc, ← Sp.map_comp,hφ,hx]

lemma WC.smooth_lift_agp (h : WC p R) (φ : R →+* S) (sur : Surjective φ)
    (ker : RingHom.ker φ ≤ (powerIdeal p R).radical)
    (A : AGp (Sp k)) [Smooth A.alg.π] [IsQuasiProjective A.alg.π]
    {s : k →+* R} {t : k →+* S} (e : φ.comp s = t) :
    Surjective (A.mapPt φ e) := by
  subst t
  intro x
  obtain ⟨y,hy,hφ⟩ := h.smooth_lift_point φ sur ker A.alg.π s x.val x.2
  exact ⟨⟨y,hy⟩,AGp.pt.ext hφ⟩

lemma WC.smooth_lift_av (h : WC p R) (φ : R →+* S) (sur : Surjective φ)
    (ker : RingHom.ker φ ≤ (powerIdeal p R).radical)
    {A : AGp (Sp k)} (a : A.AbVar)
    {s : k →+* R} {t : k →+* S} (e : φ.comp s = t) :
    Surjective (A.mapPt φ e) :=
  have := a.projective
  have := IsProjective.isQuasiProjective A.alg.π
  have := a.smooth
  h.smooth_lift_agp φ sur ker A e

lemma WC.smooth_lift_uve (h : WC p R) (φ : R →+* S) (sur : Surjective φ)
    (ker : RingHom.ker φ ≤ (powerIdeal p R).radical)
    {A : AGp (Sp k)} (U : A.UVE)
    {s : k →+* R} {t : k →+* S} (e : φ.comp s = t) :
    Surjective (U.E.mapPt φ e) := by
  intro x
  obtain ⟨a,ha⟩ := h.smooth_lift_av φ sur ker U.abVar e (U.p.pt _ x)
  obtain ⟨y,hy⟩ := U.surj _ a
  have : U.p.pt _ (U.E.mapPt φ e y) = U.p.pt _ x := by
    rw [AGp.Hom.pt_mapPt,hy,ha]
  obtain ⟨v,hv⟩ := U.exists_add_i this
  choose w hw using fun j => sur (v j)
  refine ⟨y + U.i _ w, ?_⟩
  rw [map_add,AGp.UVBase.mapPt_i, funext hw]
  exact hv.symm

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
