module

import OAI.AlgebraicGeometry.ZilberPink.Period.Retract
public import OAI.AlgebraicGeometry.ZilberPink.Period.Product
public import OAI.AlgebraicGeometry.ZilberPink.Period.Poly
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates

/-!
# Dual points

First-order realizations of generators. Used for the external
derivation argument: finite relations suffice to test existence.
Also stable when pairing.

Uses the dualHom tangent API of Geo and *Arithmetic estimates* Glass.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open scoped DualNumber
open KaehlerDifferential

abbrev Tip (H : Hall) :=
  Sol ((algebraMap ℂ ℂ[ε]).comp (algebraMap H.E ℂ)) H.A

namespace AffineSystem

variable {i : FI} (X : AffineSystem i)

@[expose] def HasTip (y : i → ℂ[ε]) : Prop :=
  ∃ z : Tip X.H, (z ∘ X.coord) = y

variable {X}

lemma Good.tip_test (h : X.Good) :
    ∃ S : Set (MvPolynomial i ℂ), S.Finite ∧
      (∀ p ∈ S, ∀ d, p.coeff d ∈ X.H.E) ∧
      (∀ p ∈ S, ∀ s, p.eval (X.place s) = 0) ∧
      (∀ y, (∀ p ∈ S, MvPolynomial.aeval y p = 0) → X.HasTip y) := by
  let f : MvPolynomial i X.H.E →+* X.H.A := (MvPolynomial.aeval X.coord).toRingHom
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian (RingHom.ker f)
  change Ideal.span (S : Set (MvPolynomial i X.H.E)) = RingHom.ker f at hS
  refine ⟨_, (S.finite_toSet.image complexify), ?_, ?_, ?_⟩
  · rintro _ ⟨p,_,rfl⟩ d
    rw [coeff_complexify]; exact (p.coeff d).property
  · rintro _ ⟨p,hp,rfl⟩ s
    have hz : p ∈ RingHom.ker f := hS ▸ Ideal.subset_span hp
    exact (eval_aeval X.coord p s).symm.trans ((congrArg _ (show f p = 0 from hz)).trans
      (_root_.map_zero _))
  · intro y hy
    let g : MvPolynomial i X.H.E →+* ℂ[ε] :=
      (MvPolynomial.aeval y).toRingHom.comp complexify
    have hg : RingHom.ker f ≤ RingHom.ker g := by
      rw [← hS, Ideal.span_le]
      exact fun p hp => hy _ ⟨p,hp,rfl⟩
    let w := f.liftOfSurjective (surj_aeval h.adjoin) ⟨g,hg⟩
    have hw (p : MvPolynomial i X.H.E) :
        w (MvPolynomial.aeval X.coord p) = MvPolynomial.aeval y (complexify p) :=
      f.liftOfSurjective_comp_apply _ ⟨g,hg⟩ p
    have hc (a) : w (algebraMap X.H.E X.H.A a) = algebraMap ℂ ℂ[ε] (a:ℂ) := by
      simpa [complexify] using hw (MvPolynomial.C a)
    refine ⟨⟨w,hc⟩, funext fun j => ?_⟩
    change w (X.coord j) = y j
    simpa [complexify] using hw (MvPolynomial.X j)

private lemma duo_tip {H K : Hall} (d : ProductSystem H K) (x : Tip H) (y : Tip K) :
    ∃ z : Tip d.hall, (∀ a, z (d.left.ψ a) = x a) ∧ (∀ a, z (d.right.ψ a) = y a) := by
  let σ := (algebraMap ℂ ℂ[ε]).comp (algebraMap d.hall.E ℂ)
  let w (b : Bool) :
      Sol (σ.comp (IntermediateField.inclusion (d.pass b).le).toRingHom) (two H K b).A :=
    match b with
    | false => x
    | true => y
  obtain ⟨z,hz⟩ := (d.spec.universal σ).2 w
  exact ⟨z, DFunLike.congr_fun (congrFun hz false), DFunLike.congr_fun (congrFun hz true)⟩

lemma pair_tip {j k : FI} {Y : AffineSystem j} (e : k ≃ (i ⊕ j)) {z : k → ℂ[ε]}
    (h : X.HasTip (z ∘ e.symm ∘ Sum.inl)) (t : Y.HasTip (z ∘ e.symm ∘ Sum.inr)) :
    (X.pair Y e).HasTip z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := t
  obtain ⟨w,h,g⟩ := duo_tip (duo X.H Y.H) x y
  refine ⟨w, funext fun u => ?_⟩
  obtain ⟨a,rfl⟩ := e.symm.surjective u
  rcases a with a|a
  · rw [Function.comp_apply, pair_coord_left]
    exact (h _).trans (congrFun hx a)
  · rw [Function.comp_apply, pair_coord_right]
    exact (g _).trans (congrFun hy a)

private lemma turn {H : Hall} (z : Tip H) {s : H.Mark}
    (e : (DualNumber.red ℂ).comp z.toRingHom = H.eval s) :
    ∃ u : Tang s, ∀ a, u (D ℚ H.A a) = (z a).snd := by
  let := (H.eval s).toAlgebra
  obtain ⟨v,hv⟩ := RingHom.Tangent.exists_dualHom (f := algebraMap ℚ H.A)
    (x := algebraMap H.A ℂ) z.toRingHom e (Subsingleton.elim ..)
  obtain ⟨t,rfl⟩ := (RingHom.Tangent.cotangentEquiv ..).surjective v
  let u : Tang s :=
    { t with
      map_smul' := fun a b => (t.map_smul a b).trans (Algebra.smul_def a _) }
  exact ⟨u, fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hv a)⟩

lemma Good.turnTip (h : X.Good) (s : X.H.Mark) (z : Tip X.H)
    (e : ∀ a, (z (X.coord a)).fst = X.place s a) :
    ∃ u : Tang s, ∀ a, u (D ℚ X.H.A a) = (z a).snd := by
  let w : X.H.Pt :=
    ⟨(DualNumber.red ℂ).comp z.toRingHom,
      fun a => congrArg (DualNumber.red ℂ) (z.commutes a)⟩
  have hw : w = X.H.loc s := h.isEmbedding_coords.injective (funext e)
  exact turn z (congrArg Sol.toRingHom hw)

lemma Good.tang_of_tip (h : X.Good) (s : X.H.Mark) {y} (hy : X.HasTip y)
    (e : ∀ a, (y a).fst = X.place s a) :
    ∃ u : Tang s, dview X.coord s u = (fun a => (y a).snd) ∧
      ∀ p : MvPolynomial i X.H.E, u (D ℚ X.H.A (MvPolynomial.aeval X.coord p)) =
        (MvPolynomial.aeval y (complexify p)).snd := by
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨u,hu⟩ := h.turnTip s z e
  refine ⟨u, funext (fun a => hu (X.coord a)), fun p => ?_⟩
  rw [hu, sol_aeval]

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
