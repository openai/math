module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Control.ControlEtale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Picard.Picard

/-!
# Arc API for étale maps

Arc existence, uniqueness, and finite-order uniqueness.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common



open PowerSeries

variable {K : Type} [Field K] {X Y : Sch K}

namespace BSD.Common.Sch.NatHom

public theorem center_app (f : X ⟶ Y) (x : X.Arc) :
    Y.center (f.onPts _ x) = f.onPts K (X.center x) :=
  (f.naturality ..).symm

public theorem app_constArc (f : X ⟶ Y) (x : X.pts K) :
    f.onPts _ (X.constArc x) = Y.constArc (f.onPts _ x) :=
  f.naturality ..

end BSD.Common.Sch.NatHom

namespace BSD.P4.Slicing.Center

variable (K)

/-- For this Control the anchor and array agree on the center. -/
def ctl : Control (pure ()) (algebraMap K K⟦X⟧) where
  Good a x := constantCoeff (x ()) = constantCoeff a
  congr' h e := (congrArg constantCoeff (eventually_pure.mp e).symm).trans h
  const _ := rfl
  add' := by intros; simp_all
  mul' := by intros; simp_all

  inv' {a x} h ha := by
    change constantCoeff (x ()) = _ at h
    have hu : IsUnit (x ()) := isUnit_iff_constantCoeff.mpr (by rw [h]; exact ha.map _)
    refine ⟨eventually_pure.mpr hu, ?_⟩
    apply (ha.map constantCoeff).mul_right_inj.mp
    dsimp only
    rw [← map_mul (f := constantCoeff) a (Ring.inverse a), Ring.mul_inverse_cancel _ ha, ← h,
      ← map_mul, Ring.mul_inverse_cancel _ hu]

lemma cc :
    constantCoeff.comp ((ctl K).read ()) = constantCoeff.comp (ctl K).anchor :=
  RingHom.ext fun z => z.2

lemma hasLift : (ctl K).HasLift := by
  intro p _ u h₁ h₂
  let b := Ring.inverse ((Polynomial.derivative p).eval₂ (ctl K).anchor u)
  let q := p.map ((ctl K).read ())
  have ok : Picard.Ok q u b := by
    unfold Picard.Ok q
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map,
      Polynomial.hom_eval₂, Polynomial.hom_eval₂, cc,
      ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, h₁, map_zero, ← map_mul]
    exact ⟨rfl, by unfold b; rw [Ring.inverse_mul_cancel _ h₂, map_one]⟩

  refine ⟨fun _ => Picard.solve (Picard.adjust q u b) + u, ?_, eventually_pure.mpr ?_⟩
  · change constantCoeff (_ + u) = _
    rw [map_add, Picard.solve_zero, zero_add]
  · dsimp only
    rw [← Polynomial.eval_map]
    exact ok.root

variable {K}

lemma tracks (X : Sch K) (y : X.Arc) :
    (ctl K).Tracks X (X.constArc (X.center y)) (fun _ => y) := by
  let f := (ctl K).lift (C.comp constantCoeff) (fun _ => RingHom.id K⟦X⟧)
    (fun b => (constantCoeff_C _).symm)
  have hf : f.comp (algebraMap K K⟦X⟧) = (ctl K).base := by
    apply RingHom.ext; intro x
    exact (ctl K).ext (congrArg C (constantCoeff_C x)) (fun _ => rfl)
  refine ⟨X.map f hf y, ?_, eventually_pure.mpr ?_⟩
  · change _ = X.map (algebraMap K K⟦X⟧) _ (X.map _ _ _)
    rw [X.map_map, X.map_map]; rfl
  · dsimp only
    rw [X.map_map]; exact X.map_id _


lemma center {a : X.Arc} {b : Unit → X.Arc} (h : (ctl K).Tracks X a b) :
    X.center (b ()) = X.center a := by
  obtain ⟨z, rfl, e⟩ := h
  rw [← eventually_pure.mp e]
  unfold Sch.center
  dsimp only
  rw [X.map_map, X.map_map]
  exact X.map_congr (cc K) _

lemma track_lift (f : X ⟶ Y) [Etale f.scheme.left] (x : X.pts K)
    (y : Y.Arc) (e : f.onPts _ x = Y.center y) :
    ∃ a : X.Arc, X.center a = x ∧ f.onPts _ a = y := by
  have h : (ctl K).Tracks Y (f.onPts _ (X.constArc x)) (fun _ => y) := by
    rw [f.app_constArc, e]; exact tracks ..
  obtain ⟨t, ht, he⟩ := (hasLift K).etale f h
  refine ⟨t (), (center ht).trans ?_, eventually_pure.mp he⟩
  unfold Sch.center
  change X.map constantCoeff _ (X.map (algebraMap K K⟦X⟧) _ x) = x
  rw [X.map_map]
  refine .trans ?_ (X.map_id x)
  exact X.map_congr (RingHom.ext constantCoeff_C) _

end BSD.P4.Slicing.Center

public section

namespace BSD.Common.Sch.NatHom


/-- Two arcs with the same center have the same image under any
base map iff their images through an étale morphism do. -/
lemma arc_map_eq_iff (f : X ⟶ Y) [Etale f.scheme.left] {c d : X.Arc}
    (h : X.center c = X.center d) {S : Type} [CommRing S]
    (i : K⟦X⟧ →+* S) {g : K →+* S} (e : i.comp (algebraMap K K⟦X⟧) = g) :
    Y.map i e (f.onPts _ c) = Y.map i e (f.onPts _ d) ↔
      X.map i e c = X.map i e d := by
  unfold onPts
  rw [← f.naturality, ← f.naturality]
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  obtain ⟨U, hu⟩ := P4.Slicing.Control.exists_eq_open f (Sch.prodFst X X) (Sch.prodSnd X X)
  let z : (X.prod X).Arc := (c,d)
  have hz : U.contains ((X.prod X).center z) :=
    (hu _ (congrArg (f.onPts K) h)).mpr h
  have : IsLocalHom (constantCoeff (R := K)) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  have hz' : U.contains z :=
    (U.contains_map_local_iff z constantCoeff _).mp hz
  exact (hu _ he).mp (U.contains_map hz' i e)


lemma arc_ext (f : X ⟶ Y) [Etale f.scheme.left] {c d : X.Arc}
    (h : X.center c = X.center d) (e : f.onPts _ c = f.onPts _ d) :
    c = d := by
  have := (f.arc_map_eq_iff h (.id _) (g := algebraMap K K⟦X⟧) rfl).mp (by rw [e])
  rwa [X.map_id, X.map_id] at this

lemma arcEq_iff (f : X ⟶ Y) [Etale f.scheme.left] {c d : X.Arc}
    (h : X.center c = X.center d) (n : ℕ) :
    Y.ArcEq (f.onPts _ c) (f.onPts _ d) n ↔ X.ArcEq c d n :=
  f.arc_map_eq_iff h _ rfl

lemma existsUnique_arc (f : X ⟶ Y) [Etale f.scheme.left] (x : X.pts K)
    (y : Y.Arc) (e : f.onPts _ x = Y.center y) :
    ∃! a : X.Arc, X.center a = x ∧ f.onPts _ a = y := by
  obtain ⟨a, ha, he⟩ := P4.Slicing.Center.track_lift f x y e
  exact ⟨a, ⟨ha, he⟩, fun _ h => f.arc_ext (h.1.trans ha.symm) (h.2.trans he.symm)⟩

end BSD.Common.Sch.NatHom

end
end OAI.NumberTheory.BirchSwinnertonDyer
