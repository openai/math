module
public import OAI.NumberTheory.BSD.AG.End.Turn
public import OAI.NumberTheory.BSD.AG.Curve.Over

/-!
# Verification of the Gaussian rotation

The coordinate transformation preserves plots by rescaling-equivariance.
Additivity follows from rigidity as it preserves zero.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve
set_option autoImplicit false

variable {R : LR} {u : R}
local notation "M" => auxCurve

private theorem root_unit (hu : u^2 = -1) : IsUnit u :=
  (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hu.symm ▸ isUnit_one.neg)

private def spin (u : R) (p : Curve M R) : Curve M R :=
  mk M (Z M p) (-X M p) (u * Y M p)

variable [CoordAPI]

private theorem spin_rep (hu : u^2 = -1) (p : Curve M R) :
    HasRep (spin u p) (Z M p) (-X M p) (u * Y M p) := by
  have h := (coord p).raw
  refine hasRep_mk ⟨?_, h.cover.imp_right (·.neg), h.bad⟩
  rw [mul_pow, hu, h.equation, auxCurve_b, Int.cast_zero]
  ring

private theorem spin_rep_of (hu : u^2 = -1) {p : Curve M R} {z x y : R}
    (h : HasRep p z x y) :
    HasRep (spin u p) z (-x) (u*y) := by
  apply (spin_rep hu p).rescale
  obtain ⟨v,hv,rfl,rfl,rfl⟩ := h
  exact Rescale.symm ⟨v,hv,rfl,by ring,by ring⟩

private theorem spin_zero (hu : u^2 = -1) : spin u 0 = 0 :=
  (spin_rep hu 0).zero_iff.mpr (by simp)

private theorem isTurn_spin (hu : u^2 = -1) (p : Curve M R) : IsTurn u p (spin u p) where
  unit hz := (spin_rep hu p).coords
    ((spin_rep hu p).raw.coord_of_unit ((coord p).unit hz))
  nonunit hz := by
    have h4 : u^3 * u = 1 := by rw [← pow_succ, show 3 + 1 = 2 * 2 by rfl, pow_mul, hu]; simp
    have h : HasRep (spin u p) (u * Z M p) (X M p) (Y M p) :=
      (spin_rep hu p).rescale (Rescale.symm ⟨u, root_unit hu, rfl,
        by rw [hu, neg_one_mul, neg_neg], by rw [← mul_assoc, h4, one_mul]⟩)
    exact h.coords (h.raw.coord_of_nonunit (fun h' => hz (isUnit_of_mul_isUnit_right h'))
      ((coord p).nonunit hz).2)

private theorem plot_spin {A : Type} [CommRing A] {p : Family (Curve M) A} (u : A)
    (hu : ∀ (R : LR) (i : A →+* R), (i u)^2 = -1) (hp : (Curve M).plot p) :
    (Curve M).plot (fun R i => spin (i u) (p R i)) := by
  rw [plot_iff] at hp ⊢
  intro R i
  obtain ⟨s,hs,h⟩ := hp R i
  refine ⟨s,hs,fun f hf => ?_⟩
  obtain ⟨z,x,y,h⟩ := h f hf
  refine ⟨z,-x,f u * y, fun S j => ?_⟩
  rw [map_neg, map_mul]
  exact spin_rep_of (hu S (j.comp f)) (h S j)

private theorem IsTurn.eq_spin (hu : u^2 = -1) {p q : Curve M R} (h : IsTurn u p q) :
    q = spin u p := by
  have h' := isTurn_spin hu p
  by_cases hz : IsUnit (Z M p)
  · apply Curve.ext <;> simp only [(h.unit hz), (h'.unit hz)]
  · apply Curve.ext <;> simp only [(h.nonunit hz), (h'.nonunit hz)]

variable [RigidAPI]

private theorem spin_add (hu : u^2 = -1) (p q : Curve M R) :
    spin u (p + q) = spin u p + spin u q := by
  let f : Hom (Curve.over M (Spec R)) (Curve M) := {
    app x := spin (x.1 u) x.2
    plot := by
      intro A _ x hx
      obtain ⟨k,hk⟩ := hx.1
      simp only [hk, RingHom.comp_apply]
      exact plot_spin (k u) (fun S j => by rw [← map_pow, ← map_pow, hu]; simp) hx.2 }
  exact hom_add f (RingHom.id R) (spin_zero hu) p q

open scoped Classical in
private def spinHom (u : R) : Curve M R →+ Curve M R :=
  if hu : u^2 = -1 then ⟨⟨spin u, spin_zero hu⟩, spin_add hu⟩ else 0

private theorem spinHom_apply (hu : u^2 = -1) (p : Curve M R) :
    spinHom u p = spin u p := by rw [spinHom, dite_eq_left hu]; rfl

private theorem exists_turning : ∃ t : Turning, t.Valid := by
  refine ⟨⟨fun _ => spinHom, ?_⟩, ?_⟩
  · intro A _ p u hu hp
    simp only [spinHom_apply (hu _ _)]
    exact plot_spin u hu hp
  · intro R u hu p
    change IsTurn u p (spinHom u p)
    rw [spinHom_apply hu]
    exact isTurn_spin hu p

private theorem turn_eq_spin (hu : u^2 = -1) (p : Curve M R) :
    turn R u p = spin u p :=
  (isTurn_of_exists exists_turning hu p).eq_spin hu

public theorem turnAPI [NegAPI] : TurnAPI where
  isTurn hu p := isTurn_of_exists exists_turning hu p
  turn_turn hu p := by
    rw [turn_eq_spin hu, turn_eq_spin hu]
    have h := spin_rep_of hu (spin_rep hu p)
    rw [neg_neg, ← mul_assoc, ← pow_two, hu, neg_one_mul] at h
    exact h.eq (hasRep p).neg
  turn_neg_root {R u} hu p := by
    have hu' : (-u)^2 = -1 := by rw [neg_sq, hu]
    rw [turn_eq_spin hu', turn_eq_spin hu]
    have h := spin_rep hu' p
    rw [neg_mul] at h
    exact h.eq (spin_rep hu p).neg

end OAI.NumberTheory.BSD.AG.Curve
