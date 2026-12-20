module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Moment
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Interpolation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Dlog
/-!
# An interval in weakly complete rings
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DaggerRing

variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ}

/-- Dagger interval with the structure used here: derivation, integration,
endpoint evaluation. -/
structure Arc (p : ℕ) (R S : Type) [CommRing R] [CommRing S] where
  good : GoodTest p S
  i : R →+* S
  left : S →+* R
  right : S →+* R
  t : S
  δ : Derivation ℤ S S
  L : S →+ R
  left_i : left.comp i = .id R
  right_i : right.comp i = .id R
  left_t : left t = 0
  right_t : right t = p
  fixed (x : R) : δ (i x) = 0
  ftc (x : S) : p * L (δ x) = right x - left x

open DualNumber

lemma exists_dagger_derivative (p : ℕ) (δ : Derivation ℤ R R) :
    ∃ D : Derivation ℤ (DaggerRing p R) (DaggerRing p R),
      ∀ x, D (unit p R x) = unit p R (δ x) := by
  let u := unit p R
  let f := (wc p R).dualNumber.lift ((mapCoeff u).comp δ.edge)
  have e : (red _).comp f = .id _ :=
    (wc p R).hom_ext (fun x => by
      unfold f; rw [RingHom.comp_apply, WC.lift_unit]; rfl)
  obtain ⟨D,hD⟩ := Derivation.exists_edge f (DFunLike.congr_fun e)
  refine ⟨D,fun x => ?_⟩
  rw [← D.snd_edge, hD, WC.lift_unit]
  rfl

namespace Arc

open Polynomial

private lemma poly_delta (p : ℕ) (R : Type) [CommRing R] :
    ∃ D : Derivation ℤ (DaggerRing p R[X]) (DaggerRing p R[X]),
      ∀ x, D (unit p _ x) = unit p _ (derivative x) :=
  exists_dagger_derivative p
    (⟨(derivative (R := R)).toAddMonoidHom.toIntLinearMap, derivative_one,
      fun x y => by
        change derivative (x*y) = x * derivative y + y * derivative x
        rw [derivative_mul]; ring⟩ : Derivation ℤ R[X] R[X])

lemma exists_arc (hp : p.Prime) (h : GoodTest p R) :
    ∃ (S : Type) (_ : CommRing S), Nonempty (Arc p R S) := by
  obtain ⟨L,hL⟩ := primitive_moment h.wc hp
  obtain ⟨D,hD⟩ := poly_delta p R
  let f := h.wc.lift (evalRingHom (0 : R))
  let g := h.wc.lift (evalRingHom (p : R))
  have := h.wc.hausdorff
  have ftc : p • L.comp D.toLinearMap.toAddMonoidHom =
      g.toAddMonoidHom - f.toAddMonoidHom := by
    apply Weak.add_ext
    intro x
    change p • L (D (unit p _ x)) = g (unit p _ x) - f (unit p _ x)
    rw [nsmul_eq_mul,hD,hL]
    simp [g,f]
  refine ⟨DaggerRing p R[X], inferInstance, ⟨?_⟩⟩
  exact {
    good := ⟨wc ..,Weak.isRegular p _ (regular_flat h.regular R[X])⟩
    i := (unit p _).comp C
    left := f
    right := g
    t := unit p _ X
    δ := D
    L := L
    left_i := RingHom.ext fun _ => by simp [f]
    right_i := RingHom.ext fun _ => by simp [g]
    left_t := by simp [f]
    right_t := by simp [g]
    fixed x := by rw [RingHom.comp_apply,hD,derivative_C,map_zero]
    ftc x := by rw [← nsmul_eq_mul]; exact DFunLike.congr_fun ftc x }

end Arc
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
