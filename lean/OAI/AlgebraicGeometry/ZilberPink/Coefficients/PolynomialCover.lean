module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CoverPolynomial
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.EtaleBasis
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# The finite étale cover for clean coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

abbrev base := line D.E D.c
abbrev H := D.base.H
def x : D.H.A := D.base.X ()

section

open MvPolynomial

def cut : MvPolynomial Unit D.E :=
  D.f (X ()) * (D.f (X ()) - C (D.c : D.E))

lemma cut_eval {R : Type} [CommRing R] (k : D.E →+* R) (z : Unit → R) :
    D.cut.eval₂ k z = D.f (z ()) * (D.f (z ()) - k (D.c : D.E)) := by
  change eval₂Hom k z D.cut = _
  rw [cut, map_mul, map_sub, map_f, eval₂Hom_X', eval₂Hom_C]

lemma cut_two : D.cut.eval₂ (algebraMap D.E ℂ) (fun _ => 2) ≠ 0 := by
  rw [cut_eval, f_two, map_ratCast]
  exact mul_ne_zero (by exact_mod_cast D.b_pos.ne') (sub_ne_zero.mpr (by exact_mod_cast D.ne))

def source : Plain D.E Unit where
  poly := D.cut
  ne := fun h => D.cut_two (by rw [h, eval₂_zero])

end

abbrev J := D.source.H
def t : D.J.A := D.source.X ()

lemma ft_good (y : D.J.Pt) : D.f (y D.t) ≠ 0 ∧ D.f (y D.t) ≠ D.c := by
  have h := D.source.good_coord y
  change D.cut.eval₂ (algebraMap D.E ℂ) _ ≠ 0 at h
  rw [cut_eval, map_ratCast, mul_ne_zero_iff, sub_ne_zero] at h
  exact h

def down : Hom D.J D.H := D.base.liftHom D.J le_rfl (fun _ => D.f D.t) (by
  rw [Plain.defined_iff]
  intro y
  rw [good_iff]
  change y.toRingHom (D.f D.t) ≠ _ ∧ y.toRingHom (D.f D.t) ≠ _
  rw [map_f]
  exact D.ft_good y)

scoped instance : Algebra D.H.A D.J.A := D.down.ψ.toAlgebra

lemma x_map : algebraMap D.H.A D.J.A D.x = D.f D.t :=
  D.base.liftHom_X D.J _ _ _ _

lemma map_base (k : D.E) :
    algebraMap D.H.A D.J.A (algebraMap D.E D.H.A k) = algebraMap D.E D.J.A k :=
  D.down.comm k

open MvPolynomial in
lemma x_unit : IsUnit (D.x * (D.x - algebraMap D.E D.H.A (D.c : D.E))) := by
  have h := D.base.unit
  rw [Plain.alg_apply, show D.base.poly = X () * (X () - C (D.c : D.E)) from rfl,
    map_mul, map_sub, aeval_X, aeval_C] at h
  exact h

section Adjoin

variable {R : Type} [CommRing R] [Algebra D.H.A R]

lemma ext {g h : D.J.A →ₐ[D.H.A] R} (e : g D.t = h D.t) : g = h := by
  have u : g.toRingHom = h.toRingHom := D.source.ext_ring (fun k => by
    rw [← D.map_base]
    exact (g.commutes _).trans (h.commutes _).symm) (fun _ => e)
  have := DFunLike.congr_fun u
  exact DFunLike.ext _ _ this

lemma lift (r : R) (hr : D.f r = algebraMap D.H.A R D.x) :
    ∃ g : D.J.A →ₐ[D.H.A] R, g D.t = r := by
  let k := (algebraMap D.H.A R).comp (algebraMap D.E D.H.A)
  have h : IsUnit (D.source.poly.eval₂ k (fun _ => r)) := by
    change IsUnit (D.cut.eval₂ _ _)
    rw [cut_eval, hr]
    simpa only [map_mul, map_sub] using! D.x_unit.map (algebraMap D.H.A R)
  let g := D.source.lift k _ h
  have t : g D.t = r := D.source.lift_X k _ h ()
  have c : g.comp (algebraMap D.H.A D.J.A) = algebraMap D.H.A R := by
    refine D.base.ext_ring (fun q => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, D.map_base]
      exact D.source.lift_base k _ h q
    · change g (algebraMap D.H.A D.J.A D.x) = _
      rw [D.x_map, map_f, t, hr]
      rfl
  exact ⟨{g with commutes' := DFunLike.congr_fun c},t⟩

open Polynomial

lemma root_iff (r : R) : eval₂ (algebraMap D.H.A R) r (D.p D.x) = 0 ↔
    D.f r = algebraMap D.H.A R D.x := by
  change eval₂RingHom _ _ _ = _ ↔ _
  rw [p, map_sub, map_f]
  simp [sub_eq_zero]

end Adjoin

lemma equiv_exists : Nonempty (AdjoinRoot (D.p D.x) ≃ₐ[D.H.A] D.J.A) := by
  obtain ⟨g,h⟩ := D.lift (AdjoinRoot.root (D.p D.x)) ((D.root_iff _).mp (AdjoinRoot.eval₂_root _))
  let u := AdjoinRoot.liftAlgHom (D.p D.x) (Algebra.ofId D.H.A D.J.A) D.t
    ((D.root_iff _).mpr D.x_map.symm)
  have tu : u (AdjoinRoot.root (D.p D.x)) = D.t := AdjoinRoot.liftAlgHom_root ..
  exact ⟨AlgEquiv.ofAlgHom u g (D.ext (by simp [h,tu])) (AdjoinRoot.algHom_ext (by simp [h,tu]))⟩

open Polynomial

lemma sep : (D.p D.x).Separable := by
  have : Algebra.FiniteType D.E D.H.A := inferInstance
  have : Algebra.FiniteType D.E (Polynomial D.H.A) := .trans (S := D.H.A) inferInstance inferInstance
  apply Sol.coprime_of_forall (algebraMap D.E ℂ)
  intro y
  let k := y.toRingHom.comp C
  have q : k (algebraMap D.E D.H.A (D.c : D.E)) = D.c := by
    calc
      _ = algebraMap D.E ℂ (D.c : D.E) := y.commutes _
      _ = _ := map_ratCast _ _
  change y.toRingHom _ = 0 → y.toRingHom _ ≠ 0
  rw [derivative_p, map_f', p, map_sub, map_f, sub_eq_zero]
  intro h
  change _ = k D.x at h
  have s := (D.x_unit.map k).ne_zero
  rw [map_mul, map_sub, q, ← h, mul_ne_zero_iff, sub_ne_zero] at s
  exact D.f'_ne _ s.1 s.2

scoped instance : Algebra.Etale D.H.A D.J.A := by
  have := EtRoot.etale_adjoinRoot _ (D.monic _) D.sep
  exact .of_equiv D.equiv_exists.some

abbrev I := Fin D.N

def basis : Module.Basis D.I D.H.A D.J.A :=
  ((AdjoinRoot.powerBasis' (D.monic D.x)).basis.map D.equiv_exists.some.toLinearEquiv).reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim _).trans (D.degree _)))

scoped instance : Module.Finite D.H.A D.J.A := Module.Finite.of_basis D.basis
scoped instance : Module.Free D.H.A D.J.A := Module.Free.of_basis D.basis

def g : EtaleBasis D.H D.J D.I where
  le := le_rfl
  ge := le_rfl
  comm := D.map_base
  b := D.basis

def T (m : D.J.Mark) : ℂ := D.J.eval m D.t

lemma cont_T : Continuous D.T :=
  (Sol.continuous_apply _).comp D.J.loc.continuous

lemma f_sheetLift (i s) : D.f (D.T (D.g.sheetLift i s)) = coord s := by
  rw [T, ← map_f, ← D.x_map]
  exact DFunLike.congr_fun (D.g.sheetLift_over i s) D.x

lemma distinct (s) : Function.Injective (fun i => D.T (D.g.sheetLift i s)) :=
  fun _ _ e => D.g.sheetLift_inj s (D.source.injective_coord (funext fun _ => e))

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
