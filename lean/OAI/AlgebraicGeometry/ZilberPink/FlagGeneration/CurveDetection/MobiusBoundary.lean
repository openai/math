module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberMaps
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Paths
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothCoordinate

/-!
# Edge at a Möbius coordinate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P Q : Plain E ι}

theorem loc_of_cut (a : Q.Shrinks P) (d : P.A)
    (h : ∀ s : P.H.Pt, P.coord s ∈ Q.good ↔ s d ≠ 0) :
    letI := a.incl.ψ.toAlgebra
    IsLocalization.Away d Q.A := by
  refine Plain.chart_loc _ a.incl.comm (fun i => ⟨_,a.incl_X i⟩) _ ?_ ?_
  · exact (Plain.unit_hall _ _).mpr fun t => (h (a.incl.pt t)).mp
      ((a.incl_coord t).symm ▸ Q.good_coord t)
  · intro s hs
    obtain ⟨t,e⟩ := (show ∃ t, Q.coord t = P.coord s from ⟨_, Q.coord_point _ ((h s).mpr hs)⟩)
    have : a.incl.pt t = s := P.injective_coord ((a.incl_coord t).trans e)
    exact ⟨t,fun x => congrArg (fun u => u x) this⟩

open Polynomial Tangent

structure MobiusBoundary (P : Plain E ι) where
  full : P.Strip
  out : P.Strip
  poly : out.poly = X * full.poly
  zero (p) : full.Good p 0
  denom : IsUnit (1 + full.z)
  b : ℚ
  ne : b ≠ 0

namespace MobiusBoundary
variable (D : MobiusBoundary P)

lemma good (p z) : D.out.Good p z ↔ z ≠ 0 ∧ D.full.Good p z := by
  simp only [Plain.Strip.Good, Plain.Strip.eval, D.poly, Polynomial.map_mul, map_X, eval_mul, eval_X,
    mul_ne_zero_iff]

lemma unit_z : IsUnit D.out.z :=
  (Plain.unit_hall _ _).mpr fun s => ((D.good ..).mp (D.out.good_coord s)).1

def origin : Hom P.H D.full.total.H :=
  D.full.liftHom (.id _) 0 ((D.full.defined_iff ..).mpr fun s => by rw [map_zero]; exact D.zero _)

lemma origin_z : D.origin.ψ D.full.z = 0 := D.full.liftHom_z ..

lemma origin_base : D.full.base.comp D.origin = .id _ := D.full.base_liftHom ..

lemma origin_pt (p) : D.origin.pt p = D.full.make p 0 (D.zero _) := by
  apply D.full.ext_pt
  · rw [D.full.make_base]
    exact congrArg (fun u => u.pt p) D.origin_base
  · rw [D.full.make_z]
    change p (D.origin.ψ _) = _
    rw [D.origin_z,map_zero]

lemma shrinks : D.out.total.Shrinks D.full.total := by
  rw [Plain.Shrinks, Plain.Strip.total_good,Plain.Strip.total_good]
  rintro x ⟨p,e,h⟩
  exact ⟨p,e,((D.good ..).mp h).2⟩

def an : D.full.total.A := algebraMap ℚ _ D.b * D.denom.unit⁻¹.val

lemma an_unit : IsUnit D.an :=
  ((isUnit_iff_ne_zero.mpr D.ne).map _).mul (Units.isUnit _)

def t : D.full.total.A := D.an * D.full.z

lemma formula : D.t * (1 + D.full.z) = algebraMap ℚ _ D.b * D.full.z := by
  unfold t an; rw [mul_right_comm,mul_assoc _ _ (1+D.full.z),D.denom.val_inv_mul,mul_one]

lemma loc :
    letI := D.shrinks.incl.ψ.toAlgebra
    IsLocalization.Away D.t D.out.total.A := by
  refine loc_of_cut _ _ fun s => ?_
  rw [t,map_mul,mul_ne_zero_iff,and_iff_right (show s D.an ≠ 0 from (D.an_unit.map s.toRingHom).ne_zero),
    D.out.total_good]
  constructor
  · rintro ⟨p,-,h⟩
    exact ((D.good ..).mp h).1
  · exact fun hz => ⟨_,D.full.base_coord s,(D.good ..).mpr ⟨hz,D.full.good_coord s⟩⟩

lemma smooth : (eval₂RingHom (algebraMap ℚ D.full.total.A) D.t).Smooth := by
  refine smooth_coord _ _ none ?_
  let δ := D.full.total.partialD none
  have dz : δ D.full.z = 1 := by classical exact (D.full.total.partialD_X _ _).trans (ite_eq_left rfl)
  have h := congrArg δ D.formula
  rw [δ.leibniz,δ.leibniz,map_add,δ.map_one_eq_zero,dz,zero_add,
    δ.map_algebraMap,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  have e : δ D.t * (1 + D.full.z)^2 = algebraMap ℚ _ D.b := by
    linear_combination (1 + D.full.z) * h - D.formula
  have u : IsUnit (δ D.t * (1 + D.full.z)^2) :=
    e.symm ▸ (isUnit_iff_ne_zero.mpr D.ne).map _
  exact isUnit_of_mul_isUnit_left u

abbrev edge : Edge P.H.A D.out.total.H.A where
  A := D.full.total.A
  t := D.t
  base := D.origin.ψ
  loc := D.shrinks.incl.ψ
  smooth := D.smooth
  zero := by rw [t,map_mul,D.origin_z,mul_zero]
  away := D.loc
  conn := inferInstance
