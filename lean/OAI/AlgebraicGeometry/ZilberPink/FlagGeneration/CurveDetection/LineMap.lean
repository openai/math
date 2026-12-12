module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineBoundary
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RegularEvaluation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap

/-!
# Preserving z and the slope b
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι κ : Type} [Finite ι] [Finite κ] {P : Plain E ι} {Q : Plain E κ}
  {s : P.Strip} {t : Q.Strip} {g : Hom Q.H P.H}

namespace MobiusBoundary

variable {D : MobiusBoundary P} {C : MobiusBoundary Q}
    {u : Hom C.full.total.H D.full.total.H}

def map (f : Pass C.out.total.H D.out.total.H)
    (p : D.full.Over C.full g u) (q : D.out.Over C.out g f.toHom) (e : D.b = C.b) :
    C.coast.Arrow D.coast where
  face := g
  full := u
  out := f
  t := by
    change u.ψ D.t = C.t
    refine hall_ext (S := C.full.total.H) fun x => ?_
    change u.pt x D.t = _
    rw [D.t_pt,C.t_pt,e,p.z_pt]
  base := by
    change D.origin.comp g = u.comp C.origin
    refine hom_ext fun x => ?_
    rw [comp_pt,comp_pt,C.origin_pt,p.pt_make,D.origin_pt]
  loc := by
    change D.letIn.comp f.toHom = u.comp C.letIn
    refine hom_ext fun x => ?_
    rw [comp_pt,comp_pt]
    exact D.full.ext_pt (by rw [D.base_pt,q.base_pt,p.base_pt,C.base_pt])
      (by rw [D.z_pt,q.z_pt,p.z_pt,C.z_pt])

variable (D) {R : Plain E ι}

open Polynomial

def shrink (a : R.Shrinks P) : MobiusBoundary R where
  full := D.full.shrink a
  out := D.out.shrink a
  poly := by
    change D.out.poly.map _ = X * D.full.poly.map _
    rw [D.poly,Polynomial.map_mul,map_X]
  zero p := (D.full.shrink_good ..).mpr (D.zero _)
  denom := by
    have h := D.denom.map (D.full.shrink_total a).incl.ψ
    rwa [map_add,map_one,(D.full.shrink_over a).z] at h
  b := D.b
  ne := D.ne

def shrinkArrow (a : R.Shrinks P) : (D.shrink a).coast.Arrow D.coast :=
  map (pass (D.out.shrink_total a).incl) (D.full.shrink_over a) (D.out.shrink_over a) rfl

lemma out_mon (h : D.full.poly.Monic) : D.out.poly.Monic := by
  rw [D.poly]; exact monic_X.mul h

lemma coeff_zero : D.full.poly.coeff 0 ≠ 0 := by
  let p := P.H.a
  have w : (D.full.poly.map p.toRingHom).eval 0 ≠ 0 := D.zero p
  rw [← coeff_zero_eq_eval_zero, coeff_map] at w
  exact fun e => w (by rw [e,map_zero])
