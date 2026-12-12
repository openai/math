module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MatchedFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BasisChange
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Pulling back matched factors and changing gauge
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec Tangent Coefficients Filter _root_.Topology

variable [Current] {S D U : Hall} {e : Edge D.A U.A} {j : Hom S D}
  {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

variable {C : Coast D U}

lemma Coast.Arrow.twins {D' U' : Hall} {C' : Coast D' U'} (f : C.Arrow C')
    {L R : Coeff U' n} (j : Hom S D) (T : MatchedFactors C'.edge L R (f.face.comp j)) :
    Nonempty (MatchedFactors C.edge (L.pull f.out) (R.pull f.out) j) := by
  refine ⟨{
    match_ := fun s a => T.match_ s (f.send a)
    ar := ?_
    cmp := fun s a => T.cmp s (f.send a)
    turn := ?_ }⟩
  · intro s t a b r
    have h := T.ar s t (f.send a) (f.send b) r
    erw [← f.up_comp j a b] at h
    exact h
  · intro s a
    have h := T.turn s (f.send a)
    erw [← f.inertia a] at h
    exact h

lemma gauge_pulse (C : Coast D U) (j : Hom S D) (L : Coeff U n) (B : GL n C.F.A)
    (h : ShiftGE L.grade L.grade 0 B.val) :
    Nonempty (MetricVelocity C.edge j (L.basisChange (GeneralLinearGroup.map C.loc.ψ B)) L) := by
  refine ⟨{
    dR := B.val.map (C.base.comp j).ψ
    filt := h.map' _ (map_zero (C.base.comp j).ψ)
    β := fun _ _ => 1
    onto := fun _ _ => msurj_one
    ar := fun _ _ _ _ _ => by simp; rfl
    turn := fun _ _ => by simp; rfl
    cmp := ?_ }⟩
  intro s a
  have c : Continuous (fun p : C.F.Pt => B.val.map p) :=
    continuous_matrix (fun _ _ => Sol.continuous_apply _)
  refine ((c.tendsto _).comp (C.wave_limit a)).congr fun i => ?_
  simp only [Function.comp_apply]
  let t := a.lift i
  change _ = ((L.P t)⁻¹).val * _ *
    ((L.P t).val * B.val.map (C.wet t))
  rw [Matrix.map_one,mul_one,← mul_assoc,Units.inv_mul,one_mul] <;> simp
