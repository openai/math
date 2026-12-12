module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryPair
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FullMonodromy

/-!
# Degenerations mapping onto a given period system

Interface for generation.
Conventions follow `Panel` and its maps. See `Anchor` at end.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix Filter
open Tangent Transport Coefficients

open scoped unitInterval _root_.Topology Matrix.Norms.Elementwise

variable {S D U : Hall}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- A tangential ray, lifted on its open part to a marking. -/
structure MarkedRay (U : Hall) {R : Type} [CommRing R] (e : Edge R U.A) (x : R →+* ℂ) where
  ray : Ray e.A
  lift : I → U.Mark
  cont : ContinuousOn lift (Set.Ioi 0)
  loc (i : I) (hi : 0 < i) : ray.point i = (U.eval (lift i)).comp e.loc
  runs : e.Runs ray x (U.eval (lift 1))

/-- Period growth at a boundary. -/
def Gentle (D U : Hall) (e : Edge D.A U.A) (L : Coeff U n) : Prop :=
  ∀ (x : D.Pt) (a : MarkedRay U e x.toRingHom), ∃ k : ℕ,
    (fun i => (L.P (a.lift i)).val) =O[𝓝[>] 0] (fun i => (1 + ‖a.ray.z i‖) ^ k) ∧
    (fun i => (L.P (a.lift i))⁻¹.val) =O[𝓝[>] 0] (fun i => (1 + ‖a.ray.z i‖)^k)

variable [Current]

def MarkedRay.up {R : Type} [CommRing R] {e : Edge R U.A} {x y : R →+* ℂ}
    (a : MarkedRay U e x) (b : MarkedRay U e y) (r : Route x y) :
    U.Route (U.loc (a.lift 1)) (U.loc (b.lift 1)) :=
  e.up a.runs b.runs r

def MarkedRay.inertia {R : Type} [CommRing R] {e : Edge R U.A} {x : R →+* ℂ}
    (a : MarkedRay U e x) :
    U.Route (U.loc (a.lift 1)) (U.loc (a.lift 1)) :=
  e.inertia a.runs

/-- A limit map along given boundary. -/
structure Link (e : Edge D.A U.A) (L : Coeff U n) (j : Hom S D) (V : Panel 2 S m) where
  dR : Matrix m n S.A
  filt (s : S.Mark) (p : ℤ) :
    (OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration L.grade p).map
      ((V.P s).val * dR.map (S.eval s)).mulVecLin ≤ (V.fiber s).F p
  β (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) : Matrix m n ℚ
  onto (s a) : Function.Surjective (β s a).mulVec
  ar (s t a b r) :
    (V.tr s t r).val * (β s a).map (algebraMap ℚ ℚ_[2]) =
      (β t b).map (algebraMap ℚ ℚ_[2]) *
        (L.tr (a.lift 1) (b.lift 1) (a.up b (j.send rfl rfl r))).val
  cmp (s a) :
    Tendsto (fun i => (β s a).map (algebraMap ℚ ℂ) * (L.P (a.lift i)).val) (𝓝[>] 0)
      (𝓝 ((V.P s).val * dR.map (S.eval s)))
  turn (s : S.Mark) (a : MarkedRay U e (j.pt (S.loc s)).toRingHom) (T : Matrix n n ℚ) :
    (L.tr (a.lift 1) (a.lift 1) a.inertia).val = T.map (algebraMap ℚ ℚ_[2]) →
    β s a * T = β s a ∧
      ∀ k : ℕ, (LinearMap.ker ((T.map (algebraMap ℚ ℂ) - 1)^k).mulVecLin).map
        ((β s a).map (algebraMap ℚ ℂ)).mulVecLin ≤ (V.fiber s).W ((k : ℤ) - 1)

/-- A witness. -/
structure DegenerationData (V : Panel 2 S m)
    {ι : Type} [Finite ι] (Y : BoundaryPair S.E ι) (L : Coeff Y.U n) : Prop where
  inhabited : Nonempty n
  good : L.Good
  wt : L.w = 0
  rich : Rich L.toArithmeticSystem
  gentle : Gentle Y.D Y.U Y.edge L
  link (f : MvPolynomial ι S.E) (hf : f ≠ 0) :
    ∃ d : S.A, d ≠ 0 ∧
    ∀ (S' : Hall) (g : Pass S' S), IsUnit (g.ψ d) →
    ∃ j : Hom S' Y.D, IsUnit (j.ψ (Y.face.alg f)) ∧
      Nonempty (Link Y.edge L j (V.pull g))

/-- A degeneration witness. The complex boundary links may be required in
arbitrary dense opens, after shrinking the base. -/
structure Anchor (V : Panel 2 S m) : Prop where
  I_mem : Complex.I ∈ S.E
  floor : ∃ h : ℤ, ∀ s, (V.fiber s).F h = ⊤
  exists_data :
    ∃ (ι : Type) (_ : Finite ι) (Y : BoundaryPair S.E ι)
      (n : Type) (_ : DecidableEq n) (_ : Fintype n) (L : Coeff Y.U n), DegenerationData V Y L

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection
