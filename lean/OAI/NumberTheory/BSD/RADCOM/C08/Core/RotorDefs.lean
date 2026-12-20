module

public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory

/-- Evaluation system on a sequence of places, with crossing rotations.
The places are indexed by a cofinite set of primes. -/
structure Rotor (W : Coh) (G : QGroup) where
  base : EvalBase.{1}
  rotation : Rotation base G
  v : base.good → W.Place
  eval : ∀ p, base.Ω p → W.C.LocLen

namespace Rotor

variable {W : Coh} {G : QGroup} (R : Rotor W G)

/-- Haar law, and laws of the places and evaluations. -/
class Law : Prop where
  haar : R.rotation.Haar
  extended (p) : (R.v p).Extended
  weight (p) : (R.v p).weight = 1
  coprime : Pairwise (fun p q => (R.v p).Coprime (R.v q))
  local_eval (p ω) {A} : (R.v p).Local A → (R.eval p ω).Local A.full
  measurable (p) {A U} : (R.v p).Local A → U ≤ A.full →
    Measurable (fun ω => R.eval p ω U)
  integral (p) {A U} : (R.v p).Local A → U ≤ A.full →
    ∫ ω, R.eval p ω U ∂(R.base.μ p) = W.charge U
  eval_mul (p ω) {A B U} : W.Bundle A → (R.v p).Local B → U ≤ B.full →
    R.eval p ω (A.full * U) = W.r A * R.eval p ω U
  eval_spec (p ω) {A X h} : W.Visible A X → 0 ≤ h →
    R.eval p ω ((R.v p).spec h A X) = h * len X
  eval_spec_mul (p ω) {A X h B U} : W.Visible A X → 0 ≤ h → W.Bundle B →
    U ≤ ((R.v p).red h B).full →
    R.eval p ω ((R.v p).spec h A X * U) = len X * R.eval p ω U

/-- Actual duration for prime and scaled duration. -/
@[expose] def duration (p : R.base.good) (b : ℝ) : ℝ := b * pWeight p

/-- Specialization at prime, using scaled duration. -/
@[expose] def spec (p : R.base.good) (b : ℝ) := (R.v p).spec (R.duration p b)

/-- Projection from the longer duration to the shorter. -/
@[expose] def down (p : R.base.good) (long short : ℝ) :=
  (R.v p).down (R.duration p long) (R.duration p short)

/-- Scaled gap of specializations at a germ. -/
def leak (g : R.rotation.Germ) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  limUnder g.u.toFilter fun i =>
    (R.eval i.2.1 i.2.2).gap (R.spec i.2.1 b A (x i.1)) (R.spec i.2.1 b A (y i.1))
    / pWeight i.2.1

lemma leak_def (g : R.rotation.Germ) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) :
    R.leak g b A x y = limUnder g.u.toFilter fun i =>
      (R.eval i.2.1 i.2.2).gap (R.spec i.2.1 b A (x i.1)) (R.spec i.2.1 b A (y i.1))
      / pWeight i.2.1 := by
  unfold leak
  exact Eq.refl _

/-- Scaled distance of specializations at a germ. -/
@[expose] def miss (g : R.rotation.Germ) (b : ℝ) (A : W.C.Ob) (x y : ℝ → W.G.Cut) : ℝ :=
  R.leak g b A x y + R.leak g b A y x

structure Family (A : W.C.Ob) (x : Z G → W.G.Cut) : Prop where
  neutral : W.Neutral A
  visible (z) : W.Visible A (x z)
  continuous : Continuous x
  cheap (u : Z G) : W.Cheap A atTop (fun n => x (u * Z.tau (-n)))
  matching : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (g : R.rotation.Germ) (z : Z G) (b : ℝ), 0 < b → b ≤ δ * z.R →
      R.miss g b A (fun _ => x z) (fun n => x (z * g.z⁻¹ * Z.tau (-n))) ≤ ε * b

/-- Canonical core action. -/
@[expose] def action : CoreAction W G := ⟨R.Family⟩

lemma orbit_iff {A x} : R.action.Orbit A x ↔ R.Family A x := .rfl

end Rotor
end OAI.NumberTheory.BSD.RADCOM
