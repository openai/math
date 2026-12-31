module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Indicial fields for stationary matching

See `Ear` (stationary profiles in inner units). Here, the fields
forming the leading terms of such profiles: fixed integer degree with
logs. Work on the full punctured domain, through both ends. In
particular the arguments of the logarithm can have arbitrary price;
we take Tate coefficients defined on the whole closed unit ball of the valuation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

structure Tuned (w p : ℝ) (T : K) : Prop where
  nonneg : 0 ≤ p
  le : p ≤ w
  one_le : 1 ≤ T

theorem Tuned.nonneg' {w p : ℝ} {T : K} (h : Tuned w p T) : 0 ≤ w :=
  h.nonneg.trans h.le

def punctured : Set (KV 4) := {x | 0 < srad x}

section

variable {E : Type}

/-- Price of the normalized field. -/
def InTune [SMul K E] [Prices E] (k : ℤ) (q : ℝ) (f : KV 4 → E) : Prop :=
  ∀ x ∈ punctured, Price q (srad x ^ (-k) • f x)

variable {R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]

structure Note (p : ℝ) (k : ℤ) (f : KV 4 → E) : Prop where
  lifts : LiftsOn f punctured
  hol : ∀ x ∈ punctured, Hol f (discAF p x)
  sta : ∀ x ∈ punctured, AxK.StationaryAt f x
  bounded : ∃ q, InTune k q f
  tone : ∀ n : KS2, ∃ c : K → E, Neck.Tate c ∧
    ∀ r : K, 0 < r → f (ktx 0 (r • n.1)) = r^k • c (K.log r)

/-- Assemble a log-homogeneous field from its coefficients. -/
def Note.make (k : ℤ) (c : KS2 → K → E) (x : KV 4) : E :=
  srad x ^ k • c (KSph.toSph (ksp x)) (K.log (srad x))

namespace Tip

/-- Euclidean Laplacian (spatial). -/
def lap (f : KV 4 → E) : KV 4 → E :=
  ∑ i : Fin 3, Cal.D i.succ (Cal.D i.succ f)

end Tip
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
