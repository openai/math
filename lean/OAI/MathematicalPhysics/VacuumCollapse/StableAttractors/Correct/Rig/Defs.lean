module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs

/-!
# Correcting a high-frequency exterior trial

This interface is common to [V] N4 (where the trial can have
relatively large second derivatives) and Drift.1 (where the trial
is well-behaved near and everywhere beyond the rim, but the residual
to be corrected is more significant).

* `Rig`: fixed exterior problem and smooth reference.
* `Retarded`: a linear energy estimate, needed only at a **pivot**
  which will be the trial itself or the reference. Not needed in a
  neighborhood, nor at the produced solution.
* `Ready`: quantitative hypotheses on the trial.
* `Correction`: the properties we obtain. The solution is exact and
  periodic; it matches across the rim and the exterior remains stable.

No Epoch hypotheses here.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct

set_option autoImplicit false

open Cyl ER Wave MeasureTheory Set

/-- Three radii leave buffers for support and extensions. -/
structure Rig where
  q : ℕ
  r : ℝ
  R : ℝ
  buffer : ℝ
  L : ℝ
  par : Settings
  g : TenF

namespace Rig
variable (b : Rig)

abbrev law : Law := b.par.repeated 0 b.L

/-- Reference cycle. Decay here means HF transport decay for energy
levels; low-mode control is separate, see `Retarded`. -/
structure Sound : Prop where
  high : 500 ≤ b.q
  one : 1 < b.r
  room : b.r < b.R
  width : b.R < b.buffer
  small : b.buffer < 2
  cycle : E5.Cycle (b.q+300) .supp b.R 0 b.L b.par b.g
  decay : ∀ m, 1 ≤ m → m ≤ b.q + 1 → E5.Decay b.R 0 b.L b.par b.g m
  rim : E5.Rim .supp b.r b.g
  channels : ∃ d > 0, b.par.Channels ⊤ (interior (E5.box 1 0 b.L)) d
  reg : COn (b.q+300) b.g (Cyl.tube b.buffer)
  settings : b.par.RegBase (b.q+300) (Cyl.tube b.buffer)
  temporal : ∀ x ∈ Cyl.tube b.buffer, Temporal (unpack (b.g x))

def vol : Measure (X 3) := volume.restrict (ball b.R)

/-- Uniformly retarded energy bound. Classical, accepts zero pair at the
bottom (not necessarily past-zero extensions). -/
def Retarded (g : TenF) (D : ℝ) : Prop :=
  ∀ (T A : ℝ), 0 < T → 0 < A →
    ∀ u : TenF,
      COn 20 u {x | x 0 ∈ Icc 0 T} →
      (∀ x, x 0 ∈ Icc 0 T → b.R < rad x → u x = 0) →
      (∀ x, x 0 = 0 → u x = 0 ∧ pd 0 u x = 0) →
      (∀ t ∈ Icc 0 T, norm2 b.vol (slice (b.law.linF g u) t) ≤ A) →
      n2 (slice (jet u (pd 0 u)) T) ≤ D * A

/-- Move from f to g whose increment costs m through first jet,
with further derivatives through q+1 priced at c per order. -/
def Jump (c m : ℋ ℝ) (f g : ℋ TenF) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ Cyl.tube b.buffer) →
    ordinary.Sym (b.q+1) (jet (g-f) (pd 0 (g-f))) x (fun _ => c) m

/-- Frequency scale S, retarded loss D, energy target ε,
proximity δ. The pivot p can be either a itself or the
reference, making one or the other jump trivial. -/
structure Ready (S : Scale) (a : ℋ TenF) (D ε δ : ℋ ℝ) (p : ℋ TenF := a) : Prop where
  smooth : Ev (COn (b.q+300) a (Cyl.tube b.buffer))
  periodic : Ev (Cyl.Periodic a b.L)
  collar : Ev (∃ r < b.r, ∀ x ∈ Cyl.tube b.R, r ≤ rad x → b.law.F a x = 0)
  small : ¬ S.Lo 0 δ
  floor : Ev (S.val ^ (-0.15 : ℝ) ≤ δ)
  slow : b.Jump (S.val ^ (0.2 : ℝ)) δ b.g p
  fast : b.Jump S.val (S.val ^ (-1.8 : ℝ)) p a
  loss : Ev (1 ≤ D ∧ D ≤ S.val ^ (0.01 : ℝ))
  retarded : Ev (b.Retarded p D)
  tiny : Ev (0 < ε ∧ ε ≤ (S.val ^ 2)⁻¹)
  resid (w : List (Fin 4)) : w.length ≤ b.q → ∀ t : ℋ ℝ,
    Cv (D * norm2 b.vol (slice (pds w (b.law.F a)) t) / (ε * S.val ^ w.length)) 0

structure Fixed (a w : TenF) : Prop where
  smooth : COn ((b.q - 20 : ℕ) : ℕ∞) w univ
  support : ∀ x, b.r ≤ rad x → w x = 0
  periodic : Cyl.Periodic w b.L
  solves : ∀ x ∈ Cyl.tube b.R, b.law.F (a+w) x = 0
  stable : Dies (b.law.linF (a+w)) 30 .supp (ball b.R) 0 b.L

/-- Exact correction and bounds at scale `S`. -/
structure Correction (S : Scale) (a w : ℋ TenF) (ε : ℋ ℝ) : Prop where
  fixed : Ev (b.Fixed a w)
  point (x : ℋ (X 4)) :
    ordinary.Sym ((b.q - 20 : ℕ) : ℕ∞) w x (fun _ => S.val) (ε * S.val ^ (0.6 : ℝ))
  energy (i : List (Fin 4)) : i.length ≤ b.q - 21 →
    ∀ t : ℋ ℝ, ordinary.Dom (n2 (slice (pds i (jet w (pd 0 w))) t)) (ε * S.val ^ i.length)

end Rig

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct
