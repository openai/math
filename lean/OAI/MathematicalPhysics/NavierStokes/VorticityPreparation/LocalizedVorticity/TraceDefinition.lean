module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector

namespace VorticityPreparation.LocalizedVorticity

/-- Accounting for concatenation. -/
structure Budget where
  /-- Sup bound on track and initial field. -/
  amp : ℝ
  /-- Sum of C¹ jump costs (a coarse regularity bound). -/
  rough : ℝ
  /-- Passive gain bound (≥ 1). -/
  gain : ℝ
  /-- Sum of sup jump costs (small). -/
  err : ℝ

def Budget.seq (p q : Budget) : Budget where
  amp := max p.amp q.amp
  rough := p.rough + q.rough
  gain := p.gain * q.gain
  err := p.err + q.err

instance : Preorder Budget where
  le p q := p.amp ≤ q.amp ∧ p.rough ≤ q.rough ∧ p.gain ≤ q.gain ∧ p.err ≤ q.err
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.1.trans g.2.1,
    h.2.2.1.trans g.2.2.1, h.2.2.2.trans g.2.2.2⟩

/-- Gain in sup norm, uniformly for passive vorticity evolution on
arbitrary subintervals, on solenoidal fields. -/
structure Gain (L : ℝ) (ν : ℝ → ℂ) (v : ℝ → VF) (a b g : ℝ) : Prop where
  one_le : 1 ≤ g
  bound {s t A : ℝ} {w} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hw : Advects L ν v w (Icc s t)) (hA : SupLe (w s) A) : SupLe (w t) (g * A)

namespace Track

/-- Traveling from f to g, with given velocity, in one or more
segments with a cut after each. Each segment uses both endpoints.
At a join the track shows the segment on the right. In particular
the final cut's output g is *not* included in the track.

E and R pay for the sum of all cut costs in sup and C¹ norms. -/
inductive Chopped (L : ℝ) (ν : ℝ → ℂ) (v : ℝ → VF) :
    (a b : ℝ) → (f g : VF) → Track → (E R : ℝ) → Prop
  | segment {a b g J E R} (le : a ≤ b)
      (adv : Advects L ν v J (Icc a b)) (out : WellField L g)
      (err : SupLe (g - J b) E) (rough : bcNorm 1 (g - J b) ≤ R) :
      Chopped L ν v a b (J a) g J E R
  | join {a b c f g h J K E R E' R'}
      (left : Chopped L ν v a b f g J E R)
      (right : Chopped L ν v b c g h K E' R') :
      Chopped L ν v a c f h (splice b J K) (E + E') (R + R')
  | mono {a b f g J E R E' R'}
      (trace : Chopped L ν v a b f g J E R) (err : E ≤ E') (rough : R ≤ R') :
      Chopped L ν v a b f g J E' R'

/-- Execution certificate, for the *active* equation: the induced
velocity in the equation comes from the track itself. -/
structure Good (r : Room) (S : MotionSchedule) (e : Env)
    (p : Budget) (f g : VF) (J : Track) : Prop where
  chopped : Chopped r.L e.ν (r.velocity S e J) S.a S.b f g J p.err p.rough
  gain : Gain r.L e.ν (r.velocity S e J) S.a S.b p.gain
  start_le : SupLe f p.amp
  bound : ∀ t ∈ S.I, SupLe (J t) p.amp

/-- Pointwise holomorphy. -/
def Hol (I : Set ℝ) (J : ℂ → Track) (U : Set ℂ) : Prop :=
  ∀ t ∈ I, ∀ x, DifferentiableOn ℂ (fun z => J z t x) U

end Track

/-! ## Removing cuts -/

/-- Success in the chamber. -/
abbrev Plays (r : Room) (S : MotionSchedule) (e : Env) (f : VF) :=
  Advects r.L e.ν (wind r S e f) (run r S e f) S.I

/-- Passive comparison, actual chamber versus track. -/
def ProbeNear (r : Room) (S : MotionSchedule) (e : Env) (f : VF) (J : Track) (ε : ℝ) : Prop :=
  ∀ ⦃u A⦄, WellField r.L u → SupLe u A →
    ∃ z, Advects r.L e.ν (r.velocity S e J) z S.I ∧ z S.a = u ∧
      ∀ t ∈ S.I, SupLe (probe r S e f u t - z t) (ε * A)

namespace Track

structure UncutData (K : ℝ) (r : Room) (S : MotionSchedule) (e : Env)
    (p : Budget) (J : Env → Track) (f : VF) (g : Env → VF) : Prop where
  good : ∀ e' : Env, e.Nudge r S.I K⁻¹ e' → Good r S e' p f (g e') (J e')
  hol : ∀ F : ℂ → Env, (∀ z ∈ Metric.ball 0 1, e.Nudge r S.I K⁻¹ (F z)) →
    Env.Hol S.I F (Metric.ball 0 1) → Hol S.I (fun z => J (F z)) (Metric.ball 0 1)

structure UncutSize (D : ℕ) (K : ℝ) (r : Room) (S : MotionSchedule) (e : Env)
    (p : Budget) : Prop where
  large : D ≤ K
  L_pos : 0 < r.L
  L_le : r.L ≤ K
  V_ge : 1 ≤ r.V
  V_le : r.V ≤ K
  motionSchedule_reg : CxRPer ∞ r.L S.H S.I
  H_le : ∀ t ∈ S.I, ∀ x, ‖S.H t x‖ ≤ K
  regular : e.Regular r S.I
  w_le : ∀ t ∈ S.I, SupLe (e.w t) K
  visc : ∀ t, ‖e.ζ r t‖ ≤ 1 / 2
  budget : p ≤ ⟨K, K, K, (K ^ D)⁻¹⟩

structure Uncut (K : ℝ) (r : Room) (S : MotionSchedule) (e : Env)
    (A : ℝ) (J : Track) (f g : VF) : Prop where
  plays : Plays r S e f
  gain : Gain r.L e.ν (wind r S e f) S.a S.b A
  near : ∀ t ∈ S.I, SupLe (run r S e f t - J t) (K ^ 10)⁻¹
  exit : SupLe (run r S e f S.b - g) (K ^ 10)⁻¹
  probe_near : ProbeNear r S e f J (K ^ 10)⁻¹

/-- Given holomorphic tracks for a ball of disturbances, all with
the same initial datum and good certificates, get the uninterrupted
chamber evolution at the center. The smallness needed on jumps is a
fixed power of K⁻¹ (sup norm). -/
def UncutLaw (D : ℕ) : Prop :=
  ∀ ⦃K r S e p J f g⦄,
    UncutSize D K r S e p → UncutData K r S e p J f g →
    Uncut K r S e p.gain (J e) f (g e)

class UncutAPI : Prop where
  uncut : ∃ D : ℕ, UncutLaw D

export UncutAPI (uncut)

end Track

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
