module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Summit

/-!
# Physical digit paths

Membership among the finite joint primitives for sufficiently
fine chamber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Persistence Arith Digit BLine

variable {p : Nat.Primes} {a : Params p}

variable [IsAlgClosed (C p)]

/-- Physical path with constant speed and one analytic endpoint presentation.
Points given by representatives; endpoint on open disk should employ
the presented representative. -/
structure Runner (a : Params p) where
  rate : PosReal
  d : ALab finiteKit
  pp : PPower p d
  top : ℝ
  tall : a.peak ≤ top
  u : C p → ℝ → DShell p d
  valid : ∀ z ∈ a.disk, ∀ t ∈ Set.Icc 0 top, IsShell (u z t)
  start : ∀ z ∈ a.disk, (physical p d).dSq (u z 0) (physical p d).std = 0
  speed : ∃ c : ℝ, ∀ z ∈ a.disk, ∀ s ∈ Set.Icc 0 top, ∀ t ∈ Set.Icc 0 top,
    Real.sqrt (rate.val * (physical p d).dSq (u z s) (u z t)) = c * |s - t|
  moves : MovesOn (Study.line _) a.openDisk (fun z => u z top)

namespace Runner

attribute [local instance] Runner.pp

variable (r : Runner a)

abbrev summit : Summit a := ⟨r.rate, r.d, r.pp, fun z => r.u z r.top, r.moves⟩

def Still := r.summit.Still

lemma radius [ShellAPI] : ∃ ε > 0, r.Still ε := r.summit.radius

variable {B : Base} [HaveSun] [Full B.R] {T : PlaceTower} (P : Portable B T)

def leg : Leg P a (P.row r.rate r.d.lab) := ⟨r.summit, .refl _⟩

def measurement (v : B.R.Place) (x : DShell p r.d) :
    v.system (P.row r.rate r.d.lab) :=
  r.summit.measurement P v x

attribute [local instance] Summit.pp

variable {P} (h : P.Correct) (e : (B.prime p).Eval)
variable [EvalRank] [Digit.API]
include h

lemma reading_speed :
    Speed a r.top 0 (fun z t => r.summit.reading P e (r.u z t)) where
  peak := r.tall
  start z hz := by
    rw [← r.summit.read_std h e, ← dist_eq_zero, ← sq_eq_zero_iff,
      r.summit.dist_sq h _
        (r.valid z hz _ ⟨le_rfl, a.peak_pos.le.trans r.tall⟩)
        (physical p r.d).valid_std, r.start z hz, mul_zero]
  speed := by
    obtain ⟨c, hc⟩ := r.speed
    refine ⟨c, fun z hz s hs t ht => ?_⟩
    rw [← Real.sqrt_sq dist_nonneg,
      r.summit.dist_sq h e (r.valid z hz s hs) (r.valid z hz t ht)]
    exact hc z hz s hs t ht

lemma fast : r.summit.Fast := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (B.prime p).Eval)
  obtain ⟨c, hc⟩ := (r.reading_speed h e).end_const
  have fixed z (hz : pt z ∈ a.openDisk) : r.summit.energy z = c^2 := by
    rw [r.summit.energy_eq h e hz]
    exact congrArg (· ^ 2) (hc z (by
      change dist z 0 < _ at hz
      rw [dist_zero_right] at hz
      exact hz.le))
  exact fun z hz => (fixed z hz).trans (fixed 0 zero_disk).symm

lemma leg_measure (v) {z} (hz : z ∈ a.disk) {t} (ht : t ∈ Set.Icc 0 r.top) :
    r.measurement P v (r.u z t) = (r.leg P).measure v z (t/r.top) := by
  apply congrArg ((B.prime p).res v)
  apply ((B.prime p).sections.eq_iff_rep ..).mpr
  apply Filter.Eventually.of_forall
  intro e
  rw [((r.leg P).regular h ..).2]
  unfold Leg.tip
  simp only [leg, LMS.act_refl]
  exact (r.reading_speed h e).interp_eq hz ht

variable (j : Marking.JointAt P.marking p) (s : Mixed.Spindle B.R)
    {D : Chamber a} (hd : (Study.line (C p)).Domain D.box.trunk)
include j hd

lemma measurement_ordinary {ε} (hw : r.Still ε) (hr : ∀ v, D.r v < ε)
    (v : B.R.Place) :
    (fun i => r.measurement P v (r.u (D.location i) (D.height i))) ∈
      ordinary s P.marking D v (P.row r.rate r.d.lab) := by
  have eq i := r.leg_measure h v (D.location_disk i)
    ⟨(D.height_mem i).1, (D.height_mem i).2.trans r.tall⟩
  rw [funext eq]
  exact (r.leg P).ordinary_mem h j s hd r.tall (r.fast h) hw hr v

end Runner
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
