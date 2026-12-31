module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.EstimatesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.ParamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.RecoveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stationary
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataLemmas
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TubeStripProbes
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.DetectApp
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SobolevCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarBridge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.WeightFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Closing the a priori estimates

We use exit times and a bootstrap improvement on any prefix. The argument
is run twice, first comparing one solution with Kerr itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr
open scoped Extensions.Matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open SmoothBranching.CEFE

open Kerr.Gauge SmoothBranching.CEFE.Gauge SmoothBranching.Ultra Filter

namespace Err
open scoped SmoothBranching.Ultra.Grow

variable {d : Drum} {e : Err d} {N : ℕ} {ε : Hy ℝ}

lemma Seed.compact (h : e.Seed N ε) (l : Level) : e.Compact N ε true 0 l where
  bulk := by simp
  slice t ht := (h.slice l t ht).mono fun _ g hp => ((g hp).mono (l.order_le N)).tier

lemma Low.central (h : e.Low N ε true d.last) {k : ℕ} (hk : k+2 ≤ N-25) :
    e.Central k ε := by
  unfold Central
  refine Major.mono h fun n B h z hz hx => ((h z hz hx).a.mono hk).trans (.of_abs_le ?_)
  exact .of_forall fun [_] => by
    have ht := z.property.1.1
    rw [abs_div, abs_div, abs_of_pos (Level.weight_pos _ ht), abs_of_pos (Level.weight_pos _ ht)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Level.weight_pos _ ht) (Level.weight_le _ ht)

/-- Estimates that are both assumptions (second sheet) and conclusions
(difference), although at different derivative counts. -/
structure Package (e : Err d) (N : ℕ) (ε : Hy ℝ) (b : Bool) (t : d.Time) : Prop where
  compact (l : Level) : e.Compact N ε b t l
  far : e.Far N ε b t
  param : e.Param ε b t

variable {b : Bool} {t : d.Time}

lemma Package.zero : (0 : Err d).Package N ε b t :=
  ⟨fun _ => Strata.zero, Far.zero, Param.zero⟩

lemma Package.weaken (h : e.Package N ε b t) {ε' : Hy ℝ} (hle : ε ≲ ε') :
    e.Package N ε' b t :=
  ⟨fun l => (h.compact l).weaken hle, h.far.monoScale hle, h.param.weaken hle⟩

lemma Package.restrict (h : e.Package N ε b d.last) (t : d.Time) :
    e.Package N ε b t :=
  ⟨fun l => (h.compact l).restrict t.le_last, h.far.restrict t.le_last,
   h.param.restrict t.le_last⟩

open Kerr.Far in
lemma Far.remote (h : e.Far N ε false t) (l : Level) : e.Remote N ε t l := by
  refine (h.w l).bulk.mono fun p hp hx w hw => ?_
  have hy : ‖e.w.Zs w p.x‖ ≲ ε * p.A / √(farWeight l p.x * x p.x) :=
    hp hx w hw
  ugrow [hy, weight_x p.x, weight_far_pos l p.x, weight_far_lower l p.x]

end Err

namespace Ctx

variable (c : Ctx)

/-- The bootstrap package including high energies. -/
def Bootstrap (b : Bool) (t : c.d.Time) : Prop :=
  c.err.Package c.N c.ε b t ∧ ∀ l, (c.scene l).High 1 b t

/-- Assumptions on second sheet. -/
abbrev Second (t : c.d.Time) := c.s'.err.Package (c.N+60) 1 true t

lemma deep : 25 ≤ c.N := (by decide : 25 ≤ 1200).trans c.large

variable {c} {t : c.d.Time}

lemma Second.low (s : c.Second t) : c.s'.err.Low (c.N+60) 1 true t :=
  (s.compact 3).low (by omega) (Nat.le_succ _)

lemma Second.far20 (s : c.Second t) : c.s'.err.Far (c.N+20) 1 true t :=
  s.far.monoOrder (by omega)

variable [Gauge.Ctrl] [ParamAPI]

/-- It suffices to detect the collar, far and high budgets; the rest then follow. -/
lemma close (driver : c.Feedback)
    (start : c.Bootstrap true 0)
    (improve : ∀ t, c.Bootstrap false t → c.Bootstrap true t) :
    c.Bootstrap true c.d.last := by
  let P (δ : Hy ℝ) (b : Bool) (t : c.d.Time) :=
    ((∀ l, c.err.Collar c.N (δ*c.ε) b t l) ∧ c.err.Far c.N (δ*c.ε) b t) ∧
    ∀ l, (c.scene l).High δ b t
  have detect : Detect P :=
    (((Detect.all (c.err.detect_collar c.N)).and (c.err.detect_far c.N)).mul c.ne).and
      (Detect.all fun l => (c.scene l).detect_high)
  have equiv {b t} : P 1 b t ↔ c.Bootstrap b t := by
    simp only [P, one_mul, Bootstrap]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨collar, far⟩
      have compact l := (collar l).compact (far.apron l)
      exact ⟨compact, far, ParamAPI.param c driver ((compact 3).low c.deep (Nat.le_succ _))⟩
    · exact fun h => ⟨fun l => (h.compact l).collar, h.far⟩
  exact equiv.mp (detect.close (Ev.of_forall one_pos) (equiv.mpr start)
    (fun t _ h => equiv.mpr (improve t (equiv.mp h))))

variable [C.HighAPI] [RecoveryAPI] [ExtractAPI] [Far.EstimateAPI]

lemma run (driver : c.Feedback) (input : c.err.Input c.N c.ε)
    (s : c.Second c.d.last) : c.err.Package c.N c.ε true c.d.last := by
  have seed := input.seed
  have init := input.far
  suffices c.Bootstrap true c.d.last from this.1
  apply close driver
  · -- Start.
    have second : c.Second 0 := s.restrict 0
    have low := (seed.compact 3).low c.deep (Nat.le_succ _)
    have param := ParamAPI.param c driver low
    have soft := soft_of_low low param second.low second.param
    exact ⟨⟨seed.compact, init, param⟩, fun l => C.HighAPI.start c l seed soft⟩
  · -- Improvement.
    rintro t ⟨boot, high⟩
    have second : c.Second t := s.restrict t
    -- Extract at low frequencies; also drive the parameters.
    have thin := Err.thin (boot.far.w 3) (by have := c.deep; unfold Level.order; omega)
    have low := ExtractAPI.improve c t driver seed second.low second.param
      ((boot.compact 3).low c.deep le_rfl) boot.param thin
    have param := ParamAPI.param c driver low
    have soft := soft_of_low low param second.low second.param
    -- Improve compact-region bounds up through the time-weight levels.
    have levels (l : Level) :
        c.err.Compact c.N c.ε true t l ∧ (c.scene l).High 1 true t := by
      induction l using WellFoundedLT.induction with
      | ind l ih =>
        exact (C.HighAPI.improve c t l seed soft (fun k hk => (ih k hk).1)
          (boot.compact l) (boot.far.remote l) (high l)
          (RecoveryAPI.improve c t l driver soft seed)).symm
    have compact l := (levels l).1
    -- Now improve on the far end.
    have far := Far.EstimateAPI.close c t driver init boot.far compact param second.far20 second.param
    exact ⟨⟨compact, far, param⟩, fun l => (levels l).2⟩

variable [Model.Solution]

lemma second (driver : c.Feedback) (α : Hy ℝ) (ha : ∀ [UIdx], 0 < α)
    (hat : α ≺₀ 1) (hs : c.s'.err.Input (c.N+60) α) : c.Second c.d.last := by
  -- Compare the second solution to Kerr itself, with extra derivatives.
  let bk := Sheet.stationary c.d c.s'.ref (fun [_] => c.s'.ref_small)
  let bg : Ctx := { c with
    s := c.s', s' := bk, N := c.N+60, ε := α
    same := fun [_] => rfl, refTiny := c.refTiny', pos := ha, tiny := hat
    large := c.large.trans (Nat.le_add_right _ _) }
  have right : bg.s'.err = 0 := Sheet.stationary_err _ _ (fun [_] => c.s'.ref_small)
  have diff : bg.err = c.s'.err := by rw [err, right, Err.sub_zero]
  have drv : bg.Feedback :=
    ⟨driver.right, fun [_] => Hist.stationary_moreValid _ _⟩
  have sc : bg.Second bg.d.last := by rw [Second, right]; exact .zero
  have pkg := run drv (by rw [diff]; exact hs) sc
  rw [diff] at pkg
  exact pkg.weaken hat.bound

public theorem estimates : EstimatesAPI where
  compare c α ha hat driver hd hs := by
    have s := second driver α ha hat hs
    have pkg := run driver hd s
    have low := (pkg.compact 3).low c.deep (Nat.le_succ _)
    refine ⟨pkg.param, Far.EstimateAPI.receipt c driver pkg.far pkg.param s.far20 s.param
      (low.central ?_)⟩
    have := c.large
    omega

end Ctx
end Kerr
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Ctx.estimates
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
