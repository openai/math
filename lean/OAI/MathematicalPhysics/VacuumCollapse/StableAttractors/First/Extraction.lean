module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Landing

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseFinal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Vac
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Extracting the primitive model (V D14)

From rough disk to smooth disk.

The two applications of the D13 theorem are asymmetric. At the
fixed-order metric from D12 we just want frequency bounds. We then
apply C4 (the smoothing theorem), for metrics that also lie within
the D13 comparison regime. For these metrics we use the full geometry
output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

noncomputable section
open scoped StableAttractors.Price
open Cyl Sail
attribute [local instance] Run.curr

/-- Our target high regularity (near s but within the damping rate). -/
def upgrade [Trial] := 8 * root / 10

theorem Visit.damps [Cut] [Trial]
    {g : Met} {u : X 4} {H : Side → Horizon} {m : Mark} {w : Cell}
    (v : Visit (toPair g) H m u w well) : Solve.Damps upgrade g := by
  have hk := v.opt.rates.pos
  have hs := v.opt.rates.small
  have rel := v.band
  rw [Rates.s] at rel
  have bound : (root : ℝ) ≤ J := Nat.floor_le J_pos.le
  have hm := Cut.hM
  refine damps_of_freq (v.opt.good.of_le ?_) v.opt.pos v.opt.periodic
    (r := 1.01*m.v.κ) ?_ ?_ ?_
  · exact_mod_cast (by omega : 10 ≤ 4*Cut.M)
  · price
  · unfold upgrade; price
  intro s
  cases s with
  | inner =>
    exact (v.opt.freq (by omega) (hi := 0) (by price)).mono (by price) (by price)
  | outer => exact v.opt.extFreq.mono (by price) (by price)

variable [Cut]

/-! ## Leave the `Run` regime -/

def RoughDisk [Trial] (c : X 4 → Cell) :=
  Solve.Rough (fixed+500) per well ((well+Red.lip)/2) c (fun t => (wheel t).g)

def Regular [Trial] (g : Met) : Prop :=
  g.Symm ∧ Gear.Has per fixed g

theorem rough_reg [Trial] {c : X 4 → Cell} (d : RoughDisk c)
    {u : X 4} (hu : u ∈ cube) : Regular (c u).g :=
  let r := Solve.Rough.each d u hu
  -- Two ingredients: Allowed (in particular symmetric), Has to fuel order
  ⟨r.2.2.1.1, r.1.fst.lower (by unfold Red.fuel; price)⟩

def Won [Trial] (u : X 4) (g : Met) : Prop :=
  0.96 < well ∧ ∃ H m,
    Visit (toPair g) H m u (wheel u) well ∧
    StationGeo Cut.M alpha period (toPair g) H m

def Robust [Trial] (c : X 4 → Cell) :=
  ∀ u ∈ cube, ∀ g : Met, Regular g →
    Gear.norm per fixed (g - (c u).g) ≤ freq ^ (-(10 : ℝ)) → Won u g

/-- Output of D12 with a reliable D13 guarantee, as an eventual
statement at fixed Cut. -/
theorem robust_disk : UsuallyT (∃ c, RoughDisk c ∧ Robust c) := by
  refine of_run ?_
  intro r
  obtain ⟨c, rough, real⟩ := correction (p := fixed + 500) (by
    unfold Red.fuel fixed baseReg
    price [Cut.hm, Cut.hM])
  rw [Ev.exists_iff]
  refine ⟨c, rough.and ?_⟩
  unfold Robust
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro u hu g h near
  obtain ⟨a, ha⟩ := real u hu
  have reg : Ev (Regular (c u).g) := by
    evt [rough, hu]; exact rough_reg rough hu
  refine Sail.compare hu ha (reg.mono fun h => h.1)
    (h.mono fun h => h.1) (h.mono fun h => h.2) ?_
  evt [h, near, reg]
  exact ⟨h.2.sub reg.2, near⟩

/-! ## At a single trial -/

theorem smooth_landing [Trial] {c : X 4 → Cell}
    (rough : RoughDisk c) (robust : Robust c) (big : 100 * fixed ≤ root) :
    Nonempty Landing.Disk := by
  have tol := Real.rpow_pos_of_pos freq_pos (-(10 : ℝ))

  -- Frequency bounds on the rough disk
  have damps (u) (hu : u ∈ cube) : Solve.Damps upgrade (c u).g := by
    have w := robust u hu _ (rough_reg rough hu)
      (by rw [sub_self, Gear.norm_zero]; exact tol.le)
    obtain ⟨_, _, v, _⟩ := w.2
    exact v.damps

  -- Smoothing; geometry on the new disk
  have hn : 10000 ≤ fixed := by unfold fixed; price [Cut.hM]
  have hH : fixed + 500 ≤ upgrade := by unfold upgrade; price
  obtain ⟨y, disk, near⟩ := Solve.smooth hn hH rough damps _ tol
  have won (u) (hu : u ∈ cube) : Won u (y u).g := by
    refine robust u hu _ ?_ (near u hu)
    -- Again use Allowed and Has
    have r := disk.each u hu
    exact ⟨r.2.2.1.1.1, r.1.fst.fst.lower (by price)⟩

  -- Lipschitz landing
  have h0 : (0 : X 4) ∈ cube := by simp [cube]
  refine landing (won 0 h0).1 hn big ?_ disk ?_
  · unfold upgrade; price
  intro u hu
  obtain ⟨_, H, m, h⟩ := won u hu
  exact ⟨H, m, _, h⟩

/-! ## Result -/

open Filter in
theorem root_large : UsuallyT (100 * fixed ≤ root) := by
  simp only [UsuallyT, Trial.tails, eventually_bind, eventually_map]
  iterate 3
    refine Eventually.of_forall fun _ => ?_
  refine (eventually_ge_atTop ((100 * fixed : ℕ) : ℝ)).mono fun j hj =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  exact Nat.le_floor (hj.trans (le_max_right _ _))

/-- Periodic family at trial parameters. -/
public theorem disk_trial : UsuallyT (Nonempty Landing.Disk) := by
  refine (Filter.Eventually.and robust_disk root_large).mono ?_
  rintro _ ⟨⟨_, rough, robust⟩, big⟩
  exact smooth_landing rough robust big

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
