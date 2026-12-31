module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# Finite-dimensional cusp model and its high-order estimates

Take metric and slots at the focus, rates, point in aligned coordinates.
The cusp as a function of those inputs admits high regularity even when
the inputs as spacetime functions do not. We use this both for estimates
on the linearized cusp and for full spatial (but fewer time) derivatives.

As usual in the polynomial-cost analysis we test symbol estimates at
arbitrarily large loss gauge scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Set Aug Cyl ER Gauge
open Source (Config Slots)
variable {c : Config}

namespace Aug
namespace JointModel
@[expose] section

abbrev Args (c : Config) := (Ten ℝ × Slots c × Rates) × X 4

def C (L : ℝ) (f : Source.Profile) (a : Args c) :=
  Source.cusp a.1.1 a.1.2.1 a.1.2.2 L (fun _ => f) (a.2 0) (X.tail a.2)

def A (p : Play c) (z : X 4) : Args c :=
  ((p.G (X.cons (z 0) focus), p.slots (z 0), p.rates), z)

end
end JointModel

end Aug

open Aug.JointModel

variable {K L : Scale} {s : Stage} {p : ℋ (Play c)}

namespace DataJet.WindowData
open scoped Source.Config
open scoped Accelerate

variable (b : WindowData K s p) (boost : L.Bd 0 K.val)
include b

-- begin internal

open Filter Topology

private theorem band {G : Gauge} :
    Source.StageLevel G c p.rates p.L (tsupport p.profile) := by
  obtain ⟨_, hv, good, _⟩ := b.rates
  obtain ⟨B, _, hB, _, hin⟩ := b.inputs
  have hp : Cv p.L s.L := cv_const.congr_ev (b.stage.mono fun e => congrArg _ e.symm)
  have box (y : ℋ (X 3)) (hy : Ev (y ∈ tsupport p.profile)) : G.Safe B y :=
    Safe.of_compact hB.compact ((hy.and hin).mono fun h => h.2.support h.1)
  have rate := hv.post (f := Rates.κ) ((continuous_apply _).continuousAt)
  refine ⟨⟨b.feed.mono fun h => h.rates, hv.dom.of_ordinary,
      (rate.safe (Ioi_mem_nhds good.pos)).dom_one_left⟩,
    hp.ev (Ioi_mem_nhds b.valid.pos), (hp.safe (Ioi_mem_nhds b.valid.pos)).dom_one_left,
    b.feed.mono fun h => h.profile.tight, fun y hy => (box y hy).dom, fun y hy => ?_⟩
  exact ((box y hy).map continuous_norm.continuousOn
    (fun _ h => norm_pos_iff.mpr (hB.off _ h))).dom_one_left

include boost in
private theorem input_profile (y : ℋ (X 3)) :
    L.g.Sym (profileReg c) p.profile y 1 1 := by
  obtain ⟨_, _, _, cost, hin⟩ := b.inputs
  exact (Sym.of_cb (hin.mono fun h => h.profile) y).mono
    (Scale.Bd.zero_iff.mp (cost.boost boost))

-- end internal

include boost

theorem joint_cusp [c.Ready] (z : ℋ (X 4)) {k : ℕ} (hk : k ≤ c.r+9000)
    (test : k+5 ≤ c.r ∨ L.g.Dom (1 : ℋ ℝ) ‖X.tail z - focus‖) :
    L.g.Sym k (C p.L p.profile) (A p z) 1 1 := /-impl-/ by
  obtain ⟨_, hg, ht⟩ := b.metric _ (.all (b.valid.ray (z 0)))
  obtain ⟨_, hs, hv⟩ := b.slots (z 0)
  obtain ⟨_, hr, _⟩ := b.rates
  have hd : L.g.Drift k (fun y => y) (A p z) 1 1 := .id
  refine Source.sym_mix_cut (g := fun a : Args c => a.1.1) (s := fun a => a.1.2.1)
    (x := fun a => X.tail a.2)
    ((hs.post continuous_fst.fst.continuousAt).safe hv.eventually)
    (hg.safe (temporal_eventually ht))
    (hd.fst.fst.sym hg.dom.of_ordinary)
    (hd.fst.snd.fst.sym hs.dom.of_ordinary)
    (hd.snd.clm (X.tailL 3)) (fun h n => ?_)
  refine Source.sym_message (v := fun a : Args c => a.1.2.2) (φ := fun _ _ => p.profile)
    (t := fun a => a.2 0) (x := fun a => X.tail a.2)
    b.band ?_ (b.feed.mono fun h => (h.profile.playlist.lower le_top).cue _)
    (.all <| Eventually.of_forall fun _ _ => Subset.rfl)
    (hd.fst.snd.snd.sym hr.dom.of_ordinary) (hd.snd.apply 0)
    ((hd.snd.clm (X.tailL 3)).sym h) (fun _ y => ?_)
  · rcases test with low | off
    · left
      refine ⟨1, one_pos, ?_⟩
      evt [b.feed] with f
      change (k : ℝ) + 1 ≤ Source.m p.rates + n.word.gain p.rates
      linarith only [show (k : ℝ) + 5 ≤ c.r by exact_mod_cast low,
        (abs_lt.mp f.near).1, f.rates.m_bounds.1, n.gain_nonneg f.rates]
    · exact .inr off
  · have le : (k : ℕ∞) + n.word.need c ≤ profileReg c := by
      budget c [hk, n.need_le]
    exact ((b.input_profile boost y).lower le).liftRight

end DataJet.WindowData

namespace Aug.PolyBase

variable (b : PolyBase K s p) (boost : L.Bd 0 K.val)
include b

theorem windowData : DataJet.WindowData K s p := /-impl-/ { b with }

include boost in
theorem joint_cusp [c.Ready] (z : ℋ (X 4)) {k : ℕ} (hk : k ≤ c.r+9000)
    (test : k+5 ≤ c.r ∨ L.g.Dom (1 : ℋ ℝ) ‖X.tail z - focus‖) :
    L.g.Sym k (C p.L p.profile) (A p z) 1 1 := /-impl-/
  b.windowData.joint_cusp boost z hk test

end Aug.PolyBase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
