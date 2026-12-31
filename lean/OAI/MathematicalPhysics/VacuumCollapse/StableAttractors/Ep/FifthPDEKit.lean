module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PDEKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion

-- internal

/-!
# Einstein PDE coefficients for low prescriptions

The low metric has band estimates substantially stronger than just
a cap; hence its two-jet fits with cost `fee`, far below `z`. Spend
this slack on composing with the regular expressions for the wave
coefficients. We also need a better bound on the nominal principal
part: uses only metric values and loses nothing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section
open scoped Tactic.Generic

open Fifth ER

-- begin internal

namespace PDEKit
open scoped Dominance Price

open scoped Accelerate

local notation "B" => (View.Band (workV 55))
local notation "V" => (workV 55)
local notation "fee" => (Epoch.tiny 17000000)

variable [Epoch]

def Safe (g : ℋ TenF) : Prop :=
  ∀ x : ℋ (X 4), (V).has x → ∃ a, Cv (g x) a ∧ Temporal (unpack a)

theorem safe [LowBook] : Safe g0 :=
  fun x _ => Fill.shelf_cv LowBook.temporal LowBook.size x

theorem tensor_band [LowBook] : B 0 z 0 (fun x => ER.wp (g0 x)) := by
  refine (View.band_zero_of (Epoch.tiny_pos _).le).mpr ?_
  intro x hx
  simp only [Real.rpow_zero]
  obtain ⟨_, ha, ht⟩ := safe x hx
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (temporal_eventually ht)
  exact (LowBook.sym x).smooth (fun y hy => wp_cAt (hs hy))
    (.of_compact (isCompact_closedBall _ _) (ha.ev (Metric.closedBall_mem_nhds _ hr)))

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Any fixed regular expression behaves well. -/
def Test (f : Inp ℝ → F) : Prop :=
  ∀ {s : ℋ Frozen} {g : ℋ TenF},
    B 2 z fee g → B 0 z 0 g → Safe g → B 0 z fee s.data →
    B 0 z (4*z) (fun x => f (s.input g x))

omit [Epoch] in
theorem test [FiniteDimensional ℝ F] {f : Inp ℝ → F} (hf : Inp.VReg f) :
    Usually (Test f) := by
  obtain ⟨N, hN⟩ := hf.sym (E := X 4)
  generic e =>
    have : Ladder := demand% ladder
    have hn := demand% (Early.const 100 (N : ℝ)).lt_big
    have hok : fee * N ≤ 4*z := calc
      _ ≤ fee * Epoch.big 100 := mul_le_mul_of_nonneg_left hn.le (Epoch.tiny_pos _).le
      _ ≤ _ := by price only
    have hz : 0 ≤ z := (Epoch.tiny_pos _).le
    intro s g hg hm ht hd
    refine (View.band_zero_of hz).mpr ?_
    intro x hx
    have hj := (View.band_zero_of hz).mp (hg.input hd) x hx
    have hm' := (View.band_zero_of hz).mp hm x hx
    simp only [Real.rpow_zero] at hm'
    refine (hN ⟨?_, hj, hm', ht x hx⟩).mono ?_
    · dominance only
    · have eq [Cur] : (K.val ^ fee)^N = K.val ^ (fee * N) :=
        (Real.rpow_mul_natCast K.pos.le _ _).symm
      simp only [eq]
      dominance only [hok]

end

theorem result [LowBook] [Ladder] (h : Test Inp.eCoeff) (t : TunedFIR) : PDEKit := by
  have su : (V).Sub (View.of K (Cyl.tube 1)) := View.of_sub (Ev.all (fun hx => hx.1))
  have sa : (V).Sub (View.all K (X 4)) := View.of_sub_all
  have cap := LowBook.cap.restrict sa
  have g : B 2 z fee g0 :=
    (LowBook.band.restrict sa).mono (by price only) le_rfl (by price only)
  have zpos : 0 ≤ z := by price only
  refine ⟨tensor_band, h g cap safe ?_, ?_⟩
  · exact (t.data.restrict su).mono le_rfl zpos (by price only)
  intro l hl
  have ss : Safe (metric l) := by
    intro x hx
    obtain ⟨_, ha, ht⟩ := safe x hx
    have b := hl.fst.bd.of_val x hx
    have cz : Cv (l x).1 0 := by
      rw [cv_zero_iff]
      dominance only [b]
    refine ⟨_, ?_, ht⟩
    simpa only [add_zero] using! ha.add cz
  refine ⟨?_, ?_⟩
  · have u : B 2 z fee l := (hl.trade 2).grow (by price only)
    refine h (s := frozen l) (g.add u.fst) (cap.add (hl.fst.grow (by price only))) ss ?_
    have a : B 2 z fee frozenStar.a :=
      ((t.a.restrict su).trade 2).mono le_rfl zpos (by price only)
    have f : B 2 z fee frozenStar.f := (t.f.restrict sa).band
    exact View.Band.data ((a.add u.snd.fst).lower (by decide)) .zero
      ((f.add u.snd.snd).lower (by decide))
  · intro x hx
    obtain ⟨_, ha, ht⟩ := ss x hx
    exact ha.ev (temporal_eventually ht)

end PDEKit

-- end internal

public theorem pdeKit : Usually PDEKit := /-impl-/ by
  generic e =>
    have : LowBook := demand% lowBook
    have : Ladder := demand% ladder
    exact PDEKit.result (@(demand% PDEKit.test Inp.vreg_eCoeff)) (demand% tunedFIR)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
