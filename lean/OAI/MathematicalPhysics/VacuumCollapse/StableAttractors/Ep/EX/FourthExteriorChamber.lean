module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

/-!
# Chamber estimates

Two applications of climate (installed field bounds) for EXBand,
EXVac and EXClose: periodicity of jet data and comparison with station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
public section
open scoped Price
open ER Cyl

section
variable {T : ℝ}

@[elab_without_expected_type]
private theorem per_apply {E F : Type} {f : X 4 → E → F} {u : X 4 → E}
    (hf : PerX T f) (hu : PerX T u) : PerX T (fun x => f x (u x)) :=
  hf.map₂ hu (fun a b => a b)

private theorem per_pi {ι E : Type} {f : ι → X 4 → E} (hf : ∀ i, PerX T (f i)) :
    PerX T (fun x i => f i x) :=
  ⟨fun x k => funext fun i => (hf i).space x k, fun x => funext fun i => (hf i).time x⟩

theorem per_data {p : Frozen} (ha : PerX T p.a) (hl : PerX T p.lam)
    (hf : PerX T p.f) : PerX T p.data :=
  per_apply (per_apply (ha.map₂ (per_pi ha.pd) Data.mk) hl) hf

theorem per_input {p : Frozen} {g : TenF} (hd : PerX T p.data)
    (hg : PerX T g) : PerX T (p.input g) := by
  have he : PerX T (hes4 g) := per_pi (fun i => per_pi (fun j => (hg.pd j).pd i))
  exact per_apply (per_apply (hg.map₂ (per_pi hg.pd) Inp.mk) he) hd

end

theorem side_eq (s : Side) : s.region.rulingSide = s := by cases s <;> rfl

variable [Epoch]

theorem actual_eq [Cur] (s : Side) : s.region.actual = gX s := by cases s <;> rfl

theorem region_per_data (h : Fill.Climate) (R : Region) :
    Ev (PerX Δ R.frozen.data) :=
  (h.temper R).aux.periodic.mono (fun ha => per_data ha (.zero _) (.zero _))

/-- Unpacked comparison for a metric matching station to climate precision. -/
theorem station_close {s : Side} {g : ℋ TenF} {x : ℋ (X 4)}
    (h : H.Bd (-0.03) (g x - station.g s x)) :
    Ev (dist (tensor g x) (station.G s x) ≤ H.val ^ (-0.01 : ℝ)) := by
  change Ev (dist (unpack (g x)) (unpack (station.g s x)) ≤ _)
  simp only [dist_eq_norm, ← unpack_sub, norm_unpack]
  exact h _ (by norm_num)

variable [Ladder]

theorem width_lo [Cur] : H.val ^ (-0.01 : ℝ) ≤ widthX^12 := by
  rw [widthX, ← Real.rpow_mul_natCast H.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le H.one_lt.le (by price only)

/-- Installed field is close enough to station to use marker speeds. -/
theorem snug (climate : Fill.Climate) (s : Side) :
    Ev (∀ x ∈ tube 1, 0.5 ≤ startX s x →
      dist (tensor s.region.actual x) (station.G s x) ≤ widthX^12) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun h => Ev.imp_iff.mpr fun t => ?_
  have b : Ev (x ∈ s.region.chamber) := by
    evt [h, t]
    cases s
    · exact ⟨h, t⟩
    · exact h
  have low := (climate.temper s.region).match_actual.of_val x b
  simp only [side_eq, Pi.sub_apply] at low
  exact (station_close low).mono (fun h => h.trans width_lo)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
