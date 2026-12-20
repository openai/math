module
public import OAI.NumberTheory.EllipticRank.Flux.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

/-- Throughput (unit for stratum normalization). -/
def step := d.left b.tilt p.base b.n.lo - d.left b.tilt p.base b.s.lo

theorem gain' :
    (b.n.mass - b.s.mass)/8 + p.V.dim/(40*tier z 6) ≤ b.step := b.gain

theorem safe_s_lo : p.base.Safe b.s.lo := by
  have k : payScale.Mod (min (d.pot b.tilt p.base b.s) 0).val := by
    xrtrop only [b.floor,b.peak.nonneg]
  exact (d.safe_of_pot (a := p.base) (x := b.s) p.base_rated b.tint.1 k).1

theorem step_size :
    0 < b.step ∧ payScale.Mod b.step.val ∧ ¬ (EjS 6).Tiny b.step.val := by
  have lb : p.V.dim/(40*tier z 6) ≤ b.step := by
    linarith only [b.gain',Sector.mass_mono b.le]
  have pos : 0 < b.step := by xrtrop
  refine ⟨pos,?_,by xrtrop⟩
  have k := (d.safe_iff p.base b.s.lo).mp b.safe_s_lo
  unfold step left at pos ⊢
  xrtrop only [pos,b.tint,k]

theorem step_pos : 0 < b.step := b.step_size.1

end Band
attribute [scoped trop_trigger Band.step] Band.step_size
namespace Band
variable {d} (b : d.Band)

/-- Potential deficit from powered north, in step units. -/
def slack (x : (p.V.pow I).Sector) :=
  (d.pot b.tilt (p.deck I) (b.n.pow I) - d.pot b.tilt (p.deck I) x) / b.step

/-- Normalized left gain from powered south. -/
def level (x : (p.V.pow I).Sector) :=
  (d.left b.tilt (p.deck I) x.lo - d.left b.tilt (p.deck I) (b.s.pow I).lo) / b.step

/-- Normalized right gain from powered south. -/
def rival (x : (p.V.pow I).Sector) :=
  (d.right b.tilt (p.deck I) x.hi - d.right b.tilt (p.deck I) (b.s.pow I).hi) / b.step

@[legal] theorem legal_slack :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.slack (I := I)) := by unfold slack; legal

@[legal] theorem legal_level :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.level (I := I)) := by unfold level; legal

/-- At powered-north potential through compilation scale on this unit
(maximal in that sense for small enough powers). -/
def Crisp (x : (p.V.pow I).Sector) := compileScale.Tiny (b.slack x).val

/-- Crisp and in band. -/
def Tight (x : (p.V.pow I).Sector) :=
  b.s.pow I ≤ x ∧ x ≤ b.n.pow I ∧ b.Crisp x

theorem conservation (x : (p.V.pow I).Sector) :
    b.slack x = b.slack (b.s.pow I) - (b.level x + b.rival x) := by
  unfold slack pot level rival; ring

@[simp] theorem slack_n : b.slack (b.n.pow I) = 0 := by simp [slack]

@[simp] theorem level_s : b.level (b.s.pow I) = 0 := by simp [level]

@[simp] theorem level_n : b.level (b.n.pow I) = z.G.res (hcard I) := by
  rw [level,Sector.lo_pow,Sector.lo_pow,
    (d.score_left _).pow,(d.score_left _).pow,← mul_sub]
  exact mul_div_cancel_right₀ _ b.step_pos.ne'

theorem submod (x y : (p.V.pow I).Sector) :
    b.slack (x ⊓ y) + b.slack (x ⊔ y) ≤ b.slack x + b.slack y := by
  unfold slack
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ b.step_pos.le
  rw [sub_add_sub_comm, sub_add_sub_comm]
  exact sub_le_sub le_rfl (d.pot_supermod ..)

theorem tight_n : b.Tight (b.n.pow I) :=
  ⟨Sector.pow_mono b.le,le_rfl,by rw [Crisp,slack_n]; xrtrop⟩

variable [compileScale.Small I]

theorem peak_n : d.Peak b.tilt (p.deck I) (b.n.pow I) := by
  have : feeScale.Small I :=
    (inferInstance : compileScale.Small I).mono (by xrtrop)
  exact b.peak.pow

theorem nn (x : (p.V.pow I).Sector) :
    0 ≤ₐ[compileScale.v] (b.slack x).val := by
  unfold slack
  xrtrop only [b.peak_n x]

private theorem small_slack :
    ((d.pot b.tilt p.base b.n - d.pot b.tilt p.base b.s) / b.step).val
      ≤ₐ[compileScale.v] 0 := by
  xrtrop only [b.gain',b.floor]

theorem tight_s : b.Tight (b.s.pow I) := by
  refine ⟨le_rfl,Sector.pow_mono b.le,?_⟩
  have e : b.slack (b.s.pow I) = z.G.res (hcard I) *
      ((d.pot b.tilt p.base b.n - d.pot b.tilt p.base b.s) / b.step) := by
    rw [slack,d.pot_pow,d.pot_pow, ←mul_sub,mul_div_assoc]
  unfold Crisp
  xrtrop only [b.nn (b.s.pow I),e,b.small_slack,compileScale.small_mod I]

/-- Crisp pair competitive with any pair. -/
theorem Crisp.compete {b : d.Band} {x : (p.V.pow I).Sector} (h : b.Crisp x)
    (y : (p.V.pow I).Sector) :
    (b.level y + b.rival y).val ≤ₐ[compileScale.v] (b.level x + b.rival x).val := by
  unfold Crisp at h
  xrtrop only [b.conservation y,b.conservation x,b.nn y,h]

/-- Replace left cut alone. -/
theorem Crisp.holds {b : d.Band} {x : (p.V.pow I).Sector} (h : b.Crisp x)
    {y : (p.V.pow I).Sector} (le : y.lo ≤ x.hi) :
    (b.level y).val ≤ₐ[compileScale.v] (b.level x).val := by
  have g := h.compete ⟨_,_,le⟩
  change (b.level y + b.rival x).val ≤ₐ[compileScale.v] _ at g
  xrtrop
