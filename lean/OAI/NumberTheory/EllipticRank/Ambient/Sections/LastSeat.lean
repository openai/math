module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
variable (z : Run)

open StageSize (rolls)

lemma rolls_size : z.G.Mod rolls ∧ (1 ≺ₐ[z.cfg.d.v] (rolls : ℝˢ)) := by
  change z.v.level.Mod _ ∧ _
  have e : z.cfg.bar = StageSize.R.v := z.facts.1
  trop [z.v.range,z.cfg.gaps_d]

variable [z.toPlayhouse.OffBook]

/-- Wire dimension budget in terms of number of rolls. -/
lemma wire_cap (X : z.C.Zone z.String) :
    X.dim ≤ z.G.res rolls * z.base.unit := by
  rw [z.unit, ← Scale.res_mul z.rolls_size.1 z.strings_spec.2.2]
  refine (z.press.vol_bound X).trans ?_
  rw [z.gaugeVol]
  change z.G.res (z.strings * z.widthTape) ≤ _
  rw [mul_comm]
  rtrop only [z.rolls_size,z.tape,z.strings_spec,
    mul_le_mul_of_nonneg_right z.tape.2 (zero_le_one.trans z.strings_spec.1)]

lemma roll_pattern : ℙᵖ(P.dial.k) = logUnit z.cfg.n * rolls := by
  have n : z.cfg.n = Pitch.n := z.size.n
  rw [n]
  exact Eq.trans (by pstd; rfl) z.pitch.k

/-- End of physical register: shift by all rolls is zero. -/
lemma roll_end : z.motor.slide (Square.base z.cfg.n ^ rolls) = 0 := by
  rw [GridMotor.slide,z.panel_strut]
  have e := z.roll_pattern
  gstd with e
  classical
  rw [← pow_mul,← e]
  exact F.strut_nil

/-- Can still place width one in last slot (tolerance 1/n). -/
lemma roll_tail :
    1 + z.cfg.logSize (Square.base z.cfg.n ^ (rolls-1)) ≤ z.widthTape + 1/z.n := by
  have e := z.roll_pattern
  have r : 1 ≤ rolls := by
    exact_mod_cast (show 1 ≤ (rolls : ℝˢ) by trop)
  have w := (Pitch.log_unit z.cfg.n).1
  pstd with e r w
  have n : 0 < (P.dial.n : ℝ) := P.stage.n_pos
  rw [Gate.Dial.width,e,← add_div,le_div_iff₀ n, add_mul, one_mul, div_mul_cancel₀ _ n.ne',
    Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,Nat.cast_sub r]
  push_cast at *
  linarith only [w]

variable [PrismAPI]

/-- Thus width-one zone shifts to last slot with kernel zone bottom. -/
lemma last_slot :
    (z.axis 1).ker (z.motor.slide (Square.base z.cfg.n ^ (rolls-1))) = ⊥ := by
  have h1 : z.Size 1 := by trop only [z.master_min]
  have h := z.pair_through z.size_zero h1 (by standardize; positivity)
    ((z.cfg.ht_nonneg _).trans (z.cfg.ht_natMat _)) z.roll_tail
  rw [z.dim_zero,bot_sup_eq,Scale.res_zero,mul_zero,zero_add,← z.axis_dim h1] at h
  rw [← Zone.dim_eq_zero]
  refine le_antisymm ?_ (Zone.dim_nonneg _)
  linarith only [h,(z.axis 1).dim_ker_add_image (z.motor.slide (Square.base z.cfg.n ^ (rolls-1)))]

lemma seat_covers : Canopy z.scope_sheet.action rolls where
  large := z.rolls_size.2
  mod := z.rolls_size.1
  zero := z.roll_end
  last := by rw [z.axis_width (by trop)]; exact z.last_slot
  cap := z.wire_cap
