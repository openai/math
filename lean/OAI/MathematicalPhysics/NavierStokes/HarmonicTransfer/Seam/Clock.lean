module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Time
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.ElemBasic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Quiet window

Basic calculus for comparing the calibration at the epoch
to the rest of the quiet window.
We also arrange a retiming `rewind` to have the launch data
defined throughout the flight (distinct from the freeze
`CylinderEvolution.zeta` used during flight).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField LayerCharging Slot Set MovingLoop
open scoped FastPack

section Quiet

variable [Scale]

/-- A longer still window for slow rates. No `hours` membership implied. -/
def Still (t : 𝓡) : Prop := ‖1 - t‖ < 1

variable {s t : 𝓡}

lemma Still.ge (h : Still t) : 2 / 3 ≤ t := by
  refine ((sub_lt_sub_iff_left (1 : 𝓡)).mp ?_).le
  refine col_lt (by norm_num) (h.trans_eq ?_)
  rw [show (1 : 𝓡) - 2 / 3 = 1 / 3 by norm_num, norm_div, norm_one, norm_ofNat_col, div_one]

lemma Still.of_near (h : Still t) (hs : ‖s - t‖ < 1) : Still s :=
  um_trans_lt' h hs

lemma Still.late (h : Still t) : ChargingGeometry.calm - ChargingGeometry.budget < t :=
  (sub_le_self _ (cexp_nonneg _)).trans_lt
    ((by norm_num [ChargingGeometry.calm] : ChargingGeometry.calm < 2 / 3).trans_le h.ge)

lemma Still.pause (h : Still t) : Paused t t := .inr (.inr ⟨h.late, h.late⟩)

variable [Params] [FarApart]

/-- Quiet window with room for interpolation on the t₀ scale. -/
structure Quiet (t : 𝓡) : Prop where
  norm : ‖1 - t‖ ≤ ‖t0‖
  thick {s : 𝓡} : ‖s - t‖ < ‖t0‖ → s < hours.hi

lemma Quiet.lt_hi (h : Quiet t) : t < hours.hi :=
  h.thick (by rw [sub_self, norm_zero]; exact norm_pos_iff.mpr t0_pos.ne')

lemma Quiet.still (h : Quiet t) : Still t :=
  h.norm.trans_lt (by trop [])

lemma Quiet.mem (h : Quiet t) : t ∈ hours.dom :=
  hours.Icc_dom ⟨(by norm_num : (0.4 : 𝓡) ≤ 2 / 3).trans h.still.ge, h.lt_hi.le⟩

lemma Quiet.norm_eq (h : Quiet t) : ‖1 - t‖ = ‖t0‖ :=
  h.norm.antisymm (hours_left h.mem)

lemma Quiet.of_near (h : Quiet t) (hs : ‖s - t‖ < ‖t0‖) : Quiet s :=
  ⟨um_trans' h.norm hs.le, fun hu => h.thick (um_trans_lt hu hs)⟩

lemma Quiet.diff (h : Quiet t) (k : Quiet s) : ‖t - s‖ ≤ ‖t0‖ :=
  um_trans (um_symm h.norm) k.norm

private lemma Quiet.of_Icc (h : Quiet t) (k : Quiet s) {u} (m : u ∈ Icc t s) : Quiet u where
  norm := (norm_mono (one_sub_pos (hours.ordConnected.out h.mem k.mem m)).le
    (sub_le_sub_left m.1 1)).trans h.norm
  thick {s'} h' :=
    calc s' = u + (s' - u) := (add_sub_cancel ..).symm
      _ ≤ s + (s' - u) := add_le_add_left m.2 _
      _ < _ := k.thick (by rwa [add_sub_cancel_left])

lemma Quiet.of_segment (h : Quiet t) (k : Quiet s) {u} (m : u ∈ uIcc t s) : Quiet u :=
  (mem_uIcc.mp m).elim (h.of_Icc k) (k.of_Icc h)

private lemma quiet_of_le (h : ‖1 - t‖ ≤ ‖t0‖) (k : 3 * t0 / 4 ≤ 1 - t) : Quiet t := by
  refine ⟨h, ?_⟩
  intro s hs
  have d : s - t < t0 / 4 := col_lt (div_nonneg t0_pos.le (by norm_num)) (by
    rwa [norm_div, norm_ofNat_col, div_one])
  exact sub_lt_sub_iff_right t |>.mp (calc
    s - t < 3 * t0 / 4 - t0 / 2 := d.trans_eq (by ring)
    _ ≤ 1 - t - t0 / 2 := sub_le_sub_right k _
    _ = _ := sub_right_comm ..)

/-- Epoch where we pin phases and freeze the reference rail. -/
abbrev epoch : 𝓡 := 1 - t0

lemma quiet_epoch : Quiet epoch :=
  quiet_of_le (by rw [sub_sub_cancel]) (by
    rw [sub_sub_cancel, div_le_iff₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) t0_pos.le)

lemma Quiet.tempo (h : Quiet t) : (tempo false t)⁻¹ = ‖t0‖ :=
  (inv_inv _).trans h.norm_eq

section
omit [FarApart]
variable [MovingLoop] [Wind] [Room]

lemma Still.rest (h : Still t) : RestAt t ChargingGeometry.calm := Room.pause_calm h.late

lemma Still.r (h : Still t) (z) : r (t, z) = r (ChargingGeometry.calm, z) :=
  congrArg Prod.fst (h.rest.Y z)

end

/-! ### Room for interpolation at quiet times -/

section Interp

omit [Params] [FarApart] in
private lemma near_step {R : ℝ} {x y v s : 𝓡}
    (hy : ‖y - x‖ < R) (hv : ‖v‖ ≤ R) (hs : ‖s‖ < 1) :
    ‖y + s • v - x‖ < R := by
  rw [add_sub_right_comm]
  refine um_add_lt hy ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt hy) hs)

omit [Params] [FarApart] in
-- q can be taken toward the longer side, one-sided.
private lemma q_step : JetStep qBand.dom {v | ‖v‖ ≤ 1} := by
  apply JetStep.of_ordConnected qBand.ordConnected
  exact fun _ hv => ⟨_, qBand.lo_mem, _, qBand.hi_mem, le_trans hv
    (norm_one (α := 𝓡) ▸ norm_mono zero_le_one (by norm_num : (1 : 𝓡) ≤ 4 - 1 / 2))⟩

variable [MovingLoop]

private lemma quiet_horiz {x y} (hx : Quiet x.1) (hy : horizNear false x y) : Quiet y.1 :=
  hx.of_near (hy.1.trans_eq hx.tempo)

omit [Params] [FarApart] in
private lemma horiz_step {x y v} (hy : horizNear false x y) (hv : v ∈ horizCap false x)
    (hs : ‖s‖ < 1) : horizNear false x (y + s • v) :=
  ⟨near_step hy.1 hv.1 hs, near_step hy.2 hv.2 hs⟩

private lemma plain_step {r : ℝ} {x : PlainPt} (hx : Quiet x.1.1.1) (hr : 1 ≤ r) :
    JetStep {y | y ∈ plain.dom ∧ plainNear false r x y} (plainCap false r x) := by
  rintro y ⟨hy, hn⟩ v hv p hp hp'
  obtain ⟨t, ht, hs⟩ := q_step y.2 hy.2 v.2
    (le_trans hv.2 (inv_le_one_of_one_le₀ hr)) p hp hp'
  refine ⟨t, ht, fun s h => ?_⟩
  have small : ‖s‖ < 1 := (dc_norm_step h).trans_lt (ht.trans_lt hp')
  have hz := horiz_step hn.1.1 hv.1.1 small
  have hm : (y + s • v).1.2 ∈ yBand.dom :=
    yBand.tile.step hy.1.2 hv.1.2 small.le
  exact ⟨⟨⟨⟨(quiet_horiz hx hz).mem, trivial⟩, hm⟩, hs s h⟩,
    ⟨hz, near_step hn.1.2 hv.1.2 small⟩, near_step hn.2 hv.2 small⟩

lemma quiet_plain {r} {x y} (hx : Quiet x.1.1.1) (hy : plainNear false r x y) :
    Quiet y.1.1.1 :=
  quiet_horiz hx hy.1.1

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

lemma interp_horiz {f : SkinPt → E} (hf : RegularOn f skin.dom)
    {x} (hx : Quiet x.1) {A B : ℝ}
    (h : ∀ y, Quiet y.1 → horizNear false x y →
      JetBound (horizCap false y) f y B ∧ ‖f y‖ ≤ A) :
    JetBound (horizCap false x) f x A := by
  have hs : JetThick {y | horizNear false x y} (horizCap false x) :=
    fun _ hy _ hv _ ht => horiz_step hy hv ht
  refine hf.interp skin.isOpen (fun _ hy => ⟨(quiet_horiz hx hy).mem, trivial⟩) hs.step ?_
    (fun y hy => (h y (quiet_horiz hx hy) hy).2) x
    (horizNear_self ⟨hx.mem, trivial⟩) (B := B)
  intro y hy
  rw [← horizNear.cap_eq hy ⟨hx.mem, trivial⟩]
  exact (h y (quiet_horiz hx hy) hy).1

lemma interp_plain {f : PlainPt → E} (hf : RegularOn f plain.dom)
    {r} (hr : 1 ≤ r) {x} (hx : x ∈ plain.dom) (hq : Quiet x.1.1.1) {A B : ℝ}
    (h : ∀ y ∈ plain.dom, Quiet y.1.1.1 → plainNear false r x y →
      JetBound (plainCap false r y) f y B ∧ ‖f y‖ ≤ A) :
    JetBound (plainCap false r x) f x A := by
  refine hf.interp plain.isOpen (fun _ hy => hy.1) (plain_step hq hr) ?_
    (fun y hy => (h y hy.1 (quiet_plain hq hy.2) hy.2).2) x ⟨hx, plainNear_self hx hr⟩ (B := B)
  intro y hy
  rw [← hy.2.cap_eq hx]
  exact (h y hy.1 (quiet_plain hq hy.2) hy.2).1

end Interp

/-- Gain a quiet-window factor for the slower skins. -/
lemma skin_slow_diff [MovingLoop] [Wind] [Room] {f : Skin} (hf : Silk true f)
    (hs : Quiet s) (ht : Quiet t) (z : 𝓡) :
    ‖f (t, z) - f (s, z)‖ ≤ ‖t0‖ * ‖f‖ := by
  have m (u) (hu : u ∈ uIcc s t) : (u, z) ∈ skin.dom :=
    ⟨hours.ordConnected.uIcc_subset hs.mem ht.mem hu, trivial⟩
  have i := f.reg.comp (RegularOn.id.prod (.const z)) m
  refine (i.ni.norm_sub_le' (f' := fun u => TrigonometricField.dt f (u, z)) ?_ ?_).trans
    (mul_le_mul_of_nonneg_right (ht.diff hs) (norm_nonneg _))
  · intro u hu
    exact (f.along ((hasDerivAt_id' u).prodMk (hasDerivAt_const u z))
      (m u hu)).hasDerivWithinAt
  · intro u hu
    simpa only [tempo, ite_true, mul_one] using
      hf.dt_bound (m u hu) (fun _ _ _ => TrigonometricField.norm_apply_le _ _)

end Quiet

end HarmonicTransfer.Seam
end

/-! ### Launch clock -/

public noncomputable section
namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField CylinderEvolution Slot
variable [Scale] [Params] {t : 𝓡}

private lemma duration_scale : duration * hStar = t0 := by
  rw [duration_eq, div_mul_cancel₀ _ hStar_pos.ne']

private lemma quiet_slot [FarApart] (ht : ‖t‖ ≤ ‖duration‖)
    (hlo : t ≤ -(3 * duration / 4)) : Quiet (slot t) := by
  have h : 1 - slot t = -t * hStar := by simp [slot]
  apply quiet_of_le
  · rw [h, norm_mul, norm_neg, ← duration_scale, norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  rw [h, ← duration_scale, ← mul_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [neg_neg] using neg_le_neg hlo) hStar_pos.le

private def anchor : Brake ‖duration‖ where
  atRest := -(3 * duration / 4)
  neg := neg_neg_of_pos (div_pos (mul_pos (by norm_num) duration_pos) (by norm_num))
  size := by rw [norm_neg, norm_div, norm_mul, norm_ofNat_col, norm_ofNat_col, div_one, one_mul]

/-- Flight-to-flight clock into the quiet window, identity on the launch patch. -/
def rewind := anchor.clock

lemma regular_rewind : Regular rewind := anchor.reg

lemma rewind_launch (ht : t ≤ covered) : rewind t = t := by
  refine anchor.live (ht.trans ?_)
  change -(0.85 * duration) ≤ 1.005 * -(3 * duration / 4)
  rw [mul_neg, mul_div_right_comm (3 : 𝓡), ← mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) duration_pos.le)

variable [FarApart]

lemma rewind_mem (ht : t ∈ win.tile.dom) : rewind t ∈ win.tile.dom := by
  refine anchor.mem win.ordConnected (win.sub ⟨?_, ?_⟩) ht
  · change -(1.15 * duration) ≤ -(3 * duration / 4)
    rw [mul_div_right_comm]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) duration_pos.le)
  · apply neg_le_neg_iff.mp
    exact (col_lt (neg_nonneg.mpr anchor.neg.le) (by
      rw [norm_neg, norm_neg, anchor.size]
      exact norm_stop.trans_lt duration_large)).le

lemma rewind_quiet (ht : t ∈ win.tile.dom) : Quiet (slot (rewind t)) :=
  quiet_slot (win_bounds (rewind_mem ht)).2.2 (anchor.le t)

lemma quiet_launch (ht : t ∈ win.tile.dom) (hlt : t < covered) : Quiet (slot t) :=
  rewind_launch hlt.le ▸ rewind_quiet ht

lemma rewind_map (ht : t ∈ win.tile.dom) {r} (hle : r ≤ ‖duration‖) :
    PositiveOrderJetBound {v | ‖v‖ ≤ r} rewind t {v | ‖v‖ ≤ r} :=
  anchor.map (win_bounds ht).2.2 hle

lemma Quiet.zeta (ht : t ∈ win.tile.dom) : Quiet (slot (CylinderEvolution.zeta t)) :=
  quiet_launch (zeta_mem ht) ((zeta_lt_hold _).trans hold_lt_covered)

end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
