module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Shadow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Tempo

/-!
# Verification due to the bank solver

Connecting the estimates on the vacuum family (including continued
branches) through to estimates in actual physical coordinates.

* `Safe` is the joint family hypothesis; `Calf` witnesses a good
  physical vacuum after spacing restoration.
* `Sharp` is the extra flux bound on the jump data, giving physical
  gradient control.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cavity

open Analysis.AsymptoticField Set Gap LayerCharging LayerCharging.BankJump
open scoped FastPack

variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Reference]

/-- Joint collar vacuum prepared by the jump solver, before any
incorporation of bank displacement. -/
structure Safe (slow : Bool) (R : ℝ) (B : Set Gap.Panel) (a : 𝓡 → Offer) : Prop where
  pos : 0 < R
  times : Gap.Window B
  sub : B ⊆ window R
  joint : Joint slow R B (family a)
  valid {p} : p ∈ B → Valid slow (a p.2)

def Sharp (B : Set Gap.Panel) (a : 𝓡 → Offer) : Prop :=
  ∀ p ∈ B, Strong (a p.2) p.1

abbrev Calf (B : Set Gap.Panel) (a : 𝓡 → Offer) :=
  Restored B (family a)

theorem safe [LayerCharging.BankJump] [RefGood] {s R B a} {c : 𝓡} (ht : Gap.Window B)
    (hs : B ⊆ window R) (hR : 0 < R) (hc : R < ‖c‖)
    (hd : Disc (fun z => a (c * z)))
    (hv : ∀ z, ‖z‖ < ‖c‖ → Valid s (a z)) :
    Safe s R B a where
  pos := hR
  times := ht
  sub := hs
  joint := RefGood.joint hR hc hd hv hs
  valid hp := hv _ (lt_of_le_of_lt (hs hp).2 hc)

/-- Bore and far-field. -/
def Clear (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  (∀ u, max ‖x 0‖ ‖x 1‖ < ‖MovingLoop.r (t, u)‖) ∨ 1 < ‖x‖

end HarmonicTransfer.Cavity

/-!
## Safety statement on the Prelude

That the prelude is from a verified jump solver family with
sharp flux estimate, and has the restored exterior.
-/

namespace HarmonicTransfer.ChamberSolution

open scoped FastPack
open Analysis.AsymptoticField ThroughLayer Cavity

variable [Scale] [Capacity] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Reference] [Prelude]

/-- Certificate that the prelude archive has the vacuum data from a
sharp joint solver family and its restored exterior. Distinguishes
original vacuum (also specified to have the rigidity property here)
and restored exterior. -/
class PreludeSafety : Prop where
  good {p : Prompt} : p.OK → ∃ a, Safe false Slot.sigWorking (base first) a ∧
    Calf (base first) a (Prelude.reel p).offset (Prelude.exterior p) ∧
    (Prelude.reel p).branch = (family a).2 ∧
    (Prelude.reel p).vac = (family a).1 ∧ Sharp (base first) a
  rig_vac (t) : t ∈ first → ∀ x, exterior t x →
    RigOn (fun s : Prompt × 𝓡 => (Prelude.reel s.1 s.2).vac t x) (promptSet ×ˢ disk)

end HarmonicTransfer.ChamberSolution

end

/-!
## Verifying the vacuum estimates after restoration

Disk: the restored vacuum's unit spatial caps imply
mildness (the small velocity-gradient bound). Neck:
the restoration displacement is zero, and we already
have mildness (with sharp flux estimate). Then in both
cases mildness passes through the final refill into the layer,
using the two continued branches.

For decay and the bore, just check there is clearance and
the velocity there doesn't change at all.
-/

noncomputable section
namespace HarmonicTransfer.Cavity.Safe

open Analysis.AsymptoticField Set Filter Metric MovingLoop Room Gap
open scoped Topology FastCol

variable [Scale]

omit [Scale] in
theorem fee_le : fee ≤ scalePowerNorm 1 :=
  Real.exp_le_exp.mpr (by norm_num [Ex.N])

theorem amp_le (t) : psiAmp t ≤ scalePowerNorm 1 := by
  unfold psiAmp
  split
  · exact fee_le
  · exact le_rfl

variable [Params] [FarApart] [MovingLoop] [Wind] [Room]

omit [FarApart] [Params] [Room] in
theorem outside_iff {B p x} :
    (p, x) ∈ (reference B).outside 0 ↔ p ∈ B ∧ exterior p.1 x := by
  change (p ∈ B ∧ ∀ z, Gap.chart (p, coord z 0) ≠ x) ↔ _
  simp only [center_chart, exterior]

def rad (R : ℝ) := min R (min ‖Slot.t0‖ ‖Slot.rStar‖)

omit [FarApart] [MovingLoop] [Wind] [Room] in
theorem rad_pos {R} (h : 0 < R) : 0 < rad R :=
  lt_min h (lt_min (norm_pos_iff.mpr Slot.t0_pos.ne') (norm_pos_iff.mpr Slot.rStar_pos.ne'))

variable [Reference] {s : Bool} {R : ℝ} {B : Set Gap.Panel}
  {a : 𝓡 → LayerCharging.Offer} {p : Gap.Panel} {x : AsymptoticVector3}

variable (W : Safe s R B a)
include W

omit [Room] in
theorem ctl (hp : p ∈ B) {d : Gap.Panel} (hd : ‖d‖ ≤ rad R) : d ∈ control s R p.1 := by
  have hi := one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (LayerCharging.tempo_one_le (slow := s) (W.sub hp).1))
    (LayerCharging.tempo_le (W.sub hp).1)
  rw [one_div, one_div, inv_inv] at hi
  obtain ⟨hr, ht, _⟩ : ‖d‖ ≤ R ∧ ‖d‖ ≤ ‖Slot.t0‖ ∧ _ := by
    simpa only [rad, le_min_iff] using hd
  exact ⟨(norm_fst_le d).trans (ht.trans hi), (norm_snd_le d).trans hr⟩

omit [Room] in
theorem tame (hp : p ∈ B) (hx : exterior p.1 x) {w}
    (hw : 0 < w) (hb : ∀ y, w ≤ ‖r (p.1, y)‖)
    {P} (hP : P ⊆ physCap s R p.1 w) :
    Tame P (family a).1 (p, x) := by
  have hh := le_max_left 1 ‖x‖
  have hf := W.joint.phi hp hx hw hb
  have hg := (W.joint.vel hp hx hw hb).mono
    (div_le_self (Real.exp_nonneg _) (one_le_pow₀ hh))
  refine ⟨((hf.prod hg).mono (max_le ?_ fee_le)).mono_set hP, hg.mono_set hP⟩
  have ha : 0 ≤ psiAmp p.1 := by unfold psiAmp; split <;> exact Real.exp_nonneg _
  exact (div_le_self ha hh).trans (amp_le _)

theorem disk (hx : (p, x) ∈ (reference B).outside 0) (hd : p.1 ≤ ChargingGeometry.join) :
    Tame (prism (rad R)) (family a).1 (p, x) := by
  obtain ⟨hp, hx⟩ := outside_iff.mp hx
  apply tame W hp hx zero_lt_one (fun y => (r_disk (p := (p.1, y)) hd).ge)
  intro d h
  exact ⟨ctl W hp h.1, h.2, (norm_le_pi_norm _ _).trans h.2, (norm_le_pi_norm _ _).trans h.2⟩

public theorem good : (reference B).Good (family a) where
  physical := W.joint.physical.mono (fun ⟨_, _⟩ h => outside_iff.mp h)
  branch i := (W.joint.branch i).mono tube_sub
  per i {_ _ _} hx hy := W.joint.per i hx.1 (tube_sub hx).2 (tube_sub hy).2
  agree hs := W.joint.agree hs.1 (tube_iff.mp hs).2

theorem store : Store B (family a) (rad R) where
  pos := rad_pos W.pos
  good := good W
  physical := by
    rintro ⟨p, x⟩ hx
    obtain ⟨hp, hx⟩ := outside_iff.mp hx
    refine (tame W hp hx (norm_pos_iff.mpr Slot.rStar_pos.ne')
      (fun _ => r_lower _) ?_).pair
    intro d hd
    have h := mem_closedBall_zero_iff.mp hd
    have h₂ : ‖d.2‖ ≤ ‖Slot.rStar‖ :=
      (norm_snd_le d).trans (h.trans ((min_le_right ..).trans (min_le_right ..)))
    exact ⟨ctl W hp ((norm_fst_le d).trans h), h₂.trans ((r_lower p).trans (r_upper p)),
      (norm_le_pi_norm _ _).trans h₂, (norm_le_pi_norm _ _).trans h₂⟩
  physical_disk := disk W
  branch i := W.joint.branch i
  branch_disk := by
    rintro i ⟨p, x⟩ ⟨hp, hx⟩ hd
    have hf := W.joint.tube_phi i hp hx
    have hg := W.joint.tube_vel i hp hx
    have h : Gap.chartPrism (rad R) (p, x) ⊆ tubeCap s R p.1 (x 0) := by
      rintro d ⟨hp', hx', hg'⟩
      exact ⟨ctl W hp hp', hg', (norm_le_pi_norm _ _).trans hx',
        (norm_le_pi_norm _ _).trans (hx'.trans (r_disk (p := (p.1, x 0)) hd).ge)⟩
    exact ⟨((hf.prod hg).mono (max_le (amp_le _) fee_le)).mono_set h, hg.mono_set h⟩
  per i {_ _ _} hx hy := W.joint.per i hx.1 hx.2 hy.2
  jump {p} hp hd z := by
    rw [div_eq_mul_inv]
    simpa only [weight, ite_eq_left hd] using W.joint.jump_vel hp z

/-- Application of vacuum restoration. -/
public theorem calf {H} (D : Drift B (family a) H) :
    ∃ v, Calf B a H v :=
  restore W.times (store W) D

section
omit W [FarApart] [Reference]

theorem clear_distance {t} (hx : Clear t x) (u) {y : AsymptoticVector3} (hy : ‖y‖ ≤ 1)
    (he : max ‖y 0‖ ‖y 1‖ = ‖r (t, u)‖) :
    ‖r (t, u)‖ ≤ ‖x - y‖ := by
  rcases hx with hx | hx
  · let P := fun y : AsymptoticVector3 => (y 0, y 1)
    have h : ‖P x‖ < ‖P y‖ := by rw [Prod.norm_def, Prod.norm_def]; exact (hx u).trans_eq he.symm
    have h₂ : ‖P (x - y)‖ = ‖r (t, u)‖ := by
      change ‖P x - P y‖ = _
      rw [um_sub_eq_right h, Prod.norm_def]
      exact he
    rw [← h₂, Prod.norm_def]
    exact max_le (norm_le_pi_norm (x - y) 0) (norm_le_pi_norm (x - y) 1)
  · rw [um_sub_eq_left (hy.trans_lt hx)]
    exact (r_upper _).trans hx.le

theorem distance {t} (hx : Clear t x) (z : Gap.Label) :
    ‖r (t, z.1)‖ ≤ ‖x - rev z.2 (MovingLoop.Y (t, z.1))‖ :=
  clear_distance hx _ ((rev_norm ..).trans_le (jet_Y _).norm) (radial_rev ..)

public theorem clear_ref {t} (hx : Clear t x) : exterior t x := by
  intro z e
  have h := (r_norm_pos _).trans_le (distance hx z)
  rw [e, sub_self, norm_zero] at h
  exact h.false

end

variable {H : Offset} {v : Water} (C : Calf B a H v)
include C

/-- On the bore and far field, nothing changes under restoration. -/
public theorem clear (hp : p ∈ B) (hx : Clear p.1 x) :
    (p, x) ∉ (moved B H).move '' (moved B H).tube ∧ v (p, x) = (family a).1 (p, x) := by
  constructor
  · rintro ⟨⟨q, y⟩, hs, e⟩
    change (q, Gap.chart _) = _ at e
    cases e
    obtain ⟨hy, he⟩ := Gap.range (wide_lt (moved_sub W.times C.drift hs))
    have h := (r_norm_pos _).trans_le (clear_distance hx _ hy he)
    rw [sub_self, norm_zero] at h
    exact h.false
  rcases le_total p.1 ChargingGeometry.join with ht | ht
  · refine C.far hp ht fun z => ?_
    rw [center_chart]
    refine lt_of_lt_of_le ?_ (distance hx z)
    rw [r_disk (p := (p.1, z.1)) ht]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  · exact C.neck hp ht _

omit C in
public theorem decay_ref : Decays B (family a).1 := by
  have h : Tendsto (fun x : AsymptoticVector3 => ‖x‖ ^ 2) (Bornology.cobounded _) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  intro p hp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (h.const_div_atTop fee))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with x hx
  have hv := W.joint.vel hp (clear_ref (Or.inr hx)) (norm_pos_iff.mpr Slot.rStar_pos.ne')
    (fun _ => r_lower _)
  rw [max_eq_right hx.le] at hv
  exact hv.norm

public theorem decay : Decays B v := by
  intro p hp
  apply (decay_ref W p hp).congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)] with x hx
  exact congrArg Prod.snd (clear W C hp (Or.inr hx)).2.symm

variable [LayerCharging.BankJump] [RefGood]

theorem mild_original (sharp : Sharp B a)
    (hx : (p, x) ∈ (moved B H).outside (tie H)) :
    MildAt fee Prod.snd v (p, x) := by
  apply mild_phys.mpr
  have hp := hx.1
  rcases le_total p.1 ChargingGeometry.join with hd | hn
  · -- Unit spatial caps in the disk.
    have h := C.disk hx hd
    have hm : PositiveOrderJetBound (closedBall 0 1) (fun y => (p, y)) x (prism 0) := by
      change PositiveOrderJetBound _ _ _ ({d | ‖d‖ ≤ _} ×ˢ {d | ‖d‖ ≤ 1})
      exact .prod (.const _ (by simp)) (.id (by simp) (fun _ hd => mem_closedBall_zero_iff.mp hd))
    have hj := h.comp hm
    refine ⟨h.norm, fun d => ?_⟩
    rw [mul_comm]
    simpa only [div_one, Function.comp_apply] using (hj.dirDerivWithin_ball zero_lt_one d).norm
  · -- In the neck we use actual identity of the fields on each slice.
    simp only [C.neck hp hn]
    have he : exterior p.1 x := by
      apply (outside_iff.mp (show (p, x) ∈ (reference B).outside 0 from ⟨hp, ?_⟩)).2
      intro z
      have h := hx.2 z
      rw [tie_neck W.times C.drift hp hn] at h
      exact h
    have h := W.joint.vel hp he (norm_pos_iff.mpr Slot.rStar_pos.ne') (fun _ => r_lower _)
    refine ⟨h.norm.trans (div_le_self (Real.exp_nonneg _)
      (one_le_pow₀ (le_max_left _ _))), ?_⟩
    exact (RefGood.gentle (W.valid hp) (W.sub hp).1 (sharp _ hp)).physical he

theorem mild_branch (sharp : Sharp B a) (i) (hx : (p, x) ∈ (moved B H).tube) :
    MildAt fee Gap.chart ((family a).2 i) (p, x) := by
  have hp := hx.1
  have hw := (moved_sub W.times C.drift hx).2
  have hv := W.joint.tube_vel i hp hw
  refine ⟨hv.norm, fun d => ?_⟩
  exact (RefGood.gentle (W.valid hp) (W.sub hp).1 (sharp _ hp)).branch i hw d

public theorem mild (sharp : Sharp B a) {cut w}
    (hc : (moved B H).Cut cut) (hr : (moved B H).Refilled (v, (family a).2) cut w)
    (p) (hp : p ∈ (moved B H).outside cut) :
    MildAt fee Prod.snd w p :=
  C.valid.mild C.good hc hr hp (mild_original W C sharp)
    (fun i _ hx _ => mild_branch W C sharp i hx)

end HarmonicTransfer.Cavity.Safe

end

end OAI.MathematicalPhysics.NavierStokes
