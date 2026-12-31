module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Accurate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Transfer
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.MeterCompare
import OAI.NumberTheory.Langlands.BudgetImage

/-!
# Rate bound from accurate meters
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open FundamentalCurve Forms Pairing ED

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} [Points k] [Points.HeightAPI k]
variable {m : Metering K} {b : Bunch K.G.Z n}

public lemma FundamentalCurve.Pairing.Metering.Valid.q_pose_le [NeZero n]
    (h : m.Valid) (p : K.Pose n) (x : K.Raw b) :
    K.q b p (K.total b x) ≤ ‖(m.marking b).point x‖^2 * K.weight p := by
  let seq : ℕ → K.Pose n := fun _ => p
  have h₁ := h.toValid.fixed b p
  have h₂ := h.toValid.reading b seq
  have := h.regular
  have : K.meter.Carries K.meter.height := h.total
  have hs : (K.fixed b p).Scales K.meter.height (K.reading b seq) K.meter.height (K.weight p) :=
    h₁.scales_of_eq h₂ (K.weight_pos p).le tendsto_const_nhds fun _ _ _ _ _ =>
      (div_one _).trans (mul_div_cancel₀ _ (K.weight_pos p).ne').symm
  rw [mul_comm, Kit.q, hs.q h₁ h₂]
  exact mul_le_mul_of_nonneg_left (h.q_le _ x) (K.weight_pos p).le

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open Forms
variable [Points B.k] [AddCommMonoid P] [LE P]
variable {d : Desk L ι J K b P} {m : Metering K} {ℓ : L.H.TorsionLength}
open ED
variable [Points.HeightAPI B.k] [Division] [Algebra K0 B.k] [Points.FramesAPI B.k] [NeZero n]

public theorem Accurate.powered {s} (h : d.Accurate m ℓ) (hw : Weaving d.back s) :
    d.Powered (m.marking b) s ℓ where
  toReady := h.toReady
  tariff := h.tariff
  regular := h.regular
  carries := h.carries
  weaving := hw
  rates := by
    intro X e _ t hx _ f a hf v hv j W x
    let i := d.pick j
    let pose := d.pose i
    let r := Reading.fixed (t.act i)
    let r' := K.fixed b pose
    have hr' := h.meter.toValid.fixed b pose
    have := h.meter.regular
    have : K.meter.Carries K.meter.height := h.meter.total
    have := h.regular hx
    have := h.carries hx
    have hr : r.OK (spoolMeter X) := Reading.ok_fixed fun c =>
      (h.embeds hf.placed).rat.mp ((hf.eval i c) ▸ hr'.rat 0 (a c))
    have he : r.post f = r'.comp a := by
      change Reading.mk _ (fun _ => f.comp (t.act i)) =
        Reading.mk _ (fun _ => (d.eval i).comp a)
      rw [show f.comp (t.act i) = _ from
        AlgHom.ext (φ₂ := (d.eval i).comp a) (fun c => (hf.eval i c).symm)]
      rfl
    rw [← hr.beta_post (hr.post (h.embeds hf.placed))
      (fee' := K.meter.height) (fun _ => (h.embeds hf.placed).height),
      he, hr'.beta_comp, ← Trop.System.term_map, ← Framed.system_map]
    have hm := h.meter.q_pose_le pose (v x)
    rw [hv, Kit.q, hr'.q_lift ((t.p.map a).lift_system W x),
      map_rat_smul, Rat.smul_def] at hm
    norm_num at hm
    rw [one_div] at hm
    rw [mul_assoc]
    exact (inv_mul_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
