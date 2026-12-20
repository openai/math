module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Closed
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb

/-!
# Large charge as quadratic penalty

Up to an elementary correction and rescaling, energy after charging a flag
is the supremum of degree with a squared-distance penalty centered on that flag.
Asymptotically recovers upper semicontinuous degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {d : Deg L ℝ} {x y : F L} {b s t : ℝ}

def penalty (d : Deg L ℝ) (x : F L) (t : ℝ) : ℝ :=
  ((d.charge x t).s - t ^ 2 * size x ^ 2 / 2) / t

lemma EBase.obj_penalty (h : d.EBase) (x) (hy : d.Adm y) (ht : 0 ≤ t) :
    (d.charge x t).obj (dil t y) =
      t ^ 2 * size x ^ 2 / 2 + t * (d.fd y - t * dist x y ^ 2 / 2) := by
  rw [obj, (h.adm_dil hy t).fd_charge, h.fd_dil ht, pair_dil_right ht,
    size_dil ht, smul_eq_mul, smul_eq_mul, pair]
  ring

namespace EFin
variable (h : d.EFin)
include h

lemma le_penalty (x) (hy : d.Adm y) (ht : 0 < t) :
    d.fd y - t * dist x y ^ 2 / 2 ≤ d.penalty x t := by
  rw [penalty, le_div_iff₀ ht, mul_comm _ t, le_sub_iff_add_le', ← h.obj_penalty x hy ht.le]
  exact (h.charge x ht.le).obj_le ((h.adm_dil hy t).charge ..)

lemma fd_le_penalty (hx : d.Adm x) (ht : 0 < t) : d.fd x ≤ d.penalty x t := by
  simpa using h.le_penalty x hx ht

lemma penalty_le (ht : 0 < t)
    (hb : ∀ y, d.FinReg y → d.fd y - t * dist x y ^ 2 / 2 ≤ b) :
    d.penalty x t ≤ b := by
  rw [penalty, div_le_iff₀ ht, sub_le_iff_le_add', mul_comm b t,
    (h.charge x ht.le).s_le_iff]
  intro y hy
  have hz := ((finReg_charge ..).mp hy).dil t⁻¹
  have hid : dil t (dil t⁻¹ y) = y := by
    rw [dil_dil ht.le (inv_nonneg.mpr ht.le), mul_inv_cancel₀ ht.ne']
    simp
  rw [← hid, h.obj_penalty x (h.adm hz) ht.le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _ hz) ht.le)

lemma penalty_antitone (x) (hs : 0 < s) (hst : s ≤ t) : d.penalty x t ≤ d.penalty x s :=
  h.penalty_le (hs.trans_le hst) fun y hy =>
    le_trans (by gcongr) (h.le_penalty x (h.adm hy) hs)

lemma eventually_penalty_le (hl : ∀ᶠ y in 𝓝 x, d.FinReg y → d.fd y ≤ b) :
    ∀ᶠ t in atTop, d.penalty x t ≤ b := by
  obtain ⟨r, hr, hl⟩ := Metric.eventually_nhds_iff.mp hl
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (1 + 2 * (d.penalty x 1 - b) / r^2)] with t ht ht'
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  refine h.penalty_le ht0 (fun y hy => ?_)
  rcases lt_or_ge (dist x y) r with hh|hh
  · exact (sub_le_self _ (by positivity)).trans (hl (dist_comm y x ▸ hh) hy)
  have he : 2 * (d.penalty x 1 - b) ≤ (t-1) * r^2 :=
    (div_le_iff₀ (sq_pos_of_pos hr)).mp (by linarith)
  have he' : 2 * (d.penalty x 1 - b) ≤ (t-1) * dist x y^2 :=
    he.trans (mul_le_mul_of_nonneg_left (by gcongr) (by linarith))
  linarith [h.le_penalty x (h.adm hy) zero_lt_one]

lemma tendsto_penalty_of_usc (hx : d.Adm x)
    (hl : ∀ b > d.fd x, ∀ᶠ y in 𝓝 x, d.FinReg y → d.fd y ≤ b) :
    Tendsto (d.penalty x) atTop (𝓝 (d.fd x)) :=
  tendsto_order.mpr
    ⟨fun a ha => (eventually_gt_atTop _).mono fun t ht => ha.trans_le (h.fd_le_penalty hx ht),
     fun b hb => by
      obtain ⟨c, hc, hc'⟩ := exists_between hb
      exact (h.eventually_penalty_le (hl c hc)).mono fun _ ht => ht.trans_lt hc'⟩

lemma eventually_fd_lt_of_penalty (ht : 0 < t) (hb : d.penalty x t < b) :
    ∀ᶠ y in 𝓝 x, d.Adm y → d.fd y < b := by
  have hc : Continuous (fun y => d.penalty x t + t * dist x y ^ 2 / 2) := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds (a := b) (by simpa))] with y hy ha
  exact (sub_le_iff_le_add.mp (h.le_penalty x ha ht)).trans_lt hy

end EFin

namespace EGood
variable (h : d.EGood)
include h

lemma tendsto_penalty (hx : d.Adm x) : Tendsto (d.penalty x) atTop (𝓝 (d.fd x)) :=
  h.tendsto_penalty_of_usc hx fun _ hb =>
    (h.eventually_fd_lt hb).mono fun _ hy ha => (hy (h.adm ha)).le

lemma iff_penalty :
    d.Adm x ∧ b ≤ d.fd x ↔ ∀ t > 0, b ≤ d.penalty x t := by
  refine ⟨fun hh _ ht => hh.2.trans (h.fd_le_penalty hh.1 ht), fun hp => ?_⟩
  by_cases ha : d.Adm x
  · exact ⟨ha, ge_of_tendsto (h.tendsto_penalty ha) ((eventually_gt_atTop _).mono hp)⟩
  obtain ⟨c, hc⟩ := exists_lt b
  have he := (h.closed_superlevel c).isOpen_compl.eventually_mem
    (show x ∉ {x | d.Adm x ∧ c ≤ d.fd x} from fun h => ha h.1)
  have he' : ∀ᶠ t in atTop, d.penalty x t ≤ c :=
    h.eventually_penalty_le (he.mono fun _ hy hh =>
      le_of_not_gt fun ht => hy ⟨h.adm hh, ht.le⟩)
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and he').exists
  exact (hc.not_ge ((hp t ht).trans ht')).elim

end EGood

end OAI.NumberTheory.BSD.RADCOM.Deg
