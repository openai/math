module
public import OAI.NumberTheory.BSD.C04.G.B.Base
import OAI.NumberTheory.BSD.C04.G.B.Order

/-!
# Lower control and order

From ranks and `NegTail`, `MaxTail`: the numerical two-test inequality,
negative part estimate, and integrated order when the lower input is split.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open HeckeWeil.AR ShaFiniteness MeasureTheory Set Filter Topology

section Stats

variable {L : Type*} [RankLat L] (x y : F L) {a b : ℝ}

lemma len_cut_restr (C : L) (t) :
    len (cut (restr C x) t) = len (C ⊓ cut x t) := by
  rw [cut_restr, len_Iic]
  rfl

lemma gap_slice (h : a ≤ b) :
    gap (x ⊓ anchor b) (anchor a) = ∫ t in a..b, len (cut x t) := by
  rw [intervalIntegral.integral_of_le h,
    ← integral_indicator measurableSet_Ioc, ← integral_gap_cut]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [cut_inf, cut_anchor, cut_anchor]
  rcases le_or_gt t a with l|l
  · rw [ite_eq_left l, gap_of_le le_top, indicator_of_notMem (fun ht => l.not_gt ht.1)]
  rw [ite_eq_right (not_le.mpr l), gap_eq, inf_bot_eq, len_bot, sub_zero]
  split
  · rename_i e
    rw [indicator_of_mem (show t ∈ Ioc a b from ⟨l,e⟩), inf_top_eq]
  · rename_i e
    rw [indicator_of_notMem (fun ht => e ht.2), inf_bot_eq, len_bot]

lemma tail_antitone : Antitone (fun t => len (cut x t)) :=
  fun _ _ h => len_mono (antitone_cut _ h)

lemma gap_cut_le (h : a ≤ b) :
    (b - a) * gap (cut x b) (cut y a) ≤ gap x y := by
  rw [← integral_gap_cut]
  calc
    _ = ∫ _ in a..b, gap (cut x b) (cut y a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ t in a..b, gap (cut x t) (cut y t) :=
      intervalIntegral.integral_mono_on h intervalIntegrable_const
        ((integrable_gap_cut ..).intervalIntegrable) fun _ ht =>
          gap_mono (antitone_cut _ ht.2) (antitone_cut _ ht.1)
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le h]
      exact setIntegral_le_integral (integrable_gap_cut ..) (.of_forall fun _ => gap_nonneg ..)

lemma deficit_le (hb : 0 ≤ b) :
    (∫ t in -b..b, total L - max (len (cut x t)) (len (cut y t))) ≤
      total L * b - (len (x ⊓ 0) + gap (y ⊓ anchor b) 0) := by
  let k t := max (len (cut x t)) (len (cut y t))
  have ka : Antitone k := fun _ _ h => max_le_max (tail_antitone x h) (tail_antitone y h)
  have left : gap (x ⊓ 0) (anchor (-b)) ≤ ∫ t in -b..0, k t := by
    rw [← anchor_zero, gap_slice x (neg_nonpos.mpr hb)]
    exact intervalIntegral.integral_mono_on (neg_nonpos.mpr hb)
      ((tail_antitone _).intervalIntegrable) ka.intervalIntegrable fun _ _ => le_max_left ..
  have right : gap (y ⊓ anchor b) 0 ≤ ∫ t in 0..b, k t := by
    rw [← anchor_zero, gap_slice y hb]
    exact intervalIntegral.integral_mono_on hb
      ((tail_antitone _).intervalIntegrable) ka.intervalIntegrable fun _ _ => le_max_right ..
  change (∫ t in -b..b, total L - k t) ≤ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const ka.intervalIntegrable,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0) ka.intervalIntegrable
        ka.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul]
  have h := len_mono (inf_le_right (a := x ⊓ 0) (b := anchor (-b)))
  rw [len_anchor, rate_F] at h
  rw [gap_eq] at left
  linarith only [left,right,h]

end Stats

variable {N I : Type*} {L : N → Type*} {M : I → Type*}
variable [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]
variable (u : Ultrafilter I) (π : I → N)
variable (H : ∀ i, F (L (π i)) → F (M i)) (C : ∀ i, M i)
variable (r : I → ℝ) (z : ℝ)

structure LowData : Prop where
  tot : ∀ᶠ i in u, total (L (π i)) = 1
  lift : ∀ᶠ i in u, IsLift (H i)
  pos : ∀ᶠ i in u, 0 < r i
  ratio : Tendsto (fun i => len (C i) / r i) u (𝓝 (Real.exp (-z)))
  neg : NegTail u π H C r
  max : MaxTail u π H C r z

variable {u π H C r z}

namespace LowData

variable (d : LowData u π H C r z)
include d

lemma len_pos : ∀ᶠ i in u, 0 < len (C i) := by
  filter_upwards [d.ratio.eventually (lt_mem_nhds (Real.exp_pos _)), d.pos] with i hi hp
  exact (div_pos_iff_of_pos_right hp).mp hi

lemma ratio' : Tendsto (fun i => r i / len (C i)) u (𝓝 (Real.exp (-z))⁻¹) := by
  simpa only [inv_div] using d.ratio.inv₀ (Real.exp_ne_zero _)

lemma small {w : I → ℝ} (nn : ∀ i, 0 ≤ w i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, w i ≤ ε * r i) :
    Tendsto (fun i => w i / len (C i)) u (𝓝 0) := by
  have l : Tendsto (fun i => w i / r i) u (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [d.pos, h _ (half_pos hε)] with i hp hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (nn i) hp.le)]
    exact ((div_le_iff₀ hp).mpr hi).trans_lt (half_lt_self hε)
  have p := l.mul d.ratio'
  rw [zero_mul] at p
  apply p.congr'
  filter_upwards [d.pos] with i hp
  exact div_mul_div_cancel₀ hp.ne'

lemma order {f g : ∀ n, F (L n)} {a b : ℝ}
    (ab : a < b)
    (hf : ∀ᶠ i in u, anchor a ≤ f (π i))
    (hg : ∀ᶠ i in u, g (π i) ≤ anchor b)
    (hs : ∀ᶠ i in u, Split (f (π i)))
    (hle : ∀ᶠ i in u, f (π i) ≤ g (π i)) :
    Tendsto (fun i => gap (restr (C i) (H i (f (π i)))) (restr (C i) (H i (g (π i))))
      / len (C i)) u (𝓝 0) := by
  apply d.small (fun _ => gap_nonneg ..)
  intro ε hε
  have tp := sub_pos.mpr ab
  filter_upwards [hf,hg,hs,hle,d.lift,d.neg 0 1 zero_le_one _ (div_pos hε tp)]
    with i xa yb s le hl k
  rw [anchor_zero] at k
  have bound := order_gap_le hl (C i) _ (fun U => k _ (inCap_ind (X := F _) U)) s le xa yb ab.le
  rwa [← mul_assoc, mul_div_cancel₀ _ tp.ne'] at bound

lemma low : RestrictionLow u π H C where
  below f a b hf := by
    apply d.small (fun _ => gap_nonneg ..)
    intro ε hε
    filter_upwards [hf, d.neg a (a ⊔ b) le_sup_left ε hε] with i h k
    exact k _ (h.mono le_rfl le_sup_right)
  two f g b hb hf hg ε hε := by
    let B := b ⊔ 1
    have hB : b ≤ B := le_sup_left
    let Z := Real.exp (-z)
    have zp : 0 < Z := Real.exp_pos _
    let δ := ε/2 * Z
    have loss : ∀ᶠ i in u,
        |1 - r i / len (C i) * Z| * (2 * B) + r i / len (C i) * δ < ε := by
      apply (((tendsto_const_nhds.sub (d.ratio'.mul_const Z)).abs.mul_const _).add
        (d.ratio'.mul_const δ)).eventually (p := fun x => x < ε)
      apply gt_mem_nhds
      change |1 - Z⁻¹ * Z| * _ + Z⁻¹ * (ε/2 * Z) < ε
      rw [inv_mul_cancel₀ zp.ne', sub_self, abs_zero, zero_mul, zero_add,
        mul_comm _ Z, ← mul_assoc, inv_mul_cancel₀ zp.ne', one_mul]
      exact half_lt_self hε
    have bound := d.max f g B le_sup_right ((hf.and hg).mono fun i h =>
      ⟨h.1.mono (neg_le_neg hB) hB, h.2.mono (neg_le_neg hB) hB⟩)
      δ (mul_pos (half_pos hε) zp)
    filter_upwards [d.tot,d.len_pos,hf,hg,loss,bound] with i tot pos f' g' loss bound
    have h := deficit_le (restr (C i) (H i (f (π i)))) (restr (C i) (H i (g (π i))))
      (hb.le.trans hB)
    simp only [total_Iic, len_cut_restr] at h
    let l := len (f (π i) ⊔ g (π i))
    have low := len_mono (f'.1.trans (le_sup_left (b := g (π i))))
    have high := len_mono (sup_le f'.2 g'.2)
    rw [len_anchor, rate_F, tot] at low high
    calc
      _ ≤ B - r i / len (C i) * (Z * (B - l) - δ) := by
        rw [div_le_iff₀ pos, sub_mul, mul_right_comm (_ / _) _ (len _),
          div_mul_cancel₀ _ pos.ne', mul_comm B]
        apply le_trans _ (le_sub_comm.mp (bound.trans h))
        exact add_le_add le_rfl (gap_mono (inf_le_inf le_rfl (anchor_mono hB)) le_rfl)
      _ = l + ((1 - r i / len (C i) * Z) * (B - l) + r i / len (C i) * δ) := by ring
      _ ≤ l + ε := by
        refine add_le_add le_rfl (le_trans (add_le_add ?_ le_rfl) loss.le)
        exact mul_le_mul (le_abs_self _) (by unfold l; linarith only [low, hB])
          (by unfold l; linarith only [high, hB]) (abs_nonneg _)

end LowData
end OAI.NumberTheory.BSD.C04.G
