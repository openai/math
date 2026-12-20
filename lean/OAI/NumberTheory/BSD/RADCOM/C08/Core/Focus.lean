module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Bill
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Early
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Focus estimates

One thin focus works both unmasked and masked. Here the error bookkeeping
is explicit; the same argument includes the unmasked case *before* scaling
is known.
-/

set_option maxHeartbeats 80000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory Rotor

variable {W : Coh} {G : QGroup} {R : Rotor W G}
variable {T : Kernel W G} {F P Q : Profile G} {z : Z G}
variable {M Y : W.G.Cut} {ε : ℝ}

private def fee (F : Profile G) (z : Z G) (ε : ℝ) :=
  ε / 8 * z.R * F.mass

private structure Batch (T : Kernel W G) (F : Profile G) (z : Z G) (ε : ℝ) : Prop where
  lsc : F.Lsc
  thin : F.ThinAt z ε
  pos : 0 < F.mass
  mass : F.mass ≤ ε
  pay : 0 < F.comass
  small : F.comass ≤ ε * z.R
  close : |F.comass - z.R * F.mass| ≤ ε * z.R * F.mass
  reg : W.Reg T.obj (T.ker F)
  rank : len (T.ker F) = T.width - F.mass
  cost : -W.deg T.obj (T.ker F) ≤ z.R * T.width * F.mass + fee F z ε
  cash (u : ℝ) : 0 ≤ u → u ≤ T.width →
    z.R * u * F.mass ≤ F.comass * (u - F.mass) + fee F z ε
  ceiling {Y : W.G.Cut} : W.Reg T.obj Y → T.ker F ≤ Y →
    z.R * T.width * (T.width - len Y) + W.deg T.obj Y ≤ fee F z ε

/-- Thinness controls mass (by a local step) and comass ratio. Arrange
all these errors at once. -/
private lemma raw (t : T.Normal R) (hw : 0 < T.width) (z : Z G) {r : ℝ} (hr : 0 < r) :
    ∃ F : Profile G, F.Lsc ∧ F.ThinAt z r ∧ 0 < F.mass ∧ W.Reg T.obj (T.ker F) ∧
      F.mass ≤ r ∧
      (z.R - r) * F.mass ≤ F.comass ∧ F.comass ≤ (z.R + r) * F.mass ∧
      -W.deg T.obj (T.ker F) ≤ T.width * F.comass + r * F.mass := by
  obtain ⟨b,hb,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Z.continuous_R.tendsto z) (Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr)))
  let B := Metric.closedBall z b
  obtain ⟨c,hc,hc'⟩ := exists_pos_mul_lt hr ((kappa G).real B)
  let d := min (min b c) r
  obtain ⟨F,hl,ht,hp,hy,hcost⟩ := t.focus hw z d (lt_min (lt_min hb hc) hr)
  have bd : d ≤ b ∧ d ≤ c := le_min_iff.mp (min_le_left ..)
  have rd : d ≤ r := min_le_right ..
  have sub : F.support ⊆ B := (ht.mono bd.1).support_subset
  refine ⟨F, hl, ht.mono rd, hp, hy, ?_,
    F.le_comass (fun x hx => (h (sub hx)).1),
    F.comass_le (fun x hx => (h (sub hx)).2), ?_⟩
  · have hm : MeasurableSet B := measurableSet_closedBall
    have hs : Bornology.IsBounded B := Metric.isBounded_closedBall
    have he : F ≤ Profile.step B c := by
      intro x
      rcases le_or_gt (F x) 0 with hn | hn
      · exact hn.trans ((Profile.step B c).nonneg _)
      · rw [Profile.step_apply_of_mem hm hs hc.le (sub (F.mem_support.mpr hn))]
        exact (ht.le _).trans bd.2
    refine (Profile.mass_mono he).trans ?_
    rw [Profile.mass_step_of_nonneg hm hs hc.le]
    exact hc'.le
  · rw [t.unit, one_mul] at hcost
    exact hcost.trans (by gcongr)

private lemma batch [W.Metric] [R.Atlas] [R.Fuse] [R.Audit]
    (t : T.Normal R) (hw : 0 < T.width) (z : Z G)
    (he : 0 < ε) {a : ℝ} (ha : 0 < a) :
    ∃ F : Profile G, F.ThinAt z a ∧ F.mass ≤ a ∧ Batch T F z ε := by
  have hz := z.R_pos
  obtain ⟨δ,hd,hce⟩ := t.ceiling hw z (show 0 < ε / 8 by positivity)
  have low {b : ℝ} (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ b :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)
  have small {b : ℝ} (p : ℝ) (hb : 0 < b) : ∀ᶠ r in 𝓝[>] (0:ℝ), p * r ≤ b :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul p)).eventually
      (ge_mem_nhds (by simpa using hb))
  have hq : ∀ᶠ r in 𝓝[>] (0:ℝ), r < z.R :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz)

  have h1 := mul_pos he hz
  have h2 : 0 < ε / 8 * z.R := by positivity
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  apply (eventually_const (f := 𝓝[>] (0:ℝ))).mp
  filter_upwards [pos, hq, low ha, low he, low hd, low hw, low h1, small (2*z.R) h1,
    small (T.width+1) h2, small (T.width + 2*z.R) h2]
    with r hr rq ra re rd rw' r1 r2 r3 r4
  obtain ⟨F,hl,ht,hp,hy,hm,lo,up,hcost⟩ := raw t hw z hr
  have top : F.comass ≤ 2*z.R * r :=
    up.trans (mul_le_mul (by linarith only [rq]) hm hp.le (by positivity))
  refine ⟨F, ht.mono ra, hm.trans ra,
    hl, ht.mono re, hp, hm.trans re,
    (mul_pos (sub_pos.mpr rq) hp).trans_le lo,
    top.trans r2, ?_, hy, ?_, ?_, ?_, fun {_} h => hce (ht.mono rd) (hm.trans rd) h⟩
  · rw [abs_le]
    constructor
    · linear_combination lo + F.mass * r1
    · linear_combination up + F.mass * r1
  · rw [t.len_eq, max_eq_left (sub_nonneg.mpr (hm.trans rw'))]
  · unfold fee
    linear_combination hcost + T.width * up + F.mass * r3
  · intro u hu huw
    unfold fee
    linear_combination u * lo + r * F.mass * huw + F.mass * top + F.mass * r4

/-- If the lower endpoint is close to maximizing score on the segment
and itself not much ahead of the upper endpoint, the slope spread is small. -/
private lemma narrow_seg [W.Metric] {A : W.C.Ob} {N : W.G.Cut} {p E : ℝ}
    (hn : W.Reg A N) (hm : W.Reg A M) (hle : N ≤ M)
    (call : ∀ X, W.Reg A X → N ≤ X → X ≤ M →
      W.deg A X ≤ W.deg A N + p * (len X - len N) + 3 * E)
    (put : W.deg A N + p * (len M - len N) ≤ W.deg A M + 2 * E) :
    (W.slope (W.cell A N M)).dev p ≤ 8 * E := by
  have seg := hn.segment hm hle
  let s := ((W.D A).onSeg N M).H p
  have gt : s ≤ W.deg A N - p * len N + 3 * E := by
    apply seg.H_le_iff.mpr
    rintro X ⟨hx,hx1,hx2⟩
    change W.deg A X - p * len X ≤ _
    linear_combination call X hx hx1 hx2
  rw [hn.slope_cell hm hle, ← SLaw.call_add_put, seg.call, seg.put]
  change s - (W.deg A N - p * len N) + (s - (W.deg A M - p * len M)) ≤ _
  linear_combination 2*gt + put

private lemma Batch.fee_pos (h : Batch T F z ε) : 0 < fee F z ε :=
  mul_pos (mul_pos (div_pos (h.pos.trans_le h.mass) (by norm_num)) z.R_pos) h.pos

variable [W.Metric] [R.GainRules]

private lemma Batch.good (h : Batch T F z ε) (t : T.Normal R)
    (hm : W.Reg T.obj M) (sup : M ⊔ T.ker F = (W.η.ob T.obj).full)
    (cost : -W.deg T.obj M ≤ fee F z ε)
    (bill : ∀ ⦃X⦄, W.Reg T.obj X → X ≤ M →
      z.R * (T.width - len M) * gap X (T.ker F) ≤
        surplus W T.obj X (T.ker F) + fee F z ε) :
    T.GoodFocus F z M ε := by
  let N := M ⊓ T.ker F
  let p := z.R * len M
  let E := fee F z ε
  have e : 0 ≤ E := h.fee_pos.le
  have fee8 : ε * z.R * F.mass = 8 * E := by unfold E fee; ring
  have hn : W.Reg T.obj N := hm.inf h.reg
  have nm : N ≤ M := inf_le_left
  have rwid : len (W.η.ob T.obj).full = T.width := t.rank_eq
  have rank : len N = len M - F.mass := by
    have v := len_val M (T.ker F)
    rw [sup, rwid, h.rank] at v
    unfold N
    linear_combination v
  have cash : p * (len M - len N) ≤ F.comass * len N + E := by
    rw [rank, sub_sub_cancel]
    exact h.cash _ (Cut.len_nonneg _) ((len_mono hm.le).trans_eq rwid)
  -- Segment containment gives a fixed intersection. Use billing
  -- to pass from the ceiling to a call bound on the segment.
  have call X (hx : W.Reg T.obj X) (nx : N ≤ X) (xm : X ≤ M) :
      W.deg T.obj X ≤ W.deg T.obj N + p * (len X - len N) + 3 * E := by
    have eq : X ⊓ T.ker F = N :=
      le_antisymm (inf_le_inf xm le_rfl) (le_inf nx inf_le_right)
    have b := bill hx xm
    rw [surplus, gap_eq, eq] at b
    have c := h.ceiling (hx.sup h.reg) le_sup_right
    have v := len_val X (T.ker F)
    rw [eq, h.rank] at v
    unfold p E
    linear_combination b + c + h.cost + (z.R * T.width) * v
  change -W.deg T.obj M ≤ E at cost
  refine ⟨h.lsc, h.thin, h.pos, h.mass, h.pay, h.small, h.close, h.reg, hm, rank, ?_, ?_, ?_⟩
  · rw [fee8]
    linear_combination cost + 7*e
  · rw [fee8]
    change -(8 * E) ≤ W.deg T.obj N + F.comass * len N
    linear_combination call M hm nm le_rfl + cost + cash + 3*e
  · rw [fee8]
    apply narrow_seg hn hm nm call
    have low := t.nonpos h.lsc hn inf_le_right
    change W.deg T.obj N + p * _ ≤ _
    linear_combination low + cash + cost

private lemma Batch.full (h : Batch T F z ε) (t : T.Normal R) :
    T.GoodFocus F z (W.η.ob T.obj).full ε := by
  apply h.good t t.neutral.bundle.reg_full (sup_eq_left.mpr h.reg.le)
  · rw [W.deg_full, t.neutral.eq, neg_zero]
    exact h.fee_pos.le
  · intro X hx _
    rw [show len (W.η.ob T.obj).full = T.width from t.rank_eq,
      sub_self, mul_zero, zero_mul, surplus]
    linear_combination W.supermod hx h.reg + h.fee_pos.le

variable [W.Strict] [R.Atlas] [R.Audit] [R.Fuse] [R.KernelRules]

private lemma focus_rules : R.FocusRules := by
  constructor
  · intro T t hw z ε he
    obtain ⟨F,_,_,h⟩ := batch t hw z he he
    exact ⟨F, h.full t⟩
  intro _ T P t hpw hp reg z ε he
  have hw := P.mass_nonneg.trans_lt hpw
  obtain ⟨δ,hd,b⟩ := t.billing hp z (show 0 < ε / 8 by positivity)
  obtain ⟨F,thin,mass,h⟩ := batch t hw z he (lt_min hd (sub_pos.mpr hpw))
  refine ⟨F, h.full t, ?_⟩
  have billed := b (thin.mono (min_le_left ..)) h.pos h.reg
  have sup := t.curtain_sup (P := P) (F := F)
    (by linarith only [(le_min_iff.mp mass).2])
  have code : R.action.Code T.obj (T.ker P) := ⟨t.core P, reg⟩
  have tr n : T.curtain P n = R.action.tr T.obj (T.ker P) (Z.tau (-n)) :=
    (t.tr_ker P _).symm
  have lim : Tendsto (fun n => -W.deg T.obj (T.curtain P n)) atTop (𝓝 0) := by
    have tu : Tendsto (fun n => (Z.tau (-n) : Z G).R) atTop (𝓝 0) :=
      Z.tendsto_R_early.comp Z.tendsto_tau_neg_early
    simp only [tr, CoreAction.Scaling.deg code]
    simpa using (tu.mul_const (W.deg T.obj (T.ker P))).neg
  filter_upwards [sup, billed, lim.eventually (ge_mem_nhds h.fee_pos)] with n hs hb hc
  refine h.good t (M := T.curtain P n) ?_ hs hc ?_
  · rw [tr]
    exact CoreAction.Scaling.reg code _
  · intro X hx hxle
    rw [t.curtain_len hpw.le, sub_sub_cancel]
    exact hb hx hxle

end OAI.NumberTheory.BSD.RADCOM.Kernel

namespace OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks

public theorem focus : Focus := by
  intro W _ G R _ _ _ _ _ _ _ _
  exact Kernel.focus_rules

end OAI.NumberTheory.BSD.RADCOM.C08.CoreTasks
