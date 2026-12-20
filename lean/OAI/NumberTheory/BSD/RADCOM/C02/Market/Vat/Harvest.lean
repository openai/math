module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Tracking
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Blend

/-!
# NA peaks return

Sample-wise two limits: t to sample, then n to infinity.
Adapted RC Aero.Rig and Return. Upper comparison by repeated
raw, error controlled by Rig packet_upper, token nonnegativity
up to small coin. Lower via Tracking (Hunt) in zero context.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open scoped Pointwise
namespace Frost

variable {K L α : Type} [Field K] [Field L] {D : Deck} {d : Aero.Inner K L}
variable (r : Frost D d) (M : Mesh)
variable [Finite α] [Nonempty α] {x : XCfg D.S K α} {n : ℕ}

lemma overhead (n : ℕ) (hx : x.Good) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in r.f, ∀ u ∈ (naJar d M n i).menu x,
      u ≤ repeatBy (Fin n) (rawX d i x) + coin (n*ε) := by
  have nn (i : d.State D.S) (a : ℝ) (ha : 0 ≤ a) :
      0 ≤ (coin (n*a) : Ledger (d.market i) (Fin n → α)) := by
    rw [← map_zero coin]
    exact coin_mono (by positivity)
  unfold naJar
  induction x using XCfg.induction_on generalizing ε with
  | zero =>
    refine .of_forall fun i => ?_
    rw [map_zero,map_zero,map_zero]
    rintro _ rfl
    exact le_add_of_nonneg_right (nn i ε hε.le)
  | add _ _ a b =>
    obtain ⟨ha,hb⟩ := good_add.mp hx
    filter_upwards [a ha (half_pos hε), b hb (half_pos hε)] with i a b
    rw [map_add,map_add,map_add]
    rintro _ ⟨_,hu,_,hv,rfl⟩
    rw [← add_halves ε, mul_add, map_add, add_add_add_comm]
    exact add_le_add (a _ hu) (b _ hv)
  | mask =>
    rw [XCfg.mask,good_sensor] at hx
    have e := (d.trim_ideal r.toRep hx).abs
    rw [abs_zero] at e
    filter_upwards [e.eventually_le_const hε] with i h
    rw [Jar.menu_sensor,rawX_sensor]
    rintro _ ⟨o,rfl⟩
    exact (d.packet_upper i M hx o).trans
      (add_le_add le_rfl (coin_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))))
  | play q f c s =>
    filter_upwards [(r.token_nonneg q f c (good_play.mp hx)).event hε] with i h
    rw [Jar.menu_play, rawX_play]
    rintro _ (rfl | rfl)
    · simpa using! repeatBy_le (I:=Fin n) h
    · exact le_add_of_nonneg_right (nn i ε hε.le)
  | record =>
    refine .of_forall fun i => ?_
    rw [Jar.menu_record,rawX_record]
    rintro _ rfl
    exact le_add_of_nonneg_right (nn i ε hε.le)

lemma exact_block (n) (hx : x.Valid) :
    ∀ᶠ i in r.f, cost (repeatBy (Fin n) (rawX d i x)) = ↑(n * single d i x) := by
  filter_upwards [r.exact_single hx] with i e
  rw [cost_repeatBy,e,Fintype.card_fin,← nsmul_eq_mul,EReal.coe_nsmul]

variable [NumberField K]

lemma peak_below (hn : 0 < n) (hx : x.Valid) {b} (hb : r.price x < b) :
    ∀ᶠ i in r.f, (naJar d M n i).peak x < b := by
  obtain ⟨ε,hε,g⟩ := exists_between (sub_pos.mpr hb)
  have t := ((r.converges hx).add_const ε).eventually_lt_const (show _ < b by linarith)
  filter_upwards [t, r.overhead M n hx.good hε, r.exact_block n hx] with i h over eq
  refine lt_of_le_of_lt ((naJar_good _ _ _ _ hn).peak_le hx.sep ?_) h
  intro u hu
  exact (cost_mono (over u hu)).trans (by
    erw [cost_coin,eq,← EReal.coe_add,← mul_add]
    exact le_rfl)

lemma return_peak (hx : x.Valid) (h : Tracking d M x) (a : ℕ → ℝ)
    (t : ∀ n, 0 < n → Tendsto (fun i => (naJar d M n i).peak x) r.f (𝓝 (a n))) :
    Tendsto a atTop (𝓝 (r.price x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨ε,hε,g⟩ := exists_between (sub_pos.mpr hb)
    obtain ⟨s,hs⟩ := h.exists
    filter_upwards [eventually_gt_atTop 0, hs ε hε] with n hn offer
    suffices r.price x ≤ a n + ε by linarith
    apply le_of_tendsto_of_tendsto (r.converges hx) ((t n hn).add_const ε)
    filter_upwards [offer r.toRep,r.exact_block n hx] with i o eq
    obtain ⟨u,hu,_,_,e,g⟩ := o.offer here_zero (by rw [zero_add]; exact eq)
    rw [zero_add] at e
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
    rw [mul_add]
    exact g.trans (add_le_add (EReal.coe_le_coe_iff.mp
      (e.ge.trans ((naJar_good _ _ _ _ hn).le_peak hx.sep hu))) le_rfl)
  · intro b hb
    obtain ⟨b',lo,hi⟩ := exists_between hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_of_tendsto (t n hn) ((r.peak_below M hn hx lo).mono (fun _ g => g.le))).trans_lt hi

end Frost

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
