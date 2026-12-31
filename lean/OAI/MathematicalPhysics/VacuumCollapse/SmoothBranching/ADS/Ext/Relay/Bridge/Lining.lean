module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Suit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Breeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Widths on the bridge and mating strips

Depth and retreat estimates for a pose, including prices,
representation, and stability when moving around the pose or
changing year. In particular, we use the bias-dependent surcharge
for the retreat at bridge top. Cf. `Aeon.Breeze`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc ZoomCalc.Cart

open Silo

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain]

/-! ## Upper and lower depths -/
/-- Upper or lower depth. -/
abbrev edgeD (i : Track) (b : Brochure) (top : Bool) :=
  if top then topD i b else botD i b

abbrev edgeE (i : Track) (b : Brochure) (top : Bool) :=
  if top then topE i b else botE i b

lemma edge_along (i : Track) (b : Brochure) (top : Bool) (v : K)
    {q r : KV 4} (h : ∀ j, j ≠ 3 → q j = r j) :
    edgeD i b top v q = edgeD i b top v r ∧ edgeE i b top v q = edgeE i b top v r := by
  cases top
  · exact ⟨congrArg (· - _) (h _ (by decide)),rfl⟩
  · change topD .. = topD .. ∧ topE .. = topE ..
    simp only [topD,topE,gauge,gaugeK,measure,h 0 (by decide), h 1 (by decide), h 2 (by decide),
      true_and]

structure Gauge.Link (g : Gauge K) (h : Hy (Gauge ℝ)) : Prop where
  roof : Models g.roof h.roof
  bottom : Models g.bottom h.bottom
  roofPay : Models g.roofPay h.roofPay
  bottomPay : Models g.bottomPay h.bottomPay

def burden (i : Track) (b : Brochure) : ℝ :=
  if i = 0 then b.slip.fee.wide else b.slip.fee.narrow

lemma topD_eq (b : Brochure) : topD 0 b = Aeon.floorD b := rfl

lemma topE_eq (b : Brochure) :
    topE 0 b = Aeon.floorE b (tax b.slip.width.past) := rfl

/-! ## Representations -/

namespace Aeon

open Stage Lantern

variable {dw : ℝ} {μ : K} {y z b : Brochure}

namespace Season

variable (s₀ : Season dw μ b)
include s₀

section
omit [Grain]

lemma tax_read {p : Hy ℝ} (r : Reads b.slip.width.past p) :
    Reads (tax b.slip.width.past) (taxRaw p) ∧ Taxed b (tax b.slip.width.past) := by
  have w := s₀.card.stamps.past
  obtain ⟨f,h⟩ := w.read_rpow r ((s 260 : ℝ) / s 800)
  let y := K.of (taxRaw p)
  have ne := (s_pos (by decide : Slot.Valid 800)).ne'
  have e : y ^ s 800 = b.slip.width.past ^ s 260 := by
    refine ((f.pow _).congr ?_).uniq (r.pow _)
    filter_upwards [r.ev_pos w.pos] with _ pos
    rw [← Real.rpow_mul_natCast pos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ne),
      Real.rpow_natCast]
  have ex : ∃ z : K, 0 < z ∧ z ^ s 800 = b.slip.width.past ^ s 260 := ⟨_,h.pos,e⟩
  rw [tax, dite_eq_left ex, (pow_left_inj₀ ex.choose_spec.1.le h.pos.le ne).mp
    (ex.choose_spec.2.trans e.symm)]
  exact ⟨f,h.pos,by rw [mul_comm]; exact h.exactPrice⟩

lemma taxed : Taxed b (tax b.slip.width.past) :=
  (s₀.tax_read (.rep _)).2

end

lemma gauge_link (i : Track) {v} {w : Hy (Swatch ℝ)} {g : Hy (Grazing ℝ)}
    (sw : b.slip.width.Link w) (gr : (b.ledger v).graze.Link g) :
    (gauge i b v).Link (gaugeRaw i w g) := by
  constructor <;> intro q _ r h
  · simp only [gauge,gaugeK,gaugeRaw,measure]
    split
    · exact (gr.x (h.apply 0) (h.apply 2) (h.apply 1)).sub
        (gr.a (h.apply 0) (h.apply 1))
    · exact (Reads.real _).sub (h.apply 2)
  · exact (h.apply 2).sub (Reads.real _)
  · simp only [gauge,gaugeK,gaugeRaw,measure]
    split
    · have a := gr.a (h.apply 0) (h.apply 1)
      exact sw.wide.add (((((s₀.tax_read sw.past).1).mul sw.past).mul a).div
        (sw.past.add a) (add_pos_of_pos_of_nonneg s₀.card.stamps.past.pos
          (s₀.offset_nonneg v q)).ne')
    · exact sw.narrow
  · simp only [gauge,gaugeK,gaugeRaw,measure]
    split
    · exact sw.wide
    · exact sw.narrow

/-! ## Classification of edges -/

end Season

private lemma axes (i : Track) (top : Bool) :
    (i = 0 ∧ top = true) ∨
    ((∀ (b : Brochure) v q, edgeE i b top v q =
      if i = 0 then b.slip.width.wide else b.slip.width.narrow) ∧
    ((∀ (b : Brochure) v q, edgeD i b top v q = K.real (board.hi i) - q 2) ∨
     (∀ (b : Brochure) v q, edgeD i b top v q = q 2 - K.real (board.lo i)))) := by
  cases top
  · exact Or.inr ⟨fun _ _ _ => rfl, Or.inr (fun _ _ _ => rfl)⟩
  · by_cases h : i = 0
    · exact Or.inl ⟨h,rfl⟩
    right
    exact ⟨fun b v q => (mateE i b h v q).trans (ite_eq_right h).symm,
      Or.inl (fun b v q => mateD i b h v q)⟩

/-! ## Toll and bounds -/

namespace Season

variable (s₀ : Season dw μ b)
include s₀

section
omit [Grain]

lemma burden_wide (i) : b.slip.fee.wide ≤ burden i b := by
  unfold burden
  split
  · exact le_rfl
  exact s₀.card.order.2.2.1

lemma burden_narrow (i) : burden i b ≤ b.slip.fee.narrow := by
  unfold burden
  split
  · exact s₀.card.order.2.2.1
  exact le_rfl

lemma burden_past (i) : b.slip.fee.past < burden i b := by
  exact LT.lt.trans_le (by eprice [s₀.card.past_wide, s₀.card.order]) (s₀.burden_wide i)

lemma burden_deep (i) : burden i b < b.slip.fee.deep :=
  (s₀.burden_narrow i).trans_lt (by eprice [s₀.card.narrow_deep, s₀.card.order])

private lemma stamp (i) : Calendar.Stamp (burden i b)
    (if i = 0 then b.slip.width.wide else b.slip.width.narrow) := by
  unfold burden
  split
  · exact s₀.card.stamps.wide
  exact s₀.card.stamps.narrow

end

variable (i : Track) (top : Bool) {v w : K} {q r : KV 4}

lemma edge_pos (v q) : 0 < edgeE i b top v q := by
  rcases axes i top with ⟨rfl,rfl⟩|⟨h,_⟩
  · exact s₀.floorE_pos s₀.taxed ..
  rw [h]
  exact (s₀.stamp i).pos

lemma edge_low (v q) : Low (burden i b) (edgeE i b top v q) := by
  rcases axes i top with ⟨rfl,rfl⟩|⟨h,_⟩
  · exact s₀.floorE_low s₀.taxed v q
  rw [h]
  exact (s₀.stamp i).low

lemma edge_high (v q) : High b.slip.fee.past (edgeE i b top v q) := by
  rcases axes i top with ⟨rfl,rfl⟩|⟨h,_⟩
  · exact s₀.floorE_high s₀.taxed ..
  rw [h]
  exact (s₀.stamp i).price.high (s₀.burden_past i)

lemma edge_small (v q) : edgeE i b top v q ≤ b.hall.d ^ s 272 := by
  have h := (s₀.edge_high i top v q).mono s₀.card.past_lb.le
  have k := (h.abs_lt (s₀.coins.d.pow (s 272)).low).le
  rw [abs_of_pos (pow_pos s₀.coins.d.pos _)] at k
  exact (le_abs_self _).trans k

/-! ## Analytic widths -/

open Function

lemma edgeD_uniform : UniformZ (feeSpace dw) (uncurry (edgeD i b top)) := by
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨_,h|h⟩
  · exact s₀.floorD_uniform
  · unfold uncurry; simp_rw [h]
    exact ⟨(LiftsOn.const _).sub (LiftsOn.id.snd.apply 2),
      fun _ _ a _ => (Arc.const _).sub (a.snd.apply 2)⟩
  · unfold uncurry; simp_rw [h]
    exact ⟨(LiftsOn.id.snd.apply 2).sub (.const _),
      fun _ _ a _ => (a.snd.apply 2).sub (.const _)⟩

lemma edgeE_uniform [ArcTheory] : UniformZ (feeSpace dw) (uncurry (edgeE i b top)) := by
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨h,_⟩
  · exact s₀.floorE_uniform _
  unfold uncurry; simp_rw [h]
  exact ⟨LiftsOn.const _, fun _ _ _ _ => Arc.const _⟩

lemma edgeE_relative {l} (k : feeSpace dw ≤ l)
    (vw : High l (w-v)) (step : High l (r-q)) :
    High 0 ((edgeE i b top w r - edgeE i b top v q) / edgeE i b top v q) := by
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨h,_⟩
  · exact s₀.floorE_step s₀.taxed k vw step
  rw [h,h,sub_self,zero_div]
  exact High.zero

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

lemma edgeD_high {l} (vw : High l (w-v)) (step : High l (r-q)) :
    High l (edgeD i b top w r - edgeD i b top v q) := by
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨_,h|h⟩
  · exact (s₀.shift_high vw step).1
  · rw [h,h,sub_sub_sub_cancel_left]
    exact step.sub_symm.apply 2
  · rw [h,h,sub_sub_sub_cancel_right]
    exact step.apply 2

lemma edgeE_high {l} (vw : High l (w-v)) (step : High l (r-q)) :
    High l (edgeE i b top w r - edgeE i b top v q) := by
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨h,_⟩
  · have t := (s₀.tax_high s₀.taxed).mul_price (s₀.shift_high vw step).2.abs.price
    rw [zero_add] at t
    exact t.of_abs_le ((s₀.floorE_lip s₀.taxed ..).trans (le_abs_self _))
  rw [h,h,sub_self]
  exact High.zero

end Season

/-! ## Changing year -/

namespace Evolving

variable (h : Evolving dw μ y z)
include h

variable (i : Track) (top : Bool)

omit [Grain] in
lemma burden_narrow : burden i z < y.slip.fee.deep := by
  eprice [h.right.burden_narrow i, h.lace.narrow_deep,h.right.card.order]

lemma shrink (v q) : High (burden i y) (edgeE i z top v q) := by
  by_cases c : i = 0
  · rw [burden, ite_eq_left c, ← h.lace.past_fee]
    exact h.right.edge_high ..
  rw [burden, ite_eq_right c]
  rcases axes i top with ⟨rfl,_⟩|⟨k,_⟩
  · contradiction
  rw [k, ite_eq_right c]
  exact h.right.card.stamps.narrow.price.high (by eprice [h.lace.narrow,h.left.card.order])

lemma edge_move [GenericTheory] (v q) :
    High (burden i y) (edgeD i z top v q - edgeD i y top v q) := by
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨_,k|k⟩
  · exact (h.drift v q).1
  · rw [k,k,sub_self]
    exact High.zero
  · rw [k,k,sub_self]
    exact High.zero

end Evolving

/-! ## Sizes, independently of fees -/

namespace Season
open scoped Buoy ZoomCalc.KLinear

open Zinc

variable (s₀ : Season dw μ b) (t : Tiny b.hall)
include s₀ t

lemma edge_tiny (i : Track) (top : Bool) (v q) :
    edgeE i b top v q ≤ p ^ 1000 := by
  buoy t [s₀.edge_small i top v q]

variable [GenericTheory]

lemma top_approx (i : Track) (v q) :
    |topD i b v q - (K.real (board.hi i) - q 2)| ≤ b.hall.d ^ s 287 := by
  by_cases hi : i = 0
  · subst i
    rw [topD_eq, board.hi_zero]
    have h := s₀.floorD_approx v q
    rw [t.m_eq] at h
    buoy t [h]
  rw [mateD i b hi, sub_self, abs_zero]
  exact pow_nonneg t.d_pos.le _

lemma viable {i : Track} {v q}
    (a : -p ≤ topD i b v q) (c : -p ≤ botD i b v q) : board.viable i (q 2) := by
  rw [bottomD] at c
  buoy (expand := [Board.viable]) t [s₀.top_approx t i v q,a,c]

lemma geographic [Tube] (i e v)
    (h : (plate i).Shape (Wing.sign e) (b.hall.d ^ s 280) (run i b e v))
    {q} (u : q ∈ (plate i).slab 0) :
    let x := run i b e v q
    |topD i b v q - board.head i (x 2) (Wing.sign e*x 3)| ≤ b.hall.d ^ s 279 ∧
    |botD i b v q - board.foot i (x 2) (Wing.sign e*x 3)| ≤ b.hall.d ^ s 279 := by
  intro x
  have d : |(plate i).labelK (x 2) (Wing.sign e*x 3) - q 2| ≤ b.hall.d ^ s 280 :=
    (h.pos u).near (by decide : (2 : Fin 4) ≠ 1)
  rw [bottomD]
  unfold Board.head Board.foot
  buoy t [s₀.top_approx t i v q,d]

/-! ## Lipschitz estimates -/

variable {δ v w : K} {q r : KV 4}
variable (clock : μ ≤ 1) (cost : |w-v| ≤ δ) (cost' : size (r-q) ≤ δ)
include clock cost cost'

omit t [Grain] in
private lemma cost_query : size (query μ w r - query μ v q) ≤ δ := by
  apply by_entry_diffs
  have h (j) : |r j - q j| ≤ δ :=
    (entry_sub _ _ _).trans cost'
  intro i
  fin_cases i
  · exact cost
  · change |μ * r 0 - μ * q 0| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos s₀.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) clock).trans (h _)
  · exact h 1
  · exact h 2

variable [ArcTheory] [IntegrationTheory]

omit t [Grain] in
private lemma cost_bias : |offset b w r - offset b v q| ≤ b.hall.m * δ := by
  rw [← s₀.bias_query, ← s₀.bias_query]
  exact (Edits.bias_le s₀.fair ..).trans (mul_le_mul_of_nonneg_left
    (s₀.cost_query clock cost cost') s₀.coins.m.pos.le)

lemma retreat_lip (i : Track) (top : Bool) :
    |edgeE i b top w r - edgeE i b top v q| ≤ b.hall.d ^ s 800 * δ := by
  rw [← t.m_eq]
  rcases axes i top with ⟨rfl,rfl⟩ | ⟨h,_⟩
  · apply (s₀.floorE_lip s₀.taxed ..).trans
    have h := (s₀.tax_high s₀.taxed).abs_lt ExactPrice.one.low
    rw [abs_one,abs_of_pos s₀.taxed.pos] at h
    exact (mul_le_of_le_one_left (abs_nonneg _) h.le).trans (s₀.cost_bias clock cost cost')
  rw [h,h,sub_self,abs_zero]
  exact mul_nonneg s₀.coins.m.pos.le ((abs_nonneg _).trans cost)

lemma top_lip (i : Track) :
    |topD i b w r - topD i b v q + (r 2 - q 2)| ≤ 2 * b.hall.d ^ s 257 * δ := by
  have nn := (abs_nonneg _).trans cost
  have dd := (pow_pos t.d_pos (s 257)).le
  by_cases hi : i = 0
  · subst i
    rw [topD_eq, s₀.floorD_eq, s₀.floorD_eq]
    have bias := (s₀.cost_bias clock cost cost').trans
      (mul_le_mul_of_nonneg_right (show b.hall.m ≤ b.hall.d ^ s 257 by
        buoy t [t.m_eq]) nn)
    have gap := (Edits.gap_le s₀.fair ..).trans
      (mul_le_mul_of_nonneg_left (s₀.cost_query clock cost cost') dd)
    rw [mul_assoc]
    klinear [bias,gap]
  rw [mateD i b hi,mateD i b hi,sub_sub_sub_cancel_left,sub_add_sub_cancel,sub_self,abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) dd) nn

end Season

end Aeon

open Stage Desk Calendar

omit [Grain] in
lemma slow_le [Bell] [Desk] [Calendar] : Calendar.slow ≤ 1 := by
  suffices h : ∀ [UIdx], Bell.slow ≤ 1 from
    read_slow.le .one (.of_forall (@fun _ => @h world))
  intro
  exact Bell.slow_bounds.2.trans (Real.rpow_le_one m_pos.le m_lt_one.le (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
