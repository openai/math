module

public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Scales
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Price
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic

/-! # Cone price parameters at active slot -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain

open OAI.NumberTheory.ShaFiniteness Real Set

variable (p : Param) {c w e H t : ℝ} {B : Box}

def slope (c : ℝ) : ℝ := 2 / c

lemma slope_pos (hc : 0 < c) : 0 < slope c := div_pos (by norm_num) hc

lemma slope_le (hc : 0 < c) : (active p c).nuHi ≤ slope c := by
  refine (active p c).nuHi_lt_two_mul_nuLo.le.trans ?_
  rw [active_nuLo _ hc, ← mul_div_assoc, mul_one]
  exact le_rfl

variable {p}

lemma exp_bounds (hc : 0 < c) (hb : B ≤ active p c) (ht : t ∈ B.cc) :
    exp t ∈ Icc (1/c) (2/c) := by
  have ha := Band.cc_mono hb.1 ht
  constructor
  · rw [← active_nuLo p hc]
    exact Real.exp_le_exp.mpr ha.1
  · exact (Real.exp_le_exp.mpr ha.2).trans (slope_le _ hc)

lemma slope_h (hc : 0 < c) (hb : B ≤ active p c) :
    slope c * B.h ≤ 2 / p.P := by
  refine (mul_le_mul_of_nonneg_left hb.2 (slope_pos hc).le).trans ?_
  rw [active_h p hc.le, slope, ← mul_div_assoc, div_mul_cancel₀ _ hc.ne']

lemma Wide.cap (h : Wide p w c H) (hb : B ≤ active p c) (ht : t ∈ B.cc) :
    A p / 2 ≤ Cones.cap w (A p) t := by
  have ha : A p ≤ exp t * w := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_bounds h.weight hb ht).1 h.pos.le)
    rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ h.weight).mpr h.aw
  have hpos := A_pos p
  rw [Cones.cap, Cones.harm, le_div_iff₀ (by linarith)]
  nlinarith

lemma Wide.small (h : Wide p w c H) (hb : B ≤ active p c) (ht : t ∈ B.cc) :
    gate p < Cones.cap w (A p) t / 1e4 := by
  linarith [gate_small p, A_pos p, h.cap hb ht]

section

variable (p)

/-- Conditions to lift a horizontal test with a gain in score. -/
def Boost (w c e : ℝ) (m : ℕ) (B : Box) (horiz gain : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ gain ≤ p.P * (d - bump p w m) ∧
    ∀ x ∈ B.cell.closed, horiz + exp x.1 * d < e - slope c * x.2

variable {p} {n m : ℕ}

lemma gain_small : p.T * p.L^5 ≤ p.P * (gate p / 200) := by money

lemma four (hc : 0 < c) (hb : B ≤ active p c) (ht : t ∈ B.cc)
    {r : ℝ} (hr : 0 ≤ r) :
    exp t * (c*r/10) ≤ r/5 := by
  refine (mul_le_mul_of_nonneg_right (exp_bounds hc hb ht).2 (by positivity)).trans ?_
  apply le_of_eq; field_simp; ring

lemma Fine.deep (h : Fine p w c H n m) (he : ZoneOK p e) (hb : B ≤ active p c) :
    Boost p w c e m B (baseD p) (c*p.T*p.L^5) := by
  have hc := h.weight
  have hg := gate_pos p
  refine ⟨c * gate p / 10, by positivity, ?_, ?_⟩
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (gain_small (p := p)) hc.le).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ p.P_pos.le
    linarith [h.mesh, mul_pos hc hg,
      mul_le_mul_of_nonneg_left (tick_small p h.steps) hc.le]
  intro x hx
  have : slope c * x.2 ≤ gate p / 1000 :=
    (mul_le_mul_of_nonneg_left hx.2.2 (slope_pos hc).le).trans
      ((slope_h hc hb).trans (whole_small p))
  linarith [he.1, base_small p, four hc hb hx.1 hg.le]

/-- Full age, possibly on a subband. -/
def FullBox (p : Param) (c : ℝ) (B : Box) : Prop :=
  B ≤ active p c ∧ B.h = (active p c).h

lemma full_withBand {I : Band} (hi : I ≤ (active p c).band) :
    FullBox p c ((active p c).withBand I) := ⟨⟨hi, le_rfl⟩, rfl⟩

lemma FullBox.age (hb : FullBox p c B) (hc : 0 < c) (n j : ℕ) :
    slope c * (C14.age B n j).h = j * tick p n := by
  rw [age_h, hb.2, active_h p hc.le, tick, slope]
  field_simp

lemma Fine.shallow (h : Fine p w c H n m) (e : ℝ) (hb : FullBox p c B) (j : ℕ) :
    ∃ gain : ℝ, 0 < gain ∧ Boost p w c e m (C14.age B n (j+1)) (pass p n e j) gain := by
  have hc := h.weight
  have ht := tick_pos p h.steps
  refine ⟨_, ?_, c*tick p n/10, by positivity, le_rfl, ?_⟩
  · exact mul_pos p.P_pos (by linarith [h.mesh, mul_pos hc ht])
  intro x hx
  have hu : x.2 ≤ (C14.age B n (j+1)).h := hx.2.2
  have ha := mul_le_mul_of_nonneg_left hu (slope_pos hc).le
  rw [hb.age hc, Nat.cast_add, Nat.cast_one] at ha
  rw [pass]
  linarith [four hc hb.1 hx.1 ht.le]

end

open Filter Topology

variable {n m : ℕ}

/-- Parameters for upper generation of the cone. We use arbitrary k
distinct labels. -/
structure Netting (p : Param) (w c : ℝ) (n k : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ w
  mass : k * δ = slack p w c
  full {B : Box} (hb : B ≤ active p c) {t} (ht : t ∈ B.cc) :
    exp t * w + A p < exp t * (k * δ)
  small {B : Box} (hb : B ≤ active p c) {t} (ht : t ∈ B.cc) :
    exp t * (p.d * δ) ≤ tick p n / 1000

lemma Fine.netting (h : Fine p w c H n m) :
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, Netting p w c n k δ := by
  have hz : Tendsto (fun k : ℕ => slack p w c / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz' := (hz.const_mul (p.d:ℝ)).const_mul (2/c)
  rw [mul_zero, mul_zero] at hz'
  have ht : 0 < tick p n / 1000 := div_pos (tick_pos p h.steps) (by norm_num)
  obtain ⟨k,hk,hw,hd⟩ := ((eventually_gt_atTop 0).and
    ((hz.eventually (gt_mem_nhds h.pos)).and
      (hz'.eventually (gt_mem_nhds ht)))).exists
  let δ := slack p w c / k
  have hp : 0 < δ := div_pos h.slack_pos (by positivity)
  have eq : (k:ℝ)*δ = slack p w c := mul_div_cancel₀ _ (by positivity)
  refine ⟨k,hk,δ,hp,le_of_lt hw,eq,?_,?_⟩
  · intro B hb t ht
    have ha := A_pos p
    rw [eq, slack, mul_add]
    have hmul := (div_le_iff₀ h.weight).mp (exp_bounds h.weight hb ht).1
    nlinarith
  · intro B hb t ht
    exact (mul_le_mul_of_nonneg_right (exp_bounds h.weight hb ht).2
      (by positivity)).trans (le_of_lt hd)

lemma step_of_le {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (u : ℝ)
    (h₀ : x 0 ≤ u) (h : u ≤ x n) :
    ∃ j : Fin n, x j ≤ u ∧ u ≤ x (j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (x n) u with hx | hx
    · exact ⟨⟨n, Nat.lt_succ_self _⟩, hx, h⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hx.not_ge h₀)
      obtain ⟨j,hj⟩ := ih hn' hx.le
      exact ⟨j.castSucc,hj⟩

lemma slab (hn : 0 < n) (hc : 0 < c) (hb : FullBox p c B) {B' : Box} (h : B' ≤ B) (e : ℝ) :
    ∃ j : Fin n, B' ≤ age B n (j+1) ∧
      e - slope c * B'.h + tick p n ≤ over p n e j := by
  obtain ⟨j,lo,hi⟩ := step_of_le hn (fun k => (age B n k).h) B'.h
    (by simpa only [age_h, Nat.cast_zero, zero_mul, zero_div] using B'.h_nonneg)
    (by rw [age_self B hn]; exact h.2)
  refine ⟨j,⟨h.1,hi⟩,?_⟩
  rw [over, ← hb.age hc]
  gcongr
  exact (slope_pos hc).le

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
