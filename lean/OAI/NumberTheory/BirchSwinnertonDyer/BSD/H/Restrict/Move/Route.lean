module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Visit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Switch.Old

@[expose] public noncomputable section

/-!
# Band move: witness comparisons

Receive comparisons into the window of length (1−ε)ℓ at zone,
covered by the center grid to very high accuracy.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

/-- Remaining axes after the band move. -/
def day (ι : Type) [Fintype ι] [LinearOrder ι] : Finset (Axis ι) := univ.erase ⊥

@[simp] lemma mem_day (i : ι) : (i : Axis ι) ∈ day ι := by simp [day]
@[simp] lemma notMem_day : ⊥ ∉ day ι := by simp [day]

lemma exp_window {x y z : ℝ} (hx : z ≤ exp x) (hy : x ≤ y) :
    z * (y-x) ≤ exp y - exp x := by
  apply (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hy)).trans
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, add_sub_cancel, mul_add,mul_one] at h
  exact le_sub_iff_add_le.mpr h

namespace Window

omit [Fintype ι] [LinearOrder ι]
variable (s : Stage r)

/-- The offsets here and below apply to left endpoints. -/
def left := (r.ε/2 - 1) * s.ℓ
def right := (-r.ε/2) * s.ℓ

lemma width : right s - left s = (1-r.ε) * s.ℓ := by
  unfold right left; ring

lemma sides : -s.ℓ ≤ left s ∧ right s ≤ 0 := by
  have := s.ℓ_pos
  constructor
  · unfold left; linear_combination (s.ℓ/2) * r.ε_pos.le
  · exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [r.ε_pos]) s.ℓ_pos.le

def interval := Set.Ioc (left s) (right s)

lemma cover {x} (hx : |x| ≤ (1-r.ε)/2) :
    ∃ i c, |x-r.center i c| ≤ r.spacing/2 := by
  let y := (x+(1-r.ε)/2)/r.pitch
  have y0 : 0 ≤ y := div_nonneg (by linarith only [(abs_le.mp hx).1]) r.pitch_pos.le
  have y1 : y ≤ r.k := by
    apply (div_le_iff₀ r.pitch_pos).mpr
    linarith only [(abs_le.mp hx).2, r.pitch_mul]
  let i : r.Bin := ⟨min ⌊y⌋₊ (r.k-1), by have := r.k_pos; omega⟩
  have lo : (i:ℝ) ≤ y :=
    le_trans (by exact_mod_cast (min_le_left ⌊y⌋₊ (r.k-1))) (Nat.floor_le y0)
  have hi : y ≤ (i:ℝ)+1 := by
    change _ ≤ ((min ⌊y⌋₊ (r.k-1) : ℕ):ℝ)+1
    rw [Nat.cast_min, Nat.cast_sub r.k_pos, Nat.cast_one, ← min_add_add_right]
    exact le_min (Nat.lt_floor_add_one _).le (by linarith only [y1])
  refine ⟨i, r.center_cover i (abs_le.mpr ?_)⟩
  have l := (le_div_iff₀ r.pitch_pos).mp lo
  have h := (div_le_iff₀ r.pitch_pos).mp hi
  unfold Round.mid
  exact ⟨by linear_combination l, by linear_combination h⟩

lemma nearest {x} (h : x ∈ interval s) :
    ∃ i c, |x - (r.center i c - 1/2) * s.ℓ| ≤ r.spacing/2 * s.ℓ := by
  have l : r.ε/2 - 1 ≤ x / s.ℓ := (le_div_iff₀ s.ℓ_pos).mpr h.1.le
  have u : x / s.ℓ ≤ -r.ε/2 := (div_le_iff₀ s.ℓ_pos).mpr h.2
  obtain ⟨i,c,hc⟩ := cover (r:=r) (x:=x / s.ℓ + 1/2)
    (abs_le.mpr (by constructor <;> linarith only [l,u]))
  rw [← sub_sub_eq_add_sub] at hc
  have hb := mul_le_mul_of_nonneg_right hc (abs_nonneg s.ℓ)
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ s.ℓ_pos.ne', abs_of_pos s.ℓ_pos] at hb
  exact ⟨i,c,hb⟩

end Window

open Window

omit [LinearOrder ι] in
lemma window (hr : r.Ready) (s : Stage r) :
    (1-4*r.ε) * s.ℓ ≤
      (1-r.fee/4) * (exp (right s) - exp (left s)) := by
  have one :
      (1-r.ε) * ((1-r.ε) * s.ℓ) ≤ exp (right s) - exp (left s) := by
    rw [← width]
    refine exp_window (le_trans ?_ (add_one_le_exp _)) (sub_nonneg.mp ?_)
    · linarith only [(sides s).1, hr.zone_width s, hr.one_div_fee, hr.fee_le]
    · rw [width]; exact mul_nonneg r.one_sub_pos.le s.ℓ_pos.le
  have nn := mul_nonneg r.one_sub_pos.le (mul_nonneg r.one_sub_pos.le s.ℓ_pos.le)
  apply (mul_le_mul_of_nonneg_right (Discount.four r.ε_pos.le r.ε_lt.le) s.ℓ_pos.le).trans
  simp only [mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg r.one_sub_pos.le nn) r.one_sub_le).trans
    (mul_le_mul (by linarith only [hr.fee_le,r.ε_pos]) one nn hr.qpos.le)

namespace Court

variable (hp : Court r g w e η) (s : Stage r)
variable [CompleteSpace X]

/-- Candidate near the raised level, delivered into a window. -/
lemma near_zone (F : Score X) {a : Blob I} (ha : s.Shape a) (hl : w.Low a)
    (hz : a.B.x - w.zone ∈ interval s) :
    Near s (hp.bank s (day ι)) F (g.simplex a) F := by
  obtain ⟨b,c,hc⟩ := nearest s hz
  let p := hp.seed s a.paint w.zone b c
  have hm : hp.Member s (day ι) p := by
    refine ⟨hp.seed_shape .., rfl,?_,w.zone, by simp [bases], b,c,rfl⟩
    intro i
    simpa [p,seed,colors] using hl.labels i
  have dist : |a.B.x - p.B.x| ≤ r.spacing/2 * s.ℓ := by
    rw [show p.B.x = w.zone + (r.center b c-1/2) * s.ℓ from rfl, ← sub_sub]
    exact hc
  have sp : r.spacing ≤ 1 :=
    r.spacing_le.trans (div_le_self zero_le_one (by exact_mod_cast r.M_pos))
  have lt := dist.trans_lt (mul_lt_of_lt_one_left s.ℓ_pos (by linarith only [sp]))
  refine ⟨rfl,hp.standard s ha,_,hm.mem,?_⟩
  rw [ha.overlap hm.toShape hp.toOk hp.layout hl.tint rfl lt, hp.mass]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (((div_le_iff₀ s.ℓ_pos).mpr dist).trans (half_le_self r.spacing_pos.le)) _)
    (mul_nonneg hp.W_pos.le (sq_nonneg _))

lemma band_near {F} (h : F ∈ (hp.bank s univ).set) :
    Offer r e (w.bandM * ((1-4*r.ε) * s.v ⊥))
      (Near s (hp.bank s (day ι)) F) := by
  obtain ⟨a,ha,rfl⟩ := hp.of_mem s h
  have he := hp.good.echo_low ha.tinyBox.toWide (ha.night (mem_univ _)).1
    (ha.all_low (fun _ => mem_univ _))
  have small := (hp.period s).trans (by norm_num : (0.54:ℝ) ≤ 1)
  refine hp.offer (he (left s) (right s)
    ((neg_le_neg small).trans (sides s).1) ((sides s).2.trans zero_le_one)
    (by rw [width]; exact hp.window_len s)) ?_ ?_ ?_
  · rw [mul_left_comm _ w.bandM, ha.height, ha.tint, s.v_bot,
      mul_left_comm _ (s.h / r.W * r.tint)]
    apply mul_le_mul_of_nonneg_left _ hp.good.bandM_pos.le
    apply le_trans _ (mul_le_mul_of_nonneg_left (window hp.toReady s)
      (mul_nonneg (div_nonneg s.h_pos.le hp.W_pos.le) hp.tint_pos.le))
    exact le_of_eq (by ring)
  · exact mul_nonneg hp.good.bandM_pos.le (mul_nonneg hp.ε4.le (hp.v_pos s ⊥).le)
  · rintro v u ⟨e,hz,k,l⟩
    refine .inr (hp.near_zone s _ ?_ l hz)
    exact ⟨by rw [e,FreqBox.trans_h,ha.height],
      by rw [e,FreqBox.trans_len,ha.len], by rw [l.tint,hp.tint], k.trans ha.slope⟩

end Court
end BSD.H.Restrict.Move

/-!
# Band move: auxiliary and test

Both use wide translation windows that ensure coverage of the zone.
The auxiliary blob is a band ramp of nearly full mass.
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

namespace Court

variable (hp : Court r g w e η) (s : Stage r)
variable {a : Blob I}

lemma exp_gate {b ℓ δ : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hℓ : 0 ≤ ℓ)
    (hδ : 0 ≤ δ) (h : ℓ ≤ b) (hloss : 4*ℓ ≤ δ*b) :
    (1-δ)*(1-exp (-b)) ≤ exp (-ℓ) - exp (ℓ-b) := by
  have half : b ≤ 2*(1-exp (-b)) := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos (-b)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at a
    have nn := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hb))
    linear_combination a+(1-exp (-b))*hb'
  have e := exp_le_one_iff.mpr (sub_nonpos.mpr h)
  have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-ℓ)) (exp_pos (ℓ-b)).le
  rw [← exp_add, ← add_sub_assoc, neg_add_cancel, zero_sub] at a
  linear_combination (δ/2)*half + hloss/2 + a + ℓ*e + add_one_le_exp (-ℓ)

/-- General offer from the window covering the zone. -/
lemma band_offer (h : OpenBand r w a)
    {q : ℝ} {R : Score X → Score X → Prop}
    (rate : q ≤ (1-r.fee/4) * ((1-r.fee/4) * yieldBand r a))
    (hq : 0 ≤ q)
    (rel : ∀ b : Blob I, b.OK r.W → b.k = a.k → b.paint = a.paint →
      w.star ⊆ b.tint → hp.zoneBox s ≤ b.B → R (g.simplex a) (g.simplex b)) :
    Offer r e (w.bandM * q) R := by
  have he := hp.good.echo_test (h.wide hp.toReady) h.launch h.toTest
  let l := s.ℓ - a.B.len
  let u := -s.ℓ
  let c := 1-r.fee/4
  have ll : -a.B.len ≤ l := by dsimp [l]; linarith only [s.ℓ_pos]
  have low : -1 ≤ l := (neg_le_neg (a.B.len_le'.trans (by norm_num))).trans ll
  have high : u ≤ 1 := (neg_nonpos.mpr s.ℓ_pos.le).trans zero_le_one
  have hδ := div_nonneg hp.fee_pos.le (by norm_num : (0:ℝ) ≤ 4)
  have hl := (hp.zone_loss s).trans (mul_le_mul_of_nonneg_left h.len hδ)
  have width : c * a.B.len ≤ u-l := by
    dsimp [c,u,l]; linarith only [hl,s.ℓ_pos]

  have wide : 1/(r.N:ℝ)^4 ≤ u-l := by
    apply hp.wide_half.trans
    rw [← mul_one_div, mul_comm]
    exact (mul_le_mul (by linarith only [hp.less_fee]) h.len hp.floor_pos.le
      hp.qpos.le).trans width

  refine hp.offer (he l u low high wide) ?_ (mul_nonneg hp.good.bandM_pos.le hq) ?_
  · rw [mul_left_comm _ w.bandM]
    apply mul_le_mul_of_nonneg_left _ hp.good.bandM_pos.le
    apply rate.trans
    apply mul_le_mul_of_nonneg_left _ hp.qpos.le
    have hw := exp_gate a.B.len_pos.le (a.B.len_le'.trans (by norm_num)) s.ℓ_pos.le hδ
      ((hp.zone_width s).trans h.len) hl
    apply le_trans _ (mul_le_mul_of_nonneg_left hw
      (mul_nonneg (div_nonneg a.B.pos.le hp.W_pos.le) (I.frac_nonneg a.tint)))
    rw [yieldBand,bandRate,FreqBox.μ]
    apply le_of_eq
    have := a.B.len_pos
    have := hp.W_pos
    field_simp
  · rintro v b ⟨he',hx,k,p,t⟩
    refine .inl (rel b ⟨?_,?_⟩ k p t ?_)
    · rw [he',FreqBox.trans_μ]; exact h.usable
    · rw [k]; exact h.nn
    · have len : b.B.y - b.B.x = a.B.len := by
        rw [← FreqBox.len,he',FreqBox.trans_len]
      rw [FreqBox.le_iff, FreqBox.band_subset, zone_x, zone_y, zone_h]
      refine ⟨?_,by rw [he',FreqBox.trans_h]; exact h.age⟩
      dsimp [l,u] at hx
      constructor <;> linarith only [hx.1,hx.2,len]

lemma band_aux [CompleteSpace X] :
    Auxiliary s e w.bandM (hp.bank s (day ι)) := by
  let c := 1-r.fee/4
  let x := 1/(r.N:ℝ)
  have x1 : x ≤ 0.54 := hp.floor_small.trans (by norm_num)
  have cx : c ≤ 1-x := sub_le_sub_left hp.quarter_floor _
  have xp : 0 < 1-x := hp.qpos.trans_le cx
  choose p hl using hp.good.tests
  let B := FreqBox.ofLen 0 x (r.W * (1-x) / x) hp.floor_pos x1
    (div_pos (mul_pos hp.W_pos xp) hp.floor_pos)
  have len : B.len = x := FreqBox.ofLen_len ..
  have mass : B.μ = r.W * (1-x) := by
    rw [FreqBox.μ,len]
    exact div_mul_cancel₀ _ hp.floor_pos.ne'
  let a := Blob.mk B univ p 0
  have h : OpenBand r w a := by
    refine ⟨⟨?_, le_rfl⟩, ⟨hp.good.all,hl⟩, ?_, ?_, len.ge⟩
    · exact mass.le.trans (mul_le_of_le_one_right hp.W_pos.le
        (sub_le_self _ hp.floor_pos.le))
    · change |(0:ℝ)| ≤ _
      exact le_trans (by norm_num) hp.range_big
    · change x ≤ _ / x
      have : x ≤ (1000:ℝ)⁻¹ := hp.floor_small
      rw [le_div_iff₀ hp.floor_pos]
      exact mul_le_mul hp.floor_W (by linarith only [this]) hp.floor_pos.le hp.W_pos.le

  refine ⟨g.simplex a,g.simplex_nonneg _,g.simplex_le_one _,?_,?_,?_⟩
  · rw [Round.tiny]
    exact hp.good.launch (h.wide hp.toReady) h.launch (.inr h.toTest)
  · intro F hF
    obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
    apply le_of_eq
    apply pred_disjoint
    apply hp.band_disjoint hb.tinyBox.toOK h.toOK
    · apply FreqBox.band_disjoint.mpr
      right
      change 0 + x ≤ _
      apply le_trans _ (FreqBox.band_subset.mp (hb.in_zone notMem_day).1).1
      rw [zone_x]
      linarith only [hp.good.zone,x1,hp.period s]
    · have small : (hp.zoneBox s).μ ≤ x * r.W := by
        rw [FreqBox.μ,zone_len,zone_h]
        exact mul_le_mul_of_nonneg_left ((hp.toReady.zone_len s).trans hp.floor_W) hp.floor_pos.le
      exact (add_le_add
        ((FreqBox.μ_mono (hb.in_zone notMem_day)).trans small) mass.le).trans
        (le_of_eq (by ring))

  · refine hp.band_offer s h ?_ hp.less_fee.le ?_
    · have yy : c * c ≤ yieldBand r a := by
        change _ ≤ bandRate B.len * (B.μ / r.W * I.frac univ)
        rw [len,mass,mul_div_cancel_left₀ _ hp.W_pos.ne', I.frac_univ,mul_one]
        have hb : 1-x ≤ bandRate x := le_trans
          (by linarith only [add_one_le_exp (-x)]) (le_bandRate hp.floor_pos)
        exact mul_le_mul (cx.trans hb) cx hp.qpos.le (xp.le.trans hb)
      calc
        _ = 1-4*(r.fee/4) := by ring
        _ ≤ c * (c * (c*c)) :=
          Discount.four (div_nonneg hp.fee_pos.le (by norm_num)) (sub_nonneg.mp hp.qpos.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left yy hp.qpos.le) hp.qpos.le
    · intro b hb k _ t hz
      refine ⟨rfl,g.simplex_nonneg _,g.simplex_le_one _,?_⟩
      intro F hF
      obtain ⟨b',hb',rfl⟩ := hp.of_mem s hF
      apply hb'.predict hb notMem_day hz t
      · simp [k,a]
      · rw [k]; exact fun _ => hp.L_pos.le

lemma band_test (h : Visit r w a) :
    Offer r e (w.bandM * ((1-r.fee) / slope r a ⊥))
      (Above (g.simplex a) (g.simplex (hp.test s a (day ι)))) := by
  refine hp.band_offer s h.toOpenBand ?_
    (div_nonneg hp.less_fee.le (zero_le_one.trans (h.band_one hp.toReady))) ?_
  · change _ / (yieldBand r a)⁻¹ ≤ _
    rw [div_inv_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg r.fee,hp.fee_pos])
      (h.yield_pos hp.toReady).le
  · intro b hb k p t hz
    refine ⟨rfl,hp.layout.simplex_mono (hp.test_wide s h _).toOK hb t hz k.le ?_,
      g.simplex_le_one _⟩
    simp [test,p]

theorem dawn [CompleteSpace X] (h : Visit r w a) :
    Switch s e w.bandM ⊥ (slope r a ⊥)
      (hp.bank s univ) (hp.bank s (day ι))
      (g.simplex a) (g.simplex (hp.test s a (day ι))) where
  pos := hp.good.bandM_pos
  ratio := hp.target_ratio s (mem_univ _)
  old := hp.bank_good s _
  new := hp.bank_good s _
  old_price _ hF := by
    obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
    rw [Round.tiny]
    exact hp.good.launch hb.tinyBox.toWide (hb.night (mem_univ _)).1
      (.inl (hb.all_low (fun _ => mem_univ _)))
  new_price _ hF := by
    obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
    exact hp.relax hp.good.bandM_pos (hp.good.fresh hb.tinyBox
      (hb.zone notMem_day) (hb.all_low mem_day))
  raise _ := hp.band_near s
  aux := hp.band_aux s
  d_lo := hp.one_div_fee.trans ((sub_nonneg.mp hp.less_fee.le).trans (h.band_one hp.toReady))
  old_test := ⟨g.simplex_nonneg _,g.simplex_le_one _, by
    rw [Round.tiny]
    exact hp.good.launch (h.wide hp.toReady) h.launch (.inr h.toTest)⟩
  nonneg := g.simplex_nonneg _
  comp := hp.test_comp s h _
  test := hp.band_test s h

end Court
end BSD.H.Restrict.Move

/-!
# Positive-axis moves

Swap directly at the least remaining positive axis. For the auxiliary
comparison use a broad-aperture blob there, predicting zero by
disjointness before the swap, high by covering after it.
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

namespace Court

variable (hp : Court r g w e η) (s : Stage r)
variable {S : Finset (Axis ι)} {i : ι}

omit [Fintype ι] in
/-- Ready to move on that positive axis. -/
structure Turn (S : Finset (Axis ι)) (i : ι) : Prop where
  daytime : ⊥ ∉ S
  mem : (i : Axis ι) ∈ S
  early (j : ι) : (j : Axis ι) ∉ S → j < i

omit [Fintype ι] in
lemma Turn.day_after (h : Turn S i) : ⊥ ∉ S.erase i :=
  fun h' => h.daytime (mem_of_mem_erase h')

namespace Member

variable {hp s} {a : Blob I}

lemma old (ha : hp.Member s S a) (t : Turn S i) : w.Old i a := by
  refine ⟨ha.star, fun j => ?_⟩
  by_cases h : (j : Axis ι) ∈ S
  · exact .inl (ha.low h)
  · exact .inr (.inr ⟨t.early j h, ha.high h⟩)

lemma new (ha : hp.Member s (S.erase i) a) (t : Turn S i) : w.New i a := by
  refine ⟨ha.star, fun j => ?_⟩
  by_cases h : (j : Axis ι) ∈ S.erase i
  · exact .inl (ha.low h)
  · refine .inr ⟨?_,ha.high h⟩
    obtain rfl|hne := eq_or_ne j i
    · exact le_rfl
    exact (t.early j (by simpa [hne] using h)).le

lemma swapped (ha : hp.Member s S a) (t : Turn S i) :
    hp.Member s (S.erase i) (w.swap i a) := by
  refine ⟨⟨ha.height,ha.len,ha.tint,ha.slope⟩, ha.star, ?_, ?_⟩
  · intro j
    obtain rfl|hne := eq_or_ne j i
    · simp [Showcase.swap,colors]
    · simpa [Showcase.swap,colors,hne] using ha.color j
  · rw [bases,_root_.ite_eq_right t.day_after]
    exact ⟨_, mem_singleton.mpr rfl, ha.zone_center t.daytime⟩

end Member

include hp in
lemma swap_offer (i) {a : Blob I} (hw : a.Wide r.W r.N)
    (hz : w.AtZone r.N a) (ho : w.Old i a)
    (hk : 0 < a.k i) (hs : a.k i * a.B.h ≤ 1/√r.N)
    {q} {R : Score X → Score X → Prop} (hr : q ≤ (1-r.fee/4) / a.k i) (hq : 0 ≤ q)
    (h : R (g.simplex a) (g.simplex (w.swap i a)) ∨
      R (g.simplex (w.swap i a)) (g.simplex a)) :
    Offer r e (w.M i * q) R := by
  apply hp.offer (hp.good.echo_swap i hw hz ho hk hs) _
    (mul_nonneg (hp.good.M_pos i).le hq)
  · rintro v b rfl
    exact h
  · rw [mul_div_assoc', mul_comm _ (w.M i), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr (hp.good.M_pos i).le

lemma swap_near [CompleteSpace X] (t : Turn S i) {F}
    (h : F ∈ (hp.bank s S).set) :
    Offer r e (w.M i * ((1-4*r.ε) * s.v i))
      (Near s (hp.bank s (S.erase i)) F) := by
  obtain ⟨a,ha,rfl⟩ := hp.of_mem s h
  refine hp.swap_offer i ha.tinyBox.toWide (ha.zone t.daytime) (ha.old t)
    (zero_lt_one.trans_le (ha.toShape.one_le hp.toOk i)) ?_ ?_
    (mul_nonneg hp.ε4.le (hp.v_pos s i).le) ?_
  · rw [ha.slope,ha.height]
    exact hp.small s i
  · rw [ha.slope, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp.fee_le,r.ε_pos]) (hp.v_pos s i).le
  · have hm := (ha.swapped t).mem
    have hs := (hp.bank_good s _).std hm
    refine .inr ⟨rfl,hs,_,hm,?_⟩
    rw [← hs.inner]
    exact mul_le_of_le_one_right (Score.inner_self_nonneg _) (sub_le_self _ r.spacing_pos.le)

/-! ### Auxiliary -/

include hp in
lemma has_palette : ∃ p : I.Pattern, ∀ j, p j ∈ w.low j := by
  have h (i : ι) : ∃ c, c ∈ w.low i :=
    card_pos.mp ((hp.A_pos i).trans_le (hp.good.qty_lo i))
  exact Classical.skolem.mp h

lemma east_aux [CompleteSpace X] (t : Turn S i) :
    Auxiliary s e (w.M i) (hp.bank s (S.erase i)) := by
  obtain ⟨p,hl⟩ := hp.has_palette
  let z := 1-s.v i
  let k j := if j = i then z⁻¹ else 0
  let a := Blob.mk (hp.zoneBox s) w.star p k

  have lb : 1-r.fee/4 ≤ z := sub_le_sub_left (hp.v_tiny s i) _
  have zz := hp.qpos.trans_le lb
  have zp : 0 < z⁻¹ := inv_pos.mpr zz
  have zb : z⁻¹ ≤ r.L := by
    apply le_trans _ hp.two_le_L
    rw [← one_div, div_le_iff₀ zz]
    linarith only [hp.less_fee,lb]
  have kh (j) : k j ≤ r.L := by unfold k; split; exact zb; exact hp.L_pos.le
  have kn : 0 ≤ k := fun j => by change 0 ≤ k j; unfold k; split; exact zp.le; exact le_rfl
  have ka : a.k i = z⁻¹ := _root_.ite_eq_left rfl
  have hw := hp.wide_zone s p kn
  have ho : w.Old i a := ⟨rfl,fun j => .inl (hl j)⟩
  have hz := hp.at_zone s p k
  refine ⟨g.simplex a,g.simplex_nonneg _,g.simplex_le_one _,?_,?_,?_⟩
  · rw [Round.tiny]; exact hp.good.old i hw hz ho
  · intro F hF
    obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
    apply le_of_eq
    apply pred_disjoint
    refine hp.stripe_disjoint hb.tinyBox.toOK hw.toOK (hp.zone_fit s)
      (hb.in_zone t.day_after) le_rfl hb.star i ?_
      (hp.v_pos s i) zz (by simp [z]) (congrFun hb.slope i) ka
    · rw [hb.star,hb.high (notMem_erase _ _)]
      exact fun _ hc => hp.good.high_low hc i _ (hl i)
  · refine hp.swap_offer i (a:=a) hw hz ho (ka.symm ▸ zp) ?_ ?_ hp.less_fee.le ?_
    · exact (mul_le_mul_of_nonneg_right (kh i) hp.floor_pos.le).trans hp.slope_small
    · rw [ka, div_inv_eq_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_left lb hp.qpos.le)
      linarith only [hp.fee_pos,sq_nonneg r.fee]
    · refine .inl ⟨rfl,g.simplex_nonneg _,g.simplex_le_one _,?_⟩
      intro F hF
      obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
      refine hb.predict ⟨hw.usable,kn⟩ t.day_after le_rfl (by rfl) ?_ kh
      intro j hj
      change 0 < k j at hj
      have he : j = i := by by_contra hn; simp [k,hn] at hj
      subst j
      simpa [Showcase.swap] using hb.high (notMem_erase _ _)

theorem east [CompleteSpace X] (t : Turn S i) {a} (h : Visit r w a) :
    Switch s e (w.M i) i (slope r a i) (hp.bank s S) (hp.bank s (S.erase i))
      (g.simplex (hp.test s a S)) (g.simplex (hp.test s a (S.erase i))) := by
  have hw := hp.test_wide s h S
  have hz := hp.test_zone s a S
  have ho : w.Old i (hp.test s a S) := by
    refine ⟨rfl,fun j => .inr ?_⟩
    simp only [test]
    split
    · exact .inl (h.labels j)
    · rename_i hj; exact .inr ⟨t.early j hj,rfl⟩
  refine {
    pos := hp.good.M_pos i
    ratio := hp.target_ratio s t.mem
    old := hp.bank_good s S
    new := hp.bank_good s _
    old_price := ?_
    new_price := ?_
    raise := fun _ => hp.swap_near s t
    aux := hp.east_aux s t
    d_lo := h.lo i
    old_test := ⟨g.simplex_nonneg _, g.simplex_le_one _, by
      rw [Round.tiny]
      exact hp.good.old i hw hz ho⟩
    nonneg := g.simplex_nonneg _
    comp := hp.test_comp s h _
    test := ?_
  }
  · intro F hF
    obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
    rw [Round.tiny]
    exact hp.good.old i hb.tinyBox.toWide (hb.zone t.daytime) (hb.old t)
  · intro F hF
    obtain ⟨b,hb,rfl⟩ := hp.of_mem s hF
    exact hp.relax (hp.good.M_pos i) (hp.good.new i hb.tinyBox (hb.zone t.day_after) (hb.new t))
  · have hk := h.positive hp.toReady i
    refine hp.swap_offer i hw hz ho hk ?_ ?_ (div_nonneg hp.less_fee.le hk.le) ?_
    · exact (mul_le_mul_of_nonneg_right (h.hi i) hp.floor_pos.le).trans hp.slope_small
    · exact div_le_div_of_nonneg_right (by linarith only [hp.fee_pos]) hk.le
    · rw [test_swap]
      exact .inl ⟨rfl,le_rfl,g.simplex_le_one _⟩

end Court
end BSD.H.Restrict.Move

/-!
# Moving a visit through all axes
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {V : Type} {e : Effects X V} {η : ℝ}

variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {G : Score X → Score Y}

namespace Court

variable (hp : Court r g w e η) (s : Stage r)

/-- Finishing bin mass hypothesis (a Gaussian max upper bound). -/
def Endgame (hp : Court r g w e η) (s : Stage r) (G : Score X → Score Y) :=
  ∀ b z, |z| ≤ log r.L →
    size (⨆ c, s.hi G (g.simplex (hp.finish s b c)) z) ≤ exp (-z) * (1+r.ε) * s.purse

/-- Starting cuts. -/
def cut (hp : Court r g w e η) (s : Stage r) (G : Score X → Score Y)
    (j : ℝ) : Y := (hp.bank s univ).join s G j

variable (he : hp.Endgame s G)
include he

lemma mass_end (f z) (hz : |z| ≤ log r.L) :
    ((hp.bank s ∅).profile s G f).m z ≤ (1+r.ε) * exp (-z) := by
  let grp j b := ⨆ c, s.hi G (g.simplex (hp.finish s b c)) j
  have one (j) : size ((hp.bank s ∅).join s G j) ≤ ∑ b, size (grp j b) := by
    apply le_trans _ (size_finset_sup_le univ (grp j))
    apply size_mono
    rw [Bank.join]
    refine iSup₂_le fun F hF => ?_
    obtain ⟨b,c,rfl⟩ := hp.end_mem s hF
    apply le_trans _ (le_sup (f:=grp j) (mem_univ b))
    exact le_iSup_of_le c le_rfl
  simp only [Bank.profile, div_le_iff₀ (hp.target_pos s _)]
  rw [target_eq,prod_empty,mul_one,Stage.prize]
  apply ((one z).trans (sum_le_sum (fun b _ => he b z hz))).trans
  simp [Round.Bin]
  exact le_of_eq (by ring)

variable [CompleteSpace X] [CompleteSpace Y] {a : Blob I}

/-- Profiles along the route (at each suffix S of remaining axes). -/
def path (hp : Court r g w e η) (s : Stage r) (G : Score X → Score Y)
    (a : Blob I) (S : Finset (Axis ι)) : Profile :=
  (hp.bank s S).profile s G (g.simplex (if ⊥ ∈ S then a else hp.test s a S))

theorem route (ht : Trusted s e G) (h : Visit r w a) :
    Profile.Run r.ε (log r.L) (slope r a) (hp.path s G a) := by
  unfold path
  constructor
  · simp only [notMem_empty, ↓reduceIte]
    have b := hp.bank_good s ∅
    exact ⟨b.sound hp.toReady G _, hp.mass_end s he _,
      b.terminal hp.toReady ht.tails (g.simplex_nonneg _)
        (g.simplex_le_one _) (fun _ => hp.terminal s h)⟩
  intro S i up hi low
  induction i using WithBot.recBotCoe with
  | bot =>
    rw [_root_.ite_eq_left hi,_root_.ite_eq_right (notMem_erase _ _),
      eq_univ_of_forall (fun j => up ⊥ hi j bot_le)]
    exact (hp.dawn s h).step hp.toReady ht
  | coe i =>
    have t : Turn S i := ⟨fun k => (WithBot.bot_lt_coe i).not_ge (low ⊥ k),hi,
      fun j hj => lt_of_not_ge (fun k => hj (up _ hi _ (WithBot.coe_le_coe.mpr k)))⟩
    rw [_root_.ite_eq_right t.daytime,_root_.ite_eq_right t.day_after]
    exact (hp.east s t h).step hp.toReady ht

end Court
end BSD.H.Restrict.Move

end OAI.NumberTheory.BirchSwinnertonDyer
