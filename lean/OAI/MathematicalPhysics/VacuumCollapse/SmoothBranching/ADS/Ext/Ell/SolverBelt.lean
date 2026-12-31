module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# The belt and the localization radius

Some basic tools to work on the Cartesian belt in the zoom calculus.
It is a union of `disc 0`s, and strictly inside the raw belt. We also give an
API for price of the regularized radius (the index of the tests in `KY`).
In particular we take care of transferring the price through the power
used in its definition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra AxK

variable [Zoom]
  {x y : KV 4} {u : Hy (V 4)}

open OfScientific in
theorem real_decimal (n : ℕ) (b : Bool) (d : ℕ) :
    K.real (ofScientific n b d) = ofScientific n b d := by
  erw [NNRatCast.toOfScientific_def, map_nnratCast]; rfl

open OfScientific in
theorem reads_decimal (n : ℕ) (b : Bool) (d : ℕ) :
    Reads (ofScientific n b d : K) (ofScientific n b d) :=
  real_decimal n b d ▸ Reads.real _

/-! ## Belt geometry -/

theorem kSourceAnn_subset : kSourceAnn ⊆ kBelt := fun _ h =>
  Or.inl ⟨le_trans (by norm_num) h.1, le_trans h.2 (by norm_num)⟩

private theorem widen {a b : ℝ} {r : K} (ab : a < b) (h : High 0 (r - K.real b)) :
    K.real a < r := by
  have low : Low 0 (K.real b - K.real a) :=
    map_sub K.real b a ▸ (ExactPrice.real (sub_pos.mpr ab).ne').low
  have d := h.abs_lt low
  rw [abs_of_pos (sub_pos.mpr (K.real_strictMono ab)), abs_lt] at d
  exact sub_lt_sub_iff_right _ |>.mp (by simpa only [neg_sub] using d.1)

private theorem widen₂ {a b : ℝ} {r : K} (ab : a < b) (h : High 0 (r - K.real a)) :
    r < K.real b := by
  have low : Low 0 (K.real b - K.real a) :=
    map_sub K.real b a ▸ (ExactPrice.real (sub_pos.mpr ab).ne').low
  have d := h.abs_lt low
  rw [abs_of_pos (sub_pos.mpr (K.real_strictMono ab)), abs_lt] at d
  exact sub_lt_sub_iff_right _ |>.mp d.2

theorem kBelt_margin (hx : x ∈ kBelt) : 2.35 < srad x ∧ srad x < 5.05 := by
  change srad x ∈ Set.Icc _ _ ∨ _ at hx
  rw [← real_decimal, ← map_ofNat K.real] at hx
  rw [← real_decimal, ← real_decimal]
  rcases hx with h | h | h
  · exact ⟨(K.real_strictMono (by norm_num)).trans_le h.1,
      h.2.trans_lt (K.real_strictMono (by norm_num))⟩
  · exact ⟨widen (by norm_num) h, widen₂ (by norm_num) h⟩
  · exact ⟨widen (by norm_num) h, widen₂ (by norm_num) h⟩

theorem kBelt_price (hx : x ∈ kBelt) : Price 0 (srad x) := by
  have m := kBelt_margin hx
  rw [← real_decimal, ← real_decimal] at m
  exact (Price.real _).of_le ((show 0 ≤ K.real 2.35 by rw [real_decimal]; norm_num).trans m.1.le) m.2.le

section
variable [AxK.Theory]

theorem kBelt_raw (hr : Reads x u) (hx : x ∈ kBelt) :
    Ev (2.35 < Ax.srad u ∧ Ax.srad u < 5.05) :=
  let h := model_srad (Set.mem_univ _) hr
  let m := kBelt_margin hx
  ((reads_decimal ..).ev_lt h m.1).and (h.ev_lt (reads_decimal ..) m.2)

theorem kBelt_belt (hr : Reads x u) (hx : x ∈ kBelt) : Ev (u ∈ belt) :=
  (kBelt_raw hr hx).mono fun h => ⟨h.1.le, h.2.le⟩

theorem kBelt_sourceAnn (hr : Reads x u) (hu : Ev (u ∈ sourceAnn)) :
    x ∈ kBelt :=
  let h := model_srad (Set.mem_univ _) hr
  have l : 2.5 ≤ srad x := (reads_decimal ..).le h (hu.mono fun g => g.1)
  have r : srad x ≤ 4.1 := h.le (reads_decimal ..) (hu.mono fun g => g.2)
  Or.inl ⟨le_trans (by norm_num) l, le_trans r (by norm_num)⟩

theorem kSourceAnn_raw (hr : Reads x u) (hx : x ∈ kSourceAnn) :
    Ev (u ∈ sourceAnn) := by
  have h := model_srad (Set.mem_univ _) hr
  have l : 2.5 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  have r : srad x < 4.1 := lt_of_le_of_lt hx.2 (by norm_num)
  filter_upwards [(reads_decimal ..).ev_lt h l, h.ev_lt (reads_decimal ..) r] with _ l r
  exact ⟨l.le, r.le⟩

theorem high_srad_sub {p} (h : High p (y-x)) : High p (srad y - srad x) :=
  let ⟨_, hq, h⟩ := h
  ⟨_, hq, price_srad_sub h⟩

theorem kBelt_disc (hx : x ∈ kBelt) : disc 0 x ⊆ kBelt := by
  intro y hy
  have d := high_srad_sub (mem_disc.mp hy)
  rcases hx with h | h | h
  · rcases le_total 2.4 (srad y) with a | a
    · rcases le_total (srad y) 5 with b | b
      · exact .inl ⟨a,b⟩
      · exact .inr (.inr (d.of_abs_le (by
          rw [abs_of_nonneg (sub_nonneg.mpr b)]
          exact (sub_le_sub_left h.2 _).trans (le_abs_self _))))
    · exact .inr (.inl (d.sub_symm.of_abs_le (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr a)]
        exact (sub_le_sub_right h.1 _).trans (le_abs_self _))))
  · exact .inr (.inl (d.sub_trans h))
  · exact .inr (.inr (d.sub_trans h))

theorem kBelt_disc_compl (hx : x ∉ kBelt) : disc 0 x ⊆ kBeltᶜ :=
  fun _ hy h => hx (kBelt_disc h (mem_disc.mpr (mem_disc.mp hy).sub_symm))

private theorem ev_srad_change {c : K} (hc : 0 < c) :
    ∀ᶠ y in nhdsZ x, |srad y - srad x| < c := by
  obtain ⟨p, hp⟩ := exists_low hc.ne'
  filter_upwards [eventually_high_nhdsZ (x:=x) p] with y h
  simpa only [abs_of_pos hc] using (high_srad_sub h).abs_lt hp

theorem ev_kSourceAnn_compl (hx : x ∉ kSourceAnn) :
    ∀ᶠ y in nhdsZ x, y ∉ kSourceAnn := by
  rcases lt_or_ge (srad x) 2.6 with h | h
  · filter_upwards [ev_srad_change (x:=x) (sub_pos.mpr h)] with y d hy
    exact not_lt.mpr (sub_le_sub_right hy.1 _) (abs_lt.mp d).2
  · have a : 4 < srad x := lt_of_not_ge fun b => hx ⟨h,b⟩
    filter_upwards [ev_srad_change (x:=x) (sub_pos.mpr a)] with y d hy
    rw [abs_sub_comm] at d
    exact not_lt.mpr (sub_le_sub_left hy.2 _) (abs_lt.mp d).2

theorem kBelt_shiftT (t : K) : shiftT t x ∈ kBelt ↔ x ∈ kBelt := by
  change srad (shiftT t x) ∈ _ ∨ _ ↔ _
  rw [srad_shiftT]; rfl

theorem kBelt_rot (z : K) : rot z x ∈ kBelt ↔ x ∈ kBelt := by
  change srad (rot z x) ∈ _ ∨ _ ↔ _
  rw [srad_rot]; rfl

theorem kBelt_rev : rev x ∈ kBelt ↔ x ∈ kBelt := by
  change srad (rev x) ∈ _ ∨ _ ↔ _
  rw [srad_rev]; rfl

end

/-! ## Radius -/

variable {h : K} {p q r : ℝ}

abbrev Radius (h : K) (x : KV 4) (q : ℝ) : Prop :=
  ExactPrice (10*q) (radius10 h x)

private theorem pow_price_iff (a : K) {n : ℕ} (hn : 0 < n) :
    Price (n*p) (a^n) ↔ Price p a := by
  refine ⟨fun hp => ?_, fun h => h.pow _⟩
  by_contra h
  obtain ⟨r, hr, hr'⟩ := not_price_iff.mp h
  exact not_lt.mpr (hp.le (hr'.pow n)) (mul_lt_mul_of_pos_left hr (Nat.cast_pos.mpr hn))

private theorem add_price_iff {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Price p (a+b) ↔ Price p a ∧ Price p b :=
  ⟨fun hp => ⟨hp.of_le ha (le_add_of_nonneg_right hb), hp.of_le hb (le_add_of_nonneg_left ha)⟩,
    fun g => g.1.add g.2⟩

private theorem nine (a : K) :
    Price (10*p) (a^9) ↔ Price (p/0.9) a := by
  rw [show 10*p = (9:ℕ) * (p/0.9) by push_cast; ring]
  exact pow_price_iff a (by decide)

private theorem ten (a : K) :
    Price (10*p) (a^10) ↔ Price p a := by
  simpa using pow_price_iff (p := p) a (show 0 < 10 by decide)

theorem radius10_price_iff (hh : 0 ≤ h) :
    Price (10*q) (radius10 h x) ↔
      Price (q/0.9) h ∧ Price q (srad x - 3) ∧ Price q (x 3) := by
  rw [radius10, add_price_iff (by positivity) (by positivity),
    add_price_iff (by positivity) (by positivity), and_assoc, nine, ten, ten]

theorem Radius.total (hh : 0 < h) (x) : ∃ q, Radius h x q := by
  have pos : 0 < radius10 h x := by unfold radius10; positivity
  obtain ⟨p, hp⟩ := exists_exact pos.ne'
  exact ⟨p/10, by unfold Radius; rwa [mul_div_cancel₀ _ (by norm_num)]⟩

theorem Radius.unique (g : Radius h x q) (g' : Radius h x r) : q = r :=
  mul_left_cancel₀ (by norm_num) (ExactPrice.uniq g g')

theorem Radius.le_iff (g : Radius h x q) (hh : 0 ≤ h) :
    p ≤ q ↔ Price (p/0.9) h ∧ Price p (srad x - 3) ∧ Price p (x 3) := by
  rw [← radius10_price_iff hh, ExactPrice.price_iff g,
    mul_le_mul_iff_right₀ (by norm_num)]

theorem Radius.le_of_low (g : Radius h x q) (hh : 0 ≤ h)
    (low : Low p h) : q ≤ 0.9 * p :=
  (div_le_iff₀' (by norm_num)).mp (((g.le_iff hh).mp le_rfl).1.le low)

theorem Radius.patch (g : Radius h x q) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (a : Patch h p x) : q ≤ 4*p := by
  have hp' : p ≤ 4*p := le_mul_of_one_le_left hp (by norm_num)
  have vals := (g.le_iff hh).mp le_rfl
  rcases a with a | a | a
  · exact (g.le_of_low hh a).trans
      (mul_le_of_le_one_left (hp.trans hp') (by norm_num))
  · exact (vals.2.1.le a).trans hp'
  · exact (vals.2.2.le a).trans hp'

section
variable [AxK.Theory]

theorem Radius.nonneg (g : Radius h x q) (hh : 0 ≤ h) (hx : x ∈ kBelt)
    (hp : Price 0 h) : 0 ≤ q := by
  have s := kBelt_price hx
  refine (g.le_iff hh).mpr ⟨by rwa [zero_div], s.sub (.ofNat _),
    (price_srad_iff.mp s).apply 2⟩

theorem Patch.disc (a : Patch h p x) {y} (hy : y ∈ disc p x) : Patch h p y := by
  rcases a with a | a | a
  · exact Or.inl a
  · refine Or.inr (Or.inl ?_)
    simpa only [add_comm (srad x - _), sub_add_sub_cancel] using
      a.add (high_srad_sub (mem_disc.mp hy))
  · refine Or.inr (Or.inr ?_)
    simpa only [Pi.sub_apply, add_sub_cancel] using a.add ((mem_disc.mp hy).apply 3)

private theorem through (hh : 0 ≤ h) (px : Price (10*q) (radius10 h x))
    (d : Price q (y-x)) : Price (10*q) (radius10 h y) := by
  obtain ⟨h,s,t⟩ := (radius10_price_iff hh).mp px
  exact (radius10_price_iff hh).mpr ⟨h, (price_srad_sub d).sub_trans s, by
    simpa only [Pi.sub_apply, sub_add_cancel] using (d.apply 3).add t⟩

theorem Radius.disc (g : Radius h x q) (hh : 0 ≤ h)
    (hy : y ∈ disc q x) : Radius h y q := by
  refine ⟨through hh g.price (mem_disc.mp hy).price, ?_⟩
  rintro ⟨r,hr,pr⟩
  obtain ⟨s,hs,d⟩ := (mem_disc.mp hy).sub_symm
  have ten : (0:ℝ)<10 := by norm_num
  exact g.low (Price.high (through hh
    (pr.mono ((le_div_iff₀' ten).mp (min_le_right _ _)))
    (d.mono (min_le_left ..))) (mul_lt_mul_of_pos_left
      (lt_min hs ((lt_div_iff₀' ten).mpr hr)) ten))

end

/-! ## Passing from or to a raw radius -/

variable {hr : Hy ℝ}

private theorem root (hh : Reads h hr) (pos : Ev (0 ≤ hr)) :
    ∃ a : K, Reads a (hr ^ (0.9 : ℝ)) ∧ 0 ≤ a ∧ a^10 = h^9 := by
  have g : Moderate (hr ^ (0.9 : ℝ)) :=
    ((Moderate.const 1).add hh.moderate).of_bound
      (.of_le (pos.mono fun p => Real.rpow_nonneg p _) (pos.mono fun [_] p => by
        rcases le_total hr 1 with q | q
        · exact (Real.rpow_le_one p q (by norm_num)).trans (le_add_of_nonneg_right p)
        · calc
            _ ≤ hr ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le q (by norm_num)
            _ ≤ _ := by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one))
  obtain ⟨a, ha⟩ := g.exists_value
  refine ⟨a, ha, ha.nonneg (pos.mono fun p => Real.rpow_nonneg p _),
    (ha.pow 10).eq (hh.pow 9) ?_⟩
  filter_upwards [pos] with _ hp
  rw [← Real.rpow_mul_natCast hp]
  norm_num

variable [AxK.Theory]

theorem Radius.reads (g : Radius h x q) (hh : Reads h hr) (hx : Reads x u)
    (pos : Ev (0 ≤ hr)) :
    ∃ b : K, Reads b (radius hr u) ∧ ExactPrice q b := by
  obtain ⟨a, ha, pa, e⟩ := root hh pos
  let b := a + |srad x - 3| + |x 3|
  refine ⟨b, (ha.add ((model_srad (Set.mem_univ _) hx).sub (.ofNat _)).abs).add
    (hx.apply 3).abs, ?_⟩
  have iff (p) : Price p b ↔ p ≤ q := by
    unfold b
    rw [add_price_iff (add_nonneg pa (abs_nonneg _)) (abs_nonneg _),
      add_price_iff pa (abs_nonneg _), price_abs_iff, price_abs_iff, ← ten a, e, nine,
      and_assoc, g.le_iff (hh.nonneg pos)]
  exact ⟨(iff q).mpr le_rfl, fun ⟨p,hp,v⟩ => hp.not_ge ((iff p).mp v)⟩

theorem Radius.thin (g : Radius h x q) (hh : Reads h hr) (hx : Reads x u)
    (pos : Ev (0 ≤ hr)) :
    radius hr u ≐[thin] stepR q :=
  let ⟨_, hb, e⟩ := g.reads hh hx pos
  hb.exactPrice_iff.mp e

theorem Radius.shadow (g : Radius h x q) (hh : Reads h hr) (hx : Reads x u)
    (pos : Ev (0 ≤ hr)) :
    ExactPrice q (K.of (radius hr u)) :=
  let ⟨_, hb, e⟩ := g.reads hh hx pos
  hb.of_eq.symm ▸ e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
