module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Envelope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Impl.Alpha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen.JImpl

open Vol

open Vol.Ban Filter
open scoped ENNReal Topology

set_option autoImplicit false


variable {P : Probe}


open Probe Probe.RAb Det.Impl

namespace Fill

variable [P.Saturated] {X Y : Ban ℂ P}
variable (f : Wheel X Y) (g : Wheel Y X)

/-- Ball of affordable lifts: contribution to the k-th later
coefficient ≤ (k+1)⁻². -/
def budget (a : ℝ) : X.obj.Part :=
  B X a ⊓ ⨅ k : ℕ, if k = 0 then ⊤ else
    (B Y (-(2*Real.log (k+1)))).preimage (f.series k).hom

lemma budget_cost (a : ℝ) : h (B X a) (budget f a) ≤ edge f a := by
  rw [budget, h_inf_self]
  refine (h_iInf_le ..).trans (ENNReal.tsum_le_tsum fun k ↦ ?_)
  split
  · simp
  · rename_i hk
    rw [h_ocost _ (c := -a-2*Real.log (k+1)) (by ring)]
    exact (ocost_mono _ (by linarith)).trans
      (le_mul_of_one_le_left' (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))

lemma bill (a : ℝ) :
    h (Cy (g.series 0) 1) ((budget f a).image (f.series 0).hom) ≤
      fill (f.series 0) (g.series 0) (a-1) + edge f a := by
  rw [← h_Cy]
  exact (h_triangle ..).trans (add_le_add le_rfl ((h_image_le ..).trans (budget_cost f a)))

def slot (Y : Ban ℂ P) (i j : ℕ) : Y.obj.Part :=
  if j < i then ⊥ else Y.ball (1 + 1/(((j-i:ℕ):ℝ)+1))

/-- Residual invariant: a cycle beginning at slot i, still
within bounds. -/
def stage (m i : ℕ) : (copies Y (Fin m)).obj.Part :=
  Part.pi (fun j ↦ slot Y i j.val) ⊓
    (⊥ : (copies X (Fin m)).obj.Part).preimage (cut g m).hom

def rest (X : Ban ℂ P) (a : ℝ) (m i : ℕ) : (copies X (Fin m)).obj.Part :=
  Part.pi (fun j ↦ if j.val < i then ⊥ else B X a)

def column {m : ℕ} (i : Fin m) := ι _ i ≫ cut f m

variable {m : ℕ} {U : P.C}

lemma stage_iff (i : ℕ) (y : (copies Y (Fin m)).obj U) :
    stage g m i y ↔ (∀ j, slot Y i j.val (y j)) ∧ (cut g m).hom y = 0 := by
  simp [stage]

lemma lead (i : Fin m) (y : (copies Y (Fin m)).obj U) (hy : stage g m i.val y) :
    Cy (g.series 0) 1 (y i) := by
  obtain ⟨hy, hc⟩ := (stage_iff ..).mp hy
  refine ⟨?_, ?_⟩
  · have hi := hy i
    rw [slot, _root_.ite_eq_right (by simp), Nat.sub_self, Nat.cast_zero, zero_add, div_one] at hi
    exact Y.gauge.mono_mem (Real.add_one_le_exp _) hi
  · rw [Part.preimage_apply, Part.bot_apply]
    have he : (descPi (toe g.series i)).hom y = 0 := by
      change (π _ i).hom ((cut g m).hom y) = 0
      rw [hc]
      rfl
    rw [descPi_apply, Finset.sum_eq_single i, toe_diag] at he
    · exact he
    · intro j _ hji
      rcases hji.lt_or_gt with h|h
      · have hj := hy j
        rw [slot, _root_.ite_eq_left (by omega), Part.bot_apply] at hj
        simp [hj]
      · simp [toe_eq_zero h]
    · simp

lemma column_apply (i j : Fin m) (x : X.obj U) :
    (column f i).hom x j = (toe f.series j i).hom x := by
  change (column f i ≫ π _ j).hom x = _
  rw [column, Category.assoc]
  erw [ι_jet_π]
lemma adjust (hd : Link f g) (i : Fin m) (y : (copies Y (Fin m)).obj U)
    (hy : stage g m i.val y) {a : ℝ} (x : X.obj U) (hx : budget f a x)
    (he : (f.series 0).hom x = y i) :
    stage g m (i.val+1) (y - (column f i).hom x) := by
  obtain ⟨hy, hc⟩ := (stage_iff ..).mp hy
  refine (stage_iff ..).mpr ⟨fun j ↦ ?_, ?_⟩
  · change (slot Y _ _) (y j - (column f i).hom x j)
    rw [column_apply]
    have hj := hy j
    rcases lt_trichotomy j i with h|rfl|h
    · rw [slot, _root_.ite_eq_left (by omega)] at hj ⊢
      rwa [toe_eq_zero h, zero_hom, RAb.zero_apply, sub_zero]
    · rw [toe_diag, he, sub_self]
      exact Part.zero _
    · rw [slot, _root_.ite_eq_right (by omega)] at hj ⊢
      rw [toe, _root_.ite_eq_left h.le]
      rw [budget, Part.inf_apply, Part.iInf_apply] at hx
      have hk := hx.2 (j.val - i.val)
      rw [_root_.ite_eq_right (by omega), Part.preimage_apply, B] at hk
      refine Y.gauge.mono_mem ?_ (Y.gauge.sub_mem (by positivity) (by positivity) hj hk)
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity)]
      rw [show j.val - i.val = (j.val - (i.val+1)) + 1 by omega]
      push_cast
      generalize j.val - (i.val+1) = k
      field_simp
      linarith
  · rw [PreAb.Hom.app_sub, hc, ← RAb.comp_apply, ← comp_hom, column, Category.assoc, cut_zero hd]
    simp

def slab (i : Fin m) (a : ℝ) := (B X a).image (column f i).hom
def target (a : ℝ) (m i : ℕ) := (rest X a m i).image (cut f m).hom

lemma adjust_cost (hd : Link f g) (a : ℝ) (i : Fin m) :
    h (stage g m i.val) (stage g m (i.val+1) + slab f i a) ≤
      fill (f.series 0) (g.series 0) (a-1) + edge f a := by
  have ht : (stage g m i.val).image (π _ i).hom ≤ Cy (g.series 0) 1 :=
    Part.image_le_iff.mpr (fun _ y hy ↦ lead g i y hy)
  refine le_trans ?_ ((h_mono_left ht _).trans (bill f g a))
  rw [h_image]
  apply impose
  rintro U y ⟨hy, hx⟩
  rw [Part.preimage_apply, Part.image_apply] at hx
  apply Part.of_loc
  refine hx.mono ?_
  rintro V r ⟨x,hx,e⟩
  have hs : slab f i a ((column f i).hom x) := Part.mem_image _ hx.1
  simpa using Part.mem_add (adjust f g hd i _ ((stage ..).res r hy) x hx e) hs

lemma target_next (i : Fin m) (a : ℝ) :
    target f a m (i.val+1) + slab f i a ≤ target f a m i.val := by
  let slot' := fun j ↦ if i = j then B X a else ⊥
  have hs : (B X a).image (ι (fun _ ↦ X) i).hom ≤ Part.pi slot' := by
    rw [Part.image_le_iff]
    intro U x hx
    rw [Part.pi_apply]
    intro j
    by_cases h : i = j
    · subst j; simpa [slot'] using hx
    · rw [ι_apply_ne _ h]
      exact Part.zero _
  rw [target, slab, target, column, comp_hom, Part.image_comp, ← Part.image_add]
  apply Part.image_mono
  refine (add_le_add le_rfl hs).trans ?_
  rw [Part.add_le_iff]
  intro U x y hx hy
  rw [rest, Part.pi_apply] at hx ⊢
  rw [Part.pi_apply] at hy
  intro j
  change (if j.val < i.val then ⊥ else B X a) (x j + y j)
  have hx := hx j
  have hy := hy j
  by_cases h : i = j
  · subst j
    rw [_root_.ite_eq_left (by omega), Part.bot_apply] at hx
    simpa [hx, slot'] using hy
  · rw [show slot' j = ⊥ by simp [slot', h], Part.bot_apply] at hy
    rw [hy, add_zero]
    simpa [show j.val < i.val + 1 ↔ j.val < i.val by omega] using hx

lemma step (hd : Link f g) (a : ℝ) (i : Fin m) :
    h (stage g m i.val) (target f a m i.val) ≤
      (fill (f.series 0) (g.series 0) (a-1) + edge f a) +
      h (stage g m (i.val+1)) (target f a m (i.val+1)) :=
  (h_triangle ..).trans (add_le_add (adjust_cost f g hd a i)
    ((h_anti_right _ (target_next f i a)).trans (h_add_r ..)))

lemma stage_end (m : ℕ) : stage g m m = ⊥ := by
  rw [eq_bot_iff]
  intro U y hy
  rw [Part.bot_apply]
  funext i
  have := ((stage_iff ..).mp hy).1 i
  rw [slot, _root_.ite_eq_left i.isLt, Part.bot_apply] at this
  exact this

lemma fill_jet (hd : Link f g) (a : ℝ) (m : ℕ) :
    fill (cut f m) (cut g m) a ≤
      m * (fill (val f 0) (val g 0) (a-1) + edge f a) := by
  rw [Wheel.head,Wheel.head]
  let δ := fill (f.series 0) (g.series 0) (a-1) + edge f a
  have go (i : ℕ) (hi : i ≤ m) :
      h (stage g m i) (target f a m i) ≤ ((m-i:ℕ) : ℝ≥0∞) * δ := by
    induction hi using Nat.decreasingInduction with
    | self => simp [stage_end]
    | @of_succ i hi ih =>
      rw [show m-i = 1+(m-(i+1)) by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (step f g hd a ⟨i,hi⟩).trans (add_le_add le_rfl ih)
  have h0 := go 0 (by omega)
  rw [Nat.sub_zero] at h0
  refine (h_mono ?_ (Part.image_mono _ ?_)).trans h0
  · rintro U y ⟨hy, hc⟩
    refine ⟨?_,hc⟩
    rw [Part.pi_apply]
    intro i
    rw [slot, _root_.ite_eq_right (by omega)]
    exact Y.gauge.mono_mem (le_add_of_nonneg_right (by positivity)) (hy i)
  · intro U y hy
    rw [rest, Part.pi_apply] at hy
    intro i
    simpa using! hy i

open MeasureTheory Potential _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

lemma envelope_small {p q : Growth} (hf : Edge f p) (hg : Edge g q)
    (hfg : Link f g) (hgf : Link g f)
    (h0 : Tendsto (fill (val f 0) (val g 0)) atTop (𝓝 0))
    (h1 : Tendsto (fill (val g 0) (val f 0)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫⁻ z, envelope f g k z ∂circ 0 r ≤ ε := by
  have hev : ∀ᶠ δ : ℝ≥0∞ in 𝓝[>] 0, 20 * ((δ+δ)+(δ+δ)) + δ ≤ ε := by
    have hid : Tendsto (fun δ : ℝ≥0∞ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    have ha := hid.add hid
    have hb := (ENNReal.Tendsto.const_mul (a := 20) (ha.add ha) (by simp)).add hid
    simp only [add_zero, mul_zero] at hb
    exact hb.eventually (ge_mem_nhds he)
  obtain ⟨δ,hde,hd⟩ := (hev.and self_mem_nhdsWithin).exists
  change 0 < δ at hd
  obtain ⟨b,hb,hf0,hg0⟩ := ((eventually_ge_atTop 1).and
    ((h0.eventually (ge_mem_nhds hd)).and (h1.eventually (ge_mem_nhds hd)))).exists
  have hb' : 0 ≤ b+1 := by linarith
  obtain ⟨k,hk,hs,h⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_smooth.eventually (ge_mem_nhds hd)).and
      (envelope_estimate hf hg hfg hgf (b+1) ((δ+δ)+(δ+δ))))).exists
  refine ⟨k,hk, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, mem_nhdsWithin_of_mem_nhds
    ((edge_small hf hb').eventually (ge_mem_nhds hd)), mem_nhdsWithin_of_mem_nhds
    ((edge_small hg hb').eventually (ge_mem_nhds hd))] with r hr hfe hge
  refine (h r ⟨hr.1.le, hr.2⟩ ?_).trans ((add_le_add le_rfl hs).trans hde)
  intro m
  refine (add_le_add (fill_jet _ _ (Link.scale hfg r) (b+1) m)
    (fill_jet _ _ (Link.scale hgf r) (b+1) m)).trans ?_
  rw [← mul_add, add_sub_cancel_right, scale_val_zero, scale_val_zero]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add hf0 hfe) (add_le_add hg0 hge))

def Rare (c : ℂ) (V : ℂ → ℝ → ℝ≥0∞) : Prop :=
  (∀ z, Antitone (V z)) ∧ ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ∃ a : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    area c r {z | ¬(Tendsto (V z) atTop (𝓝 0) ∧ V z a ≤ ε)} ≤ ε

lemma circ_shift (c : ℂ) {r : ℝ} (hr : 0 < r) (L : ℂ → ℝ≥0∞) (hm : Measurable L) :
    ∫⁻ z, L (z-c) ∂circ c r = ∫⁻ z, L z ∂circ 0 r := by
  have hp (z : ℂ) : MeasurePreserving (fun u ↦ z + r*u) (circ 0 1) (circ z r) := by
    simpa [abs_of_pos hr] using circ_affine z r
  rw [← (hp 0).lintegral_comp hm,
    ← (hp c).lintegral_comp (hm.fun_comp (measurable_id'.sub_const c))]
  simp

lemma rare {p q : Growth} (hf : Edge f p) (hg : Edge g q)
    (hfg : Link f g) (hgf : Link g f)
    (h0 : Tendsto (fill (val f 0) (val g 0)) atTop (𝓝 0))
    (h1 : Tendsto (fill (val g 0) (val f 0)) atTop (𝓝 0))
    (c : ℂ) :
    Rare c (fun z ↦ fill (val f (z-c)) (val g (z-c))) := by
  refine ⟨fun _ _ _ ↦ Det.fill_mono _ _, fun ε he he' ↦ ?_⟩
  obtain ⟨k,hk,h⟩ := envelope_small f g hf hg hfg hgf h0 h1 (ENNReal.mul_pos he.ne' he.ne')
  obtain ⟨R,hR,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  let L (z : ℂ) := envelope f g k (z-c)
  have hm : Measurable L := (envelope_meas ..).comp (measurable_id'.sub_const c)
  refine ⟨2^k, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show 0 < R from hR)] with r hr
  refine le_trans (measure_mono ?_)
    ((meas_ge_le_lintegral_div hm.aemeasurable he.ne' he').trans
      (ENNReal.div_le_of_le_mul (lintegral_area_le hr.1 hm ?_)))
  · intro z hz
    change ε ≤ L z
    by_contra! hlt
    exact hz ⟨fill_tendsto hfg (hlt.trans_le le_top).ne,
      (fill_le_envelope hfg hk _ le_rfl).trans hlt.le⟩
  · exact fun _ hs hs' ↦ (circ_shift c hs _ (envelope_meas ..)).trans_le
      (h ⟨hs,hs'.trans hr.2⟩)

section
open Metric

variable {c : ℂ} {I : Type} [Fintype I] {V : I → ℂ → ℝ → ℝ≥0∞}

/-- In any set of positive upper density, select a sequence
with uniformly decaying costs. -/
lemma select (h : ∀ i, Rare c (V i)) {S : Set ℂ} (hs : Sᶜ ∉ ap c) :
    ∃ u : ℕ → ℂ, (∀ k, u k ∈ S) ∧ Tendsto u atTop (𝓝 c) ∧
      ∀ i (ε : ℝ≥0∞), 0 < ε → ∃ a, ∀ k, V i (u k) a ≤ ε := by
  rw [mem_ap_area, compl_compl, ENNReal.tendsto_nhds_zero] at hs
  push Not at hs
  obtain ⟨ρ,hρ,hS⟩ := hs
  obtain ⟨δ,H,hδ⟩ := ENNReal.exists_pos_sum_of_countable' hρ.ne' (I × ℕ)
  choose a ha using fun j : I × ℕ ↦ (h j.1).2 (δ j) (H j)
    (((ENNReal.le_tsum j).trans_lt hδ).trans_le le_top).ne
  let good (j : I × ℕ) (z : ℂ) :=
    Tendsto (V j.1 z) atTop (𝓝 0) ∧ V j.1 z (a j) ≤ δ j
  let bad j := {z | ¬good j z}
  obtain ⟨R,hR,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex (k : ℕ) : ∃ z ∈ S, dist z c ≤ R k ∧ ∀ i j, j ≤ k → good (i,j) z := by
    let s : Finset (I × ℕ) := Finset.univ ×ˢ Finset.Iic k
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ s, area c r (bad j) ≤ δ j :=
      (eventually_all_finset s).mpr (fun j _ ↦ ha j)
    obtain ⟨r,hr,he,hR⟩ := (hS.and_eventually (hev.and (Ioc_mem_nhdsGT (hlim.1 k)))).exists
    by_contra! hno
    apply not_le_of_gt hr
    refine (measure_mono_ae ?_).trans ((measure_biUnion_finset_le s bad).trans
      ((Finset.sum_le_sum he).trans ((ENNReal.sum_le_tsum s).trans hδ.le)))
    filter_upwards [ae_area c r] with z hz hzS
    obtain ⟨i,j,hj,hb⟩ := hno z hzS ((mem_closedBall.mp hz).trans hR.2)
    exact Set.mem_biUnion (show (i,j) ∈ s by simp [s,hj]) hb
  choose u hus hud hug using ex
  refine ⟨u,hus,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hud hlim.2), ?_⟩
  intro i ε he
  have hdi : ∑' j, δ (i,j) ≠ ⊤ :=
    ((ENNReal.tsum_comp_le_tsum_of_injective (f := Prod.mk i) (by simp [Function.Injective])
      δ).trans_lt (hδ.trans_le le_top)).ne
  obtain ⟨j,hj⟩ := ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top hdi).eventually
    (ge_mem_nhds he)).exists
  have hev : ∀ᶠ t in atTop, ∀ k ∈ Finset.range j, V i (u k) t ≤ ε :=
    (eventually_all_finset _).mpr (fun k _ ↦ (hug k i k le_rfl).1.eventually (ge_mem_nhds he))
  obtain ⟨t,ht,hsmall⟩ := ((eventually_ge_atTop (a (i,j))).and hev).exists
  refine ⟨t,fun k ↦ ?_⟩
  rcases lt_or_ge k j with hk|hk
  · exact hsmall k (by simpa using hk)
  · exact ((h i).1 _ ht).trans ((hug k i j hk).2.trans hj)

end
end Fill
end BSD.P3.Jensen.JImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
