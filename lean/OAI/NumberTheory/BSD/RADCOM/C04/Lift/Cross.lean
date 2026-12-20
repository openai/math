module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Local
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Restrict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology ENNReal

universe u
variable [FlagTheory.{u}] {L M : Type u} [RankLat L] [RankLat M]

/-- Two key estimates on cuts. -/
structure Certificate (h : L → ℝ≥0∞) (J : L → F L → ℝ) (ω : ℝ)
    (f z P : F L) : Prop where
  upper (x) :
    (↑(pair (indic x) f + ω * J x z - pair (indic x) P : ℝ) : EReal) ≤ ↑(h x)
  lower : ∃ x,
    (↑(h x) : EReal) ≤ ↑(pair (indic x) f + ω * J x z -
      (len f + ω * len z - len (P ⊓ 0)) : ℝ)

/-- One- and two-test hypotheses with certificates on each side. -/
def Pairing.Matches (p : Pairing L M) (h : L → ℝ≥0∞) (h' : M → ℝ≥0∞)
    (J : L → F L → ℝ) (J' : M → F M → ℝ) (ω : ℝ) : Prop :=
  ∀ ⦃f f'⦄, p.Rel f f' → ∀ ⦃z z'⦄, p.Rel z z' → 0 ≤ z → 0 ≤ z' →
  ∃ P P', Certificate h J ω f z P ∧ Certificate h' J' ω f' z' P' ∧
    Capped P ∧ len P = len f + ω * len z ∧
    len (P' ⊔ 0) ≤ len (P ⊔ 0) ∧
    (∀ ⦃g g'⦄, p.Rel g g' → len (P' ⊓ 0) + len (g' ⊔ 0) ≤ len (P ⊔ g))

section Geometry
variable {f g d : F L} {x y : L} {t : ℝ}

theorem pair_top (f : F L) : pair (indic (⊤ : L)) f = len f := by
  rw [indic, ind_top, pair_anchor_left, one_mul]

theorem pair_len (x : L) (hf : 0 ≤ f) : pair (indic x) f ≤ len f :=
  (pair_mono_left (ind_mono (show x ≤ ⊤ from le_top)) hf).trans_eq (pair_top f)

theorem pair_deficit (x : L) (h : f ≤ g) :
    len f - pair (indic x) f ≤ len g - pair (indic x) g := by
  rw [← pair_top f, ← pair_top g]
  exact pair_mono_diff (ind_mono le_top) h

theorem pair_len_pos (x : L) (f : F L) : pair (indic x) f ≤ len (f ⊔ 0) :=
  (pair_mono_right (ind_nonneg _) le_sup_left).trans (pair_len _ le_sup_right)

theorem pair_spike (x y : L) (ht : 0 ≤ t) :
    pair (indic x) (spike t y) = t * len (x ⊓ y) := by
  rw [spike, pair_dil_right ht, indic, indic, pair_ind]

theorem pair_full (hf : Day f) (h : strictCut f 0 ≤ x) :
    pair (indic x) f = len f := by
  obtain ⟨t,ht,hf'⟩ := hf.bound
  refine le_antisymm (pair_len _ hf.nn) (sub_nonpos.mp ((pair_deficit x (le_spike hf' h)).trans ?_))
  rw [len_spike ht.le, pair_spike _ _ ht.le, inf_idem, sub_self]

private theorem spike_restr (x : L) (ht : 0 ≤ t) :
    restr x (spike t x) = anchor t := by
  have e : meetSub x x = ⊤ := Subtype.ext (inf_idem _)
  rw [spike, restr_dil, indic, restr_ind, e, ind_top, dil_anchor ht, mul_one]

private theorem pair_clip (hf : 0 ≤ f) (hb : f ≤ anchor t)
    (ht : 0 ≤ t) (h : spike t x ≤ g) :
    pair (indic x) f ≤ len (f ⊓ g) := by
  have e : restr x f ≤ restr x g :=
    (monotone_restr x hb).trans (by
      rw [restr_anchor, ← spike_restr x ht]
      exact monotone_restr x h)
  calc
    _ = pair (indic x) (f ⊓ g) := by
      rw [indic, ← len_restr, ← len_restr, restr_inf, inf_eq_left.mpr e]
    _ ≤ _ := pair_len _ (le_inf hf ((day_spike ..).nn.trans h))

private theorem cross_gap (ht : 0 < t) (hf : InCap (-t) t f) (hg : 0 ≤ g) :
    len (f ⊔ shift g (-t)) - len (shift g (-t) ⊔ 0) ≤
      len f - pair (indic (strictCut g (t+t) : L)) f +
        t * (len (strictCut g 0) - len (strictCut g (t+t))) := by
  have hp : InCap 0 (t+t) (shift f t) := by
    simpa only [neg_add_cancel] using hf.shift t
  have c := pair_clip (day hp).nn hp.2 (add_pos ht ht).le (spike_strict_le (add_pos ht ht) hg)
  rw [pair_shift_right, indic, len_ind] at c
  have b := len_mono (le_spike (x := (strictCut g 0 : L))
    (show g ⊓ anchor t ≤ anchor t from inf_le_right)
    (strictCut_mono inf_le_left _))
  rw [len_spike ht.le] at b
  have e := len_val (shift f t) g
  rw [len_shift] at e
  have e' := len_val g (anchor t)
  rw [len_anchor] at e'
  have a := len_shift (f ⊔ shift g (-t)) t
  rw [shift_sup, shift_neg_shift] at a
  have a' := len_shift (shift g (-t) ⊔ 0) t
  rw [shift_sup, shift_neg_shift, shift_origin] at a'
  linarith only [a, a', b, c, e, e']

private theorem cross_cut (hf : Capped f) (hd : Day d) {a : ℝ}
    (h : ∀ r > 0, ∀ b : ℝ,
      a + len (shift (dil r d) b ⊔ 0) ≤ len (f ⊔ shift (dil r d) b)) :
    pair (indic (strictCut d 0 : L)) f ≤ len f - a := by
  obtain ⟨t,ht,hf',_⟩ := hf.common hf
  have z := zoom d (add_pos ht ht)
  have j := ((continuous_ind (X := F L)).tendsto _).comp z
  have H := (tendsto_const_nhds (x := len f)).sub (j.pair (tendsto_const_nhds (x := f))) |>.add
    (((tendsto_const_nhds (x := len (strictCut d 0))).sub z.len).const_mul t)
  rw [sub_self, mul_zero, add_zero] at H
  refine le_sub_comm.mp (ge_of_tendsto H ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have k := cross_gap ht hf' (hd.dil r).nn
  rw [strictCut_dil hr _ 0, zero_div] at k
  exact (le_sub_iff_add_le.mpr (h r hr _)).trans k

private theorem penalty_one (hf : 0 ≤ f) (ht : 0 < t)
    (x u : L) :
    t * dist x u ≤
      len f - t * len u - pair (indic x) (shift f (-t)) +
        (2*t) * gap u (strictCut f (2*t)) := by
  have ht' := mul_pos zero_lt_two ht
  have c := pair_deficit x (spike_strict_le ht' hf)
  rw [pair_spike _ _ ht'.le, len_spike ht'.le, ← mul_sub, inf_comm, ← gap_eq] at c
  have e : dist x u = len x - len u + 2 * gap u x := by
    rw [dist_eq_d1, d1, ← gap_sub_rev]
    ring
  rw [e, pair_shift_right, indic, len_ind]
  linarith only [c, mul_le_mul_of_nonneg_left
    (gap_triangle u (strictCut f (2*t)) x) ht'.le]

private theorem penalty (hd : Day d) (hs : strictCut d 0 = x)
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y : L, t * dist y x ≤
      r * len d - t * len x - pair (indic y) (shift (dil r d) (-t)) + ε := by
  have H := ((tendsto_const_nhds (x := x)).gap (zoom d (mul_pos zero_lt_two ht))).const_mul (2*t)
  rw [hs, gap_self, mul_zero] at H
  obtain ⟨r,hr,k⟩ := ((eventually_gt_atTop 0).and (H.eventually (gt_mem_nhds hε))).exists
  refine ⟨r,hr,fun y => (penalty_one (hd.dil r).nn ht y x).trans ?_⟩
  rw [len_dil hr.le]
  exact add_le_add le_rfl k.le

end Geometry

private def Meets (h : L → ℝ≥0∞) (K : L → ℝ) (x : L) (f : F L) (b : ℝ) : Prop :=
  (↑(h x) : EReal) ≤ ↑(pair (indic x) f + K x - b : ℝ)

section Expose
variable {h : L → ℝ≥0∞} {K : L → ℝ} {d : F L} {x : L} {a : ℝ}

private theorem expose (hd : Day d) (hs : strictCut d 0 = x)
    (p : (↑(h x) : EReal) ≤ ↑(K x - a : ℝ)) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    Meets h K x (shift (dil r d) (-t)) (a + (r * len d - t * len x)) := by
  unfold Meets
  rw [pair_shift_right, pair_dil_right hr.le, pair_full hd hs.le, indic, len_ind]
  convert p using 2
  ring

private theorem recover (lsc : LowerSemicontinuous h)
    (co : Continuous K) {C : ℝ} (bd : ∀ y, K y ≤ C)
    (hd : Day d) (hs : strictCut d 0 = x)
    (H : ∀ t : ℝ, ∀ r > 0, ∃ y,
      Meets h K y (shift (dil r d) (-t)) (a + (r * len d - t * len x))) :
    (↑(h x) : EReal) ≤ ↑(K x - a : ℝ) := by
  by_contra! hf
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hf
  rw [EReal.coe_lt_coe_iff] at hb
  obtain ⟨u,hu,hub⟩ := exists_between hb
  have hk := ((co.tendsto x).sub_const a).eventually (gt_mem_nhds hu)
  have hj := continuous_coe_ennreal_ereal.comp_lowerSemicontinuous lsc
    (fun _ _ => EReal.coe_ennreal_le_coe_ennreal_iff.mpr) x _ hb'
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp (hk.and hj)
  obtain ⟨t, ht, big⟩ : ∃ t > (0 : ℝ), C - a + (b-u) < t * δ := by
    obtain ⟨t,h⟩ := exists_gt (max 0 ((C - a + (b-u))/δ))
    obtain ⟨ht,gt⟩ := max_lt_iff.mp h
    exact ⟨t,ht,(div_lt_iff₀ hδ).mp gt⟩
  obtain ⟨r,hr,pen⟩ := penalty hd hs ht (sub_pos.mpr hub)
  obtain ⟨y,hy⟩ := H t r hr
  unfold Meets at hy
  have nn := EReal.coe_le_coe_iff.mp
    ((show (↑(0 : ℝ) : EReal) ≤ ↑(h y) from EReal.coe_ennreal_nonneg _).trans hy)
  have hd' : dist y x < δ := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [nn, pen y, bd y, big]
  obtain ⟨ky,by'⟩ := ball hd'
  have j := EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le by' hy)
  linarith only [j, ky, pen y, mul_nonneg ht.le (dist_nonneg (x := y) (y := x))]

end Expose

variable {h : L → ℝ≥0∞} {h' : M → ℝ≥0∞}
variable {J : L → F L → ℝ} {J' : M → F M → ℝ} {ω : ℝ}
variable {f z P : F L} {f' z' : F M} {x : L} {x' : M} {b : ℝ}

private theorem Certificate.le (c : Certificate h J ω f z P)
    (g : Meets h (fun y => ω * J y z) x f b) :
    b ≤ pair (indic x) P :=
  (sub_le_sub_iff_left _).mp (EReal.coe_le_coe_iff.mp ((c.upper x).trans g))

private theorem Certificate.exists (c : Certificate h J ω f z P)
    (g : b ≤ len f + ω * len z - len (P ⊓ 0)) :
    ∃ y, Meets h (fun y => ω * J y z) y f b :=
  c.lower.imp fun _ hy => hy.trans (EReal.coe_le_coe_iff.mpr (sub_le_sub_left g _))

namespace Pairing.Matches
variable {p : Pairing L M} (m : p.Matches h h' J J' ω)
include m

private theorem to_left (hf : p.Rel f f') (hz : p.Rel z z') (hn : 0 ≤ z) (hn' : 0 ≤ z')
    (g : Meets h' (fun y => ω * J' y z') x' f' b) :
    ∃ y, Meets h (fun y => ω * J y z) y f b := by
  obtain ⟨P,P',c,c',_,e,one,_⟩ := m hf hz hn hn'
  refine c.exists (((c'.le g).trans (pair_len_pos _ _)).trans (one.trans ?_))
  linarith only [e, len_val P 0, len_zero (X := F L)]

private theorem to_right (hx : p.Cuts x x')
    (hf : p.Rel f f') (hz : p.Rel z z') (hn : 0 ≤ z) (hn' : 0 ≤ z')
    (g : Meets h (fun y => ω * J y z) x f b) :
    ∃ y, Meets h' (fun y => ω * J' y z') y f' b := by
  obtain ⟨P,P',c,c',cap,e,_,two⟩ := m hf hz hn hn'
  refine c'.exists ((c.le g).trans ?_)
  obtain ⟨d,d',hd,a,_,s,_⟩ := hx.day
  rw [← hf.len_eq, ← hz.len_eq, ← e, ← s]
  refine cross_cut cap a fun r hr k => ?_
  have rel := p.rel_shift (p.rel_dil hd hr) k
  rw [(p.rel_sup rel p.zero_rel).len_eq]
  exact two rel

variable (pos : 0 < ω)
variable (lsc : LowerSemicontinuous h) (lsc' : LowerSemicontinuous h')
variable (c : IsCharge J) (c' : IsCharge J')
include pos lsc lsc' c c'

theorem expose_iff (hx : p.Cuts x x') (hz : p.Rel z z') (hn : 0 ≤ z) (a : ℝ) :
    (↑(h x) : EReal) ≤ ↑(ω * J x z - a : ℝ) ↔
    (↑(h' x') : EReal) ≤ ↑(ω * J' x' z' - a : ℝ) := by
  obtain ⟨d,d',hd,dd,dd',s,s'⟩ := hx.day
  have hn' := (p.zero_rel.le_iff hz).mp hn
  constructor
  · intro hg
    have dz' : Day z' := ⟨hn', (p.bounded hz).2⟩
    refine recover lsc' (continuous_const.mul (c'.continuous dz'))
      (fun y => mul_le_mul_of_nonneg_left (c'.le_len y dz') pos.le) dd' s' fun t r hr => ?_
    rw [← hd.len_eq, ← hx.len_eq]
    exact m.to_right hx (p.rel_shift (p.rel_dil hd hr) _) hz hn hn' (expose dd s hg t hr)
  · intro hg
    have dz : Day z := ⟨hn, (p.bounded hz).1⟩
    refine recover lsc (continuous_const.mul (c.continuous dz))
      (fun y => mul_le_mul_of_nonneg_left (c.le_len y dz) pos.le) dd s fun t r hr => ?_
    rw [hd.len_eq, hx.len_eq]
    exact m.to_left (p.rel_shift (p.rel_dil hd hr) _) hz hn hn' (expose dd' s' hg t hr)

theorem cost : p.TransfersCost h h' := by
  intro x x' hx
  have E (a : ℝ) : (↑(h x) : EReal) ≤ ↑a ↔ (↑(h' x') : EReal) ≤ ↑a := by
    simpa only [c.zero, c'.zero, mul_zero, sub_neg_eq_add, zero_add] using
      m.expose_iff pos lsc lsc' c c' hx p.zero_rel le_rfl (-a)
  apply le_antisymm <;> apply EReal.coe_ennreal_le_coe_ennreal_iff.mp <;> by_contra! g
  · obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real g
    exact ha'.not_ge ((E a).mpr ha.le)
  · obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real g
    exact ha'.not_ge ((E a).mp ha.le)

theorem sectors
    {δ : ℝ → L → L → ℝ} (read : ∀ t > 0, ∀ x y, δ t x y = J x (spike t y))
    {δ' : ℝ → M → M → ℝ} (read' : ∀ t > 0, ∀ x y, δ' t x y = J' x (spike t y)) :
    p.TransfersLocal h δ δ' := by
  refine local_of_charge c c' read read' (fun x x' hx fin z z' hz hn => ?_)
  have e := m.expose_iff pos lsc lsc' c c' hx hz hn
  rw [← m.cost pos lsc lsc' c c' hx] at e
  rw [← EReal.coe_ennreal_toReal fin] at e
  have g (a : ℝ) : a ≤ ω * J x z - (h x).toReal ↔ a ≤ ω * J' x' z' - (h x).toReal := by
    rw [le_sub_comm, ← EReal.coe_le_coe_iff, e, EReal.coe_le_coe_iff, le_sub_comm]
  exact mul_left_cancel₀ pos.ne' (sub_left_inj.mp (le_antisymm ((g _).mp le_rfl) ((g _).mpr le_rfl)))

end Pairing.Matches
end OAI.NumberTheory.BSD.RADCOM.C04.Lift
