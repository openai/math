module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Sections
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicClose
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Koszul

/-!
# Twists on sections

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

attribute [local instance] basicAPI

namespace Model

variable (M : F.Model)

omit [F.Sound] in
theorem sect_bot (y) : M.sect ⊥ y = M.val ⊓ F.rep y := by
  rw [sect, F.rep_bot, sup_bot_eq, M.closed, inf_comm]

omit [F.Sound] in
theorem sect_all : M.sect ⊥ ⊤ = M.val := by rw [sect_bot, rep_top, inf_top_eq]

omit [F.Sound] in
theorem hilb_all (w) : M.hilb ⊥ ⊤ w = F.ell w M.val ⊥ := by
  rw [hilb, sect_all, F.rep_bot]

/-- Twists act directly on sections. -/
theorem turn_sect (d) (x y) : F.turn d (M.sect x y) = (twist d M).sect x y := by
  rw [sect, F.turn_inf, F.turn_rep, F.turn_bd, F.turn_sup, F.turn_rep,
    sect, F.basic.turn_model]

theorem cut_sect (p) (x y) :
    F.cut p (M.sect x y) = (twist (-(p : D)) M).sect x y := by
  rw [← turn_sect, show -(p : D) = ((-p : D.pr) : D) from rfl, F.turn_pr,
    bd_sect, neg_neg]

theorem hilb_twist_pr (p : D.pr) (x y w) :
    (twist (p : D) M).hilb x y w = M.hilb x y (w + D.deg p) := by
  rw [hilb, ← turn_sect, F.turn_pr, bd_sect, ← F.cut_rep (-p) x, F.ell_cut,
    show ((-p : D.pr) : D) = -(p : D) from rfl, map_neg, sub_neg_eq_add, hilb]

theorem koszul (d e) (x y) :
    (twist d M).sect x y ⊓ (twist e M).sect x y = (twist (d ⊓ e) M).sect x y := by
  simp only [← turn_sect]
  simp only [sect, turn_inf, turn_rep, turn_bd]
  rw [F.turn_koszul (M.large.mono le_sup_left), inf_inf_inf_comm, inf_idem]

variable {M} {N : F.Model}

theorem sect_meet {d e} (h : d ⊓ e = 0)
    (hm : LeOff d M N) (hn : LeOff e N M) (x y) :
    (M ⊓ N).sect x y = M.sect x y ⊓ N.sect x y := by
  refine le_antisymm (le_inf (sect_mono inf_le_left le_rfl le_rfl)
    (sect_mono inf_le_right le_rfl le_rfl)) ?_
  have hd := h.symm.trans_le inf_le_left
  have he := h.symm.trans_le inf_le_right
  obtain ⟨a,ha,b,c⟩ := ((eventually_gt_atTop 0).and
    ((hm.eventually hd).and (hn.eventually he))).exists
  rw [← twist_zero (M ⊓ N)]
  rw [← smul_zero a, ← h, show a • (d ⊓ e) = a • d ⊓ a • e from
    (OrderIso.smulRight ha).map_inf d e, ← koszul]
  apply inf_le_inf <;> apply sect_mono _ le_rfl le_rfl <;> rw [OrderIso.map_inf]
  · exact le_inf (twist_ge (smul_nonneg ha.le hd) M) b
  · exact le_inf c (twist_ge (smul_nonneg ha.le he) N)

end Model

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## Lengths over a large closed denominator

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]

variable {x y : F}

theorem Small.exists_turn (hx : F.Small x) (hy : F.Large y) :
    ∃ d, 0 ≤ d ∧ x ≤ F.turn d y := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  refine ⟨(s - (r:D)) ⊔ 0, le_sup_right, hr.trans ?_⟩
  refine le_trans ?_ (F.turn_mono' le_sup_left hs)
  rw [turn_scalar, sub_sub_cancel]

/-- After a fresh cut, gap preservation modulo a fixed denominator
reduces to simultaneous-cut covariance. -/
theorem gap_fresh (g : Gap F) (hy : F.Large y) (cy : F.bd y = y)
    {d} (hx : x ≤ F.turn d y) {p : D.pr} (dis : d ⊓ (p:D) = 0) :
    g (F.cut p x) y = g (F.cut p x) (F.cut p y) := by
  rw [← g.trim_inf ((F.cut p).monotone hx) y]
  have e : y ⊓ F.cut p (F.turn d y) = F.cut p y := by
    nth_rw 1 [← F.cut_cut_neg p y]
    have t : F.cut (-p) y = F.turn p y := by rw [turn_pr,cy]
    rw [← OrderIso.map_inf, t, inf_comm, ← turn_koszul _ hy, dis, turn_zero, cy]
  rw [e]

theorem band_le_beta (hx : F.Small x) (hy : F.Large y) (cy : F.bd y = y) (i a) :
    F.band i a x y ≤ F.beta i x y := by
  obtain ⟨d,hd,h⟩ := hx.exists_turn hy
  refine ge_of_tendsto (F.beta_limit i hx hy).lim ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨p,hp,dis,e⟩ := D.fresh i hd (sub_nonneg.mpr hb)
  refine le_trans ?_ ((F.band i b).mono_left (F.cut_le hp x))
  rw [gap_fresh _ hy cy h dis, F.band_cut, e, wp_self, sub_sub_cancel]

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section

/-!
## Loss on an axis strip

-/

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} {F : Fam D} [F.Sound]
variable {n y : F} {x : F.Generic} {i : Bool}

/-- Length modulo a closed large denominator is nondecreasing in one width. -/
theorem ell_strip_mono (hn : F.Small n) (hy : F.Large y) (cy : F.bd y = y)
    {a b c : ℝ} (h : b ≤ c) :
    F.ell (wp i a b) n y ≤ F.ell (wp i a c) n y := by
  obtain ⟨d,hd,k⟩ := hn.exists_turn hy
  obtain ⟨q,hq,dis,e⟩ := D.fresh (!i) hd (sub_nonneg.mpr h)
  refine le_trans ?_ ((F.ell _).mono_left (F.cut_le hq n))
  rw [gap_fresh _ hy cy k dis, F.ell_cut, e, wp_flip, wp_sub, sub_zero, sub_sub_cancel]

/-- If cutting moves n into y, the loss modulo y is charged
to the first-axis length. -/
theorem loss (hn : F.Small n) (hy : F.Large y) (cy : F.bd y = y)
    (hx : F.rep x ≤ y) {p : D.pr} {r} (hp : 0 ≤ p) (e : D.deg p = wp i 0 r)
    (k : F.cut p n ≤ y) (w) :
    (F.ell w n y).toReal ≤ r * (F.band i (w i) n (F.rep x)).toReal := by
  have hr : 0 ≤ r := by simpa [e] using D.deg_nonneg (d := p) hp (!i)
  refine Rate.backward (F.tendsto_band i (w i) hn _) hr ?_
  filter_upwards [eventually_ge_atTop (w (!i))] with b hb
  rw [le_sub_iff_add_le, ← ENNReal.toReal_add (hn.finite _ _).ne (hn.finite _ _).ne]
  apply ENNReal.toReal_mono (hn.finite _ _).ne
  let v := wp i (w i) b
  rw [(F.ell v).split n hx]
  apply add_le_add
  · simpa using ell_strip_mono (i := i) (a := w i) hn hy cy hb
  · refine le_trans ?_ ((F.ell v).mono_left (le_inf (F.cut_le hp n) k))
    simpa only [cut_rep, e, v, wp_sub, sub_zero] using (F.ell_cut v p n (F.rep x)).symm.le

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
