module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ProtocolLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.Analysis.AsymptoticField.SmoothSawtooth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Sample


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
open AxisymmetricTransport

section
variable [Scale] [Params] [FarApart]

structure Tune where
  p : 𝓡
  pos : 0 < p
  unit : ‖p‖ = 1
  b : Block
  s : Strip

namespace Tune
variable (d : Tune) {q q' α β : 𝓡}

abbrev active := banked d.b d.s ∨ padded d.b d.s
def qRate := if d.active then ‖Bf‖ else 1

abbrev beat (α) := cbar d.p α / Slot.rStar
abbrev hot (q α) := Itin.heat d.b d.s q (d.beat α)
abbrev rapid := ‖Om / Slot.rStar‖

def span (α : 𝓡) := max (‖Itin.slope d.b d.s‖ * stretch) ‖cbar d.p α‖
def coolRate (α) := ‖Bf‖ / d.span α

open Classical in
def rate (q α) := if d.active then (if d.hot q α then rapid else d.coolRate α) else 1

section

omit [FarApart]

omit [Params] in
theorem one_lt_Bf : 1 < ‖Bf‖ := by
  rw [norm_cpowN, Real.one_lt_exp_iff]
  norm_num [Ex.Bf, Ex.b]

omit [Params] in
theorem one_le_qRate : 1 ≤ d.qRate := by
  unfold qRate
  split
  · exact one_lt_Bf.le
  · rfl

omit [Params] in
theorem qRate_le : d.qRate ≤ ‖Bc‖ := by
  have h : ‖Bf‖ ≤ ‖Bc‖ := by
    rw [norm_cpowN, norm_cpowN, Real.exp_le_exp]
    norm_num [Ex.Bf, Ex.Bc, Ex.b]
  unfold qRate
  split
  · exact h
  · exact one_lt_Bf.le.trans h

theorem rate_hot (h : d.hot q α) : d.rate q α = rapid := by
  rw [rate, ite_eq_left (Or.inl h.1), ite_eq_left h]

theorem rate_cool (ha : d.active) (h : ¬d.hot q α) : d.rate q α = d.coolRate α := by
  rw [rate, ite_eq_left ha, ite_eq_right h]

theorem flat (ha : ¬d.active) : d.rate = fun _ _ => 1 := by
  funext q α; rw [rate, ite_eq_right ha]

theorem le_span (α) : stretch ≤ d.span α := by
  apply le_max_of_le_left
  apply le_mul_of_one_le_left stretch_pos.le
  unfold Itin.slope
  split
  · rw [norm_cpowN, Real.one_le_exp_iff]
    norm_num [Ex.P]
  · exact norm_one.ge

theorem span_pos (α) : 0 < d.span α := stretch_pos.trans_le (d.le_span α)

end

theorem one_le_coolRate (α) : 1 ≤ d.coolRate α := by
  apply (one_le_div (d.span_pos α)).mpr
  apply le_trans _ one_lt_Bf.le
  apply max_le
  · unfold Itin.slope
    split
    · trop []
    rw [norm_one, one_mul]
    exact stretch_lt.le
  · exact (norm_cbar_le_period d.pos α).trans_eq d.unit

omit [FarApart] in
theorem coolRate_le (α) : d.coolRate α ≤ rapid :=
  (div_le_div_of_nonneg_left (norm_nonneg _) stretch_pos (d.le_span α)).trans (by
    rw [show rapid = ‖Om‖ / ‖Slot.rStar‖ by exact norm_div ..,
      stretch, norm_mul, ← div_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    rw [norm_cpowN, norm_cpowN, norm_cpowN, ← Real.exp_sub, Real.exp_le_exp]
    norm_num [Ex.Bf, Ex.b, Ex.T, Ex.Om])

omit [FarApart] in
theorem rate_ge (q α) (ha : d.active) : d.coolRate α ≤ d.rate q α := by
  rw [rate, ite_eq_left ha]
  split
  · exact d.coolRate_le α
  · rfl

theorem one_le_rate (q α) : 1 ≤ d.rate q α := by
  by_cases ha : d.active
  · exact (d.one_le_coolRate α).trans (d.rate_ge _ _ ha)
  · rw [d.flat ha]

theorem rate_le (q α) : d.rate q α ≤ rapid := by
  unfold rate
  split_ifs
  · rfl
  · exact d.coolRate_le α
  · exact (d.one_le_coolRate α).trans (d.coolRate_le α)

theorem radius_lt (ha : d.active) (q α) : (d.rate q α)⁻¹ < d.span α := by
  apply lt_of_le_of_lt (inv_anti₀ (zero_lt_one.trans_le (d.one_le_coolRate α))
    (d.rate_ge q α ha))
  rw [coolRate, inv_div]
  exact div_lt_self (d.span_pos α) one_lt_Bf

/-! ### Moving the beat -/

omit [FarApart] in
theorem norm_r : 0 < ‖Slot.rStar‖ := norm_pos_iff.mpr Slot.rStar_pos.ne'

theorem small {x : 𝓡} (hx : ‖x‖ ≤ stretch) : |x| < d.p / 2 := by
  exact col_abs_lt (half_pos d.pos).le
    (by rw [col_norm_half, d.unit]; exact hx.trans_lt stretch_lt)

theorem centered {x : 𝓡} (hx : ‖x‖ ≤ stretch) : cbar d.p x = x :=
  let h := abs_lt.mp (d.small hx); cbar_of_mem ⟨h.1.le, h.2⟩

omit [FarApart] in
theorem angle_hot (ha : Itin.HotPhase (d.beat α)) : ‖cbar d.p α‖ ≤ stretch := by
  have h := norm_mono (abs_nonneg _) ha.le
  rw [norm_abs_eq_norm, beat, norm_div, norm_mul, norm_ofNat_col, one_mul] at h
  rw [stretch, norm_mul]
  exact (div_le_iff₀ norm_r).mp h

theorem beat_sub (ha : Itin.HotPhase (d.beat α)) (hs : ‖β - α‖ ≤ stretch) :
    ‖d.beat β - d.beat α‖ = ‖β - α‖ / ‖Slot.rStar‖ := by
  have h := d.centered ((IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (d.angle_hot ha) hs))
  rw [cbar_cbar_add, add_sub_cancel] at h
  unfold beat
  rw [← sub_div, h, add_sub_cancel_left, norm_div]

theorem beat_sub_lt (ha : Itin.HotPhase (d.beat α)) (hs : ‖β - α‖ < stretch) :
    ‖d.beat β - d.beat α‖ < ‖emissionTimescale‖ := by
  rwa [d.beat_sub ha hs.le, div_lt_iff₀ norm_r, ← norm_mul]

omit [FarApart] in
theorem span_le : d.span β ≤ max (d.span α) ‖β - α‖ := by
  refine max_le ((le_max_left ..).trans (le_max_left ..)) ?_
  simpa only [add_sub_cancel] using
    (norm_cbar_add_le d.p α (β - α)).trans
      (max_le_max (show ‖cbar d.p α‖ ≤ d.span α from le_max_right ..) (norm_cbar_le ..))

omit [FarApart] in
theorem span_eq (hs : ‖β - α‖ < d.span α) : d.span β = d.span α :=
  (d.span_le.trans (max_le le_rfl hs.le)).antisymm
    ((le_max_iff.mp d.span_le).resolve_right (by rw [norm_sub_rev]; exact hs.not_ge))

omit [FarApart] in
theorem span_bank (hb : banked d.b d.s) (hs : ‖cbar d.p α‖ ≤ stretch) :
    d.span α = stretch := by
  rw [span, Itin.slope, ite_eq_right (not_padded hb), norm_one, one_mul, max_eq_left hs]

theorem radius_bank (hb : banked d.b d.s) (hs : ‖cbar d.p α‖ ≤ stretch) (q) :
    (d.rate q α)⁻¹ < stretch :=
  (d.radius_lt (.inl hb) q α).trans_eq (d.span_bank hb hs)

theorem spread (h : d.hot q α) (hq : ‖q' - q‖ < 1)
    (hs : ‖β - α‖ < d.span α) : d.hot q' β := by
  rw [d.span_bank h.1 (d.angle_hot h.2.2)] at hs
  exact Itin.heat_shift h hq (d.beat_sub_lt h.2.2 hs)

theorem rate_eq (hq : ‖q' - q‖ ≤ d.qRate⁻¹) (hs : ‖β - α‖ ≤ (d.rate q α)⁻¹) :
    d.rate q' β = d.rate q α := by
  by_cases ha : d.active
  · have hq' : ‖q' - q‖ < 1 := hq.trans_lt (by
      rw [qRate, ite_eq_left ha]; exact inv_lt_one_of_one_lt₀ one_lt_Bf)
    have hs' := hs.trans_lt (d.radius_lt ha _ _)
    by_cases h : d.hot q α
    · rw [d.rate_hot h, d.rate_hot (d.spread h hq' hs')]
    · have e := d.span_eq hs'
      have h' : ¬d.hot q' β := fun k => h (d.spread k (by rwa [norm_sub_rev])
        (by rwa [norm_sub_rev, e]))
      rw [d.rate_cool ha h, d.rate_cool ha h', coolRate, coolRate, e]
  · rw [d.flat ha]

/-! ### Where nonzero labels are allowed

Main strip, hot speed, the hot window, and a detuning constraint which
precludes any low nonzero label here. Stable locally, and additive including
the possibility of bending the axial frequency by different angular modes.
-/

def matchesHere (q : 𝓡) : AddSubgroup Label where
  carrier := {i | Matchstick q i}
  add_mem' := by
    rintro i k ⟨mi, j, tj, sj, hj⟩ ⟨mk, l, tl, sl, hl⟩
    refine ⟨by rw [map_add, mi, mk, zero_add], j + l, ?_, ?_, ?_⟩
    · rw [map_add, tj, tl, map_add]
    · simp only [Prod.snd_add, sj, sl]
    rw [map_add, add_mul, map_add, add_sub_add_comm]
    exact um_add hj hl
  zero_mem' := ⟨map_zero _, 0, rfl, rfl, by
    rw [map_zero, zero_mul, map_zero, sub_zero, norm_zero]; exact norm_nonneg _⟩
  neg_mem' := by
    rintro i ⟨mi, j, tj, sj, hj⟩
    refine ⟨by rw [map_neg, mi, neg_zero], -j, by rw [map_neg, tj, map_neg], ?_, ?_⟩
    · exact congrArg Neg.neg sj
    rwa [map_neg, map_neg, neg_mul, ← neg_sub', norm_neg]

open Classical in
def license (q α : 𝓡) : AddSubgroup Label :=
  if d.hot q α then matchesHere q else ⊥

variable {i : Label}

section

omit [FarApart]

theorem license_of (h : d.hot q α) (hi : Matchstick q i) : i ∈ d.license q α := by
  rw [license, ite_eq_left h]
  exact hi

theorem spec (hi : i ∈ d.license q α) (hn : i ≠ 0) :
    d.hot q α ∧ Matchstick q i := by
  unfold license at hi
  split at hi
  · exact ⟨‹_›, hi⟩
  · exact (hn hi).elim

theorem license_hot (hi : i ∈ d.license q α) (hn : i ≠ 0) : d.hot q α :=
  (d.spec hi hn).1

theorem axis (hi : i ∈ d.license q α) : Label.m i = 0 := by
  by_cases hn : i = 0
  · rw [hn, map_zero]
  exact (d.spec hi hn).2.1

omit [Params] in
theorem norm_speed (hq : Itin.HotSpeed q) : ‖q‖ = 1 :=
  norm_of_mem_qBand (qBand.Icc_dom (Icc_subset_Icc
    (show (1 / 2 : 𝓡) ≤ 0.94 by norm_num) (show (3.11 : 𝓡) ≤ 4 by norm_num) hq.mem))

omit [Params] in
theorem rho_small : ‖rho‖ < 1 := by
  rw [norm_cpowN, Real.exp_lt_one_iff]
  norm_num [Ex.rho, Ex.c]

theorem high (hi : i ∈ d.license q α) (hn : i ≠ 0) : ¬Label.low i := by
  obtain ⟨⟨_, hq, _⟩, mi, j, tj, sj, hj⟩ := d.spec hi hn
  intro h
  rw [h.ω_eq, sub_zero, norm_mul, norm_speed hq, mul_one] at hj
  have e : j = 0 := by
    by_contra ne
    exact (hj.trans_lt rho_small).not_ge (Label.one_le_norm_k ne)
  exact hn (Prod.ext (Prod.ext h mi) (sj.symm.trans (congrArg Prod.snd e)))

theorem licensed (hi : i ∈ d.license q α) : Itin.License q i := by
  by_cases hn : i = 0
  · subst i; exact .low Label.low_zero
  obtain ⟨⟨_, hq, _⟩, _, j, tj, _, hj⟩ := d.spec hi hn
  unfold Itin.License
  rw [Width.κ_wide, ← tj, ← Width.κ_wide,
    ← sub_add_cancel (Width.wide.κ j) (Label.k j), add_mul, add_sub_assoc]
  refine um_add ?_ (hj.trans rho_small.le)
  rw [norm_mul, norm_speed hq, mul_one]
  exact Width.norm_κ_sub_k ..

end

theorem shift_license (hi : i ∈ d.license q α) (hq : ‖q' - q‖ < 1)
    (hn : ‖q' - q‖ < ‖rho‖ / ‖K‖) (ha : ‖β - α‖ < stretch) : i ∈ d.license q' β := by
  by_cases h : i = 0
  · rw [h]; exact zero_mem _
  obtain ⟨hot, mi, j, tj, sj, hj⟩ := d.spec hi h
  refine d.license_of (Itin.heat_shift hot hq (d.beat_sub_lt hot.2.2 ha)) ⟨mi, j, tj, sj, ?_⟩
  rw [← sub_add_cancel q' q, mul_add, add_sub_assoc]
  refine um_add ?_ hj
  rw [norm_mul]
  exact ((mul_le_mul_of_nonneg_right (Label.norm_k_le _) (norm_nonneg _)).trans
    ((lt_div_iff₀' (norm_pos_iff.mpr (cpowN_pos _).ne')).mp hn).le)

theorem license_closed (i) : IsClosed {p : 𝓡 × 𝓡 | i ∈ d.license p.1 p.2} := by
  refine isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun p hp => ?_)
  have hs : 0 < ‖rho‖ / ‖K‖ := div_pos (norm_pos_iff.mpr (cpowN_pos _).ne')
    (norm_pos_iff.mpr (cpowN_pos _).ne')
  refine ⟨_, lt_min (lt_min zero_lt_one hs) stretch_pos, fun x hx hi => hp ?_⟩
  rw [Metric.mem_ball, dist_comm, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff,
    lt_min_iff, lt_min_iff, lt_min_iff] at hx
  exact d.shift_license hi hx.1.1.1 hx.1.1.2 hx.2.2

def weight (α : 𝓡) : LWeight where
  w := (rampWeight (-d.beat α)).eval
  nonneg := Wt.nonneg_eval _
  le := Wt.eval_le _
  zero := Wt.zero_label _
  mul := Wt.mul_le_add _
  neg := Wt.neg_label _

omit [FarApart] in
theorem weight_itin (hi : i ∈ d.license q α) :
    (d.weight α).w i = (Itin.weight q (d.beat α)).w i :=
  (Itin.weight_eq_of_license (d.licensed hi)).symm

theorem weight_le (hi : i ∈ d.license q α) (hs : ‖β - α‖ < (d.rate q α)⁻¹) :
    (d.weight β).w i ≤ (d.weight α).w i := by
  by_cases hn : i = 0
  · rw [hn, LWeight.zero, LWeight.zero]
  have h := d.license_hot hi hn
  have hb := hs.trans (d.radius_bank h.1 (d.angle_hot h.2.2) q)
  have e : rampWeight (-d.beat β) = rampWeight (-d.beat α) := by
    apply rampWeight_eq
    rw [← neg_sub', norm_neg, d.beat_sub h.2.2 hb.le]
    apply (div_lt_div_of_pos_right hs norm_r).trans_le
    rw [d.rate_hot h, rapid, norm_div, inv_div, div_right_comm, div_self norm_r.ne', one_div,
      norm_cpowN, ← Real.exp_neg, Time.norm_rise, Real.exp_le_exp]
    norm_num [Ex.Om, Ex.g]
  exact le_of_eq (congrArg (Wt.eval · i) e)

end Tune

/-!
## Angular rescaling

Near zero on main strips use χ=qα, joined to the identity via a
periodic "pluck". Its profile is a cut-off linear function with
small negative part of derivative (integrate a window between x/10 and x).
Where the cutoff acts, the radius required for angles is at most stretch;
away from the cutoff the jet is zero.
-/

namespace Tune

abbrev swath := emissionTimescale * Slot.rStar

namespace Pluck

abbrev width := 257 * swath
abbrev bump := cgate (-width) width swath
def prim (x) := intervalIntegral 0 x bump
def bend (x) := (10 / 9) * (prim x - prim ((1 / 10) * x))

omit [FarApart]

theorem swath_pos : 0 < swath := mul_pos Slot.emissionTimescale_pos Slot.rStar_pos
theorem norm_width : ‖width‖ = stretch := by rw [width, norm_mul, norm_ofNat_col, one_mul]

theorem range_bump (x) : bump x ∈ Icc 0 1 := cgate.mem ..

theorem regular_bump : Regular bump := cgate.reg _ _ _

theorem regular_prim : Regular prim := regular_intervalIntegral_right regular_bump 0

theorem regular_bend : Regular bend :=
  (RegularOn.const _).mul (regular_prim.sub (regular_prim.after ((RegularOn.const _).mul .id)))

theorem hd (x) : HasDerivAt prim (bump x) x :=
  hasDerivAt_intervalIntegral regular_bump.ni 0 x

theorem slope (x) : deriv bend x ∈ Icc (-1 / 9) (10 / 9) := by
  have h := ((hd x).sub ((hd _).comp x
    ((hasDerivAt_id' _).const_mul (1 / 10)))).const_mul (10 / 9)
  obtain ⟨h₁, h₂⟩ := range_bump x
  obtain ⟨h₃, h₄⟩ := range_bump ((1 / 10) * x)
  rw [show deriv bend x = _ from h.deriv]
  rw [mul_one]
  constructor <;> tiny_linarith

variable {x : 𝓡}

theorem jet_prim (hx : ‖x‖ ≤ stretch) :
    JetBound {v | ‖v‖ ≤ stretch} prim x stretch := by
  have hb : JetBound {v | ‖v‖ ≤ stretch} bump x 1 := cgate.jetNorm le_rfl
  refine JetBound.of_deriv (regular_prim.regAt univ_mem) hb (Eventually.of_forall hd)
    ?_ (fun _ hv => (mul_one _).trans_le hv)
  apply (norm_intervalIntegral_le (A := 1) (regular_bump.ni.mono (subset_univ _))
    (fun y _ => (norm_mono (range_bump y).1 (range_bump y).2).trans_eq norm_one)).trans
  rwa [sub_zero, mul_one]

theorem jet_bend (hx : ‖x‖ ≤ stretch) :
    JetBound {v | ‖v‖ ≤ stretch} bend x stretch := by
  have hg : JetBound {v | ‖v‖ ≤ stretch} (fun y => (1 / 10) * y) x stretch :=
    ((JetBound.const _).mul (JetBound.id hx fun _ h => h)).mono (by
      rw [norm_div, norm_one, norm_ofNat_col, div_one, one_mul])
  apply ((JetBound.const _).mul ((jet_prim hx).sub ((jet_prim hg.norm).comp_ball hg))).mono
  rw [max_self, norm_div, norm_ofNat_col, norm_ofNat_col, div_one, one_mul]

theorem bend_intervalIntegral (x) : bend x = (10 / 9) * intervalIntegral ((1 / 10) * x) x bump := by
  have h (s) : NearlyInternalOn bump s := regular_bump.ni.mono (subset_univ _)
  rw [bend, prim, prim,
    ← intervalIntegral_add_adjacent (b := (1 / 10) * x) (h _) (h _), add_sub_cancel_left]

theorem bend_id (hx : |x| ≤ 256 * swath) : bend x = x := by
  have h : EqOn bump (fun _ => 1) (uIcc ((1 / 10) * x) x) := by
    intro y hy
    apply cgate.one_of_abs_le swath_pos
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    rcases mem_uIcc.mp hy with ⟨l, r⟩ | ⟨l, r⟩ <;>
      exact abs_le.mpr ⟨by unfold width; tiny_linarith, by unfold width; tiny_linarith⟩
  rw [bend_intervalIntegral, intervalIntegral_congr h, intervalIntegral_const, smul_eq_mul]
  ring

theorem bend_zero (hx : stretch < ‖x‖) : bend x = 0 := by
  have h : EqOn bump (fun _ => 0) (uIcc ((1 / 10) * x) x) := by
    intro y hy
    have hh : |x| ≤ 10 * |y| := by
      obtain ⟨l, r⟩ := abs_le.mp (le_refl |y|)
      rcases mem_uIcc.mp hy with ⟨l', r'⟩ | ⟨l', r'⟩ <;>
        exact abs_le.mpr ⟨by tiny_linarith, by tiny_linarith⟩
    by_contra h
    have h₁ := norm_mono (abs_nonneg _) hh
    have h₂ := norm_mono (abs_nonneg _) (cgate.abs_lt swath_pos h).le
    rw [norm_abs_eq_norm, norm_mul, norm_ofNat_col, one_mul] at h₁
    exact hx.not_ge ((h₁.trans h₂).trans_eq norm_width)
  rw [bend_intervalIntegral, intervalIntegral_congr h, intervalIntegral_const, smul_zero, mul_zero]

end Pluck

/-! ### Periodize -/

open Pluck

variable (d : Tune) {α : 𝓡}

def arc (α) := bend (cbar d.p α)

theorem tail : ToFold d.p bend := by
  refine ⟨d.p / 3, 0, by tiny_linarith only [d.pos], fun y hy => bend_zero ?_⟩
  have h := norm_mono (by exact div_nonneg d.pos.le (by norm_num)) hy.le
  rw [norm_div, d.unit, norm_ofNat_col, div_one, norm_abs_eq_norm] at h
  exact stretch_lt.trans_le h

theorem regular_arc : Regular d.arc := d.tail.reg regular_bend

theorem arc_slope (α) : deriv d.arc α ∈ Icc (-1 / 9) (10 / 9) := by
  unfold arc
  rw [(d.tail.germ α).deriv_eq, deriv_comp_add_const]
  exact slope _

theorem jet_arc (hb : banked d.b d.s) (q α) :
    JetBound {v | ‖v‖ ≤ max stretch (d.rate q α)⁻¹} d.arc α stretch := by
  apply d.tail.jetNorm
  rcases lt_or_ge stretch ‖cbar d.p α‖ with h | h
  · refine ((JetBound.const 0).mono (norm_zero.trans_le stretch_pos.le)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact bend_zero hx
  rw [max_eq_left (d.radius_bank hb h q).le]
  exact jet_bend h

/-! ### Shift -/

def shift : 𝓡 × 𝓡 → 𝓡 :=
  if banked d.b d.s then fun x => (x.1 - 1) * d.arc x.2 else fun _ => 0

theorem regular_shift : Regular d.shift := by
  unfold shift
  split
  · exact (RegularOn.id.fst.sub (.const _)).mul (d.regular_arc.after RegularOn.id.snd)
  · exact RegularOn.const _

omit [FarApart] in
theorem period_shift : Function.Periodic d.shift (0, d.p) := by
  unfold shift
  split
  · intro x
    simp only [Prod.fst_add, Prod.snd_add, add_zero, arc, cbar_periodic d.pos.le x.2]
  · exact fun _ => rfl

variable {q : 𝓡}

theorem jet_shift (hq : q ∈ qBand.dom) :
    JetBound ({dq | ‖dq‖ ≤ 1} ×ˢ {v | ‖v‖ ≤ max stretch (d.rate q α)⁻¹})
      d.shift (q, α) stretch := by
  unfold shift
  split
  case isFalse => exact (JetBound.const _).mono (norm_zero.trans_le stretch_pos.le)
  next hb =>
    have g : JetBound {v | ‖v‖ ≤ 1} (fun x => x - 1) q 1 :=
      ((JetBound.id (qBand.norm_le hq) fun _ h => h).sub (.const _)).mono
        (by rw [norm_one, max_self])
    refine JetBound.mono (JetBound.mul ?_ ?_) (one_mul _).le
    · exact g.comp_fst (f := fun x : 𝓡 => x - 1) fun _ h => h.1
    · exact (d.jet_arc hb q α).comp_snd fun _ h => h.2

theorem positive (hq : q ∈ qBand.dom) : 1 / 10 ≤ 1 + dirDerivWithin univ (0, 1) d.shift (q, α) := by
  rw [← (hasDerivAt_dirDerivWithin_right (d.regular_shift.diff.differentiableAt univ_mem)).deriv]
  unfold shift
  split
  case isFalse => rw [deriv_const]; norm_num
  change 1 / 10 ≤ 1 + deriv (fun x => (q - 1) * d.arc x) α
  rw [deriv_const_mul _ (d.regular_arc.diff.differentiableAt univ_mem)]
  obtain ⟨l, u⟩ := d.arc_slope α
  obtain ⟨l', u'⟩ := qBand.bounds hq
  rcases le_total 0 (q - 1) with h | h
  · tiny_linarith [mul_le_mul_of_nonneg_left l h]
  · tiny_linarith [mul_le_mul_of_nonpos_left u h]

/-! ### Agreement with dilation and centered angle -/

def chi (q α : 𝓡) := α + d.shift (q, α)

omit [FarApart] in
theorem chi_zero (q) : d.chi q 0 = 0 := by
  have h : d.arc 0 = 0 := by rw [arc, cbar_of_zero, bend_id (by
    rw [abs_zero]; exact mul_nonneg (by norm_num) swath_pos.le)]
  unfold chi shift
  split <;> simp [h]

theorem chi_small {p} (hb : banked d.b d.s) (q) (hp : Itin.HotPhase p) :
    ∀ᶠ x : 𝓡 × 𝓡 in 𝓝 (q, Slot.rStar * p), d.chi x.1 x.2 = x.1 * x.2 := by
  have h : |Slot.rStar * p| < 256 * swath := by
    rw [abs_mul, abs_of_pos Slot.rStar_pos]
    apply (mul_le_mul_of_nonneg_left hp.le Slot.rStar_pos.le).trans_lt
    unfold swath
    rw [mul_comm Slot.rStar, mul_assoc]
    tiny_linarith only [mul_pos Slot.emissionTimescale_pos Slot.rStar_pos]
  obtain ⟨l, r⟩ := abs_lt.mp h
  filter_upwards [(continuous_snd.tendsto (q, Slot.rStar * p)).eventually
    (eventually_mem_set.mpr (Ioo_mem_nhds l r))] with x hx
  have k := (abs_lt.mpr hx).le
  have n := norm_mono (abs_nonneg _) k
  rw [norm_abs_eq_norm, norm_mul, norm_ofNat_col, one_mul] at n
  rw [chi, shift, ite_eq_left hb]
  change x.2 + (x.1 - 1) * d.arc x.2 = _
  rw [arc, d.centered n, bend_id k]
  ring

theorem bar_chi (hq : q ∈ qBand.dom) (α) : cbar d.p (d.chi q α) = d.chi q (cbar d.p α) := by
  have e : d.shift (q, cbar d.p α) = d.shift (q, α) := by
    unfold shift
    split
    · simp only [arc, cbar_cbar]
    · rfl
  unfold chi
  rw [e, ← cbar_cbar_add]
  rcases le_or_gt ‖cbar d.p α‖ stretch with h | h
  · exact d.centered ((IsUltrametricDist.norm_add_le_max ..).trans
      (max_le h (d.jet_shift hq).norm))
  · have he : d.shift (q, α) = 0 := by
      unfold shift
      split
      · exact mul_eq_zero_of_right _ (bend_zero h)
      · rfl
    rw [he, add_zero, cbar_cbar]

end Tune
end

/-! ## Verify specifications -/

namespace Tune
wvariable SkylineLaw FarApart
variable (d : Tune)

def build : Dial where
  period := d.p
  period_pos := d.pos
  norm_period := d.unit
  ang := Skyline.ang d.b d.s
  ang_closed := SkylineLaw.ang_closed ..
  qRate := d.qRate
  one_le_qRate := d.one_le_qRate
  qRate_le := d.qRate_le
  rate := d.rate
  one_le_rate := d.one_le_rate
  rate_le := d.rate_le
  rate_eq := d.rate_eq
  license := d.license
  license_closed := d.license_closed
  axis := d.axis
  high := d.high
  in_ang h hn := by
    have k := d.license_hot h hn
    rw [SkylineLaw.ang_strip (.inl k.1)]
    exact k.2.1.mem
  weight := d.weight
  weight_le := d.weight_le
  shift := d.shift
  period_shift := d.period_shift
  reg_shift := d.regular_shift.mono (subset_univ _)
  jet_shift := d.jet_shift
  positive := d.positive

theorem chi_beat {q α} (hb : banked d.b d.s) (hq : q ∈ qBand.dom)
    (h : Itin.HotPhase (d.beat α) ∨ Itin.HotPhase (d.beat (d.chi q α) / q)) :
    d.beat (d.chi q α) / q = d.beat α := by
  have act (p) (hp : Itin.HotPhase p) : d.chi q (Slot.rStar * p) = q * (Slot.rStar * p) :=
    (d.chi_small hb q hp).self_of_nhds
  have hn : q ≠ 0 := qBand.ne hq
  have r := Slot.rStar_pos.ne'
  have e (x) : Slot.rStar * d.beat x = cbar d.p x := mul_div_cancel₀ _ r
  apply mul_left_cancel₀ r
  rw [← mul_div_assoc, e, e, d.bar_chi hq]
  rcases h with h | h
  · have g := act _ h
    rw [e] at g
    rw [g, mul_div_cancel_left₀ _ hn]
  · have g := act _ h
    rw [← mul_div_assoc, e, d.bar_chi hq, mul_div_cancel₀ _ hn] at g
    exact (d.build.nonsingular hq).1.injective g

theorem built : Pitch d.b d.s d.build where
  qRate h := ite_eq_left h
  bare h := {
    identity := ite_eq_right (fun hb => h (.inl hb))
    rate_one := d.flat h
    qRate_one := ite_eq_right h
    only hi := by
      by_contra hn
      exact h (.inl (d.license_hot hi hn).1)
  }
  shift h := ite_eq_right h
  rate_hot := d.rate_hot
  rate_cool := d.rate_cool
  rate_ge := d.rate_ge
  chi_small hb _ hp := d.chi_small hb _ hp
  beat_chi := d.chi_beat
  beat_chi_norm {q} α hq := by
    have g : ‖d.chi q (cbar d.p α) - d.chi q 0‖ = ‖cbar d.p α - 0‖ :=
      d.build.norm_chi_sub hq _ _
    rw [d.chi_zero, sub_zero, sub_zero] at g
    change ‖d.beat (d.chi q α)‖ = ‖d.beat α‖
    unfold beat
    rw [d.bar_chi hq, norm_div, g, ← norm_div]
  license_hot := d.license_hot
  license_of_matchstick := d.license_of
  weight _ _ := rfl
  weight_itin := d.weight_itin

end Tune

public theorem tune_step :
    WStep (MovingLoop.Room SkylineLaw FarApart) (Choir : Choir.Law) := by
  filter_upwards with p
  intros
  let d (b : Block) (s : Strip) : Tune :=
    ⟨MovingLoop.len ChargingGeometry.calm, MovingLoop.len_pos _, MovingLoop.Room.len_neck (by
      norm_num [ChargingGeometry.join, ChargingGeometry.calm]), b, s⟩
  let c : Choir := ⟨fun b s => (d b s).build⟩
  exact ⟨c, fun _ _ => rfl, fun _ _ => rfl, fun b s => (d b s).built⟩

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
