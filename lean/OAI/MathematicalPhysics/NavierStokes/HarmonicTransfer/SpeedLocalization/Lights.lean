module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedLocalization.Boxes
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.StandardScale.Elem


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.SpeedLocalization
open Analysis.AsymptoticField Set Slot

section

variable [Scale]

/-! ## Plain and avenue strips -/

structure Lighting where
  d : 𝓡 → 𝓡
  w : 𝓡 → 𝓡
  ang : Set 𝓡
  gate : 𝓡 → 𝓡
  splice : 𝓡 → 𝓡

structure Lights [Params] [ChargingGeometry.Selected] [Layout]
    (b : Block) (i : Strip) (r : 𝓡) (l : Lighting) : Prop where
  dMask : SkyMask l.d
  wMask : SkyMask l.w
  wide {q} (h : l.d q ≠ 0) : l.w q = 1
  clear {q} (hq : q ∈ qBand.dom) (h : l.w q ≠ 0) : Sunny (lab b i q) 10000
  ends {q} (hq : q ∈ qBand.dom) (he : (¬ shore b i) ∧ q ≤ 1 ∨ 3 ≤ q) : l.d q = 1
  gateMask : SkyMask l.gate
  spliceMask : SkyMask l.splice
  closed : IsClosed l.ang
  gateSite {q} (h : l.gate q ≠ 0) :
    q ∈ aisle ∧ l.d q = 1
  reach {w q} (h : w ∈ l.ang) (hq : |q - w| ≤ 2 * r) :
    l.gate q = 1 ∧ ‖lab b i q‖ = ‖lab b i w‖ ∧
    (q ∉ l.ang → l.splice q = if q < w then 1 else 0)

/-- Left darkness optional, according to whether a shore. -/
def aprons (s : Bool) (x y : 𝓡) : 𝓡 → 𝓡 :=
  if s then dawn y else fun q => 1 - dawn x q * (1 - dawn y q)

private theorem aprons_mask (s : Bool) (x y : 𝓡) : SkyMask (aprons s x y) := by
  unfold aprons
  split
  · exact dawn_mask _
  · exact ((dawn_mask _).mul (dawn_mask _).flip).flip

private theorem aprons_one {s : Bool} {x y q : 𝓡}
    (h : (¬ s) ∧ q ≤ x ∨ y + 1 / 1000 ≤ q) : aprons s x y q = 1 := by
  rcases h with ⟨hs, h⟩ | h
  · unfold aprons
    rw [ite_eq_right hs]
    rw [dawn_zero h, zero_mul, sub_zero]
  · unfold aprons
    split
    · exact dawn_one h
    · dsimp only
      rw [dawn_one h, sub_self, mul_zero, sub_zero]

private theorem aprons_support {s : Bool} {x y q : 𝓡} (h : aprons s x y q ≠ 0) :
    (¬ s) ∧ q ≤ x + 1 / 1000 ∨ y ≤ q := by
  refine or_iff_not_imp_right.mpr (fun hn => ?_)
  have hy := (lt_of_not_ge hn).le
  unfold aprons at h
  split at h
  · exact False.elim (h (dawn_zero hy))
  rename_i hs
  refine ⟨hs, le_of_not_gt (fun lt => h ?_)⟩
  dsimp only
  rw [dawn_one lt.le, dawn_zero hy, sub_zero, mul_one, sub_self]

def plain (b : Block) (i : Strip) : Lighting where
  d := aprons (shore b i) 1 (29 / 10)
  w := aprons (shore b i) (11 / 10) (28 / 10)
  ang := ∅
  gate _ := 0
  splice _ := 0

attribute [local instance] layout

theorem plain_lights [Params] [FarApart] [ChargingGeometry.Selected] [ChargingGeometry.ReadySlot]
    (b : Block) (i : Strip) (r : 𝓡) : Lights b i r (plain b i) where
  dMask := aprons_mask ..
  wMask := aprons_mask ..
  wide := by
    intro q h
    apply aprons_one
    rcases aprons_support h with ⟨hs, hl⟩ | hr
    · exact .inl ⟨hs, by tiny_linarith only [hl]⟩
    · exact .inr (by tiny_linarith only [hr])
  clear hq h := (sun hq ((aprons_support h).imp
    (fun h => ⟨h.1, by tiny_linarith only [h.2]⟩)
    (le_trans (by tiny_linarith only)))).wide
  ends := by
    intro q _ he
    apply aprons_one
    exact he.imp_right (fun hr => by tiny_linarith only [hr])
  gateMask := SkyMask.zero
  spliceMask := SkyMask.zero
  closed := isClosed_empty
  gateSite h := (h rfl).elim
  reach h := False.elim h

def avenue : Lighting where
  d _ := 1
  w _ := 1
  ang := Icc (94 / 100) (311 / 100)
  gate := lit (9 / 10) (32 / 10)
  splice q := 1 - dawn 2 q

theorem avenue_lights [Params] [ChargingGeometry.Selected] [FarApart]
    (b : Block) (i : Strip) (M : ℝ)
    (h : ∀ q ∈ qBand.dom,
      ‖lab b i q‖ = M ∧ Sunny (lab b i q))
    {r : 𝓡} (hr : 2 * r ≤ 1 / 100) : Lights b i r avenue where
  dMask := SkyMask.one
  wMask := SkyMask.one
  wide _ := rfl
  clear hq _ := (h _ hq).2.wide
  ends _ _ := rfl
  gateMask := lit_mask ..
  spliceMask := (dawn_mask _).flip
  closed := isClosed_Icc
  gateSite h := ⟨lit_mem h, rfl⟩
  reach := by
    rintro w q hw hq
    change w ∈ Icc (94 / 100) (311 / 100) at hw
    obtain ⟨lo, hi⟩ := abs_le.mp (hq.trans hr)
    have inside : w ∈ aisle :=
      ⟨by tiny_linarith only [hw.1], by tiny_linarith only [hw.2]⟩
    have gate : avenue.gate q = 1 :=
      lit_one (by tiny_linarith only [hw.1, lo]) (by tiny_linarith only [hw.2, hi])
    have site : q ∈ aisle := lit_mem (show avenue.gate q ≠ 0 by rw [gate]; exact one_ne_zero)
    refine ⟨gate, (h _ (aisle_dom site)).1.trans (h _ (aisle_dom inside)).1.symm,
      fun hn => ?_⟩
    change 1 - dawn 2 q = _
    split
    · rename_i lt
      have bound : q < 94 / 100 := lt_of_not_ge (fun ge => hn ⟨ge, lt.le.trans hw.2⟩)
      rw [dawn_zero (by tiny_linarith only [bound]), sub_zero]
    · rename_i ge
      have bound : 311 / 100 < q :=
        lt_of_not_ge (fun le => hn ⟨hw.1.trans (le_of_not_gt ge), le⟩)
      rw [dawn_one (by tiny_linarith only [bound]), sub_self]

section Reserve

/-! ## Reserve lighting -/

variable [Params] [FarApart] [ChargingGeometry.Selected]

def logs (q : 𝓡) : 𝓡 := clog (sweep q)

structure Reach (r : 𝓡) : Prop where
  pos : 0 < r
  norm : ‖r‖ = 1
  small : 2 * r ≤ 1 / 100
  near {x y} (hx : x ∈ aisle) (hy : y ∈ aisle) (h : |x - y| ≤ 2 * r) :
    |logs x - logs y| ≤ 1

theorem logs_regular : Regular logs :=
  (lab_regular _ _).clog (fun x _ => (sweep_pos x).ne')

theorem logs_jet (x) : JetBound unitDirs logs x 1 :=
  (sweep_jet x).clog (sweep_pos x).ne' le_rfl

theorem on_logs {f} (hf : SkyMask f) : SkyMask (fun x => f (logs x)) :=
  hf.comp logs_regular (fun x => (logs_jet x).map)

theorem logs_mono : StrictMonoOn logs aisle :=
  fun _ hx _ hy h => clog_lt_clog (sweep_pos _) (sweep_mono hx hy h)

/- Inverting a bound on log-speed derivative gives a reach
still of valuation size 1, small enough for all our windows. -/
theorem has_reach : ∃ r, Reach r := by
  let s := (aisle : Set 𝓡)
  have ni : NearlyInternal (deriv logs) := by
    rw [deriv_as_dirDerivWithin]
    exact (logs_regular.cd uniqueDiffOn_univ _).ni
  obtain ⟨z, _, hmax⟩ := kSet_Icc.exists_isMaxOn
    (show s.Nonempty from nonempty_Icc.mpr (by tiny_linarith only))
    (ni.abs.mono (subset_univ s))
  let M := 100 + |deriv logs z|
  have hm : 100 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have hp : 0 < M := lt_of_lt_of_le (by tiny_linarith only) hm
  have hn : ‖M‖ = 1 := by
    rw [show M = 100 + |deriv logs z| from rfl,
      norm_add_of_nonneg (by tiny_linarith only) (abs_nonneg _),
      norm_ofNat_col, norm_abs_eq_norm, max_eq_left (deriv_le_of_jet (logs_jet z))]
  let r := (1 / M) / 2
  have twice : 2 * r = 1 / M := by dsimp [r]; tiny_linarith only
  refine ⟨r, div_pos (one_div_pos.mpr hp) (by tiny_linarith only), ?_, ?_, ?_⟩
  · dsimp [r]
    rw [norm_div, norm_ofNat_col, norm_div, norm_one, hn, div_one, div_one]
  · rw [twice]
    exact one_div_le_one_div_of_le (by tiny_linarith only) hm

  · intro x y hx hy h
    obtain ⟨t, ht, e⟩ := (logs_regular.ni.mono (subset_univ (uIcc y x))).mvt
      (f' := deriv logs) (fun q _ => (logs_jet q).reg.diff.hasDerivAt)
    rw [e, abs_mul]
    rw [twice, le_div_iff₀' hp] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) h
    have hm' := hmax (ordConnected_Icc.uIcc_subset hy hx ht)
    exact hm'.trans (le_add_of_nonneg_left (by positivity))

/-- Reserve mask in a range, and near the log grid points.
Restrict q by first applying `logs`. -/
def beam (a b : ℝ) (d q : 𝓡) :=
  lit (clog (cpowN a)) (clog (t0⁻¹ * cpowN b)) (logs q) *
    lit (-d) d (gap (logs q))

theorem beam_mask (a b : ℝ) {d : 𝓡} (hd : d ≤ 1000) : SkyMask (beam a b d) :=
  on_logs ((lit_mask ..).mul (ringlet (neg_le_neg hd) hd))

def zone (a b : ℝ) (d : 𝓡) : Set 𝓡 :=
  (fun q => ‖sweep q‖) ⁻¹' Icc (Real.exp a) (‖t0‖⁻¹ * Real.exp b) ∩
    {q | |gap (logs q)| ≤ d}

theorem beam_site {a b : ℝ} {d q : 𝓡} (h : beam a b d q ≠ 0) : q ∈ zone a b d := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
  obtain ⟨l, r⟩ := lit_mem h₁
  have lo := (clog_le_clog_iff (cpowN_pos a) (sweep_pos q)).mp l
  have hi := (clog_le_clog_iff (sweep_pos q)
    (mul_pos (inv_pos.mpr t0_pos) (cpowN_pos b))).mp r
  refine ⟨?_, abs_le.mpr (lit_mem h₂)⟩
  rw [← norm_cpowN, ← norm_cpowN, ← norm_inv, ← norm_mul]
  exact ⟨norm_mono (cpowN_pos a).le lo, norm_mono (sweep_pos q).le hi⟩

theorem beam_one {a b : ℝ} {d q : 𝓡}
    (hl : Real.exp a < ‖sweep q‖)
    (hr : ‖sweep q‖ < ‖t0‖⁻¹ * Real.exp b)
    (hn : |gap (logs q)| ≤ d - 1 / 1000) :
    beam a b d q = 1 := by
  rw [← norm_cpowN] at hl
  rw [← norm_cpowN, ← norm_inv, ← norm_mul] at hr
  have lo : _ < logs q := log_gap (cpowN_pos _) (sweep_pos q) hl
  have hi : logs q + 100000 < _ :=
    log_gap (sweep_pos q) (mul_pos (inv_pos.mpr t0_pos) (cpowN_pos b)) hr
  rw [beam, lit_one (by tiny_linarith only [lo]) (by tiny_linarith only [hi]), one_mul]
  exact lit_one (by tiny_linarith only [(abs_le.mp hn).1]) (abs_le.mp hn).2

/- The angular set (port) can be defined with valuation norm cuts.
It must be closed, but need not be nearly-internal as such. Inscribe
a mask pilot (booster) using ordinary cuts, and use a wider beam key
as the gate. -/
abbrev key := beam 0.06 0.0001 15
abbrev port := zone 0.07 0.00007 5
abbrev pilot := beam 0.07 0.00007 5

def portLight : Lighting where
  d q := lit (-200) 200 (gap (logs q))
  w q := lit (-300) 300 (gap (logs q))
  ang := port
  gate := key
  splice q := lit (-10) 0 (gap (logs q))

theorem port_closed : IsClosed port :=
  let hs := continuousOn_univ.mp (lab_regular .reserve .ld).ni.continuousOn
  let hg := continuous_dist.comp (continuousOn_univ.mp logs_regular.ni.continuousOn)
  (isClosed_Icc.preimage hs.norm).inter (isClosed_le hg continuous_const)

private theorem key_one {q}
    (h : ‖sweep q‖ ∈ Icc (Real.exp 0.07) (‖t0‖⁻¹ * Real.exp 0.00007))
    (hd : |gap (logs q)| ≤ 6) : key q = 1 :=
  beam_one (lt_of_lt_of_le (by tfast) h.1) (h.2.trans_lt (by
    exact mul_lt_mul_of_pos_left (by tfast) (inv_pos.mpr (norm_pos_iff.mpr t0_pos.ne'))))
    (hd.trans (by tiny_linarith only))

private theorem key_middle {q} (h : key q ≠ 0) : q ∈ Icc (12 / 10) (13 / 10) := by
  obtain ⟨hl, hr⟩ := (beam_site h).1
  constructor
  · exact le_of_not_gt fun bad =>
      ((sweep_left bad.le).trans_lt (by tfast)).not_ge hl
  · exact le_of_not_gt fun bad =>
      (lt_of_lt_of_eq (by tfast) (sweep_right bad.le).symm).not_ge hr

private theorem key_reach {r} (hr : Reach r)
    {w q} (hw : w ∈ port) (hq : |q - w| ≤ 2 * r) :
    key q = 1 ∧ ‖sweep q‖ = ‖sweep w‖ ∧
      (q ∉ port → portLight.splice q = if q < w then 1 else 0) := by
  obtain ⟨hz, hd : |gap (logs w)| ≤ 5⟩ := hw
  have hm := key_one hz (hd.trans (by tiny_linarith only))
  obtain ⟨l, u⟩ := key_middle (hm.trans_ne one_ne_zero)
  obtain ⟨lo, hi⟩ := abs_le.mp (hq.trans hr.small)
  have mw : w ∈ aisle := ⟨by tiny_linarith only [l], by tiny_linarith only [u]⟩
  have mq : q ∈ aisle := ⟨by tiny_linarith only [l, lo], by tiny_linarith only [u, hi]⟩
  have d := hr.near mq mw hq
  have d' := d.trans (by tiny_linarith only : (1 : 𝓡) ≤ 100000)
  have he := norm_of_log_close (sweep_pos w) (sweep_pos q) d'
  -- Crossing to q can't change the valuation constraint, so if
  -- outside port at q, it has to be on one side of a grid window.
  -- The sign of the gap there tells which; use it to splice.
  change ‖sweep w‖ ∈ Icc _ _ at hz
  rw [he] at hz
  have s := gap_shift (hd.trans (by tiny_linarith only)) d'
  have near : |gap (logs q)| ≤ 6 := by
    rw [s]
    exact (abs_add_le ..).trans ((add_le_add hd d).trans (by tiny_linarith only))
  refine ⟨key_one hz near, he.symm, fun hn => ?_⟩
  have out : 5 < |gap (logs q)| := lt_of_not_ge fun le => hn ⟨hz, le⟩
  change lit (-10) 0 (gap (logs q)) = _
  simp only [← logs_mono.lt_iff_lt mq mw]
  rcases lt_abs.mp out with high | low
  · rw [ite_eq_right (by tiny_linarith only [s, high, (abs_le.mp hd).2])]
    exact not_ne_iff.mp fun h => by tiny_linarith (α := 𝓡) only [high, (lit_mem h).2]
  · rw [ite_eq_left (by tiny_linarith only [s, low, (abs_le.mp hd).1])]
    exact lit_one (by tiny_linarith only [(abs_le.mp near).1]) (by tiny_linarith only [low])

private theorem port_d {q : 𝓡} (h : |gap (logs q)| ≤ 100) : portLight.d q = 1 :=
  lit_one (by tiny_linarith only [(abs_le.mp h).1]) (by tiny_linarith only [(abs_le.mp h).2])

theorem port_lights [ChargingGeometry.ReadySlot] {r : 𝓡} (hr : Reach r) :
    Lights .reserve .ld r portLight where
  dMask := on_logs (ringlet (by tiny_linarith only) (by tiny_linarith only))
  wMask := on_logs (ringlet (by tiny_linarith only) (by tiny_linarith only))
  wide := by
    intro q h
    obtain ⟨hl, hu⟩ := lit_mem h
    exact lit_one (by tiny_linarith only [hl]) (by tiny_linarith only [hu])
  clear := by
    intro q _ h
    have hd : |gap (logs q)| ≤ 300 := abs_le.mpr (lit_mem h)
    exact ⟨sweep_pos q, le_trans (by tfast) (sweep_low q), hd.trans (by tiny_linarith only)⟩

  ends hq he := port_d (sun hq (he.imp
    (fun h => ⟨h.1, h.2.trans (by tiny_linarith only)⟩)
    (le_trans (by tiny_linarith only)))).near
  gateMask := beam_mask _ _ (by tiny_linarith only)
  spliceMask := on_logs (ringlet (by tiny_linarith only) (by tiny_linarith only))
  closed := port_closed
  gateSite h :=
    let hm := key_middle h
    let hd : |gap (logs _)| ≤ 15 := (beam_site h).2
    ⟨⟨by tiny_linarith only [hm.1], by tiny_linarith only [hm.2]⟩,
      port_d (hd.trans (by tiny_linarith only))⟩
  reach hw hq := key_reach hr hw hq

private theorem reserve_gate {q} (h : key q ≠ 0) :
    ‖sweep q‖ * ‖t0‖ ≤ Real.exp 0.0001 := by
  rw [← le_div_iff₀ (norm_pos_iff.mpr t0_pos.ne'), div_eq_inv_mul]
  exact (beam_site h).1.2

private theorem pilot_one {q} (h : ReserveWindow q) : pilot q = 1 :=
  beam_one (lt_of_lt_of_le (by tfast) h.low) (h.high.trans_lt
    (lt_mul_of_one_lt_right (inv_pos.mpr (norm_pos_iff.mpr t0_pos.ne')) (by tfast)))
    (h.near.trans (by tiny_linarith only))

def lighting (b : Block) (i : Strip) : Lighting :=
  match channel b i with
  | .plain => plain b i
  | .main | .fast => avenue
  | .refill => portLight

theorem lights [ChargingGeometry.ReadySlot] {r : 𝓡} (hr : Reach r) (b : Block) (i : Strip) :
    Lights b i r (lighting b i) := by
  cases h : channel b i <;> rw [lighting, h]
  · exact avenue_lights b i _ (fun _ => main_day h) hr.small
  · exact avenue_lights b i _ (fun _ => fast_day h) hr.small
  · obtain ⟨rfl, rfl⟩ := channel_refill_iff.mp h
    exact port_lights hr
  · exact plain_lights b i r

end Reserve

/-! ## Nights and very slow spacing -/

section

def taper (a : 𝓡) (b : Block) (i : Strip) : 𝓡 → 𝓡 :=
  if shore b i then dawn a else fun _ => 1

def black (b : Block) (i : Strip) (q : 𝓡) : 𝓡 := 1 - taper 1 b i q
abbrev warp := taper (55 / 100)
abbrev weft := taper (515 / 1000)

theorem taper_mask (a b i) : SkyMask (taper a b i) := by
  unfold taper
  split
  · exact dawn_mask _
  · exact SkyMask.one

variable {b : Block} {i : Strip} {a q : 𝓡}

theorem taper_off (h : ¬ shore b i) : taper a b i q = 1 := by
  rw [taper, ite_eq_right h]

theorem taper_zero (h : shore b i) (hq : q ≤ a) : taper a b i q = 0 := by
  rw [taper, ite_eq_left h, dawn_zero hq]

theorem taper_one (hq : a + 1 / 1000 ≤ q) : taper a b i q = 1 := by
  unfold taper
  split
  · exact dawn_one hq
  · rfl

theorem taper_hole (h : taper a b i q ≠ 1) : shore b i ∧ q < a + 1 / 1000 :=
  ⟨not_not.mp (fun hn => h (taper_off hn)), lt_of_not_ge (fun ge => h (taper_one ge))⟩

theorem black_one (h : shore b i) (hq : q ≤ 1) : black b i q = 1 := by
  rw [black, taper_zero h hq, sub_zero]

theorem black_region (h : black b i q ≠ 0) : shore b i ∧ q ≤ 12 / 10 := by
  obtain ⟨hs, hq⟩ := taper_hole (show taper 1 b i q ≠ 1 from
    fun he => h (by rw [black, he, sub_self]))
  exact ⟨hs, by tiny_linarith only [hq]⟩

theorem weft_warp (h : warp b i q ≠ 0) : weft b i q = 1 := by
  by_contra hn
  obtain ⟨hs, hq⟩ := taper_hole hn
  exact h (taper_zero hs (by tiny_linarith only [hq]))

open Filter Topology

/-- A cutoff detecting speeds of size at most one. Compose via a smooth
compactification so the step argument has bounded jet. -/
def lazyDay (y : 𝓡) := dawn (1 / 2) (1 + y)⁻¹

private theorem lazy_speed {y} (hy : 0 ≤ y) (h : lazyDay y ≠ 0) : ‖y‖ ≤ 1 := by
  have hx : 1 / 2 < (1 + y)⁻¹ := lt_of_not_ge fun he => h (dawn_zero he)
  rw [← one_div, lt_div_iff₀ (by positivity)] at hx
  simpa only [norm_one] using norm_mono hy (show y ≤ 1 by tiny_linarith only [hx])

private theorem lazy_low {y} (hy : 0 ≤ y) (h : ‖y‖ < 1) : lazyDay y = 1 := by
  apply dawn_one
  rw [← one_div, le_div_iff₀ (by positivity), add_mul]
  tiny_linarith only [tiny h]

private theorem lazy_mask {f} (hf : Good f) : SkyMask (fun x => lazyDay (f x)) := by
  have h := (Good.const (show (0 : 𝓡) ≤ 1 from zero_le_one)).add hf
  have nz (x) := (add_pos_of_pos_of_nonneg one_pos (hf.nonneg x)).ne'
  refine (dawn_mask _).comp (h.reg.inv (fun x _ => nz x)) (fun x => ?_)
  have low : 1 ≤ ‖1 + f x‖ := by
    rw [norm_add_of_nonneg zero_le_one (hf.nonneg x), norm_one]
    exact le_max_left ..
  exact (((h.cjet x).inv (nz x) le_rfl).mono (inv_le_one_of_one_le₀ low)).map

variable [Params] [FarApart] [ChargingGeometry.Selected]

/- γ is the slow auxiliary source of spacing. Where it's needed, we're
on a shore at q between 1 and 1.3. So the following mask works. -/
def glimmer (b : Block) (i : Strip) : 𝓡 → 𝓡 :=
  if shore b i then fun q =>
    dawn (9 / 10) q * lazyDay (lab b i q) * hinge (-115 / 100 + 1 * q)
  else fun _ => 0

theorem glimmer_mask (b i) : SkyMask (glimmer b i) := by
  unfold glimmer
  split
  · rename_i h
    exact ((dawn_mask _).mul (lazy_mask (shore_lab h))).mul
      (hinge_mask.affine _ _ norm_one.le)
  · exact SkyMask.zero

theorem glimmer_speed (h : glimmer b i q ≠ 0) : ‖lab b i q‖ ≤ 1 := by
  unfold glimmer at h
  split at h
  · rename_i hs
    exact lazy_speed ((shore_lab hs).nonneg q)
      (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  · exact False.elim (h rfl)

theorem shade_here (h : shore b i) (hq : q ≤ 9 / 10) :
    black b i q = 1 ∧ glimmer b i q = 0 := by
  refine ⟨black_one h (by tiny_linarith only [hq]), ?_⟩
  rw [glimmer, ite_eq_left h]
  rw [dawn_zero hq, zero_mul, zero_mul]

theorem shade_warp (h : warp b i q ≠ 1) : black b i q = 1 ∧ glimmer b i q = 0 := by
  obtain ⟨hs, hq⟩ := taper_hole h
  exact shade_here hs (by tiny_linarith only [hq])

theorem glimmer_slope [ChargingGeometry.ReadySlot] (l : 1 ≤ q)
    (hq : q ∈ qBand.dom) (hv : ‖lab b i q‖ < 1) : deriv (glimmer b i) q = 1 := by
  obtain ⟨h, r⟩ := slow_only hq hv
  have e : glimmer b i =ᶠ[𝓝 q] fun x => hinge (-115 / 100 + x) := by
    have c := continuousOn_univ.mp (lab_regular b i).ni.continuousOn
    filter_upwards [c.norm.continuousAt (gt_mem_nhds hv),
      lt_mem_nhds (show 9 / 10 + 1 / 1000 < q by tiny_linarith only [l])] with x hx hy
    rw [glimmer, ite_eq_left h]
    rw [dawn_one hy.le, lazy_low ((shore_lab h).nonneg x) hx, one_mul, one_mul, one_mul]
  have m : -115 / 100 + q ∈ Ioo (-(1 / 5)) (1 / 5) :=
    ⟨by tiny_linarith only [l], by tiny_linarith only [r]⟩
  rw [e.deriv_eq]
  exact ((hinge_deriv m).comp q ((hasDerivAt_id' q).const_add _)).deriv.trans (mul_one _)

end

/-! ## Assembly -/

section

variable [Params] [ChargingGeometry.Selected] [FarApart]

@[implicit_reducible] def mounted (r : 𝓡) : Skyline where
  day b i := (lighting b i).d
  wideDay b i := (lighting b i).w
  night := black
  gamma := glimmer
  thread := warp
  hem := weft
  ang b i := (lighting b i).ang
  gate b i := (lighting b i).gate
  splice b i := (lighting b i).splice
  reach := r
  booster := pilot

theorem cut (r : 𝓡) : @ShoreCut _ (mounted r) :=
  letI := mounted r
  {
    dark h hq := shade_here h (hq.trans (by norm_num))
    thread_zero h hq := taper_zero (a := 55 / 100) h (hq.trans (by norm_num))
    thread_one hq := taper_one (a := 55 / 100) (le_trans (by norm_num) hq)
    hem_one hq := taper_one (a := 515 / 1000) (le_trans (by norm_num) hq)
    off_thread := taper_off
    off_hem := taper_off
  }

variable {b : Block} {i : Strip}

private theorem avenue_ang (h : channel b i = .main ∨ channel b i = .fast) :
    (lighting b i).ang = Icc 0.94 3.11 := by
  have e : avenue.ang = Icc 0.94 3.11 := by
    change Icc _ _ = _
    congr 1 <;> norm_num
  rcases h with h | h <;> rw [lighting, h] <;> exact e

private theorem dark_middle {q r} (hq : q ∈ qBand.dom) (hl : Lights b i r (lighting b i))
    (hd : (lighting b i).d q ≠ 1) (hn : black b i q ≠ 1) : q ∈ Icc 1 3 := by
  refine ⟨le_of_not_gt (fun lt => ?_),
    le_of_not_gt (fun gt => hd (hl.ends hq (.inr gt.le)))⟩
  by_cases hs : shore b i
  · exact hn (black_one hs lt.le)
  · exact hd (hl.ends hq (.inl ⟨hs, lt.le⟩))

private theorem black_zero {q} (h : black b i q ≠ 0) : lab b i q = 0 :=
  shore_zero (black_region h).1 (black_region h).2

variable [ChargingGeometry.ReadySlot]

private theorem top_lab {q} (hq : q ∈ qBand.dom) : ‖lab b i q‖ ≤ ChargingGeometry.grid.top := by
  refine (lab_norm_le b i hq).trans ?_
  rw [ChargingGeometry.ReadySlot.top_eq]
  tfast

omit [ChargingGeometry.ReadySlot] in
private theorem seamPlateau {q r} (hl : Lights b i r (lighting b i)) (hq : q ∈ qBand.dom)
    (he : ‖q - 1 / 2‖ < 1 ∧ shore b i = false ∨ ‖q - 4‖ < 1) :
    (lighting b i).d q = 1 :=
  hl.ends hq (he.imp
    (fun h => ⟨by rw [h.2]; decide, by tiny_linarith only [tiny h.1]⟩)
    (fun h => by tiny_linarith only [tiny h]))

private theorem install :
    ∃ _ : Skyline, ShoreCut ∧ SkylineLaw := by
  obtain ⟨r, hr⟩ := has_reach
  have ok := lights hr
  have inner {q : 𝓡} (m : q ∈ Icc 1 3) : q ∈ aisle :=
    ⟨le_trans (by tiny_linarith only) m.1, m.2.trans (by tiny_linarith only)⟩
  have rr (q : 𝓡) : |q - q| ≤ 2 * r := by
    rw [sub_self, abs_zero]; tiny_linarith only [hr.pos]
  let sky := mounted r
  exact ⟨sky, cut r, {
    lab_regular := lab_regular
    lab_nonneg := lab_nonneg
    lab_norm_le := lab_norm_le
    lab_cjet := lab_cjet
    lab_norm_eq := lab_norm_eq
    day_mask := fun b i => (ok b i).dMask
    wideDay_mask := fun b i => (ok b i).wMask
    night_mask := fun b i => (taper_mask 1 b i).flip
    gamma_mask := glimmer_mask
    thread_mask := taper_mask _
    hem_mask := taper_mask _
    gate_mask := fun b i => (ok b i).gateMask
    splice_mask := fun b i => (ok b i).spliceMask
    booster_mask := beam_mask _ _ (by tiny_linarith only)
    wideDay_safe := fun hq h => ((ok _ _).clear hq h).safe (top_lab hq)
    wideDay_fast := fun hq h => ((ok _ _).clear hq h).big
    wideDay_near := fun hq h => ((ok _ _).clear hq h).near
    wideDay_night := fun hq h =>
      not_not.mp (fun hn => ((ok _ _).clear hq h).pos.ne' (black_zero hn))
    day_wide := fun {b i} _ _ h => (ok b i).wide h
    night_only := fun _ h => (black_region h).1
    night_lab := fun _ h => black_zero h
    gamma_speed := fun _ h => glimmer_speed h
    thread_night := fun _ h => (shade_warp h).1
    thread_gamma := fun _ h => (shade_warp h).2
    thread_hem := fun _ h => weft_warp h
    corridor_rise := fun {b i} _ hq h => climb b i (inner (dark_middle hq (ok b i) h.1 h.2))
    corridor_gamma := fun {b i} _ hq h => glimmer_slope (dark_middle hq (ok b i) h.1 h.2).1 hq
    shore_hem := fun h _ hl => taper_zero (a := 515 / 1000) h
      (by tiny_linarith only [tiny hl])
    seam_day := fun b i _ hq he => seamPlateau (ok b i) hq he
    ang_closed := fun b i => (ok b i).closed
    gate_of_ang := fun {b i} _ h => ((ok b i).reach h (rr _)).1
    gate_mem := fun {b i} _ h => aisle_eq ▸ ((ok b i).gateSite h).1
    gate_day := fun {b i} _ h => ((ok b i).gateSite h).2
    gate_rise := fun {b i} _ h => climb b i ((ok b i).gateSite h).1
    reach_pos := hr.pos
    reach_norm := hr.norm
    reach_gate := fun {b i} _ _ h hq => ((ok b i).reach h hq).1
    reach_lab := fun {b i} _ _ h hq => ((ok b i).reach h hq).2.1
    splice_eq := fun {b i} _ _ h hn hq => ((ok b i).reach h hq).2.2 hn
    ang_plain := by
      intro b i h; change (lighting b i).ang = _; rw [lighting, h]; rfl
    ang_strip := avenue_ang
    lab_main := fun h hq => (main_day h hq).1
    lab_fast := fun h hq => (fast_day h hq).1
    reserve_gate_bound := fun h => reserve_gate h
    reserve_pos := sweep_pos
    reserve_start := fun h => (sweep_left (h.trans (by norm_num))).trans_lt (by tfast)
    reserve_end := fun h =>
      lt_of_lt_of_eq (by tfast) (sweep_right (le_trans (by norm_num) h)).symm
    booster_ang := fun h => beam_site h
    booster_window := fun h => pilot_one h
  }⟩

end

end

attribute [local instance] layout

public theorem setLights :
    WStep (FarApart ChargingGeometry.ReadySlot)
      (Layout LayoutBounds Skyline ShoreCut : SkylineLaw) := by
  filter_upwards with p
  intro _ _ _ _
  obtain ⟨sky, hcut, h⟩ := install
  exact ⟨layout, drawBounds, sky, hcut, h⟩

end HarmonicTransfer.SpeedLocalization

end

end OAI.MathematicalPhysics.NavierStokes
