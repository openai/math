module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Flue
public import OAI.Analysis.AsymptoticField.StepCount
import OAI.Analysis.AsymptoticField.ValuationHistory.MCad.Control
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Matrix


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ChronologicalExpansion
open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Flue

variable {a b s t : 𝓡}
variable {d e e' M A B C : ℝ}
variable {f g : Flue} {I : Set 𝓡} {X Y : Flame} {Z W : 𝓡 → Flame}

open Topology Filter

/-- Erase quadratic errors in NI increments. -/
private lemma erase {f : 𝓡 → AsymptoticVector3} (hf : NearlyInternalOn f (Icc a b)) (hA : 0 ≤ A)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖f t - f s‖ ≤ max (A * ‖t - s‖) (C * ‖t - s‖ ^ 2))
    (r) (hr : r ∈ Icc a b) :
    ‖f r - f a‖ ≤ A * ‖b - a‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (col_step (Icc_subset_uIcc hr)) hA)
  apply NearlyInternalOn.lip_of_local (hf.mono (Icc_subset_Icc_right hr.2)) hr.1 hA
  intro t ht ε he
  have hev : ∀ᶠ s in 𝓝[<] t, C * ‖t - s‖ < ε := by
    have hc : ContinuousAt (fun s => C * ‖t - s‖) t :=
      continuousAt_const.mul (continuousAt_const.sub continuousAt_id).norm
    exact (hc.eventually (gt_mem_nhds (by simpa using hA.trans_lt he))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, hs, hst⟩ := (hev.and (Ico_mem_nhdsLT ht.1)).exists
  have htb := ht.2.trans hr.2
  refine ⟨s, hst, (h s ⟨hst.1, hst.2.le.trans htb⟩ t ⟨ht.1.le, htb⟩ hst.2.le).trans ?_⟩
  rw [sq, ← mul_assoc]
  exact max_le (by gcongr) (by gcongr)

lemma length_unit (hs : s ∈ Icc (0 : 𝓡) 1) (ht : t ∈ Icc (0 : 𝓡) 1) : ‖t - s‖ ≤ 1 := by
  simpa using col_span (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))

variable [Params]

lemma price_erase (hd : 0 < d) (hz : Lantern Z (Icc a b)) (hA : 0 ≤ A)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Price d (Z t - Z s) (max (A * ‖t - s‖) (C * ‖t - s‖ ^ 2))) :
    ∀ r ∈ Icc a b, Price d (Z r - Z a) (A * ‖b - a‖) := by
  intro r hr u hu
  rw [dm_le_iff hd]
  constructor
  · exact erase (hz.eval u).fst hA (fun s hs t ht st => (h s hs t ht st).stem _ hu) _ hr
  · rw [← div_mul_eq_mul_div]
    refine erase (C := C / d) (hz.eval u).snd (div_nonneg hA hd.le) ?_ r hr
    intro s hs t ht st
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact ((h s hs t ht st).tip hd _ hu).trans ((monotone_id.div_const hd.le).map_max).le

lemma price_via {M D} (hx : Price d (X - Y) D) (hy : Price d Y M) :
    Price d X (max M D) := by
  rw [← sub_add_cancel X Y]
  exact (hx.mono (le_max_right ..)).add (hy.mono (le_max_left ..))

lemma Softly.length_unit (hf : f.Softly d e I) (hs : s ∈ I) (ht : t ∈ I) :
    ‖t - s‖ ≤ 1 :=
  Flue.length_unit (hf.unit hs) (hf.unit ht)

lemma Softly.gain (hf : f.Softly d e I) (hs : s ∈ I) (ht : t ∈ I) :
    e * ‖t - s‖ < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right hf.nonneg (hf.length_unit hs ht)) hf.small

/-- Erase and absorb the feedback: bound total change if increments
cost at rate A plus a small multiple of change so far. -/
lemma feedback (hab : a ≤ b) (hf : f.Softly d e (Icc a b))
    (ha : 0 ≤ A) (hz : Lantern Z (Icc a b))
    (step : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ∀ M, Price d (Z s - Z a) M → Price d (Z t - Z s)
        (max (max A (e * M) * ‖t - s‖) (C * ‖t - s‖ ^ 2))) :
    ∀ r ∈ Icc a b, Price d (Z r - Z a) (A * ‖b - a‖) := by
  have test : AbsorptionTest (fun M => ∀ r ∈ Icc a b, Price d (Z r - Z a) M) :=
    .all fun _ => .all fun _ => .boundsOn _ _
  have l := left_mem_Icc.mpr hab
  have bounded := (hz.sub (Lantern.const (hz.lit l))).price d
  apply test.absorb_max (mul_nonneg ha (norm_nonneg _)) (hf.gain l (right_mem_Icc.mpr hab)) bounded
  intro M _ hm
  rw [mul_right_comm e, ← max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact price_erase hf.weight hz (ha.trans (le_max_left ..))
    fun s hs t ht st => step s hs t ht st M (hm s hs)

lemma Carries.weighted (hz : f.Carries Z I) (d) :
    ∃ C, ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      Price d (Z t - Z s - f.spark s t (Z s)) (C * ‖t - s‖ ^ 2) := by
  obtain ⟨C, h⟩ := hz.remainder
  refine ⟨max C (|d| * C), fun s hs t ht hst => ?_⟩
  rw [max_mul_of_nonneg _ _ (sq_nonneg _), mul_assoc]
  simpa only [div_one] using (h s hs t ht hst).reweight zero_lt_one d

lemma spark_price (hf : f.Softly d e I) (hs : s ∈ I) (ht : t ∈ I)
    (hx : Lit X) (hm : Price d X M) :
    Price d (f.spark s t X) (e * M * ‖t - s‖) := by
  rw [mul_right_comm e]
  exact hf.watt_spark hs ht hx hm

/-! ### Prices for one carrier and comparison of two -/

lemma Carries.travel (hz : f.Carries Z (Icc a b)) (hab : a ≤ b)
    (hf : f.Softly d e (Icc a b)) (hb : Price d (Z a) B) :
    ∀ t ∈ Icc a b, Price d (Z t - Z a) (e * ‖b - a‖ * B) := by
  rw [mul_right_comm]
  obtain ⟨C, h⟩ := hz.weighted d
  apply feedback (C := C) hab hf (mul_nonneg hf.nonneg hb.nonneg) hz.toLantern
  intro s hs t ht st M hm
  apply price_via (h s hs t ht st)
  rw [← mul_max_of_nonneg _ _ hf.nonneg]
  exact spark_price hf hs ht (hz.lit hs) (price_via hm hb)

lemma Carries.proceed (hz : f.Carries Z (Icc a b)) (hab : a ≤ b)
    (hf : f.Softly d e (Icc a b)) (hb : Price d (Z a) B) :
    ∀ t ∈ Icc a b, Price d (Z t) B := by
  intro t ht
  have he := hf.gain (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  exact (price_via (hz.travel hab hf hb t ht) hb).mono
    (max_le le_rfl (mul_le_of_le_one_left hb.nonneg he.le))

/-- Freeze initial data, recovering exact quadratic budget. -/
lemma Carries.ticket (hz : f.Carries Z (Icc a b)) (hab : a ≤ b)
    (hf : f.Softly d e (Icc a b)) (hb : Price d (Z a) B) :
    Price d (Z b - Z a - f.spark a b (Z a)) ((e * ‖b - a‖) ^ 2 * B) := by
  have close := hz.travel hab hf hb
  have ha := left_mem_Icc.mpr hab
  have hx := hz.lit ha
  let U t := Z t - sear (f.b t) (f.a t) (Z a)
  have hu : Lantern U (Icc a b) := by
    have : ∃ M, ∀ t ∈ Icc a b, ‖f.a t‖ ≤ M := by
      rw [← uIcc_of_le hab]
      exact NearlyInternalOn.interval_bounded (by rw [uIcc_of_le hab]; exact hf.ni)
    obtain ⟨_, h⟩ := this
    exact hz.toLantern.sub ((Lantern.const hx).sear hf.smoke hf.ni h)
  have inc {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      U t - U s = Z t - Z s - f.spark s t (Z a) := by
    unfold U spark drift covar
    rw [sear_sub_left (hf.smoke.gas ht) (hf.smoke.gas hs) _ _ hx]
    exact sub_sub_sub_comm ..
  rw [← inc ha (right_mem_Icc.mpr hab), sq, mul_assoc, mul_right_comm e]
  obtain ⟨C, h⟩ := hz.weighted d
  refine price_erase (C := C) hf.weight hu (mul_nonneg hf.nonneg (close a ha).nonneg) ?_
    b (right_mem_Icc.mpr hab)
  intro s hs t ht hst
  apply price_via _ (spark_price hf hs ht ((hz.lit hs).sub hx) (close s hs))
  rw [inc hs ht, (hf.torch_spark hs ht).sub (hz.lit hs) hx, sub_sub_sub_cancel_right]
  exact h s hs t ht hst

lemma Near.spark_gap {δ} (hn : f.Near g d δ I)
    (hf : f.Softly d e I) (hg : g.Softly d e' I) (hs : s ∈ I) (ht : t ∈ I)
    (hx : Lit X) (hy : Lit Y) (hm : Price d (X - Y) M) (hb : Price d Y B) :
    Price d (f.spark s t X - g.spark s t Y) (max (δ * B) (e * M) * ‖t - s‖) := by
  rw [← sub_add_sub_cancel _ (f.spark s t Y), ← (hf.torch_spark hs ht).sub hx hy,
    max_mul_of_nonneg _ _ (norm_nonneg _)]
  apply ((spark_price hf hs ht (hx.sub hy) hm).mono (le_max_right ..)).add
  apply Price.mono _ (le_max_left ..)
  unfold spark
  rw [← sear_sub_left (hf.gas hs ht) (hg.gas hs ht) _ _ hy, mul_right_comm]
  exact Watt.sear hf.weight ((hf.gas hs ht).sub (hg.gas hs ht))
    (hn.drift hs ht) (hn.covar hs ht) hy hb

lemma Carries.compare {δ} (hab : a ≤ b) (hf : f.Softly d e (Icc a b))
    (hg : g.Softly d e' (Icc a b)) (hn : f.Near g d δ (Icc a b))
    (hz : f.Carries Z (Icc a b)) (hw : g.Carries W (Icc a b))
    (eq : Z a = W a) (hb : Price d (W a) B) :
    Price d (Z b - W b) (δ * ‖b - a‖ * B) := by
  obtain ⟨C, zc⟩ := hz.weighted d
  obtain ⟨D, wc⟩ := hw.weighted d
  rw [mul_right_comm]
  have ha := mul_nonneg hn.nonneg hb.nonneg
  have z : (Z - W) a = 0 := sub_eq_zero.mpr eq
  change Price _ ((Z - W) b) _
  rw [← sub_zero ((Z - W) b), ← z]
  refine feedback (C := max C D) hab hf ha (hz.toLantern.sub hw.toLantern)
    ?_ b (right_mem_Icc.mpr hab)
  intro s hs t ht hst M hm
  rw [z, sub_zero] at hm
  apply price_via _ (hn.spark_gap hf hg hs ht (hz.lit hs) (hw.lit hs) hm
    (hw.proceed hab hg hb s hs))
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm (Z t), sub_sub_sub_comm (Z t - Z s),
    max_mul_of_nonneg _ _ (sq_nonneg _)]
  exact ((zc s hs t ht hst).mono (le_max_left ..)).sub ((wc s hs t ht hst).mono (le_max_right ..))

lemma Carries.unique (hab : a ≤ b) (hf : f.Softly d e (Icc a b))
    (hz : f.Carries Z (Icc a b)) (hw : f.Carries W (Icc a b)) (eq : Z a = W a) :
    Z b = W b := by
  have hn : f.Near f d 0 (Icc a b) := by
    constructor
    · exact le_rfl
    · intro s _ t _
      rw [sub_self, zero_mul]; exact Price.zero le_rfl
    · intro s _ t _
      rw [sub_self, dm_zero, zero_mul]
  have h := Carries.compare hab hf hf hn hz hw eq ((hw.lit (left_mem_Icc.mpr hab)).best d)
  rw [zero_mul, zero_mul] at h
  have r := right_mem_Icc.mpr hab
  exact sub_eq_zero.mp (h.eq_zero hf.weight ((hz.lit r).sub (hw.lit r)))

/-! ### Dual linearity and wrapup -/

lemma Carries.plus (hz : f.Carries Z I) (hf : f.Softly d e I) (hw : f.Carries W I) :
    f.Carries (Z + W) I where
  toLantern := hz.toLantern.add hw.toLantern
  remainder := by
    obtain ⟨C, zc⟩ := hz.remainder
    obtain ⟨D, wc⟩ := hw.remainder
    refine ⟨max C D, fun s hs t ht hst => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, (hf.torch_spark hs ht).add (hz.lit hs) (hw.lit hs),
      add_sub_add_comm, add_sub_add_comm, max_mul_of_nonneg _ _ (sq_nonneg _)]
    exact ((zc s hs t ht hst).mono (le_max_left ..)).add ((wc s hs t ht hst).mono (le_max_right ..))

lemma Carries.scale (hz : f.Carries Z I) (hf : f.Softly d e I) (c : 𝓡) :
    f.Carries (c • Z) I where
  toLantern := hz.toLantern.smul (NearlyInternalOn.const c) fun _ _ => le_rfl
  remainder := by
    obtain ⟨C, zc⟩ := hz.remainder
    refine ⟨‖c‖ * C, fun s hs t ht hst => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, (hf.torch_spark hs ht).smul (hz.lit hs),
      ← smul_sub, ← smul_sub, mul_assoc]
    exact (zc s hs t ht hst).smul c

lemma Carries.touch (hz : f.Carries Z I) (hf : f.Softly d e I) :
    f.Carries (fun s => flick (Z s)) I where
  toLantern := hz.toLantern.flick
  remainder := by
    obtain ⟨C, zc⟩ := hz.remainder
    refine ⟨C, fun s hs t ht hst => ?_⟩
    rw [(hf.torch_spark hs ht).comm (hz.lit hs), ← flick_sub, ← flick_sub]
    exact ((zc s hs t ht hst).flick zero_le_one).mono (one_mul _).le

namespace Steady

variable (h : f.Steady d e I) (hs : s ∈ I) (ht : t ∈ I)
include h hs ht

lemma on_segment : f.Steady d e (Icc s t) :=
  h.mono (h.interval.out hs ht) ordConnected_Icc

variable (hst : s ≤ t)
include hst

lemma trace (hx : Lit X) :
    ∃ Z, f.Carries Z (Icc s t) ∧ Z s = X ∧ Z t = f.run s t X :=
  let p := h.path_spec hs ht hst hx
  ⟨_, p.1, p.2, rfl⟩

lemma agree {Z} (hz : f.Carries Z (Icc s t)) : f.run s t (Z s) = Z t := by
  obtain ⟨_, hw, he, hb⟩ := h.trace hs ht hst (hz.lit (left_mem_Icc.mpr hst))
  exact hb.symm.trans (Carries.unique hst (h.on_segment hs ht).toSoftly hw hz he)

lemma torch : Torch (f.run s t) where
  lit hx := by
    obtain ⟨_, hz, _, he⟩ := trace h hs ht hst hx
    exact he ▸ hz.lit (right_mem_Icc.mpr hst)
  add hx hy := by
    obtain ⟨_, hz, rfl, hz'⟩ := trace h hs ht hst hx
    obtain ⟨_, hw, rfl, hw'⟩ := trace h hs ht hst hy
    rw [← hz', ← hw']
    exact agree h hs ht hst (hz.plus (h.on_segment hs ht).toSoftly hw)
  smul hx c := by
    obtain ⟨_, hz, rfl, hz'⟩ := trace h hs ht hst hx
    rw [← hz']
    exact agree h hs ht hst (hz.scale (h.on_segment hs ht).toSoftly c)
  comm hx := by
    obtain ⟨_, hz, rfl, hz'⟩ := trace h hs ht hst hx
    rw [← hz']
    exact agree h hs ht hst (hz.touch (h.on_segment hs ht).toSoftly)

lemma watt : Watt d (f.run s t) 1 := by
  intro X B hx hb
  obtain ⟨_, hz, rfl, hz'⟩ := h.trace hs ht hst hx
  rw [one_mul, ← hz']
  exact hz.proceed hst (h.on_segment hs ht).toSoftly hb _ (right_mem_Icc.mpr hst)

lemma close : Watt d (f.run s t - id) (e * ‖t - s‖) := by
  intro X B hx hb
  obtain ⟨_, hz, rfl, hz'⟩ := h.trace hs ht hst hx
  rw [Pi.sub_apply, ← hz']
  exact hz.travel hst (h.on_segment hs ht).toSoftly hb _ (right_mem_Icc.mpr hst)

lemma ticket : Watt d (f.run s t - id - f.spark s t) ((e * ‖t - s‖) ^ 2) := by
  intro X B hx hb
  obtain ⟨_, hz, rfl, hz'⟩ := h.trace hs ht hst hx
  rw [Pi.sub_apply, Pi.sub_apply, ← hz']
  exact hz.ticket hst (h.on_segment hs ht).toSoftly hb

lemma compare (hg : g.Steady d e' (Icc s t)) {δ} (hn : f.Near g d δ (Icc s t)) :
    Watt d (f.run s t - g.run s t) (δ * ‖t - s‖) := by
  intro X B hx hb
  obtain ⟨_, hw, rfl, hw'⟩ := hg.trace (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst hx
  obtain ⟨_, hz, he, hz'⟩ := h.trace hs ht hst hx
  rw [Pi.sub_apply, ← hz', ← hw']
  exact Carries.compare hst (h.on_segment hs ht).toSoftly hg.toSoftly hn hz hw he hb

omit hst

lemma join {u} (hsu : s ≤ u) (hut : u ≤ t)
    {X} (hx : Lit X) :
    f.run u t (f.run s u X) = f.run s t X := by
  have hu := h.interval.out hs ht ⟨hsu, hut⟩
  have hst := hsu.trans hut
  obtain ⟨Z, hz, he⟩ := h.paths _ hs _ ht hst X hx
  rw [← he, h.agree hs hu hsu (hz.mono (Icc_subset_Icc_right hut)),
      h.agree hu ht hut (hz.mono (Icc_subset_Icc_left hsu)), h.agree hs ht hst hz]

end Steady
end Flue

/-!
## Baffled propagator

A uniform finite-depth Picard approximation to the Wick propagator,
using discrete chronological words (Paper IV §CA.2c). We use a sharp
integer grid, with integrated generators on the steps. This will give
both joint near-internality and the entropy argument.
-/

/-! ### Wick sums -/

section
variable [Params] {d B : ℝ}
variable {a b : 𝓡} {f : 𝓡 → Plume}

/-- Single-field sum. -/
def wickSum (a b : 𝓡) (f : 𝓡 → Plume) (u : AsymptoticVector3) := isum a b fun k => f k u

lemma WickFamily.wick_sum (h : WickFamily f (irange a b)) : Wick (wickSum a b f) := by
  obtain ⟨B, hb⟩ := h.bound
  obtain ⟨reg, hd⟩ := (isNIFunctional_isum a b).regOn
    (f := fun u k => f k u) (.of_isOpen isOpen_univ)
    uniqueDiffOn_univ (fun _ hk => (h.wick hk).reg)
    (fun vs => (h.ni_cds vs).comp
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) fun _ hp => ⟨hp.2, hp.1⟩)
  have hn u vs : NearlyInternalOn (fun k => cds univ vs (f k) u) (irange a b) :=
    (h.ni_cds vs).comp (NearlyInternalOn.id.prod (NearlyInternalOn.const u)) fun _ hk => ⟨hk, trivial⟩
  refine ⟨⟨reg, ‖isize a b‖ * B, ?_⟩, fun u hu => ?_, fun u => ?_⟩
  · exact fun u hu => ⟨reg.regAt Filter.univ_mem, fun vs hv =>
      (congrArg norm (hd u hu vs)).le.trans (norm_isum_bound (hn u vs)
        fun k hk => ((h.wick hk).jet_all (hb k hk) u).bound vs hv)⟩
  · exact (isum_congr (fun _ hk => (h.wick hk).out hu)).trans (isum_zero a b)
  let d i k := dirDerivWithin univ (asymptoticUnitVec i) (f k) u i
  have hni i : NearlyInternalOn (d i) (irange a b) := (hn u [_]).apply i
  have e (i : Fin 3) : dirDerivWithin univ (asymptoticUnitVec i)
    (wickSum a b f) u i = isum a b (d i) := by
    exact (congrFun (hd u trivial [asymptoticUnitVec i]) i).trans
      (isum_map (hn u _) (NearlyInternalOn.id.apply i) (fun _ _ => rfl)).symm
  rw [cdiv, Fin.sum_univ_three, e, e, e, ← isum_add (hni _) (hni _),
    ← isum_add ((hni _).add (hni _)) (hni _)]
  refine (isum_congr ?_).trans (isum_zero a b)
  intro k hk
  have hx := (h.wick hk).closed u
  rw [cdiv, Fin.sum_univ_three] at hx
  exact hx

open StepCount

/-- Prefix sum of fields. -/
def scan (Z : 𝓡 → Flame) (j : 𝓡) (u : AsymptoticVector3) := total (fun k => Z k u) j

lemma Lantern.lit_scan {j} {Z : 𝓡 → Flame} (h : Lantern Z (irange 0 (j - 1))) :
    Lit (scan Z j) := by
  have hs u : ChronologicalExpansion.stem (scan Z j) u = isum 0 (j - 1)
    (fun k => ChronologicalExpansion.stem (Z k) u) :=
    (isum_map (h.eval u) NearlyInternalOn.id.fst (fun _ _ => rfl)).symm
  have ht u : ChronologicalExpansion.tip (scan Z j) u = isum 0 (j - 1)
    (fun k => ChronologicalExpansion.tip (Z k) u) :=
    (isum_map (h.eval u) NearlyInternalOn.id.snd (fun _ _ => rfl)).symm
  constructor
  · rw [funext hs]; exact h.stem.wick_sum
  · rw [funext ht]; exact h.tip.wick_sum

omit [Params] in
lemma dm_total_bound (hd : 0 < d) {K : StepCount} {f : 𝓡 → AsymptoticVector3 × AsymptoticVector3}
    (h : NearlyInternalOn f K.idx) (hb : ∀ k ∈ K.idx, dm d (f k) ≤ B) {j} (hj : j ∈ K.times) :
    dm d (total f j) ≤ ‖K.n‖ * B := by
  simp_rw [dm_le_iff hd] at hb ⊢
  have m := h.mono (K.init' hj)
  unfold total
  constructor
  · rw [← isum_map m NearlyInternalOn.id.fst (fun _ _ => rfl)]
    exact K.norm_total h.fst (fun k hk => (hb k hk).1) hj
  · rw [← isum_map m NearlyInternalOn.id.snd (fun _ _ => rfl), mul_div_assoc]
    exact K.norm_total h.snd (fun k hk => (hb k hk).2) hj

lemma Lantern.scan {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {S : Set α}
    {K : StepCount} {Z : α × 𝓡 → Flame} (h : Lantern Z (S ×ˢ K.idx)) :
    Lantern (fun p => scan (fun j => Z (p.1, j)) p.2) (S ×ˢ K.times) := by
  have rows i (hi : i ∈ S) : Lantern (fun j => Z (i, j)) K.idx :=
    h.comp ((NearlyInternalOn.const i).prod NearlyInternalOn.id) fun _ hj => ⟨hi, hj⟩
  obtain ⟨_, hb⟩ := h.bound
  refine ⟨fun p hp => ((rows _ hp.1).mono (K.init' hp.2)).lit_scan,
    ⟨_, fun p hp u hu => dm_total_bound zero_lt_one ((rows _ hp.1).eval u)
      (fun j hj => hb (_, j) ⟨hp.1, hj⟩ u hu) hp.2⟩, ?_⟩
  exact K.ni_total (S := (S ×ˢ K.times) ×ˢ univ) (f := fun q j => Z (q.1.1, j) q.2)
    (h.ni.comp ((NearlyInternalOn.id.fst.fst.fst.prod NearlyInternalOn.id.snd).prod
      NearlyInternalOn.id.fst.snd)
      fun _ hp => ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩)
    NearlyInternalOn.id.fst.snd (fun _ hp => hp.1.2)

end

/-! ### The grid -/

namespace Flue

abbrev Grate := StepCount

namespace Grate

def mesh (K : Grate) := ‖K.n‖⁻¹

def refine (n : ℕ) : Grate :=
  ⟨cceil (cpowN n), cceil_mem _, (cpowN_zero.ge.trans (cpowN_le.mpr (Nat.cast_nonneg _))).trans
    (le_cceil _)⟩

def tick (K : Grate) (s t j : 𝓡) := s + j * ((t - s) * K.n⁻¹)

variable (K : Grate) {s t j : 𝓡}

lemma norm_pos : 0 < ‖K.n‖ := norm_pos_iff.mpr K.pos.ne'

lemma mesh_pos : 0 < K.mesh := inv_pos.mpr K.norm_pos

lemma mesh_cancel : ‖K.n‖ * K.mesh = 1 := mul_inv_cancel₀ K.norm_pos.ne'

open Filter Topology in
lemma tendsto_mesh : Tendsto (fun n => (refine n).mesh) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_mono
    (fun n => (norm_cpowN n).ge.trans (norm_mono (cpowN_pos _).le (le_cceil _)))
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)

lemma mesh_le : K.mesh ≤ 1 := inv_le_one_of_one_le₀ K.cost

lemma start : K.tick s t 0 = s := by simp [tick]

lemma finish : K.tick s t K.n = t := by
  rw [tick, mul_comm K.n, mul_assoc, inv_mul_cancel₀ K.pos.ne', mul_one, add_sub_cancel]

lemma length (h : ‖t - s‖ ≤ 1) : ‖K.tick s t (j + 1) - K.tick s t j‖ ≤ K.mesh := by
  rw [tick, tick, add_one_mul, ← add_assoc, add_sub_cancel_left, norm_mul, norm_inv]
  exact mul_le_of_le_one_left K.mesh_pos.le h

lemma mono (hst : s ≤ t) : Monotone (K.tick s t) :=
  fun _ _ hj => add_le_add le_rfl (mul_le_mul_of_nonneg_right hj
    (mul_nonneg (sub_nonneg.mpr hst) (inv_pos.mpr K.pos).le))

lemma span (hst : s ≤ t) (hj : j ∈ K.times) : K.tick s t j ∈ Icc s t :=
  ⟨K.start.ge.trans (K.mono hst hj.2.1), (K.mono hst hj.2.2).trans K.finish.le⟩

lemma order (hst : s ≤ t) : K.tick s t j ≤ K.tick s t (j + 1) :=
  K.mono hst (le_add_of_nonneg_right zero_le_one)

lemma ni {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {s t j : α → 𝓡} {S}
    (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S) (hj : NearlyInternalOn j S) :
    NearlyInternalOn (fun i => K.tick (s i) (t i) (j i)) S :=
  hs.add (hj.mul ((ht.sub hs).mul (NearlyInternalOn.const _)))

end Grate

/-- Sparks on the grid steps, evaluated at a vector of fields Z.
For the actual iteration we need this only at j in K.idx (the steps). -/
def rack (f : Flue) (K : Grate) (s t : 𝓡) (Z : 𝓡 → Flame) (j : 𝓡) : Flame :=
  f.spark (K.tick s t j) (K.tick s t (j + 1)) (Z j)

/-- Depth n baffled propagation: the sum of chronological words
of lengths 0 through n, acting on X; at j in K.times only use
steps 0 through j-1. -/
def baffle (f : Flue) (K : Grate) (s t : 𝓡) (X : Flame) : ℕ → 𝓡 → Flame
  | 0 => fun _ => X
  | n + 1 => fun j => X + scan (f.rack K s t (f.baffle K s t X n)) j

variable {d e B : ℝ}

/-- Back to unweighted prices. -/
def toll (d : ℝ) := max 1 d⁻¹

omit [Scale] in
lemma norm_toll {E : Type} [NormedAddCommGroup E] {x : E × E} (hd : 0 < d)
    (h : dm d x ≤ B) : ‖x‖ ≤ toll d * B := by
  have hb := (dm_nonneg ..).trans h
  obtain ⟨hl, hr⟩ := (dm_le_iff hd).mp h
  rw [Prod.norm_def, toll, max_mul_of_nonneg _ _ hb, one_mul, ← div_eq_inv_mul]
  exact max_le_max hl hr

variable [Params]

lemma price_toll {X : Flame} (hd : 0 < d) (h : Price d X B) : Price 1 X (toll d * B) :=
  fun u hu => (dm_one _).le.trans (norm_toll hd (h u hu))

/-! ### Baffle preserves lanterns -/

section
variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀]
variable {S : Set α} {f : α → Flue} {I : α → Set 𝓡} {s t : α → 𝓡} {X : α → Flame}

lemma bank_spark (h : Bank f d e I S) (hx : Lantern X S)
    (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S) (hr : ∀ i ∈ S, s i ∈ I i ∧ t i ∈ I i) :
    Lantern (fun i => (f i).spark (s i) (t i) (X i)) S := by
  have b {u} (hu : NearlyInternalOn u S) (hm : ∀ i ∈ S, u i ∈ I i) :
      NearlyInternalOn (fun p => (f p.1).b (u p.1) p.2) (S ×ˢ buffer) :=
    h.ni_b.comp ((NearlyInternalOn.id.fst.prod
      (hu.comp NearlyInternalOn.id.fst fun _ hp => hp.1)).prod NearlyInternalOn.id.snd)
      fun _ hp => ⟨⟨hp.1, hm _ hp.1⟩, hp.2⟩
  have a {u} (hu : NearlyInternalOn u S) (hm : ∀ i ∈ S, u i ∈ I i) :
      NearlyInternalOn (fun i => (f i).a (u i)) S :=
    h.ni_a.comp (NearlyInternalOn.id.prod hu) fun i hi => ⟨hi, hm i hi⟩
  have l i hi := (hr i hi).1
  have r i hi := (hr i hi).2
  have hf i (hi : i ∈ S) := (h.steady hi).toSoftly
  have hg i hi := ((hf i hi).gain (l i hi) (r i hi)).le
  have sm : Smoke (fun i => (f i).drift (s i) (t i)) S :=
    ⟨fun i hi => (hf i hi).gas (l i hi) (r i hi),
      ⟨_, fun i hi => price_toll (hf i hi).weight
        (((hf i hi).drift (l i hi) (r i hi)).mono (hg i hi))⟩,
      (b ht r).sub (b hs l)⟩
  have cov : NearlyInternalOn (fun i => (f i).covar (s i) (t i)) S := (a ht r).sub (a hs l)
  exact hx.sear sm cov fun i hi => norm_toll (hf i hi).weight
    (((hf i hi).covar (l i hi) (r i hi)).trans (hg i hi))

lemma bank_rack (K : Grate) (h : Bank f d e I S)
    (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S)
      (hr : ∀ i ∈ S, s i ∈ I i ∧ t i ∈ I i ∧ s i ≤ t i)
    {j} (hj : NearlyInternalOn j S) (hm : MapsTo j S K.idx)
    {Z : α → 𝓡 → Flame} (hz : Lantern (fun i => Z i (j i)) S) :
    Lantern (fun i => (f i).rack K (s i) (t i) (Z i) (j i)) S := by
  refine bank_spark h hz (K.ni hs ht hj) (K.ni hs ht (hj.add (NearlyInternalOn.const 1))) ?_
  intro i hi
  obtain ⟨l, r, st⟩ := hr i hi
  have sub := (h.steady hi).interval.out l r
  exact ⟨sub (K.span st (K.sub (hm hi))), sub (K.span st (K.succ (hm hi)))⟩

lemma bank_baffle (K : Grate) (n) (h : Bank f d e I S) (hx : Lantern X S)
    (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S)
      (hr : ∀ i ∈ S, s i ∈ I i ∧ t i ∈ I i ∧ s i ≤ t i) :
    Lantern (fun p => (f p.1).baffle K (s p.1) (t p.1) (X p.1) n p.2) (S ×ˢ K.times) := by
  have hx' : Lantern (fun p => X p.1) (S ×ˢ K.times) :=
    hx.comp NearlyInternalOn.id.fst fun _ hp => hp.1
  induction n with
  | zero => simp_rw [baffle]; exact hx'
  | succ n ih =>
    have fst : MapsTo Prod.fst (S ×ˢ K.idx) S := fun _ hp => hp.1
    have sparks := bank_rack K (pull_bank h NearlyInternalOn.id.fst fst)
      (hs.comp NearlyInternalOn.id.fst fst)
        (ht.comp NearlyInternalOn.id.fst fst) (fun _ hp => hr _ hp.1)
      NearlyInternalOn.id.snd (fun _ hp => hp.2)
      (Z := fun p => (f p.1).baffle K (s p.1) (t p.1) (X p.1) n)
      (ih.mono (prod_mono Subset.rfl K.sub))
    simp_rw [baffle]
    exact hx'.add sparks.scan

end

variable {K : Grate} {s t : 𝓡} {Z G : 𝓡 → Flame} {f : Flue} {X : Flame}

lemma baffle_lantern (h : f.Steady d e (Icc s t)) (hst : s ≤ t)
    (hx : Lit X) (K : Grate) (n) :
    Lantern (f.baffle K s t X n) K.times :=
  (bank_baffle K n (Bank.const (S := @univ 𝓡) h) (Lantern.const hx)
    (NearlyInternalOn.const s) (NearlyInternalOn.const t)
    (fun _ _ => ⟨left_mem_Icc.mpr hst, right_mem_Icc.mpr hst, hst⟩)).comp
    ((NearlyInternalOn.const 0).prod NearlyInternalOn.id) (fun _ hj => ⟨trivial, hj⟩)

/-! ### Error

Induction on depth. Charge the one-step error against the spark
of the previous layer. There's the quadratic price of this
*actual* step and the contraction applied to the previous error.
Then sum (costs the norm of the count).
-/

open StepCount in
private lemma telescope (hst : s ≤ t) (hz : Lantern Z (Icc s t)) (hg : Lantern G K.idx)
    (hd : 0 < d)
    (step : ∀ j ∈ K.idx, Price d (Z (K.tick s t (j + 1)) - Z (K.tick s t j) - G j)
      (K.mesh * B)) :
    ∀ i ∈ K.times, Price d (Z (K.tick s t i) - (Z s + scan G i)) B := by
  intro i hi u hu
  let p j := Z (K.tick s t j) u
  let v j := p (j + 1) - p j
  have np : NearlyInternalOn p K.times :=
    (hz.eval u).comp (K.ni (NearlyInternalOn.const s)
      (NearlyInternalOn.const t) NearlyInternalOn.id) (fun _ hj => K.span hst hj)
  have nv : NearlyInternalOn v K.idx :=
    (np.comp (NearlyInternalOn.id.add (NearlyInternalOn.const 1))
      (fun _ hj => K.succ hj)).sub (np.mono K.sub)
  have ng := hg.eval u
  have zero : p 0 = Z s u := by unfold p; rw [K.start]
  change dm d (p i - (Z s u + total (fun j => G j u) i)) ≤ B
  rw [← sub_sub, ← zero, ← K.total_diff (f := v) np (fun _ _ => rfl) hi]
  unfold total
  rw [← isum_sub (nv.mono (K.init' hi)) (ng.mono (K.init' hi))]
  apply (dm_total_bound hd (nv.sub ng) (fun j hj => step j hj u hu) hi).trans
  rw [← mul_assoc, K.mesh_cancel, one_mul]

/-- Relative loss at depth n. -/
def loss (e : ℝ) (K : Grate) (n : ℕ) := max (e ^ n) K.mesh

omit [Params] in
lemma loss_step (he : 0 ≤ e) (he' : e ≤ 1) (K : Grate) (n) :
    e * loss e K n ≤ loss e K (n + 1) := by
  unfold loss
  rw [mul_max_of_nonneg _ _ he, pow_succ']
  exact max_le_max le_rfl (mul_le_of_le_one_left K.mesh_pos.le he')

private lemma pay_step (h : f.Steady d e (Icc s t)) (hz : f.Carries Z (Icc s t))
    (hst : s ≤ t) (hx : Lit X) (hb : Price d (Z s) B) (n)
    (len : ‖t - s‖ ≤ K.mesh) (ha : Price d (Z s - X) (loss e K n * B)) :
    Price d (Z t - Z s - f.spark s t X) (K.mesh * (loss e K (n + 1) * B)) := by
  have hf := h.toSoftly
  have l := left_mem_Icc.mpr hst
  have r := right_mem_Icc.mpr hst
  have gap := hf.watt_spark l r ((hz.lit l).sub hx) ha
  rw [(hf.torch_spark l r).sub (hz.lit l) hx] at gap
  rw [← sub_add_sub_cancel _ (f.spark s t (Z s)), ← mul_assoc]
  apply Price.add
  · apply (hz.ticket hst hf hb).mono
    have bd := mul_le_of_le_one_left (norm_nonneg (t - s)) hf.small.le |>.trans len
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ hb.nonneg
    exact mul_le_mul bd (bd.trans (le_max_right ..))
      (mul_nonneg hf.nonneg (norm_nonneg _)) K.mesh_pos.le
  · apply gap.mono
    rw [mul_comm e, ← mul_assoc, mul_assoc ‖t - s‖ e]
    apply mul_le_mul_of_nonneg_right _ hb.nonneg
    exact mul_le_mul len (loss_step hf.nonneg hf.small.le _ _)
      (mul_nonneg hf.nonneg (K.mesh_pos.le.trans (le_max_right ..))) K.mesh_pos.le

lemma baffle_error (h : f.Steady d e (Icc s t)) (hz : f.Carries Z (Icc s t))
    (hst : s ≤ t) (hb : Price d (Z s) B) (K : Grate) (n) :
    ∀ j ∈ K.times, Price d (Z (K.tick s t j) - f.baffle K s t (Z s) n j) (loss e K n * B) := by
  have hs := left_mem_Icc.mpr hst
  have ht := right_mem_Icc.mpr hst
  have proceed := hz.proceed hst h.toSoftly hb
  induction n with
  | zero =>
    intro j hj
    rw [baffle, loss, pow_zero, max_eq_left K.mesh_le, one_mul]
    exact (proceed _ (K.span hst hj)).sub hb
  | succ n ih =>
    have lamp := baffle_lantern h hst (hz.lit hs) K n
    have rack : Lantern (f.rack K s t (f.baffle K s t (Z s) n)) K.idx :=
      bank_rack K (Bank.const h) (NearlyInternalOn.const s)
        (NearlyInternalOn.const t) (fun _ _ => ⟨hs, ht, hst⟩)
        NearlyInternalOn.id (fun _ hj => hj) (Z := fun _ => f.baffle K s t (Z s) n)
        (lamp.mono K.sub)
    simp only [baffle]
    apply telescope hst hz.toLantern rack h.weight
    intro j hj
    have l := K.span hst (K.sub hj)
    have r := K.span hst (K.succ hj)
    exact pay_step (h.on_segment l r) (hz.mono (h.interval.out l r)) (K.order hst)
      (lamp.lit (K.sub hj)) (proceed _ l) n
      (K.length (h.toSoftly.length_unit hs ht)) (ih _ (K.sub hj))

open Filter Topology

/-- Endpoint approximation at refinement n and depth n. -/
def draft (f : Flue) (s t : 𝓡) (X : Flame) (n : ℕ) :=
  f.baffle (Grate.refine n) s t X n (Grate.refine n).n

lemma lit_draft (h : f.Steady d e (Icc s t)) (hst : s ≤ t)
    (hx : Lit X) (n) : Lit (f.draft s t X n) :=
  (baffle_lantern h hst hx _ n).lit (Grate.refine n).top

lemma accurate (d e B : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {f : Flue} {s t} {X}, f.Steady d e (Icc s t) → s ≤ t →
      Lit X → Price d X B → Price 1 (f.run s t X - f.draft s t X n) ε := by
  by_cases he' : 0 ≤ e ∧ e < 1
  · have lim : Tendsto (fun n => toll d * (loss e (Grate.refine n) n * B)) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one he'.1 he'.2
      simpa only [max_self, loss, zero_mul, mul_zero] using
        ((hp.max Grate.tendsto_mesh).mul_const B).const_mul (toll d)
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn f s t X h st hx hb
    obtain ⟨Z, hz, rfl, eq⟩ := h.trace (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st hx
    have err := baffle_error h hz st hb (Grate.refine n) n _ (Grate.refine n).top
    rw [Grate.finish, eq] at err
    exact (price_toll h.weight err).mono hn.le
  · exact Eventually.of_forall fun _ _ _ _ _ h => (he' ⟨h.nonneg, h.small⟩).elim

/-! ### Joint NI of the actual propagation, by approximation -/

theorem _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Lantern.run
    {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀]
    {S : Set α} {f : α → Flue} {I : α → Set 𝓡} {s t : α → 𝓡} {X : α → Flame}
    (hx : Lantern X S) (h : Bank f d e I S) (hs : NearlyInternalOn s S) (ht : NearlyInternalOn t S)
    (hr : ∀ i ∈ S, s i ∈ I i ∧ t i ∈ I i ∧ s i ≤ t i) :
    Lantern (fun i => (f i).run (s i) (t i) (X i)) S := by
  obtain ⟨B, hb⟩ := hx.price d
  have seg i hi := (h.steady hi).on_segment (hr i hi).1 (hr i hi).2.1
  have le i hi := (hr i hi).2.2
  have torch i hi := (h.steady hi).torch (hr i hi).1 (hr i hi).2.1 (le i hi)
  have watt i hi := (h.steady hi).watt (hr i hi).1 (hr i hi).2.1 (le i hi)
  refine ⟨fun i hi => (torch i hi).lit (hx.lit hi),
    ⟨_, fun i hi => price_toll (seg i hi).weight (watt i hi (hx.lit hi) (hb i hi))⟩, ?_⟩
  have approx (n) : Lantern (fun i => (f i).draft (s i) (t i) (X i) n) S :=
    (bank_baffle (Grate.refine n) n h hx hs ht hr).comp
      (NearlyInternalOn.id.prod (NearlyInternalOn.const _))
      fun _ hi => ⟨hi, (Grate.refine n).top⟩
  apply niOn_of_tendstoUniformlyOn (fun n => (approx n).ni)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [accurate d e B (half_pos he)] with n hn
  rintro ⟨i, u⟩ ⟨hi, -⟩
  rw [dist_eq_norm, ← dm_one]
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact (hn (seg i hi) (le i hi) (hx.lit hi) (hb i hi)).all
    (((torch i hi).lit (hx.lit hi)).sub ((approx n).lit hi)) u

end Flue

end StableCascade.ChronologicalExpansion

end

end OAI.MathematicalPhysics.NavierStokes
