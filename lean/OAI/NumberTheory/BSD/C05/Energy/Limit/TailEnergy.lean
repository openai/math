module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Area
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Energy tail API
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree

open Filter Topology HeckeWeil.AR

variable {L : Type*} [RankLat L] {D : Degree L}

lemma finite_iff_hasTail : D.Finite ↔ D.HasTail := finite_iff_area

lemma Finite.hasTail (h : D.Finite) : D.HasTail := finite_iff_hasTail.mp h

lemma HasTail.finite (h : D.HasTail) : D.Finite := finite_iff_hasTail.mpr h

/-- Even if nonfinite (both sides defaulting to zero); used to simplify
rewriting, not to draw conclusions about bounds outside finite energy. -/
lemma tailEnergy_zero (D : Degree L) : D.tailEnergy 0 = D.energy := by
  by_cases h : D.Finite
  · exact h.energy_area.symm
  rw [tailEnergy, MeasureTheory.integral_undef (mt finite_iff_hasTail.mpr h)]
  symm
  apply Real.sSup_of_not_bddAbove
  rintro ⟨c,hc⟩
  exact h ⟨c, fun P hP => hc ⟨P, hP, rfl⟩⟩

lemma bound_iff_part {c : ℝ} : D.Bound c ↔ ∀ u, D.tailPart 0 u ≤ c := by
  rw [bound_iff, finite_iff_hasTail, tailPart_bound_iff, tailEnergy_zero]

lemma energy_eq_of_tailDensity {K : Type*} [RankLat K] {E : Degree K}
    (h : D.tailDensity = E.tailDensity) :
    D.energy = E.energy := by
  rw [← D.tailEnergy_zero, ← E.tailEnergy_zero, tailEnergy, tailEnergy, h]

lemma energy_eq_of_call_put {K : Type*} [RankLat K] {E : Degree K}
    (hc : D.call = E.call) (hp : D.put = E.put) :
    D.energy = E.energy :=
  energy_eq_of_tailDensity (funext fun s => by rw [tailDensity, tailDensity, hc, hp])

lemma finite_iff_of_call_put {K : Type*} [RankLat K] {E : Degree K}
    (hc : D.call = E.call) (hp : D.put = E.put) :
    D.Finite ↔ E.Finite :=
  finite_iff_of_call_eq hc hp

section
variable {J : Type*} [Fintype J] (V : J → L) (a : J → ℝ)

lemma finite_fee : (D.fee V a).Finite ↔ D.Finite := by
  rw [finite_iff_hasTail, finite_iff_hasTail, hasTail_fee]

lemma Finite.fee (h : D.Finite) : (D.fee V a).Finite :=
  (finite_fee V a).mpr h

lemma Finite.feeOne (h : D.Finite) (x : L) : (D.feeOne x).Finite := h.fee ..

end

variable {ι : Type*} {K : ι → Type*} [∀ i, RankLat (K i)]
    {l : Filter ι} {d : ∀ i, Degree (K i)}

lemma Finite.safe (h : D.Finite) : Safe l (fun _ => D) :=
  h.hasTail.safe_const

lemma Safe.eventually_finite (h : Safe l d) : ∀ᶠ i in l, (d i).Finite :=
  h.hasTail.mono fun _ k => k.finite

lemma safe_iff_finite_tail : Safe l d ↔
    (∀ᶠ i in l, (d i).Finite) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, (d i).tailEnergy t ≤ ε :=
  ⟨fun h => ⟨h.eventually_finite, h.tail⟩, fun ⟨hf,ht⟩ =>
    Safe.of_tail (hf.mono fun _ k => k.hasTail) ht⟩

namespace TailLimit
variable (h : TailLimit l d D)
include h

lemma of_bound [l.NeBot] {c : ℝ} (hb : ∀ᶠ i in l, (d i).Bound c) : D.Bound c :=
  bound_iff_part.mpr fun u => le_of_tendsto (h.part 0 u)
    (hb.mono fun _ hi => bound_iff_part.mp hi _)

lemma energy_lsc (hf : ∀ᶠ i in l, (d i).Finite) (k : D.Finite)
    {c : ℝ} (hc : c < D.energy) :
    ∀ᶠ i in l, c < (d i).energy := by
  simp only [← tailEnergy_zero] at hc ⊢
  exact h.lsc (hf.mono fun _ hi => hi.hasTail) k.hasTail hc

lemma finite [l.NeBot] (s : Safe l d) : D.Finite := (h.hasTail s).finite

lemma tendsto_energy [l.NeBot] (s : Safe l d) :
    Tendsto (fun i => (d i).energy) l (𝓝 D.energy) := by
  simp only [← tailEnergy_zero]
  exact h.tendsto_tail s 0

lemma energy_le [l.NeBot] {c : ℝ} (hf : ∀ᶠ i in l, (d i).Finite)
    (he : ∀ r, c < r → ∀ᶠ i in l, (d i).energy ≤ r) :
    D.Finite ∧ D.energy ≤ c := by
  have b r (hr : c < r) := h.of_bound ((hf.and (he r hr)).mono fun _ => bound_iff.mpr)
  obtain ⟨r,hr⟩ := exists_gt c
  exact ⟨(b r hr).finite, le_of_forall_gt_imp_ge_of_dense fun _ hr' => (b _ hr').energy_le⟩

lemma energy_le_limit [l.NeBot] {c : ℝ} (hf : ∀ᶠ i in l, (d i).Finite)
    (he : Tendsto (fun i => (d i).energy) l (𝓝 c)) :
    D.Finite ∧ D.energy ≤ c :=
  h.energy_le hf fun _ hr => he.eventually (ge_mem_nhds hr)

lemma safe_of_energy_upper [l.NeBot] (hf : ∀ᶠ i in l, (d i).Finite)
    (he : ∀ r, D.energy < r → ∀ᶠ i in l, (d i).energy ≤ r) :
    Safe l d := by
  apply h.safe_of_upper (t := 0) (hf.mono fun _ hi => hi.hasTail) (h.energy_le hf he).1.hasTail
  simpa only [tailEnergy_zero] using he

lemma safe_of_energy [l.NeBot] (hf : ∀ᶠ i in l, (d i).Finite)
    (he : Tendsto (fun i => (d i).energy) l (𝓝 D.energy)) :
    Safe l d :=
  h.safe_of_energy_upper hf fun _ hr => he.eventually (ge_mem_nhds hr)

lemma tendsto_energy_iff [l.NeBot] (hf : ∀ᶠ i in l, (d i).Finite) :
    Tendsto (fun i => (d i).energy) l (𝓝 D.energy) ↔ Safe l d :=
  ⟨h.safe_of_energy hf, h.tendsto_energy⟩

end TailLimit

/-! ### Comparing beyond a common cutoff -/

open MeasureTheory Set

variable {M : Type*} [RankLat M] {E : Degree M} {t : ℝ}

lemma tailPart_le (hle : ∀ s, t ≤ s → D.tailDensity s ≤ E.tailDensity s) (u : ℝ) :
    D.tailPart t u ≤ E.tailPart t u :=
  setIntegral_mono_on (D.integrable_tailPart ..) (E.integrable_tailPart ..)
    measurableSet_Ioc fun s hs => hle s hs.1.le

lemma Finite.tailEnergy_le (h : E.Finite)
    (hle : ∀ s, t ≤ s → D.tailDensity s ≤ E.tailDensity s) :
    D.Finite ∧ D.tailEnergy t ≤ E.tailEnergy t := by
  rw [finite_iff_hasTail, ← tailPart_bound_iff]
  exact fun u => (tailPart_le hle u).trans (h.hasTail.part_le ..)

lemma Finite.of_tailDominated (h : E.Finite)
    (hle : ∀ s, t ≤ s → D.tailDensity s ≤ E.tailDensity s) :
    D.Finite :=
  (h.tailEnergy_le hle).1

lemma Safe.of_tailDominated {N : ι → Type*} [∀ i, RankLat (N i)] {e : ∀ i, Degree (N i)}
    (h : Safe l e)
    (hle : ∀ᶠ i in l, ∀ s, t ≤ s → (d i).tailDensity s ≤ (e i).tailDensity s) :
    Safe l d := by
  intro ε he
  obtain ⟨s,hs,g⟩ := h ε he
  refine ⟨max t s, hs.trans_le (le_max_right ..), ?_⟩
  filter_upwards [hle,g] with i a b u
  exact (tailPart_le (fun _ hy => a _ ((le_max_left ..).trans hy)) u).trans
    (((e i).tailPart_anti (le_max_right ..) u).trans (b u))

/-! ### Elementary area bounds -/

variable (D)

lemma lipschitzWith_tailDensity :
    LipschitzWith ⟨2 * total L, mul_nonneg (by norm_num) (total_nonneg _)⟩ D.tailDensity := by
  have hp : LipschitzWith ⟨total L, total_nonneg _⟩ (fun s => D.put (-s)) :=
    LipschitzWith.of_dist_le_mul fun s t => by simpa using D.lipschitzWith_put.dist_le_mul (-s) (-t)
  simp only [two_mul]
  exact D.lipschitzWith_call.add hp

lemma tailDensity_sub_le {s : ℝ} (hst : s ≤ t) :
    D.tailDensity s - D.tailDensity t ≤ 2 * total L * (t - s) := by
  have k := D.lipschitzWith_tailDensity.dist_le_mul t s
  rw [dist_comm, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at k
  exact (le_abs_self _).trans k

lemma tailPart_upper {s : ℝ} (hst : s ≤ t) :
    D.tailPart s t ≤ (t - s) * D.tailDensity s := by
  calc
    _ ≤ ∫ _ in Ioc s t, D.tailDensity s :=
      setIntegral_mono_on (D.integrable_tailPart ..) (integrableOn_const measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun _ hx => D.antitone_tailDensity hx.1.le
    _ = _ := by simp [hst]

lemma tailPart_lower {s : ℝ} (hst : s ≤ t) :
    (t - s) * D.tailDensity t ≤ D.tailPart s t := by
  calc
    _ = ∫ _ in Ioc s t, D.tailDensity t := by simp [hst]
    _ ≤ _ :=
      setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (D.integrable_tailPart ..)
        measurableSet_Ioc fun _ hx => D.antitone_tailDensity hx.2

variable {D}

lemma Finite.tailEnergy_le_energy (h : D.Finite) (ht : 0 ≤ t) :
    D.tailEnergy t ≤ D.energy :=
  (h.hasTail.antitone ht).trans_eq D.tailEnergy_zero

lemma Finite.tailDensity_le (h : D.Finite) (ht : 0 ≤ t) :
    t * D.tailDensity t ≤ D.energy := by
  simpa only [sub_zero, tailEnergy_zero] using
    (D.tailPart_lower ht).trans (h.hasTail.part_le ..)

lemma Finite.energy_le_tailEnergy (h : D.Finite) (ht : 0 ≤ t) :
    D.energy ≤ 2 * D.tailEnergy t + 4 * t^2 * total L := by
  rw [← D.tailEnergy_zero, h.hasTail.split ht]
  have k : t ≤ 2*t := by rw [two_mul]; exact le_add_of_nonneg_right ht
  have a := (D.tailPart_lower k).trans (h.hasTail.part_le ..)
  have b := mul_le_mul_of_nonneg_left (D.tailDensity_sub_le (ht.trans k)) ht
  linarith only [a, b, D.tailPart_upper ht]

lemma Finite.energy_bound_of_tailDominated (h : E.Finite) (ht : 0 ≤ t)
    (hle : ∀ s, t ≤ s → D.tailDensity s ≤ E.tailDensity s) :
    D.Bound (2 * E.energy + 4 * t^2 * total L) := by
  obtain ⟨g,r⟩ := h.tailEnergy_le hle
  refine bound_iff.mpr ⟨g, (g.energy_le_tailEnergy ht).trans ?_⟩
  gcongr
  exact r.trans (h.tailEnergy_le_energy ht)

lemma Finite.energy_fee_le (h : D.Finite) {J : Type*} [Fintype J] (V : J → L) (a : J → ℝ) :
    (D.fee V a).energy ≤ 2 * D.energy + 4 * (volumeFee a)^2 * total L := by
  apply ((h.fee V a).energy_le_tailEnergy (volumeFee_nonneg a)).trans
  gcongr
  simpa only [zero_add, tailEnergy_zero] using
    (h.hasTail.le_translate (D.tailDensity_fee_le V a) 0).2

lemma Safe.exists_bound (h : Safe l d)
    {m : ℝ} (hm : ∀ᶠ i in l, total (K i) ≤ m) :
    ∃ C, ∀ᶠ i in l, (d i).Bound C := by
  obtain ⟨t, ht, g⟩ := h.tail 1 zero_lt_one
  refine ⟨2 * 1 + 4 * t^2 * m, ?_⟩
  filter_upwards [h.eventually_finite, g, hm] with i hf gi mi
  refine bound_iff.mpr ⟨hf, (hf.energy_le_tailEnergy ht.le).trans ?_⟩
  gcongr

lemma Safe.of_energy_zero (hf : ∀ᶠ i in l, (d i).Finite)
    (he : Tendsto (fun i => (d i).energy) l (𝓝 0)) : Safe l d :=
  safe_iff_finite_tail.mpr ⟨hf, fun _ hε => ⟨1, zero_lt_one,
    (hf.and (he.eventually (ge_mem_nhds hε))).mono fun _ k =>
      (k.1.tailEnergy_le_energy zero_le_one).trans k.2⟩⟩

/-! ### Comparing to a sum -/

lemma tailPart_le_scale {r a : ℝ} (hr : 0 < r) (b : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b))
    (h : ∀ s ∈ Ioc a b, D.tailDensity (r*s) ≤ g s) :
    D.tailPart (r*a) (r*b) ≤ r * ∫ s in Ioc a b, g s := by
  rcases le_total b a with hba|hab
  · simp only [tailPart, Ioc_eq_empty_of_le hba,
      Ioc_eq_empty_of_le (mul_le_mul_of_nonneg_left hba hr.le),
      setIntegral_empty, mul_zero, le_refl]
  rw [← inv_mul_le_iff₀ hr]
  have t := intervalIntegral.integral_comp_mul_left (a := a) (b := b) D.tailDensity hr.ne'
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hr.le), smul_eq_mul] at t
  unfold tailPart
  rw [← t]
  have hc : Continuous (fun s => D.tailDensity (r*s)) :=
    D.continuous_tailDensity.comp (continuous_const.mul continuous_id')
  exact setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hg measurableSet_Ioc h

lemma tailPart_le_sum_scale {N : Type*} [RankLat N] {F : Degree N}
    {r C : ℝ} (hr : 0 < r)
    (h : ∀ s, 0 ≤ s → D.tailDensity (r*s) ≤ C * (E.tailDensity s + F.tailDensity s))
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    D.tailPart (r*a) (r*b) ≤ (r*C) * (E.tailPart a b + F.tailPart a b) := by
  unfold tailPart
  rw [mul_assoc,
    ← integral_add (E.integrable_tailPart ..) (F.integrable_tailPart ..),
    ← integral_const_mul]
  exact tailPart_le_scale hr _
    (((E.integrable_tailPart ..).add (F.integrable_tailPart ..)).const_mul C)
    (fun s hs => h s (ha.trans hs.1.le))

namespace Safe

variable {N₁ N₂ : ι → Type*} [∀ i, RankLat (N₁ i)] [∀ i, RankLat (N₂ i)]
    {e : ∀ i, Degree (N₁ i)} {f : ∀ i, Degree (N₂ i)}

lemma of_le_sum_scale (he : Safe l e) (hf : Safe l f) {r C : ℝ} (hr : 0 < r)
    (h : ∀ᶠ i in l, ∀ s, 0 ≤ s →
      (d i).tailDensity (r*s) ≤ C * ((e i).tailDensity s + (f i).tailDensity s)) :
    Safe l d := by
  intro ε hε
  let B := max (r * C) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  have pos := div_pos (half_pos hε) hB
  obtain ⟨a,ha,g⟩ := he _ pos
  obtain ⟨b,_,k⟩ := hf _ pos
  have ht := ha.trans_le (le_max_left a b)
  refine ⟨r * max a b, mul_pos hr ht, ?_⟩
  filter_upwards [g,k,h] with i gi ki hi u
  obtain ⟨v,rfl⟩ : ∃ v, u = r * v := ⟨u/r, by rw [mul_div_cancel₀ _ hr.ne']⟩
  apply (tailPart_le_sum_scale hr hi ht.le _).trans
  apply (mul_le_mul_of_nonneg_right (le_max_left (r*C) 1)
    (add_nonneg (tailPart_nonneg ..) (tailPart_nonneg ..))).trans
  rw [mul_comm, ← le_div_iff₀ hB]
  exact (add_le_add
    (((e i).tailPart_anti (le_max_left ..) v).trans (gi v))
    (((f i).tailPart_anti (le_max_right ..) v).trans (ki v))).trans_eq (by rw [← add_div, add_halves])

lemma of_le_add (he : Safe l e) (hf : Safe l f) {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ i in l, ∀ s, 0 ≤ s →
      (d i).tailDensity (r*s) ≤ (e i).tailDensity s + (f i).tailDensity s) :
    Safe l d :=
  he.of_le_sum_scale hf (C := 1) hr (by simpa only [one_mul])

lemma of_le_scale (he : Safe l e) {r C : ℝ} (hr : 0 < r)
    (h : ∀ᶠ i in l, ∀ s, 0 ≤ s → (d i).tailDensity (r*s) ≤ C * (e i).tailDensity s) :
    Safe l d :=
  he.of_le_sum_scale he (C := C/2) hr (h.mono fun _ hi s hs => (hi s hs).trans_eq (by ring))

lemma of_le_const_mul (he : Safe l e) {C : ℝ}
    (h : ∀ᶠ i in l, ∀ s, 0 ≤ s → (d i).tailDensity s ≤ C * (e i).tailDensity s) :
    Safe l d :=
  he.of_le_scale (C := C) zero_lt_one (by simpa only [one_mul])

lemma of_add_integrable (he : Safe l e) {r T : ℝ} (hr : 0 < r)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi T)) (hg₀ : ∀ s, T < s → 0 ≤ g s)
    (h : ∀ᶠ i in l, ∀ s, T < s → (d i).tailDensity (r * s) ≤ (e i).tailDensity s + g s) :
    Safe l d := by
  intro ε hε
  have ht : Tendsto (fun a => ∫ s in Ioi a, g s) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have pos := half_pos (div_pos hε hr)
  obtain ⟨a,ha,ea⟩ := he _ pos
  obtain ⟨b,hb,hT,gb⟩ := ((eventually_ge_atTop a).and ((eventually_ge_atTop T).and
    (ht.eventually (ge_mem_nhds pos)))).exists
  have ig := hg.mono_set (Ioi_subset_Ioi hT)
  refine ⟨r*b, mul_pos hr (ha.trans_le hb), ?_⟩
  filter_upwards [h,ea] with i hi ei u
  obtain ⟨v,rfl⟩ : ∃ v, u = r * v := ⟨u/r, by rw [mul_div_cancel₀ _ hr.ne']⟩
  have gi := ig.mono_set (show Ioc b v ⊆ Ioi b from fun _ => And.left)
  have eg : IntegrableOn (fun s => (e i).tailDensity s + g s) (Ioc b v) :=
    ((e i).integrable_tailPart ..).add gi
  apply (tailPart_le_scale hr v eg (fun s hs => hi s (hT.trans_lt hs.1))).trans
  rw [integral_add ((e i).integrable_tailPart ..) gi, mul_comm, ← le_div_iff₀ hr]
  have gl : (∫ s in Ioc b v, g s) ≤ ∫ s in Ioi b, g s :=
    setIntegral_mono_set ig ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
      hg₀ _ (hT.trans_lt hs)) (.of_forall fun _ => And.left)
  exact (add_le_add (((e i).tailPart_anti hb v).trans (ei v)) (gl.trans gb)).trans_eq
    (add_halves _)

lemma of_fourth (he : Safe l e) {J : ι → Type*} [∀ i, Fintype (J i)]
    (p y : ∀ i, J i → ℝ) {C : ℝ}
    (hp : ∀ᶠ i in l, ∀ j, 0 ≤ p i j)
    (hb : ∀ᶠ i in l, ∑ j, p i j * y i j ^ 4 ≤ C)
    (h : ∀ᶠ i in l, ∀ s, 0 < s →
      (d i).tailDensity (2*s) ≤ (e i).tailDensity s + ∑ j, p i j * max (|y i j|-s) 0) :
    Safe l d := by
  apply he.of_add_integrable (T := 1) zero_lt_two (fun s => max C 0 * s ^ (-3 : ℝ))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _)
    (fun s hs => mul_nonneg (le_max_right ..) (Real.rpow_nonneg (by linarith only [hs]) _))
  filter_upwards [hp,hb,h] with i pi bi hi s hs
  have sp : 0 < s := zero_lt_one.trans hs
  refine (hi s sp).trans (add_le_add le_rfl ?_)
  rw [Real.rpow_neg sp.le, Real.rpow_ofNat, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos sp 3), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (bi.trans (le_max_left ..))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pi j)
  rw [← (show Even 4 from ⟨2,rfl⟩).pow_abs]
  rcases le_total |y i j| s with hy|hy
  · rw [max_eq_right (sub_nonpos.mpr hy), zero_mul]; positivity
  · exact (mul_le_mul (max_le (sub_le_self _ sp.le) (abs_nonneg _))
      (pow_le_pow_left₀ sp.le hy 3) (pow_nonneg sp.le _) (abs_nonneg _)).trans_eq (pow_succ' _ 3).symm

end Safe

end OAI.NumberTheory.BSD.Degree
