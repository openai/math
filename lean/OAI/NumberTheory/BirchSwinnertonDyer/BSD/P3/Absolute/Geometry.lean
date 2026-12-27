module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Duration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Unfold


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory Filter
open scoped ENNReal

namespace BSD.P3.Absolute.Tile

open P2 Phase WeilGroup
variable {p : Nat.Primes} {W : Coloring}
  (A : Tile p W) {x : TimeAxis}

def factor (p : Nat.Primes) (W : Coloring) : ℝ :=
  period p * volume.real (W.kernel p : Set (WeilGroup p))

lemma factor_pos : 0 < factor p W := by
  apply mul_pos (period_pos _)
  exact ENNReal.toReal_pos
    (W.open_kernel.measure_pos _ ⟨_,(W.kernel p).one_mem⟩).ne'
    W.compact_kernel.measure_lt_top.ne

def pattern : Phase p → ℝ :=
  A.sector.indicator fun q => factor p W / Real.exp (q.timeFrom A.lo)

lemma pattern_of (hx : x ∈ A.body) :
    A.pattern (of p x) = factor p W / x.R := by
  rw [pattern,indicator_of_mem (show of p x ∈ A.sector from ⟨_,hx,rfl⟩),
    A.time_eq (A.body_sub hx)]; rfl

lemma pattern_nonneg (q) : 0 ≤ A.pattern q :=
  indicator_nonneg (fun _ _ => div_nonneg factor_pos.le (Real.exp_pos _).le) _

lemma pattern_out {q} (h : q ∉ A.sector) : A.pattern q = 0 :=
  indicator_of_notMem h _

lemma pattern_mem : MemLp A.pattern ∞ volume := by
  apply MemLp.of_bound (f := A.pattern)
    ((measurable_const.div (measurable_timeFrom _).exp).indicator
      A.measurable_sector).aestronglyMeasurable (factor p W / Real.exp A.lo)
  apply Eventually.of_forall
  intro q
  rw [Real.norm_of_nonneg (A.pattern_nonneg _)]
  by_cases h : q ∈ A.sector
  · rw [pattern,indicator_of_mem h]
    exact div_le_div_of_nonneg_left factor_pos.le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (timeFrom_mem _ _).1)
  · rw [A.pattern_out h]; exact div_nonneg factor_pos.le (Real.exp_pos _).le

/-- Unit-strength duration. -/
def mark : Duration p := A.pattern_mem.toLp _

lemma mark_ae : A.mark =ᵐ[volume] A.pattern := MemLp.coeFn_toLp _

lemma mark_nonneg : 0 ≤ A.mark :=
  Duration.nonneg_iff.mpr (A.mark_ae.mono fun q e => e.symm ▸ A.pattern_nonneg q)

lemma mark_supported : A.mark.Supported A.sector :=
  A.mark_ae.mono fun _ e h => e.trans (A.pattern_out h)

lemma mark_lower : ∃ b > 0, Duration.indicator A.sector b ≤ A.mark := by
  refine ⟨factor p W / Real.exp A.hi, div_pos factor_pos (Real.exp_pos _),
    Duration.le_iff.mpr ?_⟩
  filter_upwards [A.mark_ae, Duration.indicator_ae A.measurable_sector
    (factor p W / Real.exp A.hi)] with q hq e
  rw [hq,e]
  by_cases h : q ∈ A.sector
  · rw [indicator_of_mem h]
    obtain ⟨x,hx,rfl⟩ := h
    rw [A.pattern_of hx]
    exact div_le_div_of_nonneg_left factor_pos.le x.R_pos
      (Real.exp_le_exp.mpr hx.1.2.le)
  · rw [indicator_of_notMem h]; exact A.pattern_nonneg _

lemma shift_pattern (w) (q) : (deck w).R * (A.shift w).pattern q = A.pattern q := by
  by_cases h : q ∈ A.sector
  · obtain ⟨x,hx,rfl⟩ := h
    rw [A.pattern_of hx, ← of_mul_deck x w, (A.shift w).pattern_of (A.shift_body.mpr hx),
      TimeType.mul_R, ← div_div, mul_div_cancel₀ _ (deck w).R_ne_zero]
  · rw [A.pattern_out h, (A.shift w).pattern_out (by simpa),mul_zero]

lemma shift_mark (w) : (deck w).R • (A.shift w).mark = A.mark := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (deck w).R (A.shift w).mark, (A.shift w).mark_ae, A.mark_ae]
    with q e he hk
  rw [e,Pi.smul_apply,he,hk]
  exact A.shift_pattern w q

@[expose] def cost := mass A.mark

lemma sector_pos : 0 < volume.real A.sector :=
  ENNReal.toReal_pos
    ((A.open_vivid.measure_pos _ A.vivid_nonempty).trans_le (measure_mono A.vivid_sub)).ne'
    (measure_ne_top _ _)

lemma cost_pos : 0 < A.cost := by
  obtain ⟨b,hb,h⟩ := A.mark_lower
  refine lt_of_lt_of_le ?_ (map_rel mass h)
  rw [Duration.mass_indicator A.measurable_sector]
  exact mul_pos A.sector_pos hb

lemma shift_cost (w) : (deck w).R * (A.shift w).cost = A.cost := by
  rw [cost,cost,← Duration.mass_smul,A.shift_mark]

lemma ae_vivid : ∀ᵐ q, q ∈ A.hull → q ∈ A.vivid := by
  have h (t : ℝ) : ∀ᵐ q : Phase p, q.time ≠ toIcoMod (period_pos p) 0 t :=
    (measurePreserving_time (p := p)).quasiMeasurePreserving.ae
      (p := (· ≠ toIcoMod (period_pos p) 0 t)) (by simp [ae_iff])
  filter_upwards [h A.lo,h A.hi] with q h₁ h₂
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,⟨⟨hx.1.1.lt_of_ne (fun e => h₁ (by rw [time_of,e])),
    hx.1.2.lt_of_ne (fun e => h₂ (by rw [time_of,e]))⟩,hx.2⟩,rfl⟩

lemma ae_heart : ∀ᵐ x, x ∈ A.slab → x ∈ A.heart := by
  have h (t : ℝ) : ∀ᵐ x : TimeAxis, x.t ≠ t :=
    TimeType.measurePreserving_t.quasiMeasurePreserving.ae
      (p := (· ≠ t)) (by simp [ae_iff])
  filter_upwards [h A.lo,h A.hi] with x h₁ h₂
  exact fun hx => ⟨⟨hx.1.1.lt_of_ne (Ne.symm h₁),hx.1.2.lt_of_ne h₂⟩,hx.2⟩

lemma heart_deck (hx : x ∈ A.heart) (w) :
    x * deck w ∈ A.heart ↔ w ∈ W.kernel p := by
  refine ⟨fun h => (A.mul_slab_iff (A.body_sub (A.heart_sub hx))).mp
    (A.body_sub (A.heart_sub h)), ?_⟩
  intro h
  simpa [A.shift_eq.mpr h] using A.shift_heart (w := w) |>.mpr hx

@[expose] def model (x : TimeAxis) : ℝ :=
  A.heart.indicator (fun x => 1 / x.R) x

lemma measurable_model : Measurable A.model :=
  (measurable_const.div TimeType.measurable_R).indicator A.open_heart.measurableSet

lemma fold_model_of (hx : x ∈ A.heart) :
    fold A.model (of p x) = A.pattern (of p x) := by
  rw [A.pattern_of (A.heart_sub hx),factor,fold_of]
  have he (w : WeilGroup p) :
      A.model (x * deck w) = (W.kernel p : Set (WeilGroup p)).indicator
        (fun _ => 1 / x.R) w := by
    by_cases h : w ∈ (W.kernel p : Set (WeilGroup p))
    · rw [model,indicator_of_mem h,indicator_of_mem ((A.heart_deck hx w).mpr h)]
      simp [TimeType.R, (W.mem_kernel.mp h).1]
    · rw [model,indicator_of_notMem h,indicator_of_notMem (mt (A.heart_deck hx w).mp h)]
  simp_rw [he, integral_indicator_const _ W.open_kernel.measurableSet, smul_eq_mul]
  ring

lemma fold_model_ae : fold A.model =ᵐ[volume] A.mark := by
  refine EventuallyEq.trans ?_ A.mark_ae.symm
  filter_upwards [A.ae_vivid] with q hq
  by_cases h : q ∈ A.hull
  · obtain ⟨x,hx,rfl⟩ := hq h
    exact A.fold_model_of hx
  · rw [A.pattern_out (fun k => h (A.sector_sub k))]
    have he (w : WeilGroup p) : A.model (q.rep * deck w) = 0 :=
      indicator_of_notMem (fun k => h (A.sector_sub ⟨_,A.heart_sub k,by simp⟩)) _
    simp [fold,he]

lemma integrable_slab : IntegrableOn (fun x => 1 / x.R) A.slab :=
  (continuous_const.div TimeType.continuous_R TimeType.R_ne_zero).continuousOn.integrableOn_compact
    A.compact_slab

lemma integrable_model : Integrable A.model :=
  (integrable_indicator_iff A.open_heart.measurableSet).mpr
    (A.integrable_slab.mono_set (A.heart_sub.trans A.body_sub))

lemma cost_eq : A.cost = ∫ x in A.slab, 1 / x.R := by
  rw [cost,Duration.mass_eq,← integral_congr_ae A.fold_model_ae,
    integral_fold p A.integrable_model, ← integral_indicator A.compact_slab.measurableSet]
  apply integral_congr_ae
  filter_upwards [A.ae_heart] with x hx
  by_cases h : x ∈ A.slab
  · rw [model,indicator_of_mem (hx h),indicator_of_mem h]
  · rw [model,indicator_of_notMem h,
      indicator_of_notMem (fun k => h (A.body_sub (A.heart_sub k)))]

end BSD.P3.Absolute.Tile

namespace BSD.P3.Absolute

open P2 Phase WeilGroup

structure EdgeOK (E : Seam) : Prop where
  nn : 0 ≤ E
  compact : E.Compact

variable {p : Nat.Primes} {W V : Coloring}
  {E F : Seam} {r s : ℝ}

lemma EdgeOK.transpose (h : EdgeOK E) : EdgeOK E.transpose :=
  ⟨(Profile.transpose_nonneg E).mpr h.nn,h.compact.transpose⟩

lemma EdgeOK.add (h : EdgeOK E) (k : EdgeOK F) : EdgeOK (E+F) :=
  ⟨add_nonneg h.nn k.nn,h.compact.add k.compact⟩

lemma EdgeOK.smul (h : EdgeOK E) (hr : 0 ≤ r) : EdgeOK (r • E) :=
  ⟨smul_nonneg hr h.nn,h.compact.smul _⟩

lemma thick_cont (E : Seam) :
    Continuous (fun z : TimeAxis × TimeAxis => E.thick z.1 z.2) :=
  (TimeType.continuous_R.comp continuous_fst).mul
    (E.smooth.continuous.comp (continuous_fst.div' continuous_snd))

/-- Misses the given pair of phase regions. -/
@[expose] def Miss (K L : Set (Phase p)) (E : Seam) : Prop :=
  ∀ z ∈ tsupport E, ∀ q ∈ L, z • q ∉ K

variable {K L K' L' : Set (Phase p)}

lemma Miss.restrict (h : Miss K L E) (hk : K' ⊆ K) (hl : L' ⊆ L) : Miss K' L' E :=
  fun _ hz _ hq hx => h _ hz _ (hl hq) (hk hx)

variable (A B : Tile p W)

/-- Part of a closed tile over a set of phases. -/
@[expose] def Tile.patch (K : Set (Phase p)) : Set TimeAxis := A.slab ∩ of p ⁻¹' K

lemma Tile.compact_patch (hk : IsClosed K) : IsCompact (A.patch K) :=
  A.compact_slab.inter_right (hk.preimage continuous_of)

lemma Tile.patch_mono (h : K ⊆ K') : A.patch K ⊆ A.patch K' :=
  fun _ k => ⟨k.1,h k.2⟩

@[simp] lemma Tile.patch_univ : A.patch univ = A.slab := by simp [patch]

@[simp] lemma Tile.shift_patch {w} {x} :
    x * deck w ∈ (A.shift w).patch K ↔ x ∈ A.patch K := by simp [patch]

lemma Tile.kernel_patch {w : WeilGroup p} (hw : w ∈ W.kernel p) {x} (hx : x ∈ A.patch K) :
    x * deck w ∈ A.patch K := by
  simpa [A.shift_eq.mpr hw] using A.shift_patch (w := w) |>.mpr hx

/-- An edge is a radial generator on a given phase pair if its absolute
thickness has the required strict lower bound there. We shall use closed
pairs of phases; `K` is automatically intersected with `A.hull`. -/
@[expose] def Thick (K L : Set (Phase p)) (r : ℝ) (E : Seam) : Prop :=
  ∀ x ∈ A.patch K, ∀ y ∈ B.patch L, r < E.thick x y

/-- On incidences from a given set of sources, only direct labels can see
the edge and have bounded absolute thickness. -/
@[expose] def Thin (L : Set (Phase p)) (r : ℝ) (E : Seam) : Prop :=
  ∀ z ∈ tsupport E, ∀ y ∈ B.patch L, of p (z*y) ∈ A.hull →
    z*y ∈ A.slab ∧ E.thick (z*y) y ≤ r

variable {A B}

lemma Thick.mono (h : Thick A B K L r E) (hs : s ≤ r) : Thick A B K L s E :=
  fun x hx y hy => hs.trans_lt (h x hx y hy)

lemma Thick.restrict (h : Thick A B K L r E) (hk : K' ⊆ K) (hl : L' ⊆ L) :
    Thick A B K' L' r E :=
  fun x hx y hy => h x (A.patch_mono hk hx) y (B.patch_mono hl hy)

lemma Thick.transpose (h : Thick A B K L r E) : Thick B A L K r E.transpose := by
  intro y hy x hx
  simpa using h x hx y hy

lemma Thick.shift (h : Thick A B K L r E) (w : WeilGroup p) :
    Thick (A.shift w) (B.shift w) K L ((deck w).R * r) E := by
  intro x hx y hy
  obtain ⟨x,rfl⟩ := (Equiv.mulRight (deck w)).surjective x
  obtain ⟨y,rfl⟩ := (Equiv.mulRight (deck w)).surjective y
  have k := mul_lt_mul_of_pos_left
    (h x (A.shift_patch.mp hx) y (B.shift_patch.mp hy)) (deck w).R_pos
  simpa [Profile.thick,mul_assoc,mul_left_comm] using k

lemma Thick.pull {f : W.Push V}
    (h : Thick (A.push f) (B.push f) K L r E) :
    Thick A B K L r E :=
  fun x hx y hy => h x ⟨A.push_slab f hx.1,hx.2⟩ y ⟨B.push_slab f hy.1,hy.2⟩

lemma Thin.restrict (h : Thin A B L r E) (hl : L' ⊆ L) : Thin A B L' r E :=
  fun z hz y hy => h z hz y (B.patch_mono hl hy)

lemma Thin.mono (h : Thin A B L r E) (hs : r ≤ s) : Thin A B L s E :=
  fun z hz y hy hx => let ⟨k,l⟩ := h z hz y hy hx; ⟨k,l.trans hs⟩

lemma thin_of_window {d : ℝ} (hd : d + Tile.span p < period p)
    (h : Function.support E ⊆ A.window B d) :
    ∃ r, Thin A B univ r E := by
  obtain ⟨r,hr⟩ := ((A.compact_slab.prod B.compact_slab).image (thick_cont E)).bddAbove
  refine ⟨r,fun z hz y hy hx => ?_⟩
  have k := Tile.window_force (closure_minimal h (A.closed_window B d) hz) hd hy.1 hx
  exact ⟨k,hr ⟨(z*y,y),⟨k,hy.1⟩,rfl⟩⟩

lemma Thin.on_incidence (h : Thin A B L r F) (k : Thick A B K L r E) :
    ∀ z ∈ tsupport F, ∀ q ∈ B.hull ∩ L, z • q ∈ A.hull ∩ K → F z < E z := by
  rintro z hz _ ⟨⟨y,hy,rfl⟩,hq⟩ ⟨hx,hk⟩
  obtain ⟨hu,ht⟩ := h z hz y ⟨hy,hq⟩ hx
  apply (mul_lt_mul_iff_right₀ (z*y).R_pos).mp
  simpa [Profile.thick] using ht.trans_lt (k _ ⟨hu,hk⟩ y ⟨hy,hq⟩)

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
