module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Patches
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Kernel

/-!
# Slicing and the one-edge formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll

open P2 Absolute SharedCat Set Filter MeasureTheory
open Nat (Primes)
open scoped Cut ENNReal

variable {I : Type} {p : Primes}

variable {g : Schedule I p} {E Q : Cut Seam} {F : Level} {U V : Set (Phase p)} {a b : Stop p}

/-! ## Slicing an edge for a linear budget -/

section

open scoped Topology

lemma smaller {E E' : Cut Seam} (le : E' ≤ E) (ck : E.val.Compact) : E'.val.Compact :=
  ck.mono fun z hz => le_antisymm ((le z).trans_eq hz) (E'.property z)

lemma Dyad.smaller (h : Dyad F E Q) {E' : Cut Seam} (lvl : E'.val.AtLevel F) (le : E' ≤ E) :
    Dyad F E' Q where
  ck := Toll.smaller le h.ck
  ck' := h.ck'
  lvl := lvl
  lvl' := h.lvl'
  diff x y hx := h.diff x y (hx.trans_le (le _))

lemma Dyad.closed (h : Dyad F E Q) {x y : F.Time}
    (hx : x ∈ tsupport (E.val.down F)) (hy : y ∈ tsupport (Q.val.down F)) : x.g ≠ y.g := by
  have aux (r : Cut Seam) (z : F.Time) (hz : z ∈ tsupport (r.val.down F)) :
      ∃ w : F.Time, w.g = z.g ∧ 0 < r.val.down F w := by
    obtain ⟨w,e,hw⟩ := mem_closure_iff.mp hz _
      (isOpen_discrete {z.g} |>.preimage TimeType.continuous_g) rfl
    exact ⟨w, e, lt_of_le_of_ne (r.property _) (Ne.symm hw)⟩
  obtain ⟨x',ex,hx'⟩ := aux E x hx
  obtain ⟨y',ey,hy'⟩ := aux Q y hy
  rw [← ex, ← ey]
  exact h.diff x' y' hx' hy'

def Limit (g : Schedule I p) (L : List (Job I p)) (K : Cut Seam → ℝ≥0∞)
    (E : Cut Seam) : Prop :=
  ∀ D, g.fee D (g.bar E :: L) ≤ g.c * K E

def LinearBudget (K : Cut Seam → ℝ≥0∞) : Prop := ∀ a b, K (a+b) = K a + K b

namespace Valid
variable (v : Valid g)

private def hull (v : Valid g) (L : List (Job I p)) {K} (k : LinearBudget K) :
    AddSubmonoid Seam where
  carrier := {r | ∃ h, Limit g L K ⟨r,h⟩}
  zero_mem' := by
    refine ⟨le_rfl, fun D => ?_⟩
    change g.fee D (g.bar 0 :: L) ≤ _
    rw [map_zero,v.zero]
    exact zero_le
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    refine ⟨add_nonneg ha hb, fun D => ?_⟩
    change g.fee D (g.bar (⟨a,ha⟩+⟨b,hb⟩) :: L) ≤ g.c * K (⟨a,ha⟩+⟨b,hb⟩)
    rw [map_add,k,mul_add]
    exact (v.split ..).trans (add_le_add (h _) (h' _))

include v

lemma cover (ck : E.val.Compact) (L : List (Job I p)) {K} (k : LinearBudget K)
    (h : ∀ x : TimeAxis, ∃ U ∈ 𝓝 x, ∀ R : Cut Seam, R.val.Compact →
      tsupport (fun z => R.val z) ⊆ U → Limit g L K R) :
    Limit g L K E := by
  suffices E.val ∈ v.hull L k from this.choose_spec
  choose U hU final using h
  obtain ⟨F,δ,hδ,t⟩ := CloseTime.compact_witness ck.hasCompactSupport
    (P := fun x y => y ∈ U x) (fun x _ => ⟨x,hU x⟩)
  obtain ⟨G,gE,-⟩ := E.val.common_level E.val
  obtain ⟨H,fh,gh⟩ := exists_ge_ge F G
  refine Seam.Shard.localize (gE.mono gh) E.property ck _ (fun x hx => ?_)
  have hx' : H.liftTime x ∈ tsupport (fun z => E.val z) := by
    refine (closure_minimal ?_ ((isClosed_tsupport _).preimage H.continuous_liftTime)) hx
    exact fun y hy => subset_tsupport _ hy

  obtain ⟨x₀,hsub⟩ := t _ hx'
  let W := {y : H.Time | |x.t - y.t| ≤ δ ∧ x.g = y.g}
  have ct : Continuous (fun y : H.Time => |x.t - y.t|) := by fun_prop
  have closed : IsClosed W := (isClosed_le ct continuous_const).inter
      (isClosed_eq continuous_const TimeType.continuous_g)
  have nh : W ∈ 𝓝 x := by
    filter_upwards [
      ct.continuousAt
        (ge_mem_nhds (show |x.t - x.t| < δ by simpa)),
      TimeType.continuous_g.continuousAt ((isOpen_discrete {x.g}).mem_nhds rfl)]
      with y hy (e : y.g = x.g)
    exact ⟨hy,e.symm⟩
  refine ⟨W,nh,fun r lvl nn le loc => ⟨nn,final x₀ _ (smaller le ck) ?_⟩⟩
  have sub : tsupport (fun z => r z) ⊆ H.resTime ⁻¹' W := by
    refine closure_minimal ?_ (closed.preimage H.continuous_resTime)
    rintro z (hz : r z ≠ 0)
    apply loc
    rwa [Function.mem_support, lvl.down_resTime]
  rintro z hz
  obtain ⟨time,col⟩ := sub hz
  rw [← H.resTime_liftTime x] at col
  exact hsub z ((CloseTime.mk time col).mono fh le_rfl)

end Valid

lemma em_add {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    [Mass P ℝ] (a b : Cut P) :
    em (a+b) = em a + em b := by
  change ENNReal.ofReal (mass (a.val + b.val)) = _
  rw [map_add, ENNReal.ofReal_add (map_nonneg _ a.property) (map_nonneg _ b.property)]
  rfl

open Rx

def Tight (E Q : Cut Seam) {F : Level} (A : Finset (Place F)) (η : ℝ) : Prop :=
  ∀ w ∈ A, ∀ y, E.val.down F y ≠ 0 →
    cost F w (ofSeam E.val) (ofSeam Q.val) ≤ ENNReal.ofReal (potential F w Q.val y + η)

theorem Valid.slice (v : Valid g) (h : Dyad F E Q) (L : List (Job I p)) {K}
    (k : LinearBudget K)
    (A : Finset (Place F)) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (pay : ∀ η : ℝ, 0 < η → ∀ R, Dyad F R Q → R ≤ E → Tight R Q A η →
      Limit g L (fun r => K r + em r * (ENNReal.ofReal η * b)) R) :
    Limit g L K E := by
  have lim : Tendsto (fun η => g.c * (K E + em E * (ENNReal.ofReal η * b))) (𝓝[>] 0)
      (𝓝 (g.c * (K E + em E * (ENNReal.ofReal 0 * b)))) := by
    apply ENNReal.Tendsto.const_mul _ (.inr v.finite)
    apply tendsto_const_nhds.add
    apply ENNReal.Tendsto.const_mul _ (.inr ENNReal.ofReal_ne_top)
    exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (.inr hb)
  rw [ENNReal.ofReal_zero, zero_mul, mul_zero, add_zero] at lim
  intro D
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have km : LinearBudget (fun r => K r + em r * (ENNReal.ofReal η * b)) := by
    intro a b
    dsimp only
    rw [k,em_add,add_mul,add_add_add_comm]
  suffices E.val ∈ v.hull L km from this.choose_spec D
  refine Seam.Shard.reduce ⟨E.property,h.ck,h.lvl,E.val.bv⟩
    ⟨Q.property,h.ck',h.lvl',Q.val.bv⟩ ?_ A hη _ (fun q hq le tight => ?_)
  · exact disjoint_left.mpr (fun _ hx hy => h.closed hx hy rfl)
  exact ⟨hq.nonneg, pay η hη _ (h.smaller hq.level le) le tight⟩

end

/-! ## Budgets on phase sectors -/

section

def depth (E : Cut Seam) (z : TimeAxis) : ℝ≥0∞ := ENNReal.ofReal (E.val z)

@[fun_prop] lemma measurable_depth (E : Cut Seam) : Measurable (depth E) :=
  E.val.continuous.measurable.ennreal_ofReal

lemma depth_add (E Q : Cut Seam) (z : TimeAxis) : depth (E+Q) z = depth E z + depth Q z :=
  ENNReal.ofReal_add (E.property z) (Q.property z)

lemma depth_mu (E : Cut Seam) : ∫⁻ z, depth E z = em E :=
  (ofReal_integral_eq_lintegral_ofReal E.val.integrable (.of_forall E.property)).symm

def income (H : Phase p × TimeAxis → ℝ≥0∞) (V : Set (Phase p)) (E : Cut Seam) :
    Measure (Phase p) :=
  (((volume.restrict V).prod volume).withDensity (fun t => depth E t.2 * H t)).map
    (fun t => t.2 • t.1)

variable {H : Phase p × TimeAxis → ℝ≥0∞}

lemma measurable_translate : Measurable (fun t : Phase p × TimeAxis => t.2 • t.1) :=
  (continuous_snd.smul continuous_fst).measurable

private lemma by_region (mU : MeasurableSet U) :
    income H V E U = ∫⁻ t in {t : Phase p × TimeAxis | t.2 • t.1 ∈ U},
      depth E t.2 * H t ∂((volume.restrict V).prod volume) := by
  rw [income, Measure.map_apply measurable_translate mU,
    withDensity_apply _ (mU.preimage measurable_translate)]
  rfl

lemma income_eq (mU : MeasurableSet U) (hH : Measurable H) :
    income H V E U = ∫⁻ ψ in V, ∫⁻ z in {z : TimeAxis | z • ψ ∈ U}, depth E z * H (ψ,z) := by
  rw [by_region mU, ← lintegral_indicator, lintegral_prod]
  · refine lintegral_congr fun ψ => ?_
    rw [← lintegral_indicator]
    · rfl
    · exact mU.preimage (continuous_id.smul continuous_const).measurable
  · exact ((show Measurable _ by fun_prop).indicator (mU.preimage measurable_translate)).aemeasurable
  · exact mU.preimage measurable_translate

lemma linear_income (mU : MeasurableSet U) (hH : Measurable H) (V : Set (Phase p)) :
    LinearBudget (fun E => income H V E U) := by
  intro E Q
  simp only [by_region mU, depth_add, add_mul]
  exact lintegral_add_left (by fun_prop) _

lemma income_univ (hH : Measurable H) :
    income H V E univ = ∫⁻ ψ in V, ∫⁻ z, depth E z * H (ψ,z) := by
  simp [income_eq .univ hH]

lemma income_add_error (mU : MeasurableSet U) (r : ℝ≥0∞) :
    income (fun t => H t + r) V E U ≤ income H V E U + em E * r := by
  have const : income (fun _ => r) V E U ≤ em E * r := by
    refine (measure_mono (subset_univ _)).trans ?_
    rw [income_univ measurable_const]
    simp only [lintegral_mul_const r (measurable_depth _),depth_mu,lintegral_const,
      Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' (prob_le_one)
  refine le_trans ?_ (add_le_add le_rfl const)
  simp only [by_region mU, mul_add]
  exact (lintegral_add_right _ (by fun_prop)).le

def band (a : Stop p) (ψ : Phase p) : ℝ≥0∞ := ENNReal.ofReal (a.val ψ)

@[fun_prop] lemma measurable_band (a : Stop p) : Measurable (band a) := by unfold band; fun_prop

lemma band_integral (a : Stop p) : ∫⁻ ψ, band a ψ = em a :=
  (ofReal_integral_eq_lintegral_ofReal a.val.integrable (Duration.nonneg_iff.mp a.property)).symm

def tax (a : Stop p) : Measure (Phase p) := volume.withDensity (band a)

lemma tax_univ (a : Stop p) : tax a univ = em a := by
  rw [tax,withDensity_apply _ .univ,Measure.restrict_univ,band_integral]

instance (a : Stop p) : IsFiniteMeasure (tax a) :=
  ⟨by rw [tax_univ]; exact ENNReal.ofReal_lt_top⟩

lemma tax_portion (a : Stop p) (mU : MeasurableSet U) :
    tax a U = em (portion a U) := by
  rw [tax,withDensity_apply _ mU, ← lintegral_indicator mU, ← band_integral]
  refine lintegral_congr_ae ?_
  filter_upwards [Duration.cut_ae mU a.val] with ψ h
  change U.indicator (band a) ψ = ENNReal.ofReal (Duration.cut U a.val ψ)
  rw [h]
  by_cases e : ψ ∈ U
  · rw [indicator_of_mem e,indicator_of_mem e]; rfl
  · simp [e]

def source (E : Cut Seam) (b : Stop p) : Measure (Phase p) :=
  income (fun t => band b t.1) univ E

lemma linear_source (b : Stop p) (mU : MeasurableSet U) : LinearBudget (fun E => source E b U) :=
  linear_income mU (by fun_prop) _

lemma source_univ (E : Cut Seam) (b : Stop p) : source E b univ = em E * em b := by
  rw [source,income_univ (by fun_prop),Measure.restrict_univ]
  simp only [lintegral_mul_const _ (measurable_depth _), depth_mu,
    lintegral_const_mul _ (measurable_band _), band_integral]

instance (E : Cut Seam) (b : Stop p) : IsFiniteMeasure (source E b) :=
  ⟨by
    rw [source_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

lemma source_inside (mU : MeasurableSet U) (mV : MeasurableSet V) (onV : On b V) :
    source E b U = income (fun t => band b t.1) V E U := by
  rw [source,income_eq mU (by fun_prop), income_eq mU (by fun_prop),
    Measure.restrict_univ, ← lintegral_indicator mV]
  refine lintegral_congr_ae ?_
  filter_upwards [onV] with ψ h
  by_cases e : ψ ∈ V
  · rw [indicator_of_mem e]
  · simp [e,band,h e]

lemma source_eq (mU : MeasurableSet U) (mV : MeasurableSet V) (onV : On b V) :
    source E b U = one U V E b :=
  (source_inside mU mV onV).trans (income_eq mU (by fun_prop))

/-- Directed difference budget on two sectors (positive part via ofReal). -/
def excess (U V : Set (Phase p)) (b : Stop p) (E Q : Cut Seam) :=
  ∫⁻ ψ in V, ∫⁻ z in {z : TimeAxis | z • ψ ∈ U},
    ENNReal.ofReal (Q.val z - E.val z) * band b ψ

lemma excess_zero (mU : MeasurableSet U) (mV : MeasurableSet V)
    (le : ∀ ψ ∈ V, ∀ z : TimeAxis, z • ψ ∈ U → Q.val z ≤ E.val z) :
    excess U V b E Q = 0 := by
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem mV] with ψ hψ
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have m : MeasurableSet {z : TimeAxis | z • ψ ∈ U} :=
    mU.preimage (continuous_id.smul continuous_const).measurable
  filter_upwards [ae_restrict_mem m] with z hz
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le ψ hψ z hz)), zero_mul]

lemma one_bound {A B : Cut Seam} (mU : MeasurableSet U) (mV : MeasurableSet V) (onV : On b V)
    (le : ∀ z, A.val z ≤ max (Q.val z - E.val z) 0) :
    one U V (A+B) b ≤ excess U V b E Q + em B * em b := by
  rw [← source_eq mU mV onV, show source (A+B) b U = _ from linear_source b mU A B, ← source_univ]
  refine add_le_add ?_ (measure_mono (subset_univ _))
  dsimp only
  rw [source_eq mU mV onV]
  refine lintegral_mono fun ψ => lintegral_mono fun z => mul_le_mul_left ?_ _
  exact (ENNReal.ofReal_le_ofReal (le z)).trans_eq (by simp)

lemma captured (mU : MeasurableSet U) (mV : MeasurableSet V)
    (h : ∀ ψ ∈ V, ∀ z, E.val z ≠ 0 → z • ψ ∈ U) :
    em E * em (portion b V) ≤ source E b U := by
  rw [← tax_portion b mV, tax,withDensity_apply _ mV, ← lintegral_const_mul _ (measurable_band _),
      source,income_eq mU (by fun_prop)]
  refine le_trans ?_ (lintegral_mono_set (subset_univ V))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem mV] with ψ hψ
  have m : MeasurableSet {z : TimeAxis | z • ψ ∈ U} :=
    mU.preimage (continuous_id.smul continuous_const).measurable
  rw [lintegral_mul_const _ (measurable_depth _), ← lintegral_indicator m, ← depth_mu]
  refine mul_le_mul_left (lintegral_mono fun z => ?_) _
  by_cases e : E.val z = 0
  · simp [depth,e]
  · exact le_of_eq (indicator_of_mem (show z ∈ _ from h _ hψ z e) _).symm

lemma source_error (mU : MeasurableSet U) (mV : MeasurableSet V) (onV : On b V)
    (hH : Measurable H) (r : ℝ≥0∞)
    (le : ∀ᵐ ψ, ψ ∈ V → ∀ z, E.val z ≠ 0 → band b ψ ≤ H (ψ,z) + r) :
    source E b U ≤ income H V E U + em E * r := by
  refine le_trans ?_ (income_add_error mU _)
  rw [source_inside mU mV onV,income_eq mU (by fun_prop),income_eq mU (by fun_prop)]
  refine lintegral_mono_ae ((ae_restrict_iff' mV).mpr ?_)
  filter_upwards [le] with ψ h
  intro hψ
  refine lintegral_mono fun z => ?_
  by_cases e : E.val z = 0
  · simp [depth,e]
  · exact mul_le_mul_right (h hψ z e) _

open scoped Topology

lemma by_open {t c : ℝ≥0∞} (fc : c ≠ ⊤) (mU : MeasurableSet U) (onU : On a U)
    (h : ∀ K W : Set (Phase p), IsClosed K → IsOpen W → K ⊆ W →
      t ≤ c * (source E b W + em (portion a Kᶜ) * em b)) :
    t ≤ c * source E b U := by
  have lim : Tendsto (fun r => c * (source E b U + r + r * em b)) (𝓝[>] 0)
      (𝓝 (c * (source E b U + 0 + 0 * em b))) := by
    apply ENNReal.Tendsto.const_mul _ (.inr fc)
    exact (tendsto_const_nhds.add (tendsto_id'.mpr nhdsWithin_le_nhds)).add
      (ENNReal.Tendsto.mul_const (tendsto_id'.mpr nhdsWithin_le_nhds) (.inr ENNReal.ofReal_ne_top))
  rw [zero_mul,add_zero,add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  obtain ⟨W,uw,w,bd⟩ := U.exists_isOpen_le_add (source E b) hr.ne'
  have zero : tax a Uᶜ = 0 := by
    rw [tax_portion _ mU.compl,onU.off_zero mU]
    change ENNReal.ofReal (mass 0) = _
    simp
  obtain ⟨V,uv,v,err⟩ := Uᶜ.exists_isOpen_lt_of_lt r (zero.trans_lt hr)
  refine (h _ _ v.isClosed_compl w ((compl_subset_comm.mp uv).trans uw)).trans ?_
  rw [compl_compl, ← tax_portion _ v.measurableSet]
  exact mul_le_mul_right (add_le_add bd (mul_le_mul_left err.le _)) _

end

/-! ## Saturation -/

section

namespace Schedule
variable (g : Schedule I p)
def A : Stop p →+o Job I p := g.X.comp (cutMap RefinedPole.ofDuration)
def B : Stop p →+o Job I p := g.Y.comp (cutMap RefinedPole.ofDuration)
end Schedule

lemma em_stamp (a : Stop p) : em (stamp a) = em a :=
  congrArg _ (RefinedPole.mass_ofDuration a.val)

def here (H : Axe p) : Stop p := ⟨H.val.here,H.property.2⟩

def afar (H : Axe p) : Axe p :=
  ⟨⟨H.val.away,0,H.val.away_vanishes⟩,H.property.1,le_rfl⟩

lemma here_afar (H : Axe p) : stamp (here H) + afar H = H :=
  Subtype.ext (RefinedPole.ext (zero_add _) (add_zero _))

lemma apart_afar (a : Stop p) (H : Axe p) : apart (stamp a).val (afar H).val :=
  ⟨Apart.zero_left _, Apart.symm (Apart.zero_left _)⟩

namespace Valid
variable (v : Valid g)
variable {D : T I p} {L : List (Job I p)}
include v

lemma mono {a b} (le : a ≤ b) : g.fee D (a::L) ≤ g.fee D (b::L) := by
  apply v.weak
  intro t ht
  rcases List.mem_cons.mp ht with rfl|tL
  · exact ⟨a,List.mem_cons_self,le⟩
  · exact ⟨t,List.mem_cons_of_mem _ tL,le_rfl⟩

lemma exact_piece {R S : ℝ≥0∞} (finite : R + S ≠ ⊤)
    {x y} (sat : g.c * (R + S) ≤ g.fee D ((x+y)::L))
    (r : g.fee D (x::L) ≤ g.c * R) (s : ∀ D', g.fee D' (y::L) ≤ g.c * S) :
    g.fee D (x::L) = g.c * R := by
  have fin := ENNReal.mul_ne_top v.finite finite
  rw [mul_add] at sat fin
  refine le_antisymm r ((ENNReal.add_le_add_iff_right ((ENNReal.add_ne_top.mp fin).2)).mp ?_)
  exact sat.trans ((v.split ..).trans (add_le_add le_rfl (s _)))

lemma use_A (ck : E.val.Compact) (eg : g.bar E ∈ L) (bg : g.B b ∈ L)
    {H} (i : g.fee D L ≤ g.fee D (g.X H :: L)) :
    g.fee D L ≤ g.fee D (g.A (here H) :: L) := by
  rw [← here_afar H,map_add] at i
  refine i.trans ((v.split ..).trans ?_)
  suffices ∀ D', g.fee D' (g.X (afar H) :: L) = 0 by rw [this, add_zero]; exact le_rfl
  obtain ⟨c,h⟩ := exists_side p ck b
  have rule : g.Implied (g.bar E) (g.B b) (g.X (stamp c)) := v.rule (h.rule v.ne ck)
  intro D'
  apply nonpos_iff_eq_zero.mp
  refine (rule _ _ ⟨_,by simp [eg],le_rfl⟩ ⟨_,by simp [bg],le_rfl⟩).trans_eq ?_
  exact v.crtX (by simp) (by simp) (apart_afar c H)

lemma exact_sector (R : Set (Phase p) → ℝ≥0∞)
    (σ : Stop p →+o Job I p)
    (bound : ∀ D U, MeasurableSet U → ∀ a, On a U → g.fee D (σ a :: L) ≤ g.c * R U)
    (finite : R univ ≠ ⊤) (sum : R U + R Uᶜ = R univ)
    {c : Stop p} (sat : g.c * R univ ≤ g.fee D (σ c :: L))
    (mU : MeasurableSet U) (onU : On a U) (le : portion c U ≤ a) :
    g.fee D (σ a :: L) = g.c * R U := by
  rw [← sum] at finite sat
  refine v.exact_piece finite ?_ (bound D U mU a onU)
    (fun D' => bound D' _ mU.compl (portion c Uᶜ) portion_on)
  refine sat.trans (v.mono ?_)
  rw [← map_add]
  exact map_rel σ ((portion_compl mU c).ge.trans (add_le_add le le_rfl))

lemma exact_src (R : Measure (Phase p)) (finite : R univ ≠ ⊤)
    (ck : E.val.Compact) (eg : g.bar E ∈ L) (bg : g.B b ∈ L)
    (bound : ∀ D U, MeasurableSet U → ∀ a, On a U → g.fee D (g.A a :: L) ≤ g.c * R U)
    (whole : g.c * R univ = g.fee D L)
    {H} (i : g.fee D L ≤ g.fee D (g.X H :: L))
    (mU : MeasurableSet U) (onU : On a U) (le : portion (here H) U ≤ a) :
    g.fee D (g.A a :: L) = g.c * R U :=
  v.exact_sector _ g.A bound finite (measure_add_measure_compl mU)
    (whole.le.trans (v.use_A ck eg bg i)) mU onU le

lemma clip {X Y H Z : Axe p} (i : g.fee D L ≤ g.fee D (g.Y H :: L)) (eq : X + Y = H)
    (z : g.Y Z ∈ L) (d : apart Z.val Y.val) :
    g.fee D L ≤ g.fee D (g.Y X :: L) := by
  rw [← eq,map_add] at i
  refine i.trans ((v.split ..).trans ?_)
  rw [v.crtY (List.mem_cons_of_mem _ z) List.mem_cons_self d,add_zero]

lemma clip_phase {H} (i : g.fee D L ≤ g.fee D (g.Y H :: L)) (bg : g.B b ∈ L)
    (mV : MeasurableSet V) (onV : On b V) :
    g.fee D L ≤ g.fee D (g.B (portion (here H) V) :: L) := by
  have h := v.clip i (here_afar H) bg (apart_afar b H)
  let j : Stop p →+o Axe p := cutMap RefinedPole.ofDuration
  refine v.clip h ((map_add j _ _).symm.trans (congrArg j (portion_compl mV (here H)))) bg ?_
  exact ⟨Apart.zero_left _, onV.apart portion_on disjoint_compl_right⟩

lemma miss (ck : E.val.Compact) (u : IsClosed U) (w : IsClosed V)
    (onU : On a U) (onV : On b V)
    (h : ∀ z ∈ tsupport (fun z => E.val z), ∀ q ∈ V, z • q ∉ U) :
    g.fee D [g.B b,g.A a,g.bar E] = 0 := by
  obtain ⟨c,onC,t⟩ := Miss.guard h ck u w onV
  have rule : g.Implied (g.bar E) (g.B b) (g.A c) := v.rule (t.rule v.ne ck)
  apply nonpos_iff_eq_zero.mp
  refine (rule _ _ ⟨_,by simp,le_rfl⟩ ⟨_,by simp,le_rfl⟩).trans_eq ?_
  have d : apart (stamp a).val (stamp c).val :=
    ⟨Apart.zero_left _,onU.apart onC disjoint_compl_right⟩
  exact v.crtX (by change g.A a ∈ _; simp) List.mem_cons_self d

lemma allot (σ : Stop p →+o Job I p) (mU : MeasurableSet U) :
    g.fee D (σ a :: L) ≤ g.fee D (σ (portion a U) :: L) +
      g.fee (D-(σ (portion a U)).val) (σ (portion a Uᶜ) :: L) := by
  refine le_trans ?_ (v.split ..)
  rw [← map_add,portion_compl mU]

end Valid

end

/-! ## One edge -/

section

open scoped Topology

variable {W : Set (Phase p)}

private lemma buffer (u : IsClosed U) (w : IsOpen W) (sub : U ⊆ W) (x : TimeAxis) :
    ∃ N ∈ 𝓝 x, ∃ V : Set (Phase p), IsOpen V ∧
      (∀ z ∈ N, ∀ q ∈ Vᶜ, z • q ∉ U) ∧ (∀ z ∈ N, ∀ q ∈ V, z • q ∈ W) := by
  have ct : Continuous (fun t : TimeAxis × Phase p => t.1 • t.2) :=
    continuous_fst.smul continuous_snd
  have xck : IsCompact ({x} : Set TimeAxis) := isCompact_singleton
  have yck : IsCompact {q : Phase p | x • q ∈ U} :=
    (u.preimage (show Continuous (fun q : Phase p => x • q) by fun_prop)).isCompact
  obtain ⟨A,V,a,v,xa,hV,good⟩ := generalized_tube_lemma xck yck (w.preimage ct)
    (by rintro ⟨z,q⟩ ⟨(rfl : z = x),h⟩; exact sub h)
  obtain ⟨B,_,b,-,xb,hB,miss⟩ := generalized_tube_lemma xck v.isClosed_compl.isCompact
    (u.isOpen_compl.preimage ct)
    (by rintro ⟨z,q⟩ ⟨(rfl : z = x),h⟩; exact fun bad => h (hV bad))
  exact ⟨A ∩ B,(a.inter b).mem_nhds ⟨xa rfl,xb rfl⟩,V,v,
    fun z hz q hq => @miss (z,q) ⟨hz.2,hB hq⟩,fun z hz q hq => @good (z,q) ⟨hz.1,hq⟩⟩

namespace Valid
variable (v : Valid g) {D : T I p}
include v

lemma strip_B (ck : E.val.Compact) :
    g.fee D [g.bar E,g.B b] = g.c * (em E * em b) :=
  (v.strip _ (stone_stamp b) ck).trans (by rw [em_stamp])

private lemma open_upper (ck : E.val.Compact) (u : IsClosed U) (w : IsOpen W)
    (sub : U ⊆ W) (onU : On a U) :
    g.fee D [g.A a,g.bar E,g.B b] ≤ g.c * source E b W := by
  rw [v.swap]
  refine v.cover ck _ (linear_source _ w.measurableSet) ?_ D
  intro x
  obtain ⟨N,n,V,t,miss,cap⟩ := buffer u w sub x
  refine ⟨N,n,fun R ck loc D => ?_⟩
  have e : g.fee D [g.bar R,g.A a,g.B b] = g.fee D [g.B b,g.A a,g.bar R] :=
    v.same fun _ => List.mem_reverse.symm
  rw [e]
  refine (v.allot g.B t.measurableSet).trans ?_
  rw [v.miss ck u t.isClosed_compl onU portion_on (fun z hz => miss _ (loc hz)),add_zero]
  calc
    _ ≤ g.fee D [g.bar R,g.B (portion b V)] := v.sub (by simp)
    _ = _ := v.strip_B ck
    _ ≤ _ := mul_le_mul_right (captured w.measurableSet t.measurableSet
      (fun q hq z hz => cap _ (loc (subset_tsupport _ hz)) q hq)) _

lemma upper (ck : E.val.Compact) (mU : MeasurableSet U) (onU : On a U) :
    g.fee D [g.A a,g.bar E,g.B b] ≤ g.c * source E b U := by
  refine by_open v.finite mU onU (fun K W k w sub => ?_)
  rw [mul_add]
  refine (v.allot g.A k.measurableSet).trans (add_le_add (v.open_upper ck k w sub portion_on) ?_)
  suffices ∀ D', g.fee D' [g.A (portion a Kᶜ),g.B b] = g.c * (em (portion a Kᶜ) * em b) from
    (v.sub (by simp)).trans_eq (this _)
  exact fun D' => (v.box D' (stone_stamp _) (stone_stamp _)).trans (by rw [em_stamp,em_stamp])

open Rx

lemma exact_one
    (mU : MeasurableSet U) (mV : MeasurableSet V) (onU : On a U) (onV : On b V)
    (ck : E.val.Compact) (lvl : E.val.AtLevel F)
    (c : Cut Pole) (pin : c.val.IsPin) (cl : c.val.AtLevel F)
    (dom : b.val ≤ RefinedPole.duration p c.val)
    (src : portion (here (guard p F (ofSeam E.val.transpose) (ofX c.val))) U ≤ a) :
    g.fee D [g.bar E,g.A a,g.B b] = g.c * one U V E b := by
  rw [v.swap, ← source_eq mU mV onV]
  let H := guard p F (ofSeam E.val.transpose) (ofX c.val)
  refine v.exact_src _ (b := b) (measure_ne_top _ _) ck (by simp) (by simp) ?_ ?_
    (H := H) ?_ mU onU src
  · exact fun _ _ m _ h => v.upper ck m h
  · rw [v.strip_B ck,source_univ]
  · let Z := cutMap (ordinary (RefinedPole p)) c
    have rule : g.Implied (g.bar E) (g.Y Z) (g.X H) :=
      v.rule (guard_pin v.ne ck lvl c pin cl)
    have le : stamp b ≤ Z := ⟨Z.property.1, dom⟩
    exact rule _ _ ⟨_,by simp,le_rfl⟩ ⟨g.B b,by simp,map_rel g.Y le⟩

end Valid

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll
