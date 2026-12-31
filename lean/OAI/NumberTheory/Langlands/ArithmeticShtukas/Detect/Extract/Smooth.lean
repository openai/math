module

import Mathlib.Analysis.LocallyConvex.Separation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Defs
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weight reservoir via compact mollifiers

We need only a local gauge with elementary volume doubling and translation
bounds. For a neighborhood of an initial weight, make layers by requiring
proximity also after small translations, with radius increasing to a limit
and gaps like n⁻². Mollifying on the scale of one gap gives the reservoir
step: a normalized tent kernel has L¹-modulus of translation Lipschitz at
that scale.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract

open Filter MeasureTheory Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma supporting {p : Seminorm ℝ E} (hp : Continuous p) (x : E) :
    ∃ f : E →L[ℝ] ℝ, f x = p x ∧ ∀ y, f y ≤ p y := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], fun y => by simp⟩
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ E x hx
  let f : Module.Dual ℝ (ℝ ∙ x) := p x • e.symm.toLinearMap
  have val (t : ℝ) : f (e t) = t * p x := by simp [f, mul_comm]
  have small (y) : f y ≤ p (y:E) := by
    obtain ⟨t,rfl⟩ := e.surjective y
    rw [val, show (e t:E) = t • x by rfl, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg ..)
  obtain ⟨g,hg,h⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real _ f hp small
  refine ⟨g, ?_, fun y => (le_abs_self _).trans (h y)⟩
  have he := hg (e 1)
  rw [val, show (e 1:E) = (1:ℝ) • x by rfl, one_smul, one_mul] at he
  exact he

lemma seminorm_integral [CompleteSpace E] {p : Seminorm ℝ E} (hp : Continuous p)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → E} {g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, p (f x) ≤ g x) :
    p (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  obtain ⟨u,hu,sm⟩ := supporting hp (∫ x, f x ∂μ)
  rw [← hu, ← u.integral_comp_comm hf]
  exact integral_mono (u.integrable_comp hf) hg (fun x => (sm _).trans (h x))

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- E.g. clipped distance in a coordinate chart. -/
public structure Gauge (μ : Measure G) (l : G → ℝ) where
  nonneg : ∀ g, 0 ≤ l g
  one : l 1 = 0
  cont : Continuous l
  basis : ∀ s ∈ 𝓝 (1:G), ∃ r : ℝ, 0 < r ∧ ∀ g, l g ≤ r → g ∈ s
  C : ℝ
  pos : 1 ≤ C
  triangle : ∀ g h, l (g⁻¹ * h) ≤ l h + C * l g
  δ : ℝ
  δpos : 0 < δ
  compact : ∀ r ≤ δ, IsCompact {g | l g ≤ r}
  vol_pos : ∀ r ≤ δ, 0 < r → 0 < μ.real {g | l g ≤ r}
  double : ∀ r ≤ δ, 0 < r → μ.real {g | l g ≤ r} ≤ C * μ.real {g | l g ≤ r/2}

variable [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
variable {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {l : G → ℝ}

lemma Gauge.kernel (L : Gauge μ l) {r : ℝ} (hr : 0 < r) (hδ : r ≤ L.δ) :
    ∃ k : G → ℝ, Continuous k ∧ HasCompactSupport k ∧ (∀ g, 0 ≤ k g) ∧
    (∀ g, k g ≠ 0 → l g ≤ r) ∧ (∫ g, k g ∂μ) = 1 ∧
    ∀ g, (∫ h, |k (g⁻¹ * h) - k h| ∂μ) ≤ 4 * L.C^2 / r * l g := by
  let f (h) := max 0 (r - l h)
  have fs h : f h ≠ 0 → l h ≤ r := by
    contrapose!
    exact fun h => max_eq_left (by linarith)
  have supf : HasCompactSupport f :=
    .of_support_subset_isCompact (L.compact _ hδ) fun h => fs h
  have cf : Continuous f := continuous_const.max (continuous_const.sub L.cont)
  have intf : Integrable f μ := cf.integrable_of_hasCompactSupport supf
  have fp h : 0 ≤ f h := le_max_left ..
  let m := ∫ h, f h ∂μ
  have ii {t} (ht : t ≤ L.δ) (a : ℝ) :
      Integrable ({h | l h ≤ t}.indicator fun _ => a) μ :=
    (integrable_indicator_iff (L.compact _ ht).measurableSet).mpr
      (integrableOn_const (L.compact _ ht).measure_lt_top.ne)
  have hδ' : r/2 ≤ L.δ := by linarith
  have hm : μ.real {h | l h ≤ r/2} * (r/2) ≤ m := by
    rw [← smul_eq_mul, ← integral_indicator_const _ (L.compact _ hδ').measurableSet]
    refine integral_mono (ii hδ' _) intf (fun h => ?_)
    by_cases hh : l h ≤ r/2
    · rw [Set.indicator_of_mem (show h ∈ {h | l h ≤ r/2} from hh)]
      exact le_max_of_le_right (by linarith)
    · rw [Set.indicator_of_notMem (show h ∉ {h | l h ≤ r/2} from hh)]; exact fp h
  have mp : 0 < m := (mul_pos (L.vol_pos _ hδ' (by positivity)) (by positivity)).trans_le hm
  let k h := m⁻¹ * f h
  have ks h : k h ≠ 0 → l h ≤ r := by
    intro hh
    apply fs h
    exact fun h => hh (by simp [k,h])
  refine ⟨k,continuous_const.mul cf,
    .of_support_subset_isCompact (L.compact _ hδ) (fun h => ks h),
    fun h => mul_nonneg (by positivity) (fp h), ks, ?_, ?_⟩
  · rw [integral_const_mul]; exact inv_mul_cancel₀ mp.ne'
  intro g
  let u h := f (g⁻¹ * h) - f h
  have intu : Integrable u μ := (intf.comp_mul_left _).sub intf
  have uz : ∫ h, u h ∂μ = 0 := by
    rw [integral_sub (intf.comp_mul_left _) intf, integral_mul_left_eq_self, sub_self]
  have Cp : 0 ≤ L.C := by linarith [L.pos]
  have ul (h) : |u h| ≤ u h + {h | l h ≤ r}.indicator (fun _ => 2 * L.C * l g) h := by
    have := L.nonneg g
    by_cases hh : l h ≤ r
    · rw [Set.indicator_of_mem (show h ∈ {h | l h ≤ r} from hh)]
      have low : - (L.C * l g) ≤ u h := by
        unfold u f
        rw [max_eq_right (sub_nonneg.mpr hh), le_sub_iff_add_le]
        exact le_max_of_le_right (by linarith [L.triangle g h])
      exact abs_le.mpr ⟨by linarith, by simp only [le_add_iff_nonneg_right]; positivity⟩
    · rw [Set.indicator_of_notMem (show h ∉ {h | l h ≤ r} from hh), add_zero]
      have h0 : f h = 0 := by_contra fun nz => hh (fs h nz)
      rw [show u h = f (g⁻¹ * h) by simp [u, h0], abs_of_nonneg (fp _)]
  have mu : (∫ h, |u h| ∂μ) ≤ μ.real {h | l h ≤ r} * (2 * L.C * l g) := by
    refine le_trans (integral_mono intu.abs (intu.add (ii hδ _)) ul) ?_
    simp only [Pi.add_apply]
    rw [integral_add intu (ii hδ _), uz, zero_add,
      integral_indicator_const _ (L.compact _ hδ).measurableSet, smul_eq_mul]
  have ku h : |k (g⁻¹ * h) - k h| = m⁻¹ * |u h| := by
    simp only [k, u, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr mp)]
  simp_rw [ku]
  rw [integral_const_mul, inv_mul_le_iff₀ mp]
  have := L.nonneg g
  calc
    _ ≤ (L.C * μ.real {h | l h ≤ r/2}) * (2 * L.C * l g) :=
      mu.trans (mul_le_mul_of_nonneg_right (L.double _ hδ hr) (by positivity))
    _ = (μ.real {h | l h ≤ r/2} * (r/2)) * (4 * L.C^2 / r * l g) := by
      generalize μ.real _ = x
      field_simp
      ring
    _ ≤ _ := by gcongr

variable [CompleteSpace E] (T : G → E →L[ℝ] E)

def Near (l : G → ℝ) (W : Set E) (a : ℝ) : Set E :=
  {x | ∀ h, l h ≤ a → T (h⁻¹) x ∈ W}

lemma smooth (hm : ∀ g h x, T g (T h x) = T (g * h) x)
    (hc : ∀ x, Continuous (fun g => T g x))
    (L : Gauge μ l) {p : Seminorm ℝ E} (hp : Continuous p)
    (pi : ∀ g x, p (T g x) = p x)
    {r : ℝ} (hr : 0 < r) (hδ : r ≤ L.δ)
    {W : Set E} (hW : Convex ℝ W) (hw : IsClosed W)
    {a b : ℝ} (hab : a + L.C * r ≤ b)
    {x : E} (hx : x ∈ Near T l W b) :
    ∃ y ∈ Near T l W a,
      ∀ g, p (T g y - y) ≤ 4 * L.C^2 / r * l g * p x := by
  obtain ⟨k,kc,supk,kp,ks,k1,kl⟩ := L.kernel hr hδ
  let f (g) := k g • T g x
  have ik : Integrable k μ := kc.integrable_of_hasCompactSupport supk
  have i : Integrable f μ :=
    (kc.smul (hc x)).integrable_of_hasCompactSupport supk.smul_right
  refine ⟨∫ g, f g ∂μ, ?_, ?_⟩
  · intro h hh
    by_contra ho
    obtain ⟨u,z,hs,hz⟩ := geometric_hahn_banach_closed_point hW hw ho
    rw [← (T _).integral_comp_comm i, ← u.integral_comp_comm ((T _).integrable_comp i)] at hz
    apply hz.not_ge
    refine (integral_mono (u.integrable_comp ((T _).integrable_comp i)) (ik.mul_const z) ?_).trans
      (by rw [integral_mul_const, k1, one_mul])
    intro g
    change u (T _ (k g • T g x)) ≤ k g * z
    rw [map_smul, hm, map_smul, smul_eq_mul]
    by_cases kg : k g = 0
    · simp [kg]
    have gl := ks g kg
    have hgh : l (g⁻¹ * h) ≤ b := (L.triangle g h).trans <| LE.le.trans
      (add_le_add hh (mul_le_mul_of_nonneg_left gl (by linarith [L.pos]))) hab
    exact mul_le_mul_of_nonneg_left (hs _ (by simpa using hx _ hgh)).le (kp g)
  · intro g
    rw [← (T _).integral_comp_comm i,
      ← integral_mul_left_eq_self (fun h => T g (f h)) g⁻¹,
      ← integral_sub (((T _).integrable_comp i).comp_mul_left _) i]
    refine (seminorm_integral hp (((T _).integrable_comp i).comp_mul_left g⁻¹ |>.sub i)
      (((ik.comp_mul_left g⁻¹).sub ik).abs.mul_const (p x)) ?_).trans ?_
    · intro h
      change p (T g (k _ • T _ x) - k _ • T _ x) ≤ |k (g⁻¹ * h) - k h| * p x
      rw [map_smul, hm, mul_inv_cancel_left, ← sub_smul, map_smul_eq_mul,
        pi, Real.norm_eq_abs]
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (kl g) (apply_nonneg ..)

/-- Continuous orbits suffice; we don't assume `T` acts isometrically on `E`. -/
public theorem reservoir (hm : ∀ g h x, T g (T h x) = T (g * h) x)
    (h1 : ∀ x, T 1 x = x)
    (hc : ∀ x, Continuous (fun g => T g x))
    (L : Gauge μ l)
    {W : Set E} (hW : Convex ℝ W) (hw : IsClosed W)
    {z : E} (hz : ∀ᶠ g in 𝓝 (1:G), T g z ∈ W) :
    Nonempty (Reservoir (fun g x => T g x) l W) := by
  have inv : Tendsto Inv.inv (𝓝 (1:G)) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1:G))
  obtain ⟨s,sp,hs⟩ := L.basis _ (inv.eventually hz)
  let a n := s * ((n:ℕ):ℝ) / (n+1 : ℝ)
  let t := min L.δ (s / (2*L.C))
  have Cp : 0 < L.C := by linarith [L.pos]
  have tp : 0 < t := lt_min L.δpos (by positivity)
  refine ⟨⟨fun n => Near T l W (a n), ?_, ⟨z, ?_⟩, L.nonneg, ?_⟩⟩
  · intro n x hx
    have ap : 0 ≤ a n := by unfold a; positivity
    simpa [h1] using hx 1 (by simpa [L.one] using ap)
  · intro n g hg
    have as' : a n ≤ s := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact hs g (hg.trans as')
  · refine ⟨4*L.C^2 / t, by positivity, ?_⟩
    intro p hp pi n x hx
    let r := t / (n+1 : ℝ)^2
    have hr : 0 < r := by unfold r; positivity
    have hn : 1 ≤ (n:ℝ)+1 := by simp
    have hδ : r ≤ L.δ :=
      (div_le_self tp.le (one_le_pow₀ hn)).trans (min_le_left ..)
    have ht : t * (2*L.C) ≤ s := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have gap : a n + L.C * r ≤ a (n+1) := by
      unfold a r
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)]
    obtain ⟨y,hy,h⟩ := smooth T hm hc L hp pi hr hδ hW hw gap hx
    have eq : 4*L.C^2 / r = 4*L.C^2 / t * (n+1 : ℝ)^2 := by unfold r; field_simp
    simp only [eq] at h
    exact ⟨y,hy,h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract
