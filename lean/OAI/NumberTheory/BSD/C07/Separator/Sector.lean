module

public import OAI.NumberTheory.BSD.C07.Profile.Law

/-!
# Coset events

Elementary geometry of H-invariant Borel sets in G, i.e. unions of left
cosets. Metric tapers and invariant inner-outer approximations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open scoped Pointwise

namespace OAI.NumberTheory.BSD.Masks
variable {G : PhaseGroup}

structure Sector (H : ClosedSubgroup G) (s : Set G) : Prop where
  meas : MeasurableSet s
  inv (g h : G) (hh : h ∈ H) : g*h ∈ s ↔ g ∈ s

/-- Box with only the indicated phases. -/
def wedge (B : Box) (s : Set G) : Profile G :=
  (B.profile G).cut (Z.g ⁻¹' s)

variable {H : ClosedSubgroup G} {s t : Set G}

theorem wedge_le (B : Box) (s : Set G) : wedge B s ≤ B.profile G :=
  Profile.cut_le _ _

namespace Sector

theorem pre (hs : Sector H s) : MeasurableSet (Z.g ⁻¹' s) :=
  hs.meas.preimage Z.continuous_g.measurable

theorem compl (hs : Sector H s) : Sector H sᶜ :=
  ⟨hs.meas.compl, fun g h hh => not_congr (hs.inv g h hh)⟩

theorem wedge_mono (hs : Sector H s) (ht : Sector H t) (h : s ⊆ t)
    {B C : Box} (hle : B ≤ C) : wedge B s ≤ wedge C t := by
  intro z
  rw [wedge, Profile.cut_apply _ _ hs.pre]
  by_cases hz : z ∈ Z.g ⁻¹' s
  · rw [Set.indicator_of_mem hz, wedge, Profile.cut_apply _ _ ht.pre,
      Set.indicator_of_mem (show z ∈ Z.g ⁻¹' t from h hz)]
    exact Box.profile_mono hle z
  · rw [Set.indicator_of_notMem hz]
    exact Profile.nonneg ..

variable (H)

private theorem subset_mul (s : Set G) : s ⊆ s * (H : Set G) :=
  fun g hg => Set.mem_mul.mpr ⟨g, hg, 1, one_mem H, mul_one _⟩

private theorem mul (hm : MeasurableSet (s * (H : Set G))) :
    Sector H (s * (H : Set G)) := by
  have aux (g h : G) (hh : h ∈ H) (hg : g ∈ s * (H : Set G)) :
      g*h ∈ s * (H : Set G) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hg
    exact Set.mem_mul.mpr ⟨a,ha,b*h,mul_mem (show b ∈ H from hb) hh,(mul_assoc ..).symm⟩
  exact ⟨hm, fun g h hh => ⟨fun hg => by simpa using aux (g*h) h⁻¹ (inv_mem hh) hg, aux g h hh⟩⟩

variable {H}

theorem separate {a : G} (ha : a ∉ H) (g : G) :
    ∃ W s, IsOpen W ∧ g ∈ W ∧ Sector H s ∧ W ⊆ s ∧ ∀ y ∈ W, y * a ∉ s := by
  have ho := H.isClosed'.isOpen_compl.preimage
    (show Continuous (fun p : G × G => p.1⁻¹ * (p.2 * a)) by fun_prop)
  obtain ⟨U,V,u,v,gU,gV,sub⟩ := isOpen_prod_iff.mp ho g g (by change g⁻¹ * (g * a) ∉ H; simpa)
  refine ⟨U ∩ V,U * (H : Set G),u.inter v,⟨gU,gV⟩,mul H u.mul_right.measurableSet,
    fun _ hy => subset_mul H _ hy.1, fun y hy hh => ?_⟩
  obtain ⟨x,hx,h,hH,e⟩ := Set.mem_mul.mp hh
  apply sub (show (x,y) ∈ U ×ˢ V from ⟨hx,hy.2⟩)
  change x⁻¹ * (y*a) ∈ H
  rwa [← e, inv_mul_cancel_left]

variable (μ : Measure G) [IsFiniteMeasure μ]

theorem inner (hs : Sector H s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Sector H t ∧ IsCompact t ∧ t ⊆ s ∧ μ.real s - μ.real t < ε := by
  obtain ⟨K,sub,hK,h⟩ := hs.meas.exists_isCompact_lt_add (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr hε).ne'
  have hc : IsCompact (K * (H : Set G)) := hK.mul H.isClosed'.isCompact
  refine ⟨_, mul H hc.measurableSet, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    exact (hs.inv a b hb).mpr (sub ha)
  · have h' := (ENNReal.toReal_lt_toReal (measure_ne_top μ _)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.ofReal_ne_top⟩)).mpr h
    rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at h'
    exact sub_lt_iff_lt_add'.mpr (h'.trans_le <| add_le_add
      (measureReal_mono (subset_mul H _)) le_rfl)

theorem outer (hs : Sector H s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Sector H t ∧ IsOpen t ∧ s ⊆ t ∧ μ.real t - μ.real s < ε := by
  obtain ⟨K,k,hK,sub,h⟩ := hs.compl.inner μ hε
  refine ⟨_, k.compl, hK.isClosed.isOpen_compl, Set.subset_compl_comm.mp sub, ?_⟩
  rw [measureReal_compl k.meas]
  rw [measureReal_compl hs.meas] at h
  rwa [sub_right_comm]

theorem taper (hs : Sector H s) (op : IsOpen s) {B : Box} {w : ℝ} (hl : w < B.m)
    {g : G} (hg : g ∈ s) :
    ∃ P : Profile G, Continuous P ∧
      (∀ (z : Z G) (h : G), h ∈ H → P (z * Z.mk 0 h) = P z) ∧
      P ≤ wedge B s ∧ w < ∫ t, P (Z.mk t g) := by
  let U := B.band.zone G ∩ Z.g ⁻¹' s
  have openU : IsOpen U := (B.band.isOpen_zone G).inter (op.preimage Z.continuous_g)
  have nu : Uᶜ.Nonempty :=
    ⟨Z.mk B.band.lo g, fun h => (lt_irrefl _) h.1.1⟩
  have stable (h : G) (hh : h ∈ H) (z : Z G) : z * Z.mk 0 h ∈ U ↔ z ∈ U := by
    simp [U, Band.mem_zone, hs.inv _ h hh]
  let f (n : ℕ) (z : Z G) := min B.h (n * infDist z Uᶜ)
  have fc (n) : Continuous (f n) :=
    continuous_const.min (continuous_const.mul (continuous_infDist_pt _))
  have fn (n z) : 0 ≤ f n z :=
    le_min B.pos.le (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg)
  have fout (n) (z) (hz : z ∈ Uᶜ) : f n z = 0 := by
    simp [f, infDist_zero_of_mem hz, B.pos.le]
  let d := B.band.Ioo.indicator (fun _ => B.h)
  have hint : Integrable d volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const ((measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne)
  have hd : ∫ t, d t = B.m := by
    unfold d Band.Ioo Box.m Band.ell
    rw [integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le B.band.lt.le, smul_eq_mul, mul_comm]
  have hlim : Tendsto (fun n => ∫ t, f n (Z.mk t g)) atTop (𝓝 B.m) := by
    rw [← hd]
    apply tendsto_integral_of_dominated_convergence (F := fun n t => f n (Z.mk t g)) d
      (fun n => ((fc n).comp (by fun_prop)).aestronglyMeasurable) hint
    · intro n
      filter_upwards with t
      rw [Real.norm_of_nonneg (fn ..)]
      unfold d
      by_cases ht : t ∈ B.band.Ioo
      · rw [Set.indicator_of_mem ht]
        exact min_le_left ..
      · rw [Set.indicator_of_notMem ht, fout n (Z.mk t g) (fun h => ht h.1)]
    · filter_upwards with t
      refine tendsto_const_nhds.congr' ?_
      unfold d
      by_cases ht : t ∈ B.band.Ioo
      · have hp : 0 < infDist (Z.mk t g) Uᶜ :=
          (openU.isClosed_compl.notMem_iff_infDist_pos nu).mp
            (fun h => h ⟨ht,hg⟩)
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
          (eventually_ge_atTop B.h)] with n hn
        rw [Set.indicator_of_mem ht]
        exact (min_eq_left hn).symm
      · filter_upwards with n
        rw [Set.indicator_of_notMem ht, fout n (Z.mk t g) (fun h => ht h.1)]
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds hl)).exists
  have low (z) : f n z ≤ wedge B s z := by
    by_cases hz : z ∈ U
    · rw [wedge, Profile.cut_apply _ _ hs.pre, Set.indicator_of_mem hz.2,
        B.profile_of_mem hz.1]
      exact min_le_left ..
    · rw [fout _ _ hz]
      exact Profile.nonneg ..
  refine ⟨(wedge B s).ofLE _ (fc n).measurable (fn n) low, fc n, ?_, low, hn⟩
  intro z h hh
  have he : (· * Z.mk 0 h) '' Uᶜ = Uᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mt (stable h hh x).mp hx
    · intro hy
      refine ⟨y / Z.mk 0 h, fun h' => hy ?_, div_mul_cancel ..⟩
      simpa using (stable h hh _).mpr h'
  have ed : infDist (z * Z.mk 0 h) Uᶜ = infDist z Uᶜ := by
    conv_lhs => rw [← he]
    exact infDist_image (isometry_mul_right _)
  change f n _ = f n _
  simp only [f, ed]

end Sector
end OAI.NumberTheory.BSD.Masks
