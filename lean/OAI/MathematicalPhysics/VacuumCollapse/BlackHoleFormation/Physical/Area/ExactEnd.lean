module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact.Formula

/-!
# Supremum formula from the end certificates
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false
noncomputable section

namespace Exact
open SmoothBranching
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix

variable {M : Mfd 4}

/-! ## The two sectors of the round sphere -/

variable (k : sph 2 → Mat 2 2)

/-- Sectorial continuity (including on the equator in each fixed chart). -/
def Sectorial : Prop :=
  ∀ b, ∃ a : V 2 → ℝ, Continuous a ∧ ∀ v ∈ sector b, (k (angle b v)).det = a v

variable {k} {b : Bool}

lemma angle_cd (b : Bool) (v : V 2) : CdAt (flat 2) (sph 2) 1 (angle b) v :=
  (sph.isChart b _).symm_cdAt (mem_univ _)

lemma angle_inj (b : Bool) : Function.Injective (angle b) :=
  Function.LeftInverse.injective (g := sph.stereo b) fun _ =>
    (sph.stereo b).right_inv (mem_univ _)

lemma jac_angle {v} (hv : v ∈ sector b) : jac (flat 2) (sph 2) (angle b) v = 1 := by
  have h := jac_chart_symm (M := sph 2) (x := angle b v)
  rw [sph.chart, show sph.side (angle b v) = b from hv,
    (sph.stereo b).right_inv (mem_univ v)] at h
  exact h

private lemma sector_oc (b : Bool) : IsOpen (sector b) ∨ IsClosed (sector b) := by
  have c : Continuous (fun v => (angle b v).1 (Fin.last 2)) :=
    (continuous_apply _).comp (continuous_subtype_val.comp (sph.continuous_stereo_symm b))
  cases b
  · left
    have e : sector false = {v | (angle false v).1 (Fin.last 2) < 0} := by
      ext; simp [sector, sph.side]
    rw [e]; exact isOpen_lt c continuous_const
  · right
    have e : sector true = {v | 0 ≤ (angle true v).1 (Fin.last 2)} := by
      ext; simp [sector, sph.side]
    rw [e]; exact isClosed_le continuous_const c

private lemma sector_meas (b) : MeasurableSet (sector b) :=
  (sector_oc b).elim IsOpen.measurableSet IsClosed.measurableSet

private lemma sector_compact (b) : ∃ K, IsCompact K ∧ sector b ⊆ K := by
  let A : Set (sph 2) := {x | 1 ≤ sph.denom b x.val}
  have ca : IsCompact A := (isClosed_le continuous_const
    ((sph.contDiff_denom b 1).continuous.comp continuous_subtype_val)).isCompact
  have h : A ⊆ (sph.stereo b).source := fun _ hx => (zero_lt_one.trans_le hx).ne'
  refine ⟨_, ca.image_of_continuousOn ((sph.stereo b).continuousOn.mono h), fun v hv =>
    ⟨angle b v, ?_, (sph.stereo b).right_inv (mem_univ _)⟩⟩
  have hy := sph.denom_side (angle b v)
  rw [show sph.side (angle b v) = b from hv] at hy
  exact hy

private lemma sector_fin (b) : volume (sector b) < ⊤ :=
  let ⟨_, hc, h⟩ := sector_compact b
  (measure_mono h).trans_lt hc.measure_lt_top

lemma Sectorial.finite (hk : Sectorial k) : cutArea k < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun b _ => ?_
  obtain ⟨K, hc, h⟩ := sector_compact b
  obtain ⟨a, ha, e⟩ := hk b
  obtain ⟨r, hr⟩ := hc.bddAbove_image ha.sqrt.continuousOn
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := r)) (sector_fin b))
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (sector_meas _) fun v hv => ENNReal.ofReal_le_ofReal ?_
  rw [e v hv]
  exact hr ⟨v, h hv, rfl⟩

/-! ## Passing density and determinant comparisons to sectors -/

variable {g : Lor M} {U S E : Set M}

private lemma det_sector {v : V 2} (hv : v ∈ sector b)
    {f : sph 2 → M} (hf : CdAt (sph 2) M 1 f (angle b v)) :
    (gram g (f ∘ angle b) v).det = densitySq g f (angle b v) := by
  rw [gram, jac_comp _ hf (angle_cd b v), jac_angle hv, Matrix.mul_one]
  rfl

private lemma root_error {a b ε : ℝ} (he : 0 < ε) (h : a ≤ b + ε^2) :
    ENNReal.ofReal (Real.sqrt a) ≤ ENNReal.ofReal (Real.sqrt b) + ENNReal.ofReal ε := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  refine (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) he.le, h.trans ?_⟩)
  rw [add_sq]
  have hb : b ≤ Real.sqrt b ^ 2 := by
    rcases le_total 0 b with hb|hb
    · exact (Real.sq_sqrt hb).ge
    · exact hb.trans (sq_nonneg _)
  exact add_le_add (hb.trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) he.le))) le_rfl

private lemma coord_cd {f : sph 2 → M} {v : V 2}
    (h : CdAt (sph 2) M 1 f (angle b v) ∧ ∀ᶠ y in 𝓝 (angle b v), f y ∈ S) :
    CdAt (flat 2) M 1 (f ∘ angle b) v ∧ ∀ᶠ w in 𝓝 v, (f ∘ angle b) w ∈ S :=
  ⟨CdAt.comp (M := flat 2) (N := sph 2) v h.1 (angle_cd b v),
   (angle_cd b v).continuousAt.tendsto.eventually h.2⟩

/-! ## Upper bound -/

/-- No section exceeds the cut area. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.EndArea.le_cutArea (h : EndArea g U E k) (hg : g.Regular 0 U)
    (hk : Sectorial k) (hs : Slice g U S) :
    area g (S ∩ E) ≤ cutArea k := by
  have fin : ∑ b : Bool, volume (sector b) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun b _ => sector_fin b
  refine le_of_eps fin fun ε he => ?_
  obtain ⟨D, f, hd, hm, hf, cov⟩ := h.upper S hs (ε^2) (sq_pos_of_pos he)
  let Vd (b) := sector b ∩ (angle b ⁻¹' D)
  let F (b) := f ∘ angle b
  let A (b) := {v ∈ Vd b | (gram g (F b) v).det ≤ (k (angle b v)).det + ε^2}
  have hc : S ∩ E ⊆ ⋃ b, F b '' A b := by
    intro x hx
    obtain ⟨p, ⟨hp, hk⟩, rfl⟩ := cov hx
    let b := sph.side p
    let v := (sph 2).chart p p
    have eq : angle b v = p := ((sph 2).chart p).left_inv ((sph 2).mem p)
    have hv : v ∈ sector b := congrArg sph.side eq
    have hvD : angle b v ∈ D := by rwa [eq]
    refine mem_iUnion.mpr ⟨b, v, ⟨⟨hv, hvD⟩, ?_⟩, congrArg f eq⟩
    rwa [show F b = _ from rfl, det_sector hv (hf _ hvD), eq]
  rw [cutArea, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ((measure_mono hc).trans (measure_iUnion_le _)).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun b _ => ?_
  have cf (v) (hv : v ∈ Vd b) : CdAt (flat 2) M 1 (F b) v ∧ ∀ᶠ w in 𝓝 v, F b w ∈ S :=
    coord_cd ⟨hf _ hv.2, (hd.eventually_mem hv.2).mono fun _ h => hm h⟩
  have hA : MeasurableSet (A b) := by
    obtain ⟨a, ha, eq⟩ := hk b
    let δ (v) := (gram g (F b) v).det - (k (angle b v)).det
    have cd : ContinuousOn δ (Vd b) := by
      apply ContinuousOn.sub
      · have cg : ContinuousOn (gram g (F b)) (Vd b) := fun v hv =>
          (gram_continuousAt hg (cf v hv).1
            (hs.cauchy.subset (hm hv.2))).continuousWithinAt
        exact continuous_id.matrix_det.comp_continuousOn cg
      · exact ha.continuousOn.congr fun v hv => eq v hv.1
    have heq : A b = Vd b ∩ δ ⁻¹' Iic (ε^2) := by
      ext
      exact and_congr_right fun _ => sub_le_iff_le_add'.symm
    rw [heq]
    exact borel_preimage
      ((sector_meas b).inter (hd.preimage (sph.continuous_stereo_symm b)).measurableSet)
      cd measurableSet_Iic
  have sub : A b ⊆ sector b := fun _ hv => hv.1.1
  refine (area_image_le hg hs hA ((measure_mono sub).trans_lt (sector_fin b))
    (fun v hv => cf v hv.1)).trans ?_
  refine le_trans ?_ (add_le_add (lintegral_mono_set sub)
    (mul_le_mul_right (measure_mono sub) _))
  exact integral_error hA fun _ hv => root_error he hv.2

/-! ## Lower bound -/

private lemma compact_le_area {f : V 2 → M} {D : Set (V 2)}
    (hg : g.Regular 0 U) (hs : Slice g U S) (hd : IsCompact D)
    (hf : ∀ x ∈ D, CdAt (flat 2) M 1 f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ S)
    (inj : InjOn f D) :
    MeasurableSet[borel M] (f '' D) ∧
    (∫⁻ x in D, jacArea g f x) ≤ area g (f '' D) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  have c : ContinuousOn f D := fun x hx => (hf x hx).1.continuousAt.continuousWithinAt
  have hB := (hd.image_of_continuousOn c).isClosed.measurableSet
  have hr := inj.leftInvOn_invFunOn
  refine ⟨hB, le_area_image hg hs hd.isClosed.measurableSet hd.measure_lt_top hf hr
    (continuousOn_iff_isClosed.mpr ?_) hB⟩
  intro t ht
  refine ⟨f '' (D ∩ t), ((hd.inter_right ht).image_of_continuousOn
    (c.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  refine and_congr_left fun hy => ?_
  obtain ⟨x, hx, rfl⟩ := hy
  rw [mem_preimage, hr hx]
  exact ⟨fun h => ⟨x, ⟨hx, h⟩, rfl⟩, by
    rintro ⟨z, ⟨hz, h⟩, e⟩
    exact (inj hz hx e) ▸ h⟩

/-- Exhaust a sector avoiding a possible missing point on the sphere. -/
private lemma exhaust {D : Set (sph 2)} (hD : Dᶜ.Subsingleton) (b) (ρ : V 2 → ℝ≥0∞) :
    ∃ K : ℕ → Set (V 2), (∀ n, IsCompact (K n) ∧ K n ⊆ sector b ∩ angle b ⁻¹' D) ∧
      Tendsto (fun n => ∫⁻ v in K n, ρ v) atTop (𝓝 (∫⁻ v in sector b, ρ v)) := by
  let A := sector b ∩ angle b ⁻¹' D
  have ho : IsOpen (angle b ⁻¹' D) :=
    (isClosed_compl_iff.mp hD.finite.isClosed).preimage (sph.continuous_stereo_symm b)
  have hA : IsLocallyClosed A := by
    rcases sector_oc b with h|h
    · exact (h.inter ho).isLocallyClosed
    · exact ⟨_, _, ho, h, inter_comm ..⟩
  have hσ : IsSigmaCompact A := by
    let := hA.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨k, hk, e⟩ := hσ
  let K := accumulate k
  have hc (n) : IsCompact (K n) := isCompact_accumulate hk n
  have eq : ⋃ n, K n = A := iUnion_accumulate.trans e
  refine ⟨K, fun n => ⟨hc n, (subset_iUnion K n).trans eq.subset⟩, ?_⟩
  have ae : A =ᵐ[volume] sector b := by
    have h : ∀ᵐ v ∂volume, angle b v ∈ D :=
      ae_iff.mpr ((hD.preimage (angle_inj b)).countable.measure_zero _)
    filter_upwards [h] with v hv
    exact propext ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩
  rw [← Measure.restrict_congr_set ae,
    ← withDensity_apply (s := A) ρ ((sector_meas b).inter ho.measurableSet), ← eq]
  exact (tendsto_measure_iUnion_atTop monotone_accumulate).congr fun n =>
    withDensity_apply ρ (hc n).isClosed.measurableSet

/-- The supremum over Cauchy slices equals the cut area. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.EndArea.sup_eq (h : EndArea g U E k) (hg : g.Regular 0 U)
    (hk : Sectorial k) :
    (⨆ S, ⨆ _ : Slice g U S, area g (S ∩ E)) = cutArea k := by
  refine le_antisymm (iSup_le fun S => iSup_le fun hs => h.le_cutArea hg hk hs) ?_
  have fin : ∑ b : Bool, volume (sector b) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun b _ => sector_fin b
  refine le_of_eps fin fun ε he => ?_
  obtain ⟨D, hD, low⟩ := h.lower (ε^2) (sq_pos_of_pos he)
  choose K hK lim using fun b => exhaust hD b (weight k b)
  refine le_of_tendsto (tendsto_finsetSum Finset.univ (fun b _ => lim b))
    (Eventually.of_forall fun n => ?_)
  let A b := angle b '' K b n
  let P := ⋃ b, A b
  obtain ⟨S, hs, f, inj, map, hf⟩ := low P (iUnion_subset fun b => by
      rintro _ ⟨v, hv, rfl⟩; exact ((hK b n).2 hv).2)
    (isCompact_iUnion fun b => (hK b n).1.image (sph.continuous_stereo_symm b))
  have mem (b) {v} (hv : v ∈ K b n) : angle b v ∈ P := mem_iUnion.mpr ⟨b, v, hv, rfl⟩
  let F b := f ∘ angle b
  let B b := F b '' K b n
  have sub (b) : B b ⊆ S ∩ E := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hf _ (mem b hv)).2.1.self_of_nhds, map (mem b hv)⟩
  have patch (b) : MeasurableSet[borel M] (B b) ∧
      (∫⁻ v in K b n, jacArea g (F b) v) ≤ area g (B b) := by
    refine compact_le_area hg hs (hK b n).1 (fun v hv => coord_cd ?_)
      (fun _ hv _ hw e => angle_inj b (inj (mem b hv) (mem b hw) e))
    exact ⟨(hf _ (mem b hv)).1, (hf _ (mem b hv)).2.1⟩
  have total : ∑ b, area g (B b) ≤ area g (S ∩ E) := by
    have meas : (area g).IsCaratheodory (B true) := borel_le_area g _ (patch true).1
    rw [Fintype.sum_bool, meas (S ∩ E)]
    refine add_le_add (measure_mono (subset_inter (sub true) Subset.rfl))
      (measure_mono (fun x hx => ⟨sub false hx, fun ht => ?_⟩))
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨w, hw, e⟩ := ht
    have hw' : sph.side (angle true w) = true := ((hK _ n).2 hw).1
    have hv' : sph.side (angle false v) = false := ((hK _ n).2 hv).1
    rw [inj (mem _ hw) (mem _ hv) e, hv'] at hw'
    contradiction
  refine le_trans ?_ (add_le_add (total.trans (le_iSup₂_of_le S hs le_rfl)) le_rfl)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ =>
    le_trans ?_ (add_le_add (patch b).2 (mul_le_mul_right
      (measure_mono (((hK b n).2).trans inter_subset_left)) _))
  refine integral_error (hK b n).1.isClosed.measurableSet fun v hv => root_error he ?_
  have hb := hf _ (mem b hv)
  rw [show F b = _ from rfl, det_sector ((hK b n).2 hv).1 hb.1]
  exact sub_le_iff_le_add.mp hb.2.2

end Exact

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
