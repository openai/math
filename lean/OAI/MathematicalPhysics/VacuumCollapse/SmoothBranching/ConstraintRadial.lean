module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Radial support sets for constraint repair

For the two repairs in the datum splice. We work periodically, with
closed annuli (or balls) in the interior of a fundamental cube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Set Filter Topology
open scoped ContDiff

section Euclidean

variable {n : ℕ}

theorem Extensions.IsPreconnected.preimage_rad {s : Set ℝ} (hs : IsPreconnected s) (hn : 1 < n) :
    IsPreconnected ((rad (n := n)) ⁻¹' s) := by
  let f : ℝ × V n → V n := fun z => z.1 • dir z.2
  have hr : 1 < Module.rank ℝ (V n) :=
    Module.one_lt_rank_of_one_lt_finrank ((Module.finrank_fin_fun ℝ).symm ▸ hn)
  have hV := isConnected_compl_singleton_of_one_lt_rank hr (0 : V n)
  have hs' : IsPreconnected (s ∩ Ici 0) :=
    (hs.ordConnected.inter ordConnected_Ici).isPreconnected
  have him : rad ⁻¹' s = f '' ((s ∩ Ici 0) ×ˢ {0}ᶜ) := by
    apply Subset.antisymm
    · intro x hx
      by_cases h : x = 0
      · obtain ⟨y, hy⟩ := hV.nonempty
        refine ⟨(rad x, y), ⟨⟨hx, rad_nonneg x⟩, hy⟩, ?_⟩
        change rad x • dir y = x
        rw [h, rad_zero, zero_smul]
      exact ⟨(rad x, x), ⟨⟨hx, rad_nonneg x⟩, h⟩, rad_smul_dir x⟩
    · rintro _ ⟨⟨r, x⟩, ⟨⟨h, hr0⟩, hx⟩, rfl⟩
      change rad (r • dir x) ∈ s
      rwa [rad_smul, abs_of_nonneg hr0, rad_dir hx, mul_one]
  rw [him]
  exact (hs'.prod hV.isPreconnected).image f fun z hz =>
    (continuousAt_fst.smul ((differentiableAt_dir hz.2).continuousAt.comp
      continuousAt_snd)).continuousWithinAt

variable {a b : ℝ}

private theorem radial_step {c t : ℝ} {y w : V n}
    (hc : 0 < c) (hy : rad y ∈ Icc a b)
    (ha : a < c * rad y - rad (w - (c - 1) • y))
    (hb : c * rad y + rad (w - (c - 1) • y) < b)
    (ht : t ∈ Ioc 0 1) :
    rad (y + t • w) ∈ Ioo a b := by
  have hd := sub_nonneg.mpr ht.2
  have hcmp := abs_rad_sub_rad_le (y + t • w) ((1 - t + t * c) • y)
  have he : y + t • w - (1 - t + t * c) • y = t • (w - (c - 1) • y) := by
    rw [smul_sub, smul_smul, mul_sub, mul_one,
      show 1 - t + t * c = 1 + (t * c - t) by abel, add_smul, one_smul]
    abel
  rw [he, rad_smul, abs_of_nonneg (add_nonneg hd (mul_nonneg ht.1.le hc.le)),
    rad_smul, abs_of_pos ht.1] at hcmp
  constructor
  · linarith only [(abs_le.mp hcmp).1, mul_lt_mul_of_pos_left ha ht.1,
      mul_le_mul_of_nonneg_left hy.1 hd]
  · linarith only [(abs_le.mp hcmp).2, mul_lt_mul_of_pos_left hb ht.1,
      mul_le_mul_of_nonneg_left hy.2 hd]

/-- Inward cones for closed Euclidean annuli; `a < 0` treats balls. -/
theorem radial_cone (ha : a ≠ 0) (hb : 0 < b) (hab : a < b)
    {x : V n} (hx : rad x ∈ Icc a b) :
    ∃ v : V n, ∀ᶠ z : V n × V n in 𝓝 (x, v),
      rad z.1 ∈ Icc a b → ∀ t ∈ Ioc (0 : ℝ) 1, rad (z.1 + t • z.2) ∈ Ioo a b := by
  obtain ⟨c, hc, hx'⟩ : ∃ c > 0, c * rad x ∈ Ioo a b := by
    rcases (rad_nonneg x).eq_or_lt with he | h
    · rw [← he] at hx ⊢
      exact ⟨1, zero_lt_one, by rw [mul_zero]; exact ⟨lt_of_le_of_ne hx.1 ha, hb⟩⟩
    obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hab hb)
    exact ⟨r / rad x, div_pos (lt_of_le_of_lt (le_max_right ..) hr) h,
      by rw [div_mul_cancel₀ _ h.ne']; exact ⟨lt_of_le_of_lt (le_max_left ..) hr, hr'⟩⟩
  refine ⟨(c - 1) • x, ?_⟩
  have hm : Continuous (fun z : V n × V n => c * rad z.1) :=
    continuous_const.mul (continuous_rad.comp continuous_fst)
  have he : Continuous (fun z : V n × V n => rad (z.2 - (c - 1) • z.1)) :=
    continuous_rad.comp (continuous_snd.sub (continuous_fst.const_smul (c - 1)))
  have h₁ : a < c * rad x - rad ((c - 1) • x - (c - 1) • x) := by
    rw [sub_self, rad_zero, sub_zero]
    exact hx'.1
  have h₂ : c * rad x + rad ((c - 1) • x - (c - 1) • x) < b := by
    rw [sub_self, rad_zero, add_zero]
    exact hx'.2
  filter_upwards [((hm.sub he).tendsto (x, (c - 1) • x)).eventually (lt_mem_nhds h₁),
    ((hm.add he).tendsto (x, (c - 1) • x)).eventually (gt_mem_nhds h₂)]
    with z h₁' h₂' hz t ht using radial_step hc hz h₁' h₂' ht

theorem closure_rad_preimage_Ioo (ha : a ≠ 0) (hb : 0 < b) (hab : a < b) :
    closure ((rad (n := n)) ⁻¹' Ioo a b) = rad ⁻¹' Icc a b := by
  refine Subset.antisymm (closure_minimal (preimage_mono Ioo_subset_Icc_self)
    (isClosed_Icc.preimage continuous_rad)) ?_
  intro x hx
  obtain ⟨v, hv⟩ := radial_cone ha hb hab hx
  have h : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := x)).add
        (ht.smul (tendsto_const_nhds (x := v)))
  exact mem_closure_of_tendsto h (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) (hv.self_of_nhds hx))

end Euclidean

namespace Constraint
open Extensions

private theorem cone_ball {D : Set (V 3)} {x v : V 3}
    (h : ∀ᶠ z : V 3 × V 3 in 𝓝 (x, v), z.1 ∈ D → ∀ t ∈ Ioc (0 : ℝ) 1, z.1 + t • z.2 ∈ D) :
    ∃ r > 0, ∀ y ∈ D, dist x y < r →
      ∀ t ∈ Ioc (0 : ℝ) 1, Metric.ball (y + t • v) (t * r) ⊆ D := by
  obtain ⟨r, hr, hv⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, hr, ?_⟩
  intro y hy hd t ht z hz
  let w := t⁻¹ • (z - (y + t • v)) + v
  have hw : dist w v < r := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [dist_add_self_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
    exact (inv_mul_lt_iff₀ ht.1).mpr hz
  have hprod : dist (y, w) (x, v) < r := by
    rw [Prod.dist_eq]
    exact max_lt ((dist_comm y x).symm ▸ hd) hw
  have he : y + t • w = z := by
    rw [show w = _ + v from rfl, smul_add, smul_inv_smul₀ ht.1.ne']
    abel
  rw [← he]
  exact hv hprod hy t ht

open PDE

theorem coneFamily_copies {D : Set (V 3)}
    (hs : ∀ x ∈ D, ‖x‖ < 1 / 2)
    (hc : IsCompact D)
    (h : ∀ x ∈ D, ∃ v, ∀ᶠ z : V 3 × V 3 in 𝓝 (x, v),
      z.1 ∈ D → ∀ t ∈ Ioc (0 : ℝ) 1, z.1 + t • z.2 ∈ D) :
    ConeFamily {copies D} where
  closed := by rintro _ rfl; exact isClosed_copies hc
  periodic := by rintro _ rfl; exact isPeriodicSet_copies D
  cone := by
    intro x
    suffices ∃ v, ∀ᶠ z : V 3 × V 3 in 𝓝 (x, v),
        z.1 ∈ copies D → ∀ t ∈ Ioc (0 : ℝ) 1, z.1 + t • z.2 ∈ copies D by
      obtain ⟨v, hv⟩ := this
      obtain ⟨r, hr, hv⟩ := cone_ball hv
      exact ⟨r, hr, v, by rintro _ rfl; exact hv⟩
    by_cases hx : x ∈ copies D
    · obtain ⟨n, hn⟩ := hx
      obtain ⟨v, hv⟩ := h _ hn
      refine ⟨v, ?_⟩
      filter_upwards [((continuous_fst.add continuous_const).prodMk continuous_snd |>.tendsto
        (x, v)).eventually hv,
        (continuous_fst.tendsto _).eventually (reduce_eventuallyEq (hs _ hn))]
        with z hz he hmem t ht
      have hz' := he ▸ (mem_copies_iff hs).mp hmem
      exact ⟨n, by rw [add_right_comm]; exact hz hz' t ht⟩
    · refine ⟨0, ?_⟩
      filter_upwards [(continuous_fst.tendsto _).eventually
        ((isClosed_copies hc).isOpen_compl.eventually_mem hx)] with z hz hm
      exact False.elim (hz hm)

/-- One witness for the periodic repair region, if the region has a dense connected core. -/
theorem adjWitness_copies {Λ : ℝ} {D core U : Set (V 3)} {w : Pair}
    (ho : core ⊆ interior D) (hc : IsPreconnected core) (hd : D ⊆ closure core)
    (hU : U.Nonempty) (hopen : IsOpen U) (hsub : U ⊆ core)
    (hw : ∀ y, AdjKernel Λ w y U → EqOn y 0 U) :
    AdjWitness Λ w (copies D) := by
  let b := D ∩ interior (copies D)
  have hb : core ⊆ b := ho.trans
    (subset_inter interior_subset (interior_mono (subset_copies D)))
  have hU' := hsub.trans hb
  have hb' : IsPreconnected b := hc.subset_closure hb (inter_subset_left.trans hd)
  intro x hx
  obtain ⟨n, hn⟩ := interior_subset hx
  have hn' : x + latt n ∈ b := ⟨hn, ((isPeriodicSet_copies D).interior x n).mpr hx⟩
  refine ⟨n, U, hU'.trans inter_subset_right, hopen, ?_, hw⟩
  exact hU.mono (subset_inter Subset.rfl (hU'.trans
    (hb'.subset_connectedComponentIn hn' inter_subset_right)))

/-- Periodic closed shell; take `a < 0` for a solid ball. -/
def shell (a b : ℝ) : Set (V 3) := copies (rad ⁻¹' Icc a b)

variable {a b : ℝ}

theorem isPeriodic_shell (a b : ℝ) : IsPeriodic (fun x => x ∈ shell a b) :=
  fun x n => propext (isPeriodicSet_copies _ x n)

private theorem shell_norm_lt (hb : b < 1 / 2) (x : V 3) (hx : rad x ∈ Icc a b) :
    ‖x‖ < 1 / 2 := (norm_le_rad x).trans_lt (hx.2.trans_lt hb)

theorem mem_shell_iff (hb : b < 1 / 2) {x : V 3} :
    x ∈ shell a b ↔ rad (reduce x) ∈ Icc a b :=
  mem_copies_iff (shell_norm_lt hb)

theorem mem_shell_iff_of_lt (hb : b < 1 / 2) {x : V 3} (hx : rad x < 1 / 2) :
    x ∈ shell a b ↔ rad x ∈ Icc a b := by
  rw [mem_shell_iff hb, reduce_eq ((norm_le_rad x).trans_lt hx)]

theorem coneFamily_shell (ha : a ≠ 0) (hb : 0 < b) (hb' : b < 1 / 2) (hab : a < b) :
    ConeFamily {shell a b} := by
  apply coneFamily_copies (shell_norm_lt hb')
  · exact (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ hx => hx.2)
  · intro x hx
    obtain ⟨v, hv⟩ := radial_cone ha hb hab hx
    exact ⟨v, hv.mono fun _ hz h t ht => Ioo_subset_Icc_self (hz h t ht)⟩

theorem adjWitness_shell {Λ : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hab : a < b)
    {w : Pair} {U : Set (V 3)}
    (hU : U.Nonempty) (hopen : IsOpen U) (hsub : U ⊆ rad ⁻¹' Ioo a b)
    (hw : ∀ y, AdjKernel Λ w y U → EqOn y 0 U) :
    AdjWitness Λ w (shell a b) :=
  adjWitness_copies
    (interior_maximal (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage continuous_rad))
    (isPreconnected_Ioo.preimage_rad (by decide))
    (closure_rad_preimage_Ioo ha hb hab).ge hU hopen hsub hw

/-! ## Smooth cutoffs and compression -/

variable {χ : V 3 → ℝ}

structure DiskCutoff (a b : ℝ) (χ : V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ χ
  range : ∀ x, χ x ∈ Icc 0 1
  one : ∀ x, rad x ≤ a → ∀ᶠ y in 𝓝 x, χ y = 1
  zero : ∀ x, b ≤ rad x → ∀ᶠ y in 𝓝 x, χ y = 0

theorem exists_diskCutoff (hab : a < b) : ∃ χ, DiskCutoff a b χ := by
  have hd : Disjoint ((rad (n := 3)) ⁻¹' Iic a) (rad ⁻¹' Ici b) :=
    disjoint_left.mpr fun _ hlo hhi => hab.not_ge (le_trans hhi hlo)
  obtain ⟨χ, hc, hr, h1, h0⟩ := exists_contDiff_cutoff_of_isClosed
    (isClosed_Iic.preimage continuous_rad) (isClosed_Ici.preimage continuous_rad) hd
  exact ⟨χ, hc, hr, fun x (hx : x ∈ rad ⁻¹' Iic a) =>
    h1.filter_mono (nhds_le_nhdsSet hx),
    fun x (hx : x ∈ rad ⁻¹' Ici b) => h0.filter_mono (nhds_le_nhdsSet hx)⟩

theorem DiskCutoff.contDiff_periodize (h : DiskCutoff a b χ) (hb : b < 1 / 2) :
    ContDiff ℝ ∞ (periodize χ) :=
  PDE.contDiff_periodize h.cd hb fun x hx =>
    (h.zero x (hx.le.trans (norm_le_rad x))).self_of_nhds

structure DiskCompression (a b : ℝ) (p : V 3 → V 3) : Prop where
  cd : ContDiff ℝ ∞ p
  per : IsPeriodic p
  range : ∀ x, rad (p x) < b
  eq : ∀ x, rad x ≤ a → p =ᶠ[𝓝 x] id

theorem exists_diskCompression (hab : a < b) (hb : 0 < b) (hb' : b < 1 / 2) :
    ∃ p, DiskCompression a b p := by
  obtain ⟨χ, h⟩ := exists_diskCutoff hab
  let f (x : V 3) := χ x • x
  have hz (x : V 3) (hx : b ≤ rad x) : f x = 0 := by
    unfold f
    rw [(h.zero x hx).self_of_nhds, zero_smul]
  refine ⟨periodize f, ?_, isPeriodic_periodize f, ?_, ?_⟩
  · exact contDiff_periodize (h.cd.smul contDiff_id) hb'
      fun x hx => hz x (hx.le.trans (norm_le_rad x))
  · intro x
    rw [periodize]
    generalize reduce x = y
    rcases le_or_gt b (rad y) with hy | hy
    · rwa [hz y hy, rad_zero]
    · unfold f
      rw [rad_smul, abs_of_nonneg (h.range y).1]
      exact (mul_le_of_le_one_left (rad_nonneg y) (h.range y).2).trans_lt hy
  · intro x hx
    have hx' := (norm_le_rad x).trans_lt ((hx.trans_lt hab).trans hb')
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx'),
      h.one x hx] with y hy hy'
    rw [periodize_eq f hy]
    change χ y • y = y
    rw [hy', one_smul]

end Constraint

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
