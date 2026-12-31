module

public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.Calculus.JetBounds.Derivative

/-!
# Composition differences

FTC gives jet bounds for differences along a smooth path (`jetAt_path`).
Application to composition along a line segment gives:

* `Calculus.JetBounds.JetBoundOn.comp_sub`, `Calculus.JetBounds.JetBoundOn.comp_rem`: Lipschitz and quadratic remainder estimates
* `djet_mean_of_deriv`: mean value inequality for jets

The core estimate subtracts an arbitrary linearization and is used for both
the Lipschitz bound and the quadratic remainder bound.
-/

open OAI.Analysis.Calculus.JointSpatial
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

open _root_.MeasureTheory

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k : ℕ} {σ r s A B : ℝ} {x : E}

/-- FTC jet bound along a smooth path. -/
theorem jetAt_path (f f' : ℝ → E → F)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (t, x), HasDerivAt (fun s => f s p.2) (f' p.1 p.2) p.1)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ k (Function.uncurry f') (t, x))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, JetBoundAt k σ r (f' t) x A)
    (hend : ContDiffAt ℝ k (fun y => f 1 y - f 0 y) x) :
    JetBoundAt k σ r (fun y => f 1 y - f 0 y) x A := by
  rw [← uIcc_of_le zero_le_one] at hd hc ha
  obtain ⟨V, hV, hcx⟩ := compact_joint_cx isCompact_uIcc hc
  -- Work in a Banach space for the fundamental theorem of calculus.
  suffices ∀ {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H],
      (F →ₗᵢ[ℝ] H) → JetBoundAt k σ r (fun y => f 1 y - f 0 y) x A from
    this UniformSpace.Completion.toComplₗᵢ
  intro H _ _ _ L
  let M := L.toContinuousLinearMap
  have hm : SpatialContDiffOn k (fun t y => M (f' t y)) (uIcc 0 1 ×ˢ V) := hcx.postcomp M M.contDiff
  have hint := SpatialContDiffOn.jetAt_interval_const hm (σ := σ) (r := r) (A := A) hV (fun t ht =>
    (ha t ht).map_of_le_one M
      L.norm_toContinuousLinearMap_le)
  rw [sub_zero, abs_one, one_mul] at hint
  refine ⟨hend, ?_⟩
  rw [← jetNorm_map_isometry L hend]
  refine (hint.congr ?_).le
  filter_upwards [compact_tube isCompact_uIcc hd, hV] with y hy hy'
  rw [map_sub]
  have hc' : ContinuousOn (fun t => M (f' t y)) (uIcc 0 1) :=
    hm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hy'⟩)
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => M (f t y))
    (fun t ht => M.hasFDerivAt.comp_hasDerivAt t (hy t ht))
    (hc'.intervalIntegrable)

open AffineMap

section Line

variable {f g : E → F} {t : ℝ}

theorem contDiffAt_line (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => lineMap (f y) (g y) t) x := by
  simp_rw [lineMap_apply_module]
  exact (hf.const_smul _).add (hg.const_smul _)

theorem contDiffAt_line_joint (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun p => lineMap (f p.2) (g p.2) p.1) (t, x) := by
  simp_rw [lineMap_apply_module]
  exact ((contDiffAt_const.sub contDiffAt_fst).smul (hf.comp _ contDiffAt_snd)).add
    (contDiffAt_fst.smul (hg.comp _ contDiffAt_snd))

theorem jetSeminorm_line (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (ht : t ∈ Icc (0 : ℝ) 1) (hf' : jetSeminorm k σ r f x ≤ s) (hg' : jetSeminorm k σ r g x ≤ s) :
    jetSeminorm k σ r (fun y => lineMap (f y) (g y) t) x ≤ s := by
  simp_rw [lineMap_apply_module]
  refine (jetSeminorm_add (hf.const_smul (1 - t)) (hg.const_smul t)).trans ?_
  rw [jetSeminorm_const_smul _ hf, jetSeminorm_const_smul _ hg,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hg' ht.1)).trans (by ring_nf; exact le_rfl)

end Line

section First

variable {a b : E → F} {g : F → G}

theorem jetAt_comp_sub_core {L : E → F →L[ℝ] G} (hL : ContDiffAt ℝ k L x)
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (hg : ∀ z ∈ segment ℝ (a x) (b x), ContDiffAt ℝ (k + 1 : ℕ) g z)
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, JetBoundAt k σ r
        (fun y => fderiv ℝ g (lineMap (a y) (b y) t) - L y) x A)
    (hd : jetNorm k σ r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k σ r (fun y => g (b y) - g (a y) - L y (b y - a y)) x (A * B) := by
  let c t y := lineMap (a y) (b y) (t : ℝ)
  have hc (t : ℝ) : ContDiffAt ℝ k (Function.uncurry c) (t, x) :=
    contDiffAt_line_joint ha hb
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, c t x ∈ segment ℝ (a x) (b x) :=
    fun _ ht => lineMap_mem_segment ℝ _ _ ht
  let u t y := g (c t y) - L y (c t y)
  suffices H : JetBoundAt k σ r (fun y => u 1 y - u 0 y) x (A * B) by
    refine H.congr (Eventually.of_forall fun y => ?_)
    simp [u, c]
    abel
  refine jetAt_path u (fun t y => (fderiv ℝ g (c t y) - L y) (b y - a y)) ?_ ?_ ?_ ?_
  · intro t ht
    filter_upwards [(hc t).continuousAt.eventually ((hg _ (hs t ht)).eventually (by simp))]
      with p hp
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hasDerivAt_lineMap).sub
      ((L p.2).hasFDerivAt.comp_hasDerivAt _ hasDerivAt_lineMap)
  · intro t ht
    have h : ContDiffAt ℝ k (fderiv ℝ g) (Function.uncurry c (t, x)) :=
      (hg _ (hs t ht)).fderiv_right (by simp)
    exact ((h.comp (t, x) (hc t)).sub (hL.comp (t, x) contDiffAt_snd)).clm_apply
      ((hb.sub ha).comp (t, x) contDiffAt_snd)
  · intro t ht
    exact (hg' t ht).clm_apply ⟨hb.sub ha, hd⟩
  · have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ k (u t) x :=
      have hc' : ContDiffAt ℝ k (c t) x := contDiffAt_line ha hb
      (((hg _ (hs t ht)).of_le (by exact_mod_cast Nat.le_succ _)).comp x hc').sub
        (hL.clm_apply hc')
    exact (h _ (by simp)).sub (h _ (by simp))

/-- Lipschitz estimate at jet level. -/
theorem jetAt_comp_sub_of_deriv
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (ha' : jetSeminorm k σ r a x ≤ s) (hb' : jetSeminorm k σ r b x ≤ s)
    (hg : ∀ z ∈ segment ℝ (a x) (b x), ContDiffAt ℝ (k + 1 : ℕ) g z)
    (hg' : JetBoundOn k σ s (fderiv ℝ g) (segment ℝ (a x) (b x)) A)
    (hd : jetNorm k σ r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k σ r (fun y => g (b y) - g (a y)) x (A * B) := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, JetBoundAt k σ r
      (fun y => fderiv ℝ g (lineMap (a y) (b y) t) - 0) x A := by
    intro t ht
    simp only [sub_zero]
    exact (hg' _ (lineMap_mem_segment ℝ _ _ ht)).comp' (f := fun y => lineMap (a y) (b y) t)
      (contDiffAt_line ha hb) (jetSeminorm_line ha hb ht ha' hb')
  simpa using jetAt_comp_sub_core (L := fun _ => 0) contDiffAt_const ha hb hg h hd

theorem JetBoundOn.comp_sub
    (hg : JetBoundOn (k + 1) σ s g (segment ℝ (a x) (b x)) A) (hs : 0 < s)
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (ha' : jetSeminorm k σ r a x ≤ s) (hb' : jetSeminorm k σ r b x ≤ s)
    (hd : jetNorm k σ r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k σ r (fun y => g (b y) - g (a y)) x
      ((k + 1 : ℝ) ^ max 1 σ / s * A * B) :=
  jetAt_comp_sub_of_deriv ha hb ha' hb' (fun _ => hg.smooth) (hg.fderiv hs) hd

end First

variable {a b : E → F} {g : F → G}

theorem jetAt_comp_rem_of_deriv
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (ha' : jetSeminorm k σ r a x ≤ s) (hb' : jetSeminorm k σ r b x ≤ s)
    (hg : ∀ z ∈ segment ℝ (a x) (b x), ContDiffAt ℝ (k + 2 : ℕ) g z)
    (hg' : JetBoundOn k σ s (fderiv ℝ (fderiv ℝ g)) (segment ℝ (a x) (b x)) A)
    (hd : jetNorm k σ r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k σ r (fun y => g (b y) - g (a y) - fderiv ℝ g (a y) (b y - a y)) x (A * B ^ 2) := by
  rw [sq, ← mul_assoc]
  refine jetAt_comp_sub_core ?_ ha hb
    (fun z hz => (hg z hz).of_le (Nat.cast_le.mpr (by omega))) ?_ hd
  · exact ((hg _ (left_mem_segment ..)).fderiv_right
      (by exact_mod_cast Nat.le_succ (k + 1))).comp x ha
  · intro t ht
    let c y := lineMap (a y) (b y) t
    have hs : segment ℝ (a x) (c x) ⊆ segment ℝ (a x) (b x) :=
      (convex_segment ..).segment_subset (left_mem_segment ..)
        (lineMap_mem_segment ℝ _ _ ht)
    refine jetAt_comp_sub_of_deriv (b := c) ha (contDiffAt_line ha hb) ha'
      (jetSeminorm_line ha hb ht ha' hb')
      (fun z hz => (hg z (hs hz)).fderiv_right (by norm_cast)) (hg'.subset hs) ?_
    simp only [c, lineMap_apply_module', add_sub_cancel_right]
    rw [jetNorm_const_smul _ (hb.sub ha), Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (jetNorm_nonneg ..) ht.2).trans hd

theorem JetBoundOn.comp_rem
    (hg : JetBoundOn (k + 2) σ s g (segment ℝ (a x) (b x)) A) (hs : 0 < s)
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (ha' : jetSeminorm k σ r a x ≤ s) (hb' : jetSeminorm k σ r b x ≤ s)
    (hd : jetNorm k σ r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k σ r (fun y => g (b y) - g (a y) - _root_.fderiv ℝ g (a y) (b y - a y)) x
      (((k + 2 : ℝ) ^ max 1 σ / s) ^ 2 * A * B ^ 2) := by
  refine jetAt_comp_rem_of_deriv ha hb ha' hb' (fun _ => hg.smooth)
    (((hg.fderiv hs).fderiv hs).weaken ?_) hd
  have hA := hg.nonneg ⟨_, left_mem_segment ..⟩
  push_cast
  rw [sq, ← mul_assoc]
  have : (k + 1 : ℝ) + 1 = k + 2 := by ring
  rw [this]
  gcongr
  norm_num

private theorem jetNorm_fderiv_unit {f : E → F} {S : Set E}
    (h : JetBoundOn (k + 1) 1 1 f S A) (hs : 2 ≤ s) {m : ℕ} (hm : k ≤ m) :
    JetBoundOn k 1 1 (fderiv ℝ f) S (s ^ m * A) := by
  intro x hx
  refine ((h x hx).fderiv zero_lt_one).weaken ?_
  rw [max_self, Real.rpow_one, div_one]
  apply mul_le_mul_of_nonneg_right _ (h x hx).nonneg
  exact (show (k : ℝ) + 1 ≤ 2 ^ k by exact_mod_cast (Nat.lt_two_pow_self (n := k))).trans
    ((pow_le_pow_right₀ one_le_two hm).trans (by gcongr))

theorem JetBoundOn.comp_sub_unit
    (hg : JetBoundOn (k + 1) 1 1 g (segment ℝ (a x) (b x)) A) (hs : 2 ≤ s)
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (ha' : jetSeminorm k 1 r a x ≤ s) (hb' : jetSeminorm k 1 r b x ≤ s)
    (hd : jetNorm k 1 r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k 1 r (fun y => g (b y) - g (a y)) x (s ^ (2 * k) * A * B) := by
  refine jetAt_comp_sub_of_deriv ha hb ha' hb' (fun _ => hg.smooth) ?_ hd
  simpa [two_mul, pow_add, mul_assoc] using (jetNorm_fderiv_unit hg hs le_rfl).scale
    (one_le_two.trans hs)

theorem JetBoundOn.comp_rem_unit
    (hg : JetBoundOn (k + 2) 1 1 g (segment ℝ (a x) (b x)) A) (hs : 2 ≤ s)
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (ha' : jetSeminorm k 1 r a x ≤ s) (hb' : jetSeminorm k 1 r b x ≤ s)
    (hd : jetNorm k 1 r (fun y => b y - a y) x ≤ B) :
    JetBoundAt k 1 r (fun y => g (b y) - g (a y) - _root_.fderiv ℝ g (a y) (b y - a y)) x
      (s ^ (3 * k + 2) * A * B ^ 2) := by
  refine jetAt_comp_rem_of_deriv ha hb ha' hb' (fun _ => hg.smooth) ?_ hd
  rw [show 3 * k + 2 = k + (k + 1) + (k + 1) by omega]
  simpa [pow_add, mul_assoc] using
    (jetNorm_fderiv_unit (jetNorm_fderiv_unit hg hs le_rfl) hs k.le_succ).scale (one_le_two.trans hs)

variable {p q : F}

/-- Mean value inequality in the jet norm. -/
theorem djet_mean_of_deriv
    (hg : ∀ z ∈ segment ℝ p q, ContDiffAt ℝ (k + 1 : ℕ) g z)
    (hg' : JetBoundOn k σ r (fderiv ℝ g) (segment ℝ p q) A) (hr : 0 ≤ r) :
    djet k σ r g q g p ≤ A * dist q p := by
  rw [djet_eq ((hg _ (right_mem_segment ..)).of_le (Nat.cast_le.mpr (Nat.le_succ k)))
    ((hg _ (left_mem_segment ..)).of_le (Nat.cast_le.mpr (Nat.le_succ k)))]
  have hc (a : F) : ContDiffAt ℝ k (fun y => a + y) 0 := contDiffAt_const.add contDiffAt_id
  have hs (a : F) : jetSeminorm k σ r (fun y => a + y) 0 ≤ r := by
    exact (jetSeminorm_shift (f := fun y => y)).le.trans (jetSeminorm_id_le hr)
  exact (jetAt_comp_sub_of_deriv (g := g) (A := A) (hc p) (hc q) (hs p) (hs q)
    (by simpa) (by simpa) (by simp [dist_eq_norm])).le

theorem JetBoundOn.djet_mean (hg : JetBoundOn (k + 1) σ r g (segment ℝ p q) A) (hr : 0 < r) :
    djet k σ r g q g p ≤ (k + 1 : ℝ) ^ max 1 σ / r * A * dist q p :=
  djet_mean_of_deriv (fun _ => hg.smooth) (hg.fderiv hr) hr.le

/-- Translation difference from one extra derivative. -/
theorem JetBoundOn.difference {f : E → F} (hj : JetBoundOn (k + 1) 1 1 f univ A) (x y : E) :
    JetBoundOn k 1 1 (fun z => f (x + z) - f (y + z)) univ ((k + 1) * A * dist x y) := by
  intro z _
  have s c := ((hj.shift c).order (Nat.le_succ k)).smooth (mem_univ z)
  refine ⟨(s _).sub (s _), ?_⟩
  rw [← djet_eq_sub (s _) (s _), djet_shift]
  exact ((hj.subset (subset_univ _)).djet_mean one_pos).trans (by simp)

end JetBounds

end

end OAI.Analysis.Calculus
