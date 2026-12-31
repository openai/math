module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Clipping sliced metrics

In the reduced variables there is a smooth cutoff into good values
agreeing with identity near any prescribed closed set of good values.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.EAlg

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

def unit : V 4 := Pi.single 0 1

/-- Lower the 00 entry. -/
def lower (s : ℝ) (g : M) : M :=
  g - (s * (1 + (g 0 0)^2)) • vecMulVec unit unit

/-- Once the time vector is timelike we can interpolate to Minkowski. -/
def blend (t : ℝ) (g : M) : M :=
  (1-t) • g + t • eta 4

variable {g : M} {s t : ℝ}

theorem lower_sliced (hg : Sliced g) (hs : 0 ≤ s) : Sliced (lower s g) := by
  have hv : (vecMulVec unit unit).IsSymm := by ext i j; exact mul_comm _ _
  refine sliced_of_pos (hg.isSymm.sub (hv.smul _)) (u := sliceNormal g) ?_ ?_
  · rw [lower, sub_bil, smul_bil, hg.sliceNormal_unit, bil_vecMulVec]
    exact sub_neg_of_lt (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0)
      (mul_nonneg (by positivity) (mul_self_nonneg _)))
  · intro v hv hn
    have he : unit ⬝ᵥ v = 0 := by simp [unit, hv]
    rw [lower, sub_bil, smul_bil, bil_vecMulVec, he, zero_mul, mul_zero, sub_zero]
    exact hg.bil_pos hv hn

theorem lower_one (g : M) : bil (lower 1 g) unit unit < 0 := by
  rw [lower, sub_bil, smul_bil, bil_vecMulVec, unit, bil_single]
  simp only [single_dotProduct, Pi.single_eq_same, one_mul, mul_one]
  linarith [sq_nonneg (2 * g 0 0 - 1)]

theorem blend_sliced (hg : Sliced g) (hn : bil g unit unit < 0)
    (ht : 0 < t) (ht' : t ≤ 1) : Sliced (blend t g) := by
  refine sliced_of_pos ((hg.isSymm.smul _).add ((isSymm_eta _).smul _)) (u := unit) ?_ ?_
  · rw [blend, add_bil, smul_bil, smul_bil]
    have h : bil (eta 4) unit unit < 0 := by rw [unit, bil_single, eta_zero]; norm_num
    exact add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hn.le)
      (mul_neg_of_pos_of_neg ht h)
  · intro v hv hz
    rw [blend, add_bil, smul_bil, smul_bil]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') (hg.bil_pos hv hz).le)
      (mul_pos ht ((sliced_eta _).bil_pos hv hz))

theorem homotopy_cd {s t : G → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun q => blend (t q) (lower (s q) (decode q))) := by
  have hd : ContDiff ℝ ∞ decode :=
    contDiff_iff_contDiffAt.mpr fun _ => decode_cd contDiffAt_id
  have he : ContDiff ℝ ∞ (fun q => decode q 0 0) :=
    (entryLinearMap ℝ ℝ (0 : Fin 4) (0 : Fin 4)).toContinuousLinearMap.contDiff.comp hd
  have hl := hd.sub ((hs.mul (contDiff_const (c := (1:ℝ)) |>.add (he.pow 2))).smul
    (contDiff_const (c := vecMulVec unit unit)))
  exact ((contDiff_const.sub ht).smul hl).add (ht.smul contDiff_const)

theorem clip_inside {K O : Set G} (hc : IsClosed K) (ho : IsOpen O)
    (hs : K ⊆ O) (hg : ∀ q ∈ O, Good q) :
    ∃ f : G → G, ContDiff ℝ ∞ f ∧ (∀ q ∈ K, f =ᶠ[𝓝 q] id) ∧
      (∀ q, Good (f q)) ∧ ∀ q ∉ O, f q = encode (eta 4) := by
  obtain ⟨t, ht, tb, t1, t0⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    ho.isClosed_compl hc hs.disjoint_compl_left
  have hd : Disjoint (tsupport t) K := disjoint_right.mpr fun q hq =>
    notMem_tsupport_iff_eventuallyEq.mpr (t0.filter_mono (nhds_le_nhdsSet hq))
  obtain ⟨s, hsc, sb, s1, s0⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (isClosed_tsupport _) hc hd
  let g := fun q => blend (t q) (lower (s q) (decode q))
  have he q (hq : q ∉ O) : g q = eta 4 := by
    have e : t q = 1 := (t1.filter_mono (nhds_le_nhdsSet (show q ∈ Oᶜ from hq))).self_of_nhds
    simp [g, e, blend]
  have hsli q : Sliced (g q) := by
    by_cases hq : q ∈ O
    · have hl := lower_sliced ((sliced_decode q).mpr (hg q hq)) (sb q).1
      rcases (tb q).1.eq_or_lt with hz | hp
      · simpa [g, blend, hz.symm]
      · have hs : q ∈ tsupport t := subset_tsupport _ hp.ne'
        have e : s q = 1 := (s1.filter_mono (nhds_le_nhdsSet hs)).self_of_nhds
        exact blend_sliced hl (by rw [e]; exact lower_one _) hp (tb q).2
    · rw [he q hq]
      exact sliced_eta _
  refine ⟨fun q => encode (g q), ?_, ?_, fun _ => good_encode (hsli _),
    fun _ h => congrArg encode (he _ h)⟩
  · exact contDiff_iff_contDiffAt.mpr fun _ =>
      encode_cd (homotopy_cd hsc ht).contDiffAt (hsli _)
  · intro q hq
    filter_upwards [(s0.and t0).filter_mono (nhds_le_nhdsSet hq), ho.mem_nhds (hs hq)] with y hy hy'
    simp [g, blend, lower, hy.1, hy.2, encode_decode (hg _ hy')]

public theorem clip_closed {K : Set G} (hc : IsClosed K) (hg : ∀ q ∈ K, Good q) :
    ∃ f : G → G, ContDiff ℝ ∞ f ∧ (∀ q ∈ K, f =ᶠ[𝓝 q] id) ∧ ∀ q, Good (f q) := by
  obtain ⟨f, cd, he, hg, _⟩ := clip_inside hc isOpen_good (fun _ => hg _) (fun _ h => h)
  exact ⟨f, cd, he, hg⟩

public theorem clip_compact {K} (hc : IsCompact K) (hg : ∀ u ∈ K, Good u) :
    ∃ f : G → G, ContDiff ℝ ∞ f ∧
      (∀ u ∈ K, f =ᶠ[𝓝 u] id) ∧ IsCompact (Set.range f) ∧ ∀ v, Good (f v) := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball 0
  obtain ⟨f, cd, he, hg, out⟩ := clip_inside hc.isClosed
    (isOpen_good.inter Metric.isOpen_ball)
    (subset_inter (fun _ => hg _) hr) (fun _ h => h.1)
  refine ⟨f, cd, he, ?_, hg⟩
  let B := Metric.closedBall (0 : G) r
  have h : (f '' Bᶜ).Finite :=
    (finite_singleton _).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_singleton_iff.mpr
        (out x (fun h => hx (Metric.ball_subset_closedBall h.2))))
  rw [← image_univ, ← union_compl_self B, image_union]
  exact ((isCompact_closedBall ..).image cd.continuous).union h.isCompact

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
