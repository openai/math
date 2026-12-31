module

public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
public import OAI.NumberTheory.Langlands.KernelRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI

/-! Section laws extended to diagonal constraints for noncompact profiles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac RankMetric

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {X Y : C} {ι : Type*} {l : Filter ι}
  {U : Sb X} {V : Sb Y} {f : ι → Sb X} {g : ι → Sb Y}

lemma tendsto_tRight (h : Tendsto f l (𝓝 U)) :
    Tendsto (fun i => (tRight Y).sub (f i)) l (𝓝 ((tRight Y).sub U)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  replace h := h.mul_const (len C Y)
  rw [zero_mul] at h
  refine h.congr fun i => ?_
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← (tRight_exact Y).sub_sup,
    ← (tRight_exact Y).sub_inf, rk_tRight_sub, rk_tRight_sub, sub_mul]

lemma tendsto_tLeft (h : Tendsto g l (𝓝 V)) :
    Tendsto (fun i => (tLeft X).sub (g i)) l (𝓝 ((tLeft X).sub V)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  replace h := h.const_mul (len C X)
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← (tLeft_exact X).sub_sup,
    ← (tLeft_exact X).sub_inf, rk_tLeft_sub, rk_tLeft_sub, mul_sub]

lemma tendsto_boxPlus (hf : Tendsto f l (𝓝 U)) (hg : Tendsto g l (𝓝 V)) :
    Tendsto (fun i => (f i).boxPlus (g i)) l (𝓝 (U.boxPlus V)) :=
  (tendsto_tRight hf).sup_nhds (tendsto_tLeft hg)

end OAI.NumberTheory.Langlands.Sb

namespace OAI.NumberTheory.Langlands.LProfile

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Rectangle in an interaction (cf. `Profile.Rect`). -/
def Rect (P a b : LProfile G) : Prop :=
  ∀ ⦃x y⦄, 0 < a x → 0 < b y →
    a x + b y / scale (x * y⁻¹) ≤ P (x * y⁻¹)

lemma Rect.trunc {P a b : LProfile G} (hr : P.Rect a b) (T : ℝ) :
    (P.trunc (T + T)).Rect (a.trunc T) (b.trunc T) := by
  intro x y
  simp only [trunc_apply]
  split
  next hx =>
    split
    next hy =>
      have hs : |(x * y⁻¹).1.toAdd| < T + T := by
        simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv]
        exact (abs_add_le ..).trans_lt (add_lt_add hx (by rwa [abs_neg]))
      rw [ite_eq_left hs]
      exact fun h h' => hr h h'
    next => simp
  next => simp

end OAI.NumberTheory.Langlands.LProfile

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

/-- Assumptions for the basic volume geometry. -/
structure Valid (t : VTape R G) : Prop where
  ranks : t.k.RankLaws
  act : t.s.Action
  sect : t.k.SectionLaws t.s
  pair : t.k.PairLaws t.k t.s

theorem valid [KernelAPI]
    {R : Arith} [Arith.Ambient R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {t : VTape R G} {m : ℝ}
    (h : t.k.Good t.s m) : t.Valid :=
  ⟨h.toRankLaws, h.sample.action, h.sectionLaws, h.pair h⟩

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h

lemma mult_pos : 0 < t.k.mult := h.ranks.source.mult_pos

variable {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (P Q : LProfile G)
include hv

lemma neutral : (t.k.T v).Neutral := h.ranks.source.neutral hv

lemma rk_kernel : rk (t.kernel v P) = t.k.mult * max (v - P.mass) 0 :=
  t.rk_kernel h.ranks hv P

lemma kernel_zero : t.kernel v 0 = ⊤ := t.kernel_zero h.ranks hv

lemma kernel_anti : Antitone (t.kernel v) := t.kernel_anti h.ranks hv

lemma core_kernel : t.s.Core (t.k.T v) (t.kernel v P) :=
  h.act.core_iInf (h.neutral hv) (fun _ => h.sect.core_ker hv _)

lemma act_kernel (z : TimeGroup G) :
    t.s.act (t.k.T v) z (t.kernel v P) = t.kernel v (P.right z) := by
  refine (eq_of_le_of_rk_ge ?_ ?_).symm
  · rw [kernel.eq_1 t v P, h.act.act_iInf (h.neutral hv) (fun _ => h.sect.core_ker hv _)]
    refine le_iInf fun T => ?_
    rw [h.sect.act_ker hv]
    have eqn : t.kernel v ((P.clip T).right z) = t.k.ker v ((P.trunc T).right z) :=
      t.kernel_ofProfile h.ranks hv ((P.trunc T).right z) ((P.clip T).right z).lower
    rw [← eqn]
    exact h.kernel_anti hv fun x => P.clip_le T (x * z⁻¹)
  · rw [h.act.rk_act (h.core_kernel hv P), h.rk_kernel hv, h.rk_kernel hv, LProfile.mass_right]

include hu

lemma clear_diagonal : ((t.k.T v).tensor (t.k.T u)).Clear (t.diagonal v u P) :=
  h.sect.clear_sections hu (h.core_kernel hv P)

lemma diagonal_anti : Antitone (t.diagonal v u) :=
  fun _ _ hp => h.sect.sections_mono hu (h.core_kernel hv _) (h.core_kernel hv _)
    (h.kernel_anti hv hp)

lemma diagonal_zero : t.diagonal v u 0 = ⊤ := by
  rw [diagonal, h.kernel_zero hv, h.sect.sections_top hu (h.neutral hv)]

lemma diagonal_sup : t.diagonal v u (P ⊔ Q) = t.diagonal v u P ⊓ t.diagonal v u Q := by
  rw [diagonal, t.kernel_sup h.ranks hv]
  exact h.sect.sections_inf hu (h.core_kernel hv P) (h.core_kernel hv Q)

lemma diagonal_eq_iInf :
    t.diagonal v u P = ⨅ T, t.k.diagonal t.k t.s v u (P.trunc T) :=
  h.sect.sections_iInf hu (h.neutral hv) (fun _ => h.sect.core_ker hv _)

lemma diagonal_rev :
    t.diagonal v u P = (tBraid _ _).hom.pull (t.diagonal u v P.rev) := by
  rw [h.diagonal_eq_iInf hv hu, h.diagonal_eq_iInf hu hv,
    (tBraid (t.k.T v).gen (t.k.T u).gen).hom.gc.u_iInf]
  refine iInf_congr fun T => ?_
  rw [LProfile.trunc_rev]
  exact h.pair.diagonal_dual hv hu (P.trunc_lower T)

open scoped RankMetric

lemma diagonal_masked {P a b : LProfile G} (hr : P.Rect a b) (M N : LProfile G) :
    t.diagonal v u P ⊓ (t.kernel v M).tensor (t.kernel u N) ≤
      (t.kernel v (M + a)).boxPlus (t.kernel u (N + b)) := by
  apply ge_of_tendsto' (Sb.tendsto_boxPlus
    (t.tendsto_ker h.ranks hv (M + a)) (t.tendsto_ker h.ranks hu (N + b)))
  intro T
  rw [LProfile.trunc_add, LProfile.trunc_add]
  apply le_trans _ (h.pair.masked hv hu (hr.trunc T) (M.trunc T) (N.trunc T))
  rw [h.diagonal_eq_iInf hv hu]
  refine inf_le_inf (iInf_le _ (T + T)) ?_
  exact Sb.tensor_mono (iInf_le _ T) (iInf_le _ T)

lemma diagonal_le {P a b : LProfile G} (hr : P.Rect a b) :
    t.diagonal v u P ≤ (t.kernel v a).boxPlus (t.kernel u b) := by
  simpa [h.kernel_zero hv, h.kernel_zero hu] using h.diagonal_masked hv hu hr 0 0

lemma tendsto_diagonal {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {P : LProfile G} {F : ι → LProfile G} (hf : Monotone F) (hle : ∀ i, F i ≤ P)
    (hm : Tendsto (fun i => (F i).mass) atTop (𝓝 P.mass)) :
    Tendsto (fun i => t.diagonal v u (F i)) atTop (𝓝 (t.diagonal v u P)) := by
  have he : t.kernel v P = ⨅ i, t.kernel v (F i) :=
    tendsto_nhds_unique
      (t.tendsto_kernel h.ranks hv P hm (Eventually.of_forall fun i => Or.inl (hle i)))
      (tendsto_atTop_iInf ((h.kernel_anti hv).comp_monotone hf))
  rw [diagonal.eq_1 t v u P, he, h.sect.sections_iInf hu (h.neutral hv)
    (fun i => h.core_kernel hv (F i))]
  exact tendsto_atTop_iInf ((h.diagonal_anti hv hu).comp_monotone hf)

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
