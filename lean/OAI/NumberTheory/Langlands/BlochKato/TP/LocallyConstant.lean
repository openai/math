module

public import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
public import Mathlib.Topology.Algebra.OpenSubgroup
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.LieAlg.LieExp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Gentle tests for seams locally constant in the group variable
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal
open Set Topology

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K]
variable {q : LieQuotient K}


omit [CompactSpace K] [MeasurableSpace K] in
/-- Exponential steps do not change colors through q. -/
lemma step_mem {U : OpenSubgroup K} (hq : q.kernel ≤ U.toSubgroup)
    {g : K} (X : LieAlg q.G) (hg : q.proj g = LieAlg.exp X) : g ∈ U := by
  let S := q.proj '' (U : Set K)
  have he : q.proj ⁻¹' S = U := by
    ext y
    constructor
    · rintro ⟨z, hz, h⟩
      have h' : z⁻¹ * y ∈ U := hq ((q.proj_eq_one _).mp (by simp [h]))
      simpa using U.mul_mem hz h'
    · exact fun hy ↦ ⟨y, hy, rfl⟩
  have hs : IsClopen S := q.isQuotientMap_proj.isClopen_preimage.mp
    (he.symm ▸ show IsClopen (U : Set K) from ⟨U.isClosed, U.isOpen⟩)
  have hall : LieAlg.exp ⁻¹' S = univ := (hs.preimage LieAlg.continuous_exp).eq_univ
    ⟨0, show LieAlg.exp 0 ∈ S from ⟨1, U.one_mem, by simp [LieAlg.exp_zero]⟩⟩
  change g ∈ (U : Set K)
  rw [← he, mem_preimage, hg]
  exact show X ∈ LieAlg.exp ⁻¹' S by rw [hall]; trivial

variable {U : OpenSubgroup K} {F : Profile K} {H L : ℝ}

omit [CompactSpace K] in
lemma EdgeShape.of_open (hq : q.kernel ≤ U.toSubgroup)
    (hf : ∀ t g h, h ∈ U → F (t,g*h) = F (t,g))
    (hl : 1 ≤ L) (hh : ∀ x, F x ≤ H)
    (hd : ∀ (t u : ℝ) g, |F (.ofAdd t, g) - F (.ofAdd u, g)| ≤ H * Real.exp L * |t - u|) :
    EdgeShape q H L F := by
  have hn := (F.nonneg 1).trans (hh 1)
  refine ⟨hn, hl, hh, fun x y X h ↦ ?_⟩
  change |F ((x*y).1, x.2*y.2) - _| ≤ _
  rw [hf _ _ _ (step_mem hq X h)]
  refine (hd (x*y).1.toAdd x.1.toAdd x.2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn (Real.exp_pos _).le)
  simp

open Multiplicative

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] in
private lemma compactFiber (F : Profile K) (g : K) :
    HasCompactSupport (fun t : ℝ ↦ F (ofAdd t, g)) :=
  .of_support_subset_isCompact (F.hasCompactSupport.image
    (show Continuous (fun z : TimeGroup K ↦ z.1.toAdd) by fun_prop))
    fun _ ht ↦ ⟨(_, g), subset_tsupport _ ht, rfl⟩

lemma GentleAt.of_open (hq : q.kernel ≤ U.toSubgroup)
    (hf : ∀ t g h, h ∈ U → F (t,g*h) = F (t,g))
    (hc : ∀ g, ContDiff ℝ 1 (fun t : ℝ ↦ F (ofAdd t, g))) :
    GentleAt q F := by
  choose C hC using fun g ↦ (hc g).lipschitzWith_of_hasCompactSupport
    (compactFiber F g) one_ne_zero
  obtain ⟨s, _, hs⟩ := (isCompact_univ (X := K)).elim_nhds_subcover
    (fun g ↦ (fun y ↦ g⁻¹ * y) ⁻¹' (U : Set K))
    (fun g _ ↦ (U.isOpen.preimage (by fun_prop)).mem_nhds (by simp))
  obtain ⟨h, hh⟩ := F.bdd
  refine (EdgeShape.of_open hq hf le_rfl (H := max h ↑(s.sup C))
    (fun x ↦ (show F x ≤ h by simpa only [Profile.norm_apply] using hh x).trans (le_max_left ..)) ?_).gentleAt
  intro t u g
  obtain ⟨x, hx, hxg⟩ := mem_iUnion₂.mp (hs (mem_univ g))
  have he (t) : F (t, g) = F (t, x) := by simpa using hf t x (x⁻¹ * g) hxg
  rw [he, he]
  refine (show _ ≤ (C x) * |t-u| from (hC x).dist_le_mul t u).trans ?_
  gcongr
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by simp)))
  exact le_trans (NNReal.coe_le_coe.mpr (Finset.le_sup hx)) (le_max_right ..)

lemma Gentle.of_open [T2Space K] (U : OpenSubgroup K)
    (hf : ∀ t g h, h ∈ U → F (t,g*h) = F (t,g))
    (hc : ∀ g, ContDiff ℝ 1 (fun t : ℝ ↦ F (ofAdd t, g))) : Gentle F := by
  obtain ⟨q, hq⟩ := LieQuotient.exists_kernel_subset (U.isOpen.mem_nhds U.one_mem)
  exact (GentleAt.of_open (q := q) hq hf hc).gentle

end OAI.NumberTheory.Langlands.BlochKato.TP
