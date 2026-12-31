module

public import OAI.AlgebraicGeometry.Langlands.CFF.View
public import OAI.NumberTheory.Langlands.Study.StudyAlgebra
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Off-center, affinoid functions are approximable by rational functions of the line -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine NumberTheory.Langlands.Study Polynomial

namespace View

variable {Γ : Frame K S A} (V : View Γ R)

def E (f : F) (x : K) : K := (V.D.branch V.m.rep x).eval f

structure Patch (w : Place k F) (U : Set K) : Prop where
  box : ∀ x ∈ U, pt x ∈ V.c.box.set
  bound : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ x ∈ U, V.D.r w (pt x) ≤ s

theorem eval_point (f : affine (S : Set (Place k F))) {x} (hx : pt x ∈ V.c.box.set) :
    V.point x (Γ.eval f) = V.E f x := by
  rw [Γ.eval_branch, V.branch_point hx]
  rfl

namespace Patch

variable {V} {w : Place k F} {U : Set K} (h : V.Patch w U)
include h

section
omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

theorem lt {x} (hx : x ∈ U) : V.D.r w (pt x) < 1 :=
  let ⟨_, _, hs, h⟩ := h.bound; (h x hx).trans_lt hs

theorem dir {x} (hx : x ∈ U) : V.D.dir x = w := V.D.dir_eq.mpr (h.lt hx)

theorem w_eq {x} (hx : x ∈ U) : (V.D.branch V.m.rep x).w = w := by
  rw [V.D.w_branch, h.dir hx]

theorem lower (hw : w ∈ S) {x} (hx : x ∈ U) : V.c.r w ≤ V.D.r w (pt x) :=
  V.c.mem_box.mp (h.box _ hx) w hw

theorem norm_E {f} (hf : f ≠ 0) {x} (hx : x ∈ U) :
    ‖V.E f x‖ = V.D.r w (pt x) ^ w.ord f := by
  rw [E, Branch.norm_eval _ hf, V.D.param_branch, h.dir hx, h.w_eq hx]

theorem lower_E {f} (hf : f ≠ 0) (ho : w ∈ S ∨ w.ord f = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, c ≤ ‖V.E f x‖ := by
  rcases ho with hw | ho
  · have hp := V.c.pos _ hw
    rcases le_total 0 (w.ord f) with hn | hn
    · refine ⟨_, zpow_pos hp (w.ord f), fun x hx => ?_⟩
      rw [h.norm_E hf hx]
      exact zpow_le_zpow_left₀ hn hp.le (h.lower hw hx)
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      rw [h.norm_E hf hx]
      exact one_le_zpow_of_nonpos₀ (hp.trans_le (h.lower hw hx)) (h.lt hx).le hn
  · exact ⟨1, zero_lt_one, fun x hx => by rw [h.norm_E hf hx, ho, zpow_zero]⟩

theorem branch_pos (hw : w ∈ S) {x} (hx : x ∈ U) :
    0 < (V.D.branch V.m.rep x).paramNorm := by
  rw [V.D.param_branch, h.dir hx]
  exact (V.c.pos _ hw).trans_le (h.lower hw hx)

theorem dist_jet (f : w.ring) (n : ℕ) {x} (hx : x ∈ U) :
    dist (V.E f x) (aeval (V.D.t w x) (w.jet n f)) ≤ V.D.r w (pt x) ^ n := by
  obtain rfl := h.w_eq hx
  have hl := (V.D.branch V.m.rep x).dist_jet f n
  rw [show ‖(V.D.branch V.m.rep x).coord‖ = _ from V.D.param_branch V.m.rep x,
    V.D.coord_branch, h.dir hx] at hl
  rw [E, Branch.eval_coe]
  exact hl

variable {L : Subalgebra K (K → K)} (hL : id ∈ L)
include hL

theorem perf_t : PerfOn L U (V.D.t w) := by
  by_cases hw : w = V.D.pole
  · have eq : V.D.t w = id⁻¹ := by ext; rw [Fan.t, ite_eq_left hw]; rfl
    rw [eq]
    subst w
    refine (perfOn_mem hL).inv zero_lt_one (fun x hx => ?_)
    simpa using (V.D.r_pole_lt.mp (h.lt hx)).le
  · have eq : V.D.t w = id - algebraMap K _ (V.D.c w) := by
      ext; rw [Fan.t, ite_eq_right hw]; rfl
    rw [eq]
    exact perfOn_mem (sub_mem hL (L.algebraMap_mem _))

theorem perf_poly (P : k[X]) :
    PerfOn L U (fun x => aeval (V.D.t w x) P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp_rw [aeval_C]
    exact perfOn_mem (L.algebraMap_mem _)
  | add _ _ hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    conv => enter [3, x]; rw [map_mul, aeval_X]
    exact ih.mul (h.perf_t hL)

theorem approx_ring (f : w.ring) : ApproxOn L U (V.E f) := by
  obtain ⟨s, hs, hs', hub⟩ := h.bound
  intro ε he
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').eventually
    (gt_mem_nhds he)).exists
  refine ⟨_, h.perf_poly hL (w.jet n f), fun x hx => (h.dist_jet f n hx).trans ?_⟩
  exact (pow_le_pow_left₀ (V.D.r_nonneg ..) (hub _ hx) n).trans hn.le

theorem approx_E {f} (hf : w ∈ S ∨ f ∈ w.ring) : ApproxOn L U (V.E f) := by
  by_cases hf' : f ∈ w.ring
  · exact h.approx_ring hL ⟨_, hf'⟩
  have hw := hf.resolve_right hf'
  have hn : f ≠ 0 := fun he => hf' (he ▸ zero_mem _)
  obtain ⟨_, hc, hl⟩ := h.lower_E (inv_ne_zero hn) (.inl hw)
  refine ((h.approx_ring hL ⟨_, (w.valuation f).resolve_left hf'⟩).inv hc hl).congr
    (fun x hx => ?_)
  have hp := h.branch_pos hw hx
  rw [Pi.inv_apply, E, E, ← Branch.evalField_apply _ hp, ← Branch.evalField_apply _ hp]
  rw [map_inv₀, inv_inv]

end

variable {L : Subalgebra K (K → K)} (hL : id ∈ L)
include hL

theorem approx_eval (f : affine (S : Set (Place k F))) :
    ApproxOn L U (fun x => V.point x (Γ.eval f)) :=
  (h.approx_E hL (or_iff_not_imp_left.mpr (mem_affine.mp f.2 _))).congr
    fun _ hx => (V.eval_point f (h.box _ hx)).symm

end Patch

theorem norm_point_le (a) (x) : ‖V.point x a‖ ≤ ‖a‖ := (Berk.pt (V.point x)).le_norm a

theorem approx_all {U : Set K} {L : Subalgebra K (K → K)}
    (h : ∀ f, ApproxOn L U (fun x => V.point x (Γ.eval f))) (a : A) :
    ApproxOn L U (fun x => V.point x a) := by
  intro ε he
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp (V.m.dense a) ε he
  have aux : ∀ y ∈ Γ.alg, ApproxOn L U (fun x => V.point x y) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem _ hy => obtain ⟨_, rfl⟩ := hy; exact h _
    | algebraMap c =>
      simp_rw [AlgHom.commutes]
      exact (perfOn_mem (L.algebraMap_mem c)).approx
    | add _ _ _ _ hu hv => simp_rw [map_add]; exact hu.add hv
    | mul _ _ _ _ hu hv =>
      simp_rw [map_mul]
      exact hu.mul hv ⟨_, fun _ _ => V.norm_point_le ..⟩ ⟨_, fun _ _ => V.norm_point_le ..⟩
  obtain ⟨g, hg, hg'⟩ := aux b hb ε he
  refine ⟨g, hg, fun x hx => (dist_triangle_max _ (V.point x b) _).trans
    (max_le ?_ (hg' x hx))⟩
  rw [dist_eq_norm_sub, ← map_sub]
  exact (V.norm_point_le _ _).trans (by rw [← dist_eq_norm_sub]; exact hd.le)

end View

end OAI.AlgebraicGeometry.Langlands.CFF
