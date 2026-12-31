module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Lag
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Frame.Path
import OAI.LieTheory.Langlands.Ops
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.TimeGroup.Test
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Oscillation center

For each nonzero frame vector some smooth function detects motion at
the identity, by separation with bump functions and the mean value
theorem. Choose one function working for the whole finite frame.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

structure Spot (F : Frame G) where
  θ : TimeGroup G → ℝ
  χ : TimeGroup G → ℝ
  τ : TimeGroup G → ℝ
  smoothθ : Smooth θ
  smoothχ : Smooth χ
  smoothτ : Smooth τ
  detects (j) : F.v j ≠ 0 → F.left j θ 1 ≠ 0
  sign (j x r) : 0 < χ x → 0 < χ r → 0 ≤ F.right j θ x * F.left j θ r
  mask (x) : χ x ∈ Icc 0 1
  time (x) : τ x ∈ Icc 0 1
  center : ∀ᶠ x in 𝓝 1, χ x = 1 ∧ τ x = 1
  localize : Function.support τ ⊆ slab G
  time_l (j x s) : τ (x * F.path j s) = τ x
  time_r (j x s) : τ (F.path j s * x) = τ x

variable (F : Frame G)

private theorem detect_one (j : Fin F.n) (ne : F.v j ≠ 0) :
    ∃ f : TimeGroup G → ℝ, Smooth f ∧ F.left j f 1 ≠ 0 := by
  by_contra! h
  apply ne
  rw [← F.V_eq_zero]
  apply LieAlg.eq_of_exp_smul
  intro t
  rw [smul_zero, LieAlg.exp_zero, ← F.path_exp]
  by_contra k
  obtain ⟨f,hf,-,s,-,o⟩ := exists_smooth_tsupport_local
    (isOpen_compl_singleton.mem_nhds (show 1 ∈ ({F.path j t} : Set (TimeGroup G))ᶜ from Ne.symm k))
  have hd x : F.left j f x = 0 := by
    have d := h _ (hf.comp_mul_left x)
    simpa [Frame.left] using d
  let g u := f (F.path j u)
  have d u : HasDerivAt g 0 u := by
    have a := F.left_has hf j (F.path j u)
    simp only [hd,← F.path_add] at a
    exact (hasDerivAt_iff_isLittleO_nhds_zero).mpr (by
      simpa [g] using hasDerivAt_iff_isLittleO_nhds_zero.mp a)
  have eq := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0
  have e : f 1 = 1 := o.self_of_nhds
  have nz : g t ≠ 0 := eq.symm ▸ (show g 0 ≠ 0 by simp [g,e])
  exact (s (subset_tsupport _ nz)) rfl

private theorem detect (s : Finset (Fin F.n)) (ne : ∀ j ∈ s, F.v j ≠ 0) :
    ∃ f : TimeGroup G → ℝ, Smooth f ∧ ∀ j ∈ s, F.left j f 1 ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, isC_const (c := (0 : ℝ)), by simp⟩
  | insert j s _ ih =>
    obtain ⟨f,hf,e⟩ := ih (fun k hk => ne k (Finset.mem_insert_of_mem hk))
    by_cases z : F.left j f 1 = 0
    swap
    · refine ⟨f,hf,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|l
      · exact z
      · exact e k l
    obtain ⟨g,hg,d⟩ := detect_one F j (ne j (Finset.mem_insert_self ..))
    have ev : ∀ᶠ a : ℝ in 𝓝 0, ∀ k, k ∈ s → F.left k f 1 + a*F.left k g 1 ≠ 0 := by
      rw [eventually_all]
      intro k
      by_cases l : k ∈ s
      · have ct : Continuous (fun a => F.left k f 1 + a*F.left k g 1) := by fun_prop
        exact (ct.continuousAt.eventually_ne (by simpa using e k l)).mono
          (fun _ h _ => h)
      · exact .of_forall fun _ h => (l h).elim
    obtain ⟨a,h,ha⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
      self_mem_nhdsWithin).exists
    refine ⟨fun x => f x + a*g x,hf.add (isC_const.mul hg),?_⟩
    intro k hk
    have eq := ((F.left_has hf k 1).add ((F.left_has hg k 1).const_mul a)).deriv
    apply ne_of_eq_of_ne eq
    rcases Finset.mem_insert.mp hk with rfl|l
    · rw [z,zero_add]; exact mul_ne_zero (show 0 < a from ha).ne' d
    · exact h k l

theorem exists_spot : Nonempty (Spot F) := by
  classical
  obtain ⟨θ,hθ,d⟩ := detect F (Finset.univ.filter (fun j => F.v j ≠ 0))
    (fun _ h => (Finset.mem_filter.mp h).2)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at d
  have ev : ∀ᶠ p : TimeGroup G × TimeGroup G in 𝓝 (1,1), ∀ j,
      0 ≤ F.right j θ p.1 * F.left j θ p.2 := by
    rw [eventually_all]
    intro j
    by_cases z : F.v j = 0
    · exact .of_forall (fun p => by rw [F.left_eq hθ,(F.V_eq_zero j).mpr z,map_zero,mul_zero])
    · have ct := ((F.right_con hθ j).comp continuous_fst).mul
        ((F.left_con hθ j).comp continuous_snd)
      have pos : 0 < F.right j θ 1 * F.left j θ 1 := by
        rw [F.right_one]
        exact mul_self_pos.mpr (d j z)
      exact ct.continuousAt.eventually (le_mem_nhds pos)
  obtain ⟨U,u,V,v,k⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨χ,hχ,-,s,m,b⟩ := exists_smooth_tsupport_local (inter_mem u v)
  let g (t : ℝ) := Real.smoothTransition (2-2*t^2)
  let τ (x : TimeGroup G) := g x.1.toAdd
  refine ⟨{
    θ := θ
    χ := χ
    τ := τ
    smoothθ := hθ
    smoothχ := hχ
    smoothτ := smooth_time.postcomp (Real.smoothTransition.contDiff.comp (by fun_prop))
    detects := d
    sign := fun j x r p q => k (show (x,r) ∈ _ from
      ⟨(s (subset_tsupport χ p.ne')).1,(s (subset_tsupport χ q.ne')).2⟩) j
    mask := m
    time := fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    center := ?_
    localize := ?_
    time_l := fun j x t => by simp [τ,Frame.path]
    time_r := fun j x t => by simp [τ,Frame.path] }⟩
  · have c : Continuous (fun x : TimeGroup G => 2-2*x.1.toAdd^2) := by fun_prop
    have l : (1:ℝ) < 2-2*(1 : TimeGroup G).1.toAdd^2 := by norm_num
    filter_upwards [b,c.continuousAt.eventually (le_mem_nhds l)] with x hx e
    exact ⟨hx,Real.smoothTransition.one_of_one_le e⟩
  · intro x hx
    have p : 0 < 2-2*x.1.toAdd^2 := lt_of_not_ge (fun h => hx
      (Real.smoothTransition.zero_of_nonpos h))
    exact ⟨by nlinarith,by nlinarith⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
