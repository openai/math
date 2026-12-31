module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderSign
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.FlatRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll

-- internal

/-!
# Exterior locality for the sign equation

Exterior regularity and smallness through Weyl operators with
standard symbol bounds. Split by a cutoff: local part controlled by
exterior bounds, remainder a `sandwich` with disjoint cutoffs and
hence smoothing by the PDO calculus.

Also unwrapping torus trapping to a single ball.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Wave.HF
open Torus PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {A : Set (X d)} {ι κ : Type} [Fintype ι] [Fintype κ]
  {m j k : ℝ} {a : ℋ (Symb d (Matrix κ ι ℂ))}

@[expose] def spatial [DecidableEq ι] (χ : X d → ℂ) : Symb d (EndMat ι) :=
  fun z => χ z.1 • (1 : EndMat ι)

theorem s_spatial_scalar (P : Plan d) {χ : X d → ℂ} (hχ : Test χ) :
    P.S 0 1 (fun z => χ z.1) := /-impl-/
  s_space P hχ.per (fun _ _ => hχ.reg.contDiffAt)

theorem s_spatial (P : Plan d) [DecidableEq ι] {χ : X d → ℂ} (hχ : Test χ) :
    P.S 0 1 (spatial (ι := ι) χ) := /-impl-/ by
  simpa using! (s_spatial_scalar P hχ).smul (Plan.S.const (1 : EndMat ι))

theorem opM_spatial [DecidableEq ι] (τ : ℝ) (χ : X d → ℂ) :
    opM τ (spatial (ι := ι) χ) = localize χ := /-impl-/
  funext (opM_space_diag τ χ)

theorem localize_bound {χ : X d → ℂ} (hχ : Test χ) (j : ℝ) :
    ∃ C, (H d ι).Op j (H d ι) j (localize χ) C := /-impl-/ by
  classical
  simpa [opM_spatial, Ev.const_iff] using opM_std_bound (s_spatial (ι := ι) plan hχ) 0 j

-- begin internal

open Set Filter Topology

section
variable [DecidableEq κ]
variable {χ ψ φ : X d → ℂ}

private def lhs (χ : X d → ℂ) (a : Symb d (Matrix κ ι ℂ)) :=
  compM (1/2) (spatial χ) a

private theorem s_lhs (ha : plan.S m 1 a) (hχ : Test χ) :
    plan.S m 1 (lhs χ a) := by
  simpa only [lhs, zero_add, one_mul] using! (s_spatial plan hχ).compM ha (1/2)

private theorem op_lhs (ha : plan.S m 1 a) (hχ : Test χ)
    {u : ℋ (V d ι)} (hu : Ev ((H d ι).Has j u)) :
    Ev (opM (1/2) (lhs χ a) u = localize χ (opM (1/2) a u)) := by
  simpa only [opM_spatial] using! (s_spatial plan hχ).opM_compM ha (1/2) (has_plan hu)

private theorem spatial_flat (z : ℋ (X d × X d)) (h : Ev (z.1 ∉ tsupport χ)) :
    plan.Flat (spatial (ι := κ) χ) z := by
  apply Plan.Flat.of_zero
  refine h.mono fun hz => ?_
  filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)]
    with x (hx : χ x.1 = 0)
  simp [spatial, hx]

variable [DecidableEq ι]

private def sandwich (χ ψ : X d → ℂ) (a : Symb d (Matrix κ ι ℂ)) :=
  compM (1/2) (lhs χ a) (spatial ψ)

private theorem sandwich_flat (ha : plan.S m 1 a) (hχ : Test χ) (hψ : Test ψ)
    (hd : Disjoint (tsupport χ) (tsupport ψ)) :
    ∀ k, plan.S k 1 (sandwich χ ψ a) := by
  have h := s_lhs ha hχ
  have g := s_spatial (ι := ι) plan hψ
  refine (Plan.flat_all_iff (h.compM g (1/2)).per).mp fun z => ?_
  by_cases hz : Ev (z.1 ∈ tsupport χ)
  · exact h.compM_flat_right g _ (spatial_flat z (hz.mono fun hz => disjoint_left.mp hd hz))
  · exact h.compM_flat_left g _
      ((s_spatial plan hχ).compM_flat_left ha _ (spatial_flat z (Ev.not_iff.mpr hz)))

private theorem spatial_has (hψ : Test ψ) {u : ℋ (V d ι)} (hu : Ev ((H d ι).Has j u)) :
    Ev ((H d ι).Has j (opM (1/2) (spatial ψ) u)) := by
  obtain ⟨_, h⟩ := localize_bound (ι := ι) hψ j
  simp only [opM_spatial]
  exact hu.mono fun hu => h.has hu

private theorem op_split (ha : plan.S m 1 a) (hχ : Test χ) (hφ : Test φ) (hψ : Test ψ)
    (e : φ + ψ = 1) {u : ℋ (V d ι)} (hu : Ev ((H d ι).Has j u)) :
    Ev (opM (1/2) (lhs χ a) (localize φ u) + opM (1/2) (sandwich χ ψ a) u =
      localize χ (opM (1/2) a u)) := by
  have e' : spatial (ι := ι) φ + spatial ψ = 1 := by
    funext z
    simp [spatial, ← add_smul, show φ z.1 + ψ z.1 = 1 from congrFun e z.1]
  have h := s_lhs ha hχ
  have g := s_spatial (ι := ι) plan hψ
  unfold sandwich
  evt [h.opM_compM g (1/2) (has_plan hu),
    h.opM_add (1/2) (has_plan (spatial_has hφ hu)) (has_plan (spatial_has hψ hu)),
    (s_spatial plan hφ).opM_add_left g (1/2) (has_plan hu),
    op_lhs ha hχ hu] with h₁ h₂ h₃ h₄
  rw [← opM_spatial (1/2) φ, h₁, ← h₂, ← h₃, e', opM_one, h₄]

private theorem cut (hχ : Test χ) (hd : Disjoint (tsupport χ) (closure (cell A))) :
    ∃ φ ψ, φ + ψ = 1 ∧ Test φ ∧ Test ψ ∧
      Disjoint (tsupport φ) (closure (cell A)) ∧ Disjoint (tsupport χ) (tsupport ψ) := by
  let T := (closure (cell A))ᶜ
  have e : cell T = T :=
    Per.cell_eq (fun x k => congrArg Not ((per_cell A).closure x k)) isClosed_closure.isOpen_compl
  have h : tsupport χ ⊆ cell T := by rw [e]; exact disjoint_left.mp hd
  obtain ⟨g, hg, hs, hg1⟩ := exists_test_cutoff hχ.per.tsupport (isClosed_tsupport _) h
  obtain ⟨f, hf, hs', hf1⟩ := exists_test_cutoff hg.per.tsupport (isClosed_tsupport _) hs
  rw [e] at hs'
  refine ⟨f, 1 - f, by abel, hf, (Test.const 1).sub hf, disjoint_left.mpr hs', disjoint_left.mpr ?_⟩
  intro x hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [hg.continuous.continuousAt.eventually_ne (by rw [hg1 x hx]; exact one_ne_zero)]
    with y hy
  simp [hf1 y (subset_tsupport _ hy)]
end

-- end internal

/-- Transfer of exterior smallness (assuming global smallness at
some level). -/
theorem ext_small_opM {u : ℋ (V d ι)}
    (ha : plan.S m 1 a) (hu : Small (H d ι) j u)
    (he : ∀ χ, Test χ → Disjoint (tsupport χ) (closure (cell A)) →
      Small (H d ι) k (localize χ u))
    (χ) (hχ : Test χ) (hd : Disjoint (tsupport χ) (closure (cell A))) :
    Small (H d κ) (k-m) (localize χ (opM (1/2) a u)) := /-impl-/ by
  classical
  obtain ⟨φ, ψ, e, hφ, hψ, ho, hs⟩ := cut hχ hd
  have h := (he φ hφ ho).opM (s_lhs ha hχ) (1/2)
  have g := hu.opM (sandwich_flat ha hχ hψ hs (j-(k-m))) (1/2)
  rw [sub_sub_cancel] at g
  exact (h.add g).congr (op_split ha hχ hφ hψ e hu.weak.has)

/-- Transfer of exterior regularity (assuming global regularity
at some level). -/
theorem Exterior.op {I J : Set ℝ} {u : ℝ → V d ι} {a : ℝ → Symb d (Matrix κ ι ℂ)}
    (he : Exterior A k u I)
    (hJ : IsOpen J) (hIJ : I ⊆ J)
    (ha : plan.TS (clock J (Ev.all hJ)) 0 m 1 a)
    (hu : (H d ι).ContOn j u I) :
    Exterior A (k-m) (fun t => opM (1/2) (a t) (u t)) I := /-impl-/ by
  intro χ hχ hd
  classical
  obtain ⟨φ, ψ, e, hφ, hψ, ho, hs⟩ := cut hχ hd
  let T := clock J (Ev.all hJ)
  have h : plan.TS T 0 m 1 (fun t => lhs χ (a t)) := by
    simpa only [zero_add, one_mul] using! (s_spatial plan hχ).ts.compM ha (1/2)
  have g : plan.TS T 0 (j-(k-m)) 1 (fun t => sandwich χ ψ (a t)) := by
    refine Plan.TS.base (fun t ht => sandwich_flat (ha.eval t ht) hχ hψ hs _) ?_
    refine ((h.compM (s_spatial plan hψ).ts (1/2)).time 0 (by simp)).mono fun p z => ?_
    exact fun t ht => (p z t ht).continuousAt.continuousWithinAt
  have e₁ := Ev.const_iff.mp (h.opM_contOn (1/2) (Ev.all fun ht => hIJ ht) (Ev.all (he φ hφ ho)))
  have e₂ := Ev.const_iff.mp (g.opM_contOn (1/2) (Ev.all fun ht => hIJ ht) (Ev.all hu))
  rw [sub_sub_cancel] at e₂
  refine (e₁.add e₂).congr fun t ht => Eq.symm ?_
  exact Ev.const_iff.mp (op_split (ha.eval t (Ev.all (hIJ ht))) hχ hφ hψ e (Ev.all (hu.has ht)))

end Wave.HF
end

open Set Torus Cyl

/-! ## Trapping in one ball -/

theorem Cyl.singleBall {I : Set ℝ} (hI : IsPreconnected I)
    {x : ℝ → X 3} (hx : ContinuousOn x I) (h : ∀ t ∈ I, x t ∈ closure (cell (ball 1))) :
    ∃ k, ∀ t ∈ I, x t + step k ∈ ball 1 := /-impl-/ by
  rcases I.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨0, fun _ ht => ht.elim⟩
  have ho t ht : x t ∈ orbit (ball 1) :=
    closure_minimal (orbit_mono interior_subset) (isClosed_orbit (ball_compact 1)) (h t ht)
  obtain ⟨k, hk⟩ := ho s hs
  let f (t : ℝ) := ‖x t + step k‖
  have hf : ContinuousOn f I := (hx.add continuousOn_const).norm
  have hn {y} (hy : y ∈ ball 1) : ‖y‖ ≤ 1 := (norm_le_len y).trans hy
  have hπ : 1.5 < Real.pi := lt_of_lt_of_le (by norm_num) Real.two_le_pi
  have pin t (ht : t ∈ I) (hf : f t ≤ 1.5) : x t + step k ∈ ball 1 := by
    rw [← orbit_inter_cube (s := ball 1) (fun _ hy =>
      mem_cube_of_lt ((hn hy).trans_lt (lt_trans (by norm_num) hπ)))]
    exact ⟨(per_orbit _).mem (ho t ht) k, mem_cube_of_lt (hf.trans_lt hπ)⟩
  refine ⟨k, fun t ht => pin t ht ?_⟩
  by_contra! hb
  obtain ⟨u, hu, he⟩ := hI.intermediate_value hs ht hf (show 1.5 ∈ Icc (f s) (f t)
    from ⟨(hn hk).trans (by norm_num), hb.le⟩)
  exact (by norm_num : ¬(1.5:ℝ) ≤ 1) (he ▸ (show f u ≤ 1 from hn (pin u hu he.le)))

namespace Wave.HF.Flow

open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Flow 3 ι}

/-- To rule out polynomial growth on trapped rays, enough to
consider rays in a single ball. -/
theorem noPoly_ball (hr : F.Reg 1 univ) {L j : ℝ}
    (h : ∀ z : Ray.Phase 3, z.2 ≠ 0 → (∀ t, (F.ray 0 t z).1 ∈ ball 1) →
      ∀ x (C : ℝ), (∀ n : ℤ, ‖(F.wt j 0 (n * L) z).mulVec x‖ ≤ C * (1 + |(n : ℝ)|)) →
        x = 0) :
    F.NoPoly (ball 1) L j := /-impl-/ by
  rintro z ⟨hz, ht⟩ x C hc
  have hu (t : ℝ) : uIcc 0 t ⊆ (univ : Set ℝ) := subset_univ _
  obtain ⟨k, hk⟩ := singleBall isPreconnected_univ (x := fun t => (F.ray 0 t z).1)
    (fun t _ => (hr.ray_deriv le_rfl (hu t) hz).continuousAt.fst.continuousWithinAt)
    (fun t _ => ht t)
  apply h (z.1 + step k, z.2) hz _ x C
  · intro n
    rw [show F.wt j 0 _ (z.1 + step k, z.2) = F.wt j 0 (n*L) z from
      (hr.cos_wt le_rfl (hu _) j).per _ hz z.1 k]
    exact hc n
  · intro t
    rw [hr.ray_per le_rfl (hu t) hz k]
    exact hk t (mem_univ _)

end Wave.HF.Flow

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
