module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Format
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Polynomial

/-!
# Character rank test
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank

open Filter Topology
open Nat (Primes)

variable {ι : Type} [Fintype ι] {p : Primes}
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  {F : Type} [NontriviallyNormedField F]

open scoped Classical
open IsUltrametricDist

variable {d : ℕ}

lemma fills [FiniteDimensional ℚ_[p] R] {a : Fin d → R}
    (ha : Submodule.span ℚ_[p] (Set.range a) = ⊤)
    {x : (Fin d → ℕ) → Rˣ} (hx : ∀ t, ↑(x t) = grid a t) :
    closure (Set.range x) ∈ 𝓝 1 := by
  let L := Fintype.linearCombination ℚ_[p] a
  have cl := L.continuous_of_finiteDimensional
  have op := L.isOpenMap_of_finiteDimensional (LinearMap.range_eq_top.mp
    ((Fintype.range_linearCombination ..).trans ha))
  let S := Units.val '' Set.range x
  have dr : DenseRange (Pi.map fun _ : Fin d => (Nat.cast : ℕ → ℤ_[p])) :=
    DenseRange.piMap (fun _ => PadicInt.denseRange_natCast)
  have loc (t : Fin d → ℤ_[p]) : 1 + L (fun i => t i) ∈ closure S := by
    induction t using dr.induction_on with
    | hp => exact isClosed_closure.preimage (by fun_prop)
    | ih t =>
      refine subset_closure ⟨x t,Set.mem_range_self _,?_⟩
      simp [hx,grid,L,Fintype.linearCombination_apply, Pi.map,Algebra.smul_def]
  have near : ∀ᶠ z in 𝓝 (0:R), 1 + z ∈ closure S := by
    have h := op.map_nhds_eq (cl.continuousAt (x:=0))
    rw [map_zero] at h
    rw [← h, eventually_map]
    filter_upwards [Metric.closedBall_mem_nhds 0 one_pos] with t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    exact loc (fun i => ⟨t i,(norm_le_pi_norm t i).trans ht⟩)
  have : CompleteSpace R := FiniteDimensional.complete ℚ_[p] R
  rw [Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image]
  have c : Tendsto (fun u : Rˣ => (u:R) - 1) (𝓝 1) (𝓝 0) := by
    simpa [Pi.sub_def] using
      (Units.continuous_val.sub continuous_const (g:=fun _ => (1:R))).tendsto (1:Rˣ)
  filter_upwards [c.eventually near] with u hu
  rw [add_sub_cancel] at hu
  exact hu

section
variable [NormOneClass R] [IsUltrametricDist R]

lemma small [CompleteSpace R] {P : Rˣ → Prop} (h : ∀ᶠ x in 𝓝 1, P x) :
    ∃ S : Submonoid Rˣ, (∀ᶠ x in 𝓝 1, x ∈ S) ∧ ∀ x ∈ S, P x := by
  have hh : ∀ᶠ x in 𝓝 (1:R), ∀ y : Rˣ, ↑y = x → P y := by
    have e := Units.isOpenEmbedding_val.map_nhds_eq (1:Rˣ)
    rw [Units.val_one] at e
    rw [← e, eventually_map]
    exact h.mono fun x hx y ey => by rw [Units.ext ey]; exact hx
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_ball.eventually_iff.mp hh
  let d := min r 1
  have dp : 0 < d := lt_min rp one_pos
  let S : Submonoid Rˣ :=
    { carrier := {x | ‖(x:R) - 1‖ < d}
      one_mem' := by simpa
      mul_mem' := by
        intro x y hx hy
        have nx : ‖(x:R)‖ = 1 :=
          (rigid (lt_of_lt_of_le hx (by rw [norm_one]; exact min_le_right ..))).trans norm_one
        change ‖(x:R)*(y:R) - 1‖ < d
        rw [show _ - 1 = (x:R) * ((y:R) - 1) + ((x:R) - 1) from by ring]
        exact (norm_add_le_max ..).trans_lt
          (max_lt ((norm_mul_le ..).trans_lt (by rw [nx, one_mul]; exact hy)) hx) }
  refine ⟨S, ?_, fun x hx => hr ?_ x rfl⟩
  · have hv := Units.continuous_val.tendsto (1:Rˣ)
    rw [Units.val_one] at hv
    filter_upwards [hv (Metric.ball_mem_nhds _ dp)] with x hx
    exact show ‖(x:R) - 1‖ < d by rw [← dist_eq_norm]; exact hx
  · rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hx (min_le_left ..)

lemma extract [CompleteSpace R] [CharZero F] {f : ι → Rˣ →* Fˣ}
    {D : ℕ} {P : Index ι D → ℤ} (hp : P ≠ 0)
    (h : ∀ᶠ x in 𝓝 1, value P (fun i => (f i x : F)) = 0) :
    ∃ b : ι → ℤ, b ≠ 0 ∧ ∀ᶠ x in 𝓝 1, ∏ i, f i x ^ b i = 1 := by
  obtain ⟨S,nS,hS⟩ := small h
  let ch (b : Index ι D) : S →* F :=
    { toFun := fun x => ∏ i, (f i x.val:F) ^ (b i).val
      map_one' := by simp
      map_mul' := by intros; simp [mul_pow, Finset.prod_mul_distrib] }
  have ni : ¬ Function.Injective ch := by
    intro inj
    have li := (linearIndependent_monoidHom S F).comp ch inj
    apply hp
    funext b
    suffices (P b : F) = 0 by simpa using this
    refine Fintype.linearIndependent_iff.mp li (fun b => (P b:F)) ?_ b
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact hS x.val x.property
  obtain ⟨b,c,e,ne⟩ := Function.not_injective_iff.mp ni
  refine ⟨fun i => (b i).val - (c i).val, ?_, nS.mono fun x hx => ?_⟩
  · intro eq
    apply ne
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp (congrFun eq i)))
  · simp only [zpow_sub, zpow_natCast, ← div_eq_mul_inv, Finset.prod_div_distrib, div_eq_one]
    ext
    simpa [ch] using DFunLike.congr_fun e (⟨x,hx⟩:S)

variable {a : Fin d → R} {ε : ℝ}

omit [NormedAlgebra ℚ_[p] R] [NormOneClass R] in
lemma grid_small (ep : 0 < ε) (h : ∀ i, ‖a i‖ ≤ ε * q p)
    (t : Fin d → ℕ) : ‖grid a t - 1‖ ≤ ε := by
  rw [grid, add_sub_cancel_left]
  refine norm_sum_le_of_forall_le_of_nonneg ep.le (fun i _ => ?_)
  rw [← nsmul_eq_mul]
  have le : ‖a i‖ ≤ ε := (h i).trans (mul_le_of_le_one_right ep.le (qs p).le)
  generalize t i = n
  induction n with
  | zero => simpa using ep.le
  | succ n ih =>
    rw [succ_nsmul]
    exact (norm_add_le_max ..).trans (max_le ih le)

omit [NormedAlgebra ℚ_[p] R] [NormOneClass R] in
lemma grid_jet (ep : 0 < ε) (h : ∀ i, ‖a i‖ ≤ ε * q p)
    (t : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    Jet p n ε (fun m => grid a (Function.update t i m) - 1) := by
  cases n
  · exact fun m => grid_small ep h _
  refine ⟨fun m => grid_small ep h _, ?_⟩
  convert Jet.const (h i) using 1
  ext m
  simp only [step, grid, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [add_mul]
  · intro j _ hj
    simp [hj]
  · simp

end

/-- Arithmetic character dependence on an identity neighbourhood.
The hypothesis tests on a family of small d-dimensional grids: here
`d + 1` counts the characters. -/
public theorem Testing.dependent [NormOneClass R] [IsUltrametricDist R]
    [FiniteDimensional ℚ_[p] R] [NormedAlgebra ℚ_[p] F] [LocalFld F]
    {h : F →+* ℂ} {f : ι → Rˣ →* Fˣ} {d : ℕ}
    (ht : Testing p h f d) (cf : ∀ i, Continuous (f i))
    (hd : Fintype.card ι = d + 1) :
    ∃ b : ι → ℤ, b ≠ 0 ∧ ∀ᶠ x in 𝓝 1, ∏ i, f i x ^ b i = 1 := by
  have := FiniteDimensional.complete ℚ_[p] R
  obtain ⟨ε,se,c⟩ := choose_radius p f cf
  obtain ⟨a,C,span,sa,test⟩ := ht (2*(d+2)+2) _ (mul_pos se.pos (qp p))
  let x (t : Fin d → ℕ) := (se.unit _ (grid_small se.pos sa t)).unit
  have hx (t) : ↑(x t) = grid a t := rfl
  let y t i := (f i (x t):F)
  have hy (t i) : ‖y t i‖ ≤ 1 := by
    have l := c i 0 (x t) (by rw [pow_zero, mul_one]; exact grid_small se.pos sa t)
    have m := norm_add_le_max (y t i - 1) 1
    rw [sub_add_cancel, norm_one] at m
    exact m.trans (max_le (by simpa using l) le_rfl)
  have jet (t j n i) : Jet p n 1 (fun m => y (Function.update t j m) i) :=
    Jet.uncenter (Control.jet (k:=0) se (c i)
      (by rw [pow_zero, mul_one]; exact grid_jet se.pos sa t j n)) (by simp)
  have batch : ∀ᶠ T in atTop, ∀ t, (∀ i, t i ≤ T) →
      Batch (fun i => h (y t i)) (2*(d+2)+2) T C := by
    filter_upwards [test] with T ht t small
    obtain ⟨z,hz,g⟩ := ht t small
    rw [show z = x t from Units.ext hz] at g
    exact g
  obtain ⟨D,P,hP,hz⟩ := grid_relation h y hd hy jet C batch
  have : CharZero F := ⟨fun _ _ e => by simpa using congrArg h e⟩
  apply extract hP
  have closed : IsClosed {z | value P (fun i => (f i z : F)) = 0} :=
    isClosed_eq (by unfold value; fun_prop) continuous_const
  apply mem_of_superset (fills span hx)
  exact closure_minimal (by rintro _ ⟨t,rfl⟩; exact hz t) closed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank
