module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Turn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Weight

/-!
Growth condition forces cuspidality. Finish the finite-orbit argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

namespace Round

variable {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a)
variable {N : ℕ}

private theorem radial (z : ℍ) : let r := ‖qParam 1 z‖
    r < 1 ∧ r / (1-r)^2 ≤ 1/z.im^2 := by
  let u := Real.exp (π*z.im)
  have up : 0 < u := Real.exp_pos _
  have l : z.im + 1 ≤ u :=
    le_trans (add_le_add_left (le_mul_of_one_le_left z.im_pos.le (by linarith [Real.two_le_pi])) _)
      (Real.add_one_le_exp _)
  have h1 : 1 < u := by linarith [z.im_pos]
  have h2 : 1 < u^2 := one_lt_pow₀ h1 (by decide)
  dsimp only
  rw [Function.Periodic.norm_qParam,div_one,UpperHalfPlane.coe_im,
    show -2*π*z.im = -(π*z.im + π*z.im) by ring,Real.exp_neg,Real.exp_add, ← sq]
  change (u^2)⁻¹ < 1 ∧ _
  refine ⟨inv_lt_one_of_one_lt₀ h2,?_⟩
  change (u^2)⁻¹ / (1-(u^2)⁻¹)^2 ≤ _
  rw [← one_div, one_sub_div (by positivity), div_pow]
  have := z.im_pos
  have : 0 < u^2-1 := by linarith
  field_simp

  rw [← mul_pow]
  gcongr
  nlinarith

include h in
private theorem growth (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℍ, ‖f a z‖ ≤ C + ε / z.im^2 := by
  obtain ⟨M,p⟩ := eventually_atTop.mp (h.little.bound he)
  let b (n) := if n < M then ‖(a n:ℂ)‖ else 0
  have hb : Summable b := summable_of_ne_finset_zero (s:=Finset.range M) (by
    intro n hn
    exact _root_.ite_eq_right (mt Finset.mem_range.mpr hn))
  refine ⟨∑' n, b n, fun z => ?_⟩
  obtain ⟨l,t⟩ := radial z
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one
    (r:=‖qParam 1 z‖) (by simpa using l)
  refine ((h.series z).norm_le_of_bounded (hb.hasSum.add (hg.mul_left ε)) ?_).trans ?_
  · intro n
    rw [norm_mul,norm_pow]
    dsimp only [b]
    split
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l.le)
    · rename_i hn
      rw [zero_add, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using p n (by omega)
  · rw [← mul_one_div ε]
    gcongr


variable {γ : SL(2,ℤ)}

private theorem ray (hc : 0 < γ 1 0) : ∃ r : ℕ → ℍ, Tendsto r atTop atImInfty ∧
    ∀ n, ‖J γ (r n)‖ = γ 1 0 * (r n).im := by
  let r (n : ℕ) : ℍ := ⟨⟨-γ 1 1 / γ 1 0,n+1⟩,by simp; positivity⟩
  refine ⟨r,tendsto_comap_iff.mpr ?_, fun n => ?_⟩
  · exact tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (by simp [r,Function.comp,UpperHalfPlane.im])
      tendsto_natCast_atTop_atTop
  · have cp : (0:ℝ) < γ 1 0 := by exact_mod_cast hc
    have h : J γ (r n) = ((γ 1 0 * (r n).im:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [J,r]
      field_simp; ring
    rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg cp.le (r n).im_pos.le)]


variable (s : Cycle 2 (f a) N)
include h s

private theorem zero (hc : 0 < γ 1 0) : qcoef N (turn 2 (f a) γ) 0 = 0 := by
  rw [← norm_le_zero_iff]
  apply le_of_forall_pos_le_add
  intro ε he
  have c : (0:ℝ) < γ 1 0 := by exact_mod_cast hc
  obtain ⟨C,g⟩ := growth h (ε/(γ 1 0:ℝ)^2) (by positivity)
  obtain ⟨r,l,j⟩ := ray hc
  have t : Tendsto (fun n => ‖J γ (r n)‖) atTop atTop := by
    simp only [j]
    exact (tendsto_comap_iff.mp l).const_mul_atTop c
  have k : Tendsto (fun n => C / ‖J γ (r n)‖^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp t)
  refine le_of_tendsto_of_tendsto'
    (((s.series (turn_mem hc)).limit s.real).comp l).norm (k.add_const ε) ?_
  intro n
  rw [Function.comp_apply,turn_two,ModularForm.SL_slash_apply,
      ModularGroup.denom_apply, ← J,zpow_neg,zpow_ofNat, ← div_eq_mul_inv,norm_div,norm_pow]
  apply (div_le_div_of_nonneg_right (g _) (sq_nonneg _)).trans
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply, ← J,
    Complex.normSq_eq_norm_sq,j]
  apply le_of_eq
  have := (r n).im_pos
  field_simp


private theorem fixed (hc : 0 < γ 1 0) (dvd : (N:ℤ) ∣ γ 1 0) :
    turn 2 (f a) γ = f a := by
  apply s.ext (turn_mem hc) s.mem
  funext n
  rcases eq_or_ne n 0 with rfl|ne
  · simpa [zero h s hc,h.zero] using (Cycle.eigen_coeff h s 0).symm
  · exact compare h s hc dvd (Nat.pos_of_ne_zero ne)

omit h s in
private theorem negative (g : ℍ → ℂ) (γ) : turn 2 g (-γ) = turn 2 g γ := by
  funext τ
  rw [turn,turn,ModularGroup.SL_neg_smul]
  have j : J (-γ) τ = -J γ τ := by simp [J]; ring
  rw [j,Complex.cpow_neg,Complex.cpow_neg]
  norm_num

omit h in
private theorem positive (γ : SL(2,ℤ)) :
    ∃ δ : SL(2,ℤ), 0 < δ 1 0 ∧ turn 2 (f a) δ = turn 2 (f a) γ ∧
      ((N:ℤ) ∣ γ 1 0 → (N:ℤ) ∣ δ 1 0) := by
  obtain ⟨δ,ne,e,m⟩ : ∃ δ : SL(2,ℤ), δ 1 0 ≠ 0 ∧ turn 2 (f a) δ = turn 2 (f a) γ ∧
      ((N:ℤ) ∣ γ 1 0 → (N:ℤ) ∣ δ 1 0) := by
    rcases eq_or_ne (γ 1 0) 0 with c|c
    · have d := γ.det_coe
      rw [Matrix.det_fin_two,c,mul_zero,sub_zero] at d
      have nz := mul_ne_zero (by exact_mod_cast s.pos.ne' : (N:ℤ) ≠ 0)
        (left_ne_zero_of_mul (ne_zero_of_eq_one d))
      have val : (lower N * γ) 1 0 = N * γ 0 0 := by
        simp [lower,Matrix.mul_apply,Fin.sum_univ_two,c]
      refine ⟨lower N * γ,val.symm ▸ nz,?_,fun _ => by rw [val]; exact dvd_mul_right ..⟩
      have p := s.lower_eq dvd_rfl
      rw [turn_two] at p
      rw [turn_two,turn_two,SlashAction.slash_mul,p]
    · exact ⟨γ,c,rfl,id⟩
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨-δ,by simpa,(negative ..).trans e,fun d => by simpa using m d⟩
  · exact ⟨δ,l,e,m⟩


omit s in
theorem cusp {k} (cyc : Cycle k (f a) N) :
    IsCuspForm (Gamma0 N) 2 (f a) := by
  obtain rfl := weight h cyc
  refine ⟨⟨h.expF.control,fun γ m => ?_⟩,fun γ => ?_⟩
  · obtain ⟨δ,p,e,d⟩ := positive cyc γ
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at m
    rw [← turn_two, ← e,fixed h cyc p (d m)]
  · obtain ⟨δ,p,e,-⟩ := positive cyc γ
    rw [← turn_two, ← e]
    exact ((cyc.series (turn_mem p)).vanishes_iff cyc.real).mpr (zero h cyc p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round
