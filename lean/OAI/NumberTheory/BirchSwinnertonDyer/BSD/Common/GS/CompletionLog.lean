module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LocalCompletion
public import OAI.NumberTheory.BirchSwinnertonDyer.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.FGPBasic

/-!
# Logarithm on the completion of the bounded subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open Function CategoryTheory

variable (p : Nat.Primes) {F : Type} [NontriviallyNormedField F] [LocalFld F]
  [NormedAlgebra ℚ_[p] F] (G : GS F) [G.IsSemiAV]

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

open Filter Topology
open scoped Analytic

private lemma continuous_trick
    {M V : Type} [AddCommGroup M] [Module R M] [NormedAddCommGroup V] [NormedSpace K V]
    (f : M →+ V) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) (r : R) (x : M) :
    f (r • x) = toK r • f x := by
  let d : R →+ V := AddMonoidHom.mk' (fun a => f (a • x) - toK a • f x)
    (fun _ _ => by rw [add_smul,map_add,map_add,add_smul]; abel)
  have hd : d 1 = 0 := by simp [d]
  have hd' (u : R) : ‖d u‖ ≤ C+C :=
    (norm_sub_le _ _).trans (add_le_add (h _) (by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.norm_le_one).trans (h _)))
  suffices ‖d r‖ ≤ 0 from sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have lim : Tendsto (fun n : ℕ => ‖(p : K)‖ ^ n * (C+C)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (show ‖(p : K)‖ < 1 from Padic.norm_p_lt_one)).mul_const (C+C)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds lim
  intro n
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n r)
  replace hu := congrArg d hu
  rw [map_sub, ← nsmul_one, map_nsmul,hd,smul_zero,sub_zero,← Nat.cast_pow,
    ← nsmul_eq_mul,map_nsmul, ← Nat.cast_smul_eq_nsmul K,Nat.cast_pow] at hu
  rw [hu,norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (hd' u) (pow_nonneg (norm_nonneg _) _)

omit [LocalFld F] in
private lemma norm_prime : ‖(p.val : F)‖ < 1 := by
  rw [← map_natCast (algebraMap K F), norm_algebraMap']
  exact Padic.norm_p_lt_one

private lemma exists_completionLog :
    ∃ f : PadicCompletion p G.bounded →ₛₗ[toK] G.Lie,
      ∀ x, f (PadicCompletion.of p x) = G.padicLog x := by
  let f := AddMonoidHom.liftOfSurjective _ (G.bounded_completion_surjective p)
    ⟨G.padicLog,fun x hx =>
      G.padicLog_eq_zero_of_of_eq_zero p (norm_prime p) x hx⟩
  have hf (x) : f (PadicCompletion.of p x) = G.padicLog x := by simp [f]
  obtain ⟨C,hC⟩ := (isCompact_range G.continuous_padicLog).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  have hc (z) : ‖f z‖ ≤ C := by
    obtain ⟨x,rfl⟩ := G.bounded_completion_surjective p z
    rw [hf]
    exact hC _ (Set.mem_range_self _)
  exact ⟨{ f with map_smul' := continuous_trick p f C hc },hf⟩

/-- Logarithm on the p-completion. -/
@[no_expose]
def completionLog : PadicCompletion p G.bounded →ₛₗ[toK] G.Lie :=
  (exists_completionLog p G).choose

lemma completionLog_of (x) :
    G.completionLog p (PadicCompletion.of p x) = G.padicLog x :=
  (exists_completionLog p G).choose_spec x

lemma completionLog_invertsP : InvertsP (G.completionLog p) where
  surj y := by
    obtain ⟨n,x,hx⟩ := (G.eventually_exists_padicLog p (norm_prime p) y).exists
    exact ⟨n,_,(G.completionLog_of p x).trans hx⟩
  ker {z} hz := by
    have : Finite (G.completionLog p).ker := by
      let g : G.padicLog.ker → (G.completionLog p).ker :=
        fun x => ⟨PadicCompletion.of p x.val, LinearMap.mem_ker.mpr
          ((G.completionLog_of p _).trans x.prop)⟩
      apply Finite.of_surjective g
      rintro ⟨w,hw⟩
      obtain ⟨x,rfl⟩ := G.bounded_completion_surjective p w
      exact ⟨⟨x,(G.completionLog_of p x).symm.trans hw⟩,rfl⟩
    use alog p (G.completionLog p).ker
    rw [← Nat.cast_smul_eq_nsmul R,Nat.cast_pow]
    exact congrArg Subtype.val (FGP.pow_alog_smul p (A := (G.completionLog p).ker) ⟨z,hz⟩)

lemma ext_padicLog {E : Type*} [AddCommGroup E] [Module K E]
    {f g : G.Lie →ₗ[K] E} (w : ∀ x, f (G.padicLog x) = g (G.padicLog x)) : f = g := by
  apply (G.completionLog_invertsP p).ext
  intro z
  obtain ⟨x,rfl⟩ := G.bounded_completion_surjective p z
  rw [completionLog_of,w]

variable {G} {H : GS F} [H.IsSemiAV]

lemma NatHom.completionLog_map (u : G ⟶ H) (x) :
    H.completionLog p (PadicCompletion.map p u.bounded x) =
      u.lie (G.completionLog p x) := by
  obtain ⟨y,rfl⟩ := G.bounded_completion_surjective p x
  rw [PadicCompletion.map_of, completionLog_of, completionLog_of, NatHom.padicLog_bounded]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
