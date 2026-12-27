module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coset
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
The naïve T operators on period-one forms at principal level.
When they preserve the level, true level lies in Γ₀.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane CongruenceSubgroup Filter
open scoped ModularForm MatrixGroups Manifold Topology
open Auto
local notation "𝟚" => (2 : ℤ)
namespace Hecke

variable {f : ℍ → ℂ} {N ℓ : ℕ} {σ : SL(2,ℤ)}

private def corr (σ : SL(2,ℤ)) : Idx ℓ → SL(2,ℤ)
  | none => σ
  | some _ => 1

private def R (σ : SL(2,ℤ)) (i : Idx ℓ) := corr σ i • rep i

open Delta

private theorem row (hσ : σ ∈ Gamma0 N)
    (hd : (σ 1 1 : ZMod N) = ℓ) (i : Idx ℓ) :
    Borel N (R σ i) ∧ ((R σ i).1 1 1 : ZMod N) = ℓ := by
  cases i <;>
    simp [Borel,R,corr,val_smul,rep,Matrix.mul_apply,Fin.sum_univ_two,Gamma0_mem.mp hσ,hd]

theorem unit_d (hσ : σ ∈ Gamma0 N) : IsUnit (σ 1 1 : ZMod N) :=
  (Group.isUnit (⟨σ,hσ⟩ : Gamma0 N)).map (Gamma0Map N)

theorem invariant_corrected [Fact ℓ.Prime]
    (hf : Invariant (Gamma1 N) 2 f) (hσ : σ ∈ Gamma0 N)
    (hd : (σ 1 1 : ZMod N) = ℓ) :
    Invariant (Gamma1 N) 2 (U ℓ f + V ℓ (f ∣[𝟚] σ)) := by
  have hu := hd ▸ unit_d hσ
  have hc : N.Coprime ℓ := ((ZMod.isUnit_iff_coprime _ _).mp hu).symm
  rw [show U ℓ f + V ℓ (f ∣[𝟚] σ) = ∑ i : Idx ℓ, f ∣[𝟚] (rat (R σ i)) from ?aux]
  case aux =>
    simp [U_apply,V_apply,Fintype.sum_option,R,corr,
      rat_smul,SlashAction.slash_mul,GQ.slash_int,add_comm]
  intro γ hg
  obtain ⟨π,hπ⟩ := perm_twisted (ℓ := ℓ) (corr σ) γ
  rw [SlashAction.sum_slash]
  refine Fintype.sum_equiv π _ _ fun i => ?_
  obtain ⟨δ,h⟩ := hπ i
  change right (R σ i) γ = δ • R σ (π i) at h
  obtain ⟨b,d⟩ := row hσ hd i
  obtain ⟨b',d'⟩ := row hσ hd (π i)
  have hδ := (b'.smul_iff hc).mp (h ▸ b.right (Gamma1_in_Gamma0 N hg))

  obtain ⟨-,dg,-⟩ := (Gamma1_mem _ _).mp hg
  have e := congrArg (fun A => (A.1 1 1 : ZMod N)) h
  unfold Borel at b
  simp [val_smul,val_right,Matrix.mul_apply,Fin.sum_univ_two,b,d,dg,Gamma0_mem.mp hδ,d'] at e
  have dd : (δ 1 1 : ZMod N) = 1 := hu.mul_right_cancel (by rw [one_mul,← e])
  rw [slash_rel _ _ h,hf.gamma1_mem δ hδ dd]

open ModularGroup (S coe_S)

theorem V_S_V (ℓ : ℕ) [NeZero ℓ] (f) :
    V ℓ ((V ℓ f) ∣[𝟚] S) = f ∣[𝟚] S := by
  let c : ℚˣ := Units.mk0 ℓ (by exact_mod_cast NeZero.ne ℓ)
  have e : vMat ℓ * GQ.int S * vMat ℓ = GQ.scalar c * GQ.int S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,coe_S,c]
  rw [V_apply,V_apply,← GQ.slash_int,← SlashAction.slash_mul,
    ← SlashAction.slash_mul, ← mul_assoc,e,SlashAction.slash_mul,GQ.slash_scalar,GQ.slash_int]
  simp

variable [NeZero N]

private theorem coeff_vanish [NeZero ℓ] (hg : IsForm (Gamma N) 2 (V ℓ f))
    {n : ℕ} (hn : ¬ ℓ ∣ n) :
    qcoef N (f ∣[𝟚] S) n = 0 := by
  have h := ((hg.slash_gamma S).qseries.stretch (NeZero.pos ℓ) (vMat_smul ℓ)).smul ℓ
  rw [← V_S_V ℓ f,V_apply,funext (slash_vMat _ ℓ)]
  exact (congrFun (h.qcoef_eq (by exact_mod_cast NeZero.pos N)) n).trans (by simp [hn])

private theorem zero_const {c : ℂ}
    (hg : Invariant (Gamma N) 2 (fun _ => c)) : c = 0 := by
  let γ : SL(2,ℤ) := ⟨!![1,0; (N:ℤ),1], by simp [Matrix.det_fin_two]⟩
  have h := (ModularForm.slash_action_eq'_iff ..).mp
    (congrFun (hg γ (by simp [γ])) I)
  by_contra hc
  have e : (1 : ℂ) = (N*Complex.I+1)^2 :=
    mul_right_cancel₀ hc (by simpa [γ,zpow_ofNat] using h)
  have he := congrArg Complex.im e
  simp [sq] at he
  have : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  linarith

/-- No unbounded family of V-shifts staying at the same level. -/
theorem V_escape (hf : IsForm (Gamma N) 2 f)
    (h : ∀ n : ℕ, ∃ ℓ : Nat.Primes, n < ℓ.val ∧ Invariant (Gamma N) 2 (V ℓ f)) :
    f = 0 := by
  let g := f ∣[𝟚] S
  have hg := hf.slash_gamma S
  have hn (n) (hn : n ≠ 0) : qcoef N g n = 0 := by
    obtain ⟨l,hl,hv⟩ := h n
    exact coeff_vanish ⟨hf.controlled.heckeV _,hv⟩
      (fun d => hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d))

  let c := qcoef N g 0
  have he : g = fun _ => c := by
    apply hg.qseries.ext
    convert QSeries.const (w := N) c using 1
    funext n
    split
    · rename_i h; subst n; rfl
    · exact hn n ‹_›
  have hc : c = 0 := zero_const (N := N) (by rw [← he]; exact hg.invariant)
  rw [hc] at he
  exact (SlashAction.slash_eq_zero_iff ..).mp he


theorem upgrade (hf : IsForm (Gamma N) 2 f) (hp : Period 1 f)
    (hT : ∀ᶠ q : Nat.Primes in cofinite, Invariant (Gamma N) 2 (T q f)) :
    IsForm (Gamma0 N) 2 f := by
  refine ⟨hf.controlled,fun γ hγ => ?_⟩
  have hi := invariant_gamma1_iff.mpr ⟨hf.invariant,hp⟩
  apply sub_eq_zero.mp
  refine V_escape ((hf.slash_gamma γ).sub hf) fun n => ?_
  obtain ⟨m,hm⟩ := ((eventually_cofinite.mp hT).image Subtype.val).bddAbove
  obtain ⟨p,hn,hp,hd⟩ := Nat.forall_exists_prime_gt_and_eq_mod (unit_d hγ) (max n m)
  have : Fact p.Prime := ⟨hp⟩
  let q : Nat.Primes := ⟨p,hp⟩
  refine ⟨q,lt_of_le_of_lt (le_max_left ..) hn, ?_⟩
  have ht : Invariant (Gamma N) 2 (T q f) := by
    by_contra h
    exact hn.not_ge ((hm ⟨q,h,rfl⟩).trans (le_max_right ..))
  have h := ((invariant_corrected (ℓ := q) hi hγ hd.symm).mono (gamma_le_gamma1 N)).sub ht
  rw [map_sub]
  simpa [T_apply] using h

end Hecke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
