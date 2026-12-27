module

import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Levels
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing

/-!
# Integral span and resolvents

At each cyclotomic level, the conjugates of the primitive root of unity and the integers of the previous level span the ring of integers over ℤ_p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common IntermediateField
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

lemma norm_ζ_sub_one (p : Primes) (n : ℕ) :
    ‖(dial p).ζ n - 1‖ < 1 := by
  cases n with
  | zero => simp [ζ_zero]
  | succ n =>
    rw [norm_sub_rev]
    by_contra! h
    have r := norm_one_sub_primitive p.val n (ζ_primitive p (n+1))
    rw [← map_natCast (algebraMap (K p) (Sky p))] at r
    have e := r.trans (norm_algebraMap' (Sky p) (p.val : K p))
    exact (Padic.norm_p_lt_one (p := p.val)).not_ge ((one_le_pow₀ h).trans e.le)

lemma norm_ζ_le (p : Primes) (n : ℕ) :
    ‖(dial p).ζ n‖ ≤ 1 := by
  rw [← sub_add_cancel ((dial p).ζ n) 1]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (norm_ζ_sub_one p n).le norm_one.le)

def ball (p : Primes) (n : ℕ) : Submodule (Z p) (Sky p) where
  carrier := {x | x ∈ level p n ∧ ‖x‖ ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1,
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx.2 hy.2)⟩
  smul_mem' c x hx := by
    rw [← IsScalarTower.algebraMap_smul (K p)]
    refine ⟨(level p n).smul_mem hx.1, ?_⟩
    rw [norm_smul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) c.property) hx.2

lemma mem_ball (n : ℕ) (x : Sky p) :
    x ∈ ball p n ↔ x ∈ level p n ∧ ‖x‖ ≤ 1 := Iff.rfl

lemma ball_mono (p : Primes) : Monotone (ball p) :=
  fun _ _ h _ hx => ⟨level_mono p h hx.1,hx.2⟩

lemma pow_ζ_mem_ball (p : Primes) (n i : ℕ) :
    (dial p).ζ n ^ i ∈ ball p n :=
  ⟨_root_.pow_mem (ζ_mem p n) _, by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_ζ_le ..)⟩

lemma seat_mem_ball (n : ℕ) (b : Deck p n) :
    (dial p).seat n b ((dial p).ζ n) ∈ ball p n := by
  rw [(dial p).acts]
  exact pow_ζ_mem_ball ..

lemma ball_zero (p : Primes) :
    ball p 0 = Submodule.span (Z p) {1} := by
  apply le_antisymm
  · intro x hx
    rw [mem_ball, level_zero, IntermediateField.mem_bot] at hx
    rcases hx with ⟨⟨c,rfl⟩,h⟩
    refine Submodule.mem_span_singleton.mpr
      ⟨⟨c,(norm_algebraMap' (Sky p) c).ge.trans h⟩,?_⟩
    rw [← IsScalarTower.algebraMap_smul (K p), ← Algebra.algebraMap_eq_smul_one]
    rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨one_mem _,norm_one.le⟩

lemma mem_adjoin (n : ℕ) {x : Sky p} (hx : x ∈ ball p (n+1)) :
    x ∈ Algebra.adjoin (Z p) {(dial p).ζ (n+1)} := by
  have le : level p (n+1) ≤ (Hodge.layer p n).comap (sky p).val :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self (K p) (Hodge.zeta p (n+1)))
  have h := Hodge.layer.integral (show (x : Closure p) ∈ Hodge.layer p n from le hx.1) hx.2
  let S := Algebra.adjoin (Z p) {(dial p).ζ (n+1)}
  have : (x : Closure p) ∈ S.toSubring.map (sky p).val.toRingHom := by
    refine Subring.closure_le.mpr ?_ h
    rintro _ (rfl|⟨c,hc,rfl⟩)
    · exact Subring.mem_map.mpr
        ⟨(dial p).ζ (n+1),Algebra.self_mem_adjoin_singleton (Z p) _,rfl⟩
    · refine Subring.mem_map.mpr
        ⟨_,S.algebraMap_mem ⟨c,hc⟩,?_⟩
      rw [IsScalarTower.algebraMap_apply (Z p) (K p)]
      exact (sky p).val.commutes c
  obtain ⟨y,hy,e⟩ := Subring.mem_map.mp this
  rwa [← show y = x from Subtype.ext e]

lemma seat_ζ_eq (n : ℕ) (b : Deck p n) {i : ℕ} (hi : b.val = i) :
    (dial p).seat n b ((dial p).ζ n) = (dial p).ζ n ^ i := by
  rw [(dial p).acts, hi, ZMod.val_natCast, (ζ_primitive p n).eq_orderOf,
    pow_mod_orderOf]

lemma ball_step (n : ℕ) (S : Submodule (Z p) (Sky p)) (h : ball p n ≤ S)
    (hζ : ∀ b, (dial p).seat (n+1) b ((dial p).ζ (n+1)) ∈ S) :
    ball p (n+1) ≤ S := by
  have : (Algebra.adjoin (Z p) {(dial p).ζ (n+1)}).toSubmodule ≤ S := by
    refine (Algebra.adjoin_toSubmodule_le _).mpr fun x hx => ?_
    obtain ⟨i,rfl⟩ := Submonoid.mem_closure_singleton.mp hx
    by_cases e : p.val ∣ i
    · obtain ⟨i,rfl⟩ := e
      rw [pow_mul, ζ_pow]
      exact h (pow_ζ_mem_ball ..)
    · have cp := (p.property.coprime_iff_not_dvd.mpr e).symm.pow_right (n+1)
      rw [← seat_ζ_eq (n+1) _ (ZMod.coe_unitOfCoprime i cp)]
      exact hζ _
  exact fun _ hx => this (mem_adjoin n hx)

lemma level_step (n : ℕ) (S : Submodule (K p) (Sky p))
    (h : (level p n).toSubmodule ≤ S)
    (hζ : ∀ b, (dial p).seat (n+1) b ((dial p).ζ (n+1)) ∈ S) :
    (level p (n+1)).toSubmodule ≤ S := by
  intro x hx
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm (K p) ‖x‖
  have hc0 := (norm_nonneg x).trans_lt hc
  apply (S.smul_mem_iff (inv_ne_zero (norm_pos_iff.mp hc0))).mp
  apply ball_step n (S.restrictScalars (Z p)) (fun _ hy => h hy.1) hζ
  rw [mem_ball, norm_smul, norm_inv, inv_mul_le_iff₀ hc0, mul_one]
  exact ⟨(level p (n+1)).smul_mem hx,hc.le⟩

/-! ### Resolvent -/

def see (p : Primes) : Sky p →+* ℂ :=
  (j p).toRingHom.comp (sky p).val.toRingHom

lemma see_base (c : K p) :
    see p (algebraMap _ _ c) = scalar (j p) c :=
  congrArg (j p) ((sky p).val.commutes c)

variable {n : ℕ}

def resolvent (χ : Chars p n) : Sky p →ₛₗ[scalar (j p)] ℂ where
  toFun x := ∑ d, (χ d)⁻¹ * see p ((dial p).seat n d x)
  map_add' := by
    intro x y
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    rw [Algebra.smul_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_mul, AlgEquiv.commutes, see_base, mul_left_comm]

lemma resolvent_seat (χ : Chars p n) (b : Deck p n) {x : Sky p}
    (hx : x ∈ level p n) :
    resolvent χ ((dial p).seat n b x) = χ b * resolvent χ x := by
  simp only [resolvent, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun d => ?_
  have hn := ((Group.isUnit b).map χ).ne_zero
  rw [Equiv.coe_mulRight, seat_mul d b hx, map_mul, mul_inv_rev, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

lemma resolvent_active (χ : Chars p n) :
    ¬ (level p n).toSubmodule ≤ LinearMap.ker (resolvent χ) := by
  let f (d : Deck p n) : level p n →* ℂ :=
    ((see p).comp (((dial p).seat n d).toAlgHom.comp (level p n).val).toRingHom).toMonoidHom
  have inj : Function.Injective f := by
    intro c d eq
    have t := DFunLike.congr_fun eq ⟨_,ζ_mem p n⟩
    change see p ((dial p).seat n c _) = see p ((dial p).seat n d _) at t
    exact seat_ζ_inj p n ((see p).injective t)
  have ind := (linearIndependent_monoidHom _ ℂ).comp f inj
  rw [Fintype.linearIndependent_iff] at ind
  intro h
  have : (χ 1)⁻¹ = 0 := by
    refine ind (fun d => (χ d)⁻¹) ?_ 1
    funext x
    rw [Finset.sum_apply]
    exact h x.property
  simp at this

lemma resolvent_nonzero {χ : Chars p (n+1)}
    (prim : ∃ d, drop n d = 1 ∧ χ d ≠ 1) {y : Sky p} {c : K p} (hc : c ≠ 0)
    (hy : y - c • (dial p).ζ (n+1) ∈ level p n) :
    resolvent χ y ≠ 0 := by
  intro e
  apply resolvent_active χ
  have old : (level p n).toSubmodule ≤ LinearMap.ker (resolvent χ) := by
    intro x (hx : x ∈ level p n)
    obtain ⟨d,hd,hn⟩ := prim
    rw [LinearMap.mem_ker]
    by_contra h
    apply hn
    apply mul_right_cancel₀ h
    rw [one_mul, ← resolvent_seat χ d (level_mono p (Nat.le_succ n) hx),
      ← seat_down (Nat.le_succ n) d hx]
    rw [← drop, hd, seat_one hx]
  have rz := old hy
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, e, eq_comm,
      LinearMap.map_smulₛₗ, smul_eq_mul] at rz
  have hz := (mul_eq_zero.mp rz).resolve_left ((map_ne_zero _).mpr hc)
  refine level_step n _ old (fun b => ?_)
  rw [LinearMap.mem_ker, resolvent_seat χ b (ζ_mem p (n+1)), hz, mul_zero]

variable {W : WeierstrassCurve ℤ} {P : BSDSpec.Kato.Places}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Frame W p P ι)

lemma goal_eq (k : ℕ) (χ : Chars p n) (y : Sky p) :
    goal F (dial p) (j p) k n χ y =
      F.L n χ / period F k * resolvent χ y := rfl

lemma goal_seat (k : ℕ) (χ : Chars p n) (b : Deck p n)
    {x : Sky p} (hx : x ∈ level p n) :
    goal F (dial p) (j p) k n χ ((dial p).seat n b x) =
      χ b * goal F (dial p) (j p) k n χ x := by
  rw [goal_eq, goal_eq, resolvent_seat χ b hx, mul_left_comm]

lemma goal_smul (k : ℕ) (χ : Chars p n) (c : K p) (x : Sky p) :
    goal F (dial p) (j p) k n χ (c • x) =
      scalar (j p) c * goal F (dial p) (j p) k n χ x := by
  rw [goal_eq, goal_eq, LinearMap.map_smulₛₗ, smul_eq_mul, mul_left_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
