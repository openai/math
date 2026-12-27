module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Stalk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase

/-!
# Torsion in small-ramification reduction kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel.Local

open IsLocalRing

/-! A finite-difference argument on the stalk gives injectivity of reduction on
torsion when the absolute ramification index is strictly less than `p-1`.
If `x` reduces to zero, translation by `x` at the origin is `1 + D`
with `D` of image divisible by the uniformizer. If some prime multiple
of `x` is zero, a binomial calculation forces `D` to vanish (at least
after evaluating at the origin; this suffices). -/

private lemma cycle {S : Type} [Ring S] (d : S) {p : ℕ} (hp : p.Prime) (e : (d+1)^p = 1) :
    ∃ z, (p:S) * d = -(d * d^(p-1)) + p * d * d * z := by
  have f := (Commute.one_right d).add_pow_prime_eq hp
  simp only [e,one_pow,mul_one] at f
  let I := Finset.Ioo 0 p
  let c (k : ℕ) := p.choose k / p
  let z := ∑ k ∈ I.erase 1, d ^ (k - 2) * (c k:S)
  have eq : ∑ k ∈ I, d ^ (k - 1) * (c k:S) = 1 + d * z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one,hp.one_lt⟩)]
    have : c 1 = 1 := by simp [c,hp.pos]
    rw [this, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    unfold z
    rw [Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    obtain ⟨ne,pos,_⟩ : k ≠ 1 ∧ 0 < k ∧ k < p :=
      (Finset.mem_erase.mp hk).imp_right Finset.mem_Ioo.mp
    rw [← mul_assoc, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
  rw [eq,mul_add,mul_one,← mul_assoc] at f
  refine ⟨-z, ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel hp.pos, mul_neg]
  rw [add_comm (d^p) 1, add_assoc, eq_comm, add_eq_left] at f
  rw [add_left_comm] at f
  rw [← neg_add]
  exact eq_neg_of_add_eq_zero_left f

section

variable {R : Type} [CommRing R] [IsLocalRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]

private lemma stiffEval {A : Type} [AddCommGroup A] [Module R A]
    (d : Module.End R A) (f : A →ₗ[R] R)
    {π : R} (hπ : π ∈ maximalIdeal R) (hd : ∀ x, ∃ y, d x = π • y)
    {p : ℕ} (hp : p.Prime) (he : p*π ∣ π^(p-1)) (ho : (d+1)^p = 1) :
    ∀ x, f (d x) = 0 := by
  have iter (x) (a : ℕ) : ∃ y, (d^a) x = π^a • y := by
    induction a with
    | zero => exact ⟨x, by simp⟩
    | succ a ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := hd y
      exact ⟨z, by rw [pow_succ',pow_succ, Module.End.mul_apply,hy,map_smul,hz,mul_smul]⟩
  obtain ⟨z,hz⟩ := cycle d hp ho
  obtain ⟨r,hr⟩ := he
  suffices LinearMap.range (f.comp d) = ⊥ from fun x => this.le ⟨x,rfl⟩
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _
    (IsNoetherian.noetherian _) ?_ (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha⟩ := iter x (p-1)
  obtain ⟨b,hb⟩ := hd (z x)
  have hx : f (d x) = π • f (d (-(r • a)+b)) := by
    apply mul_left_cancel₀ (show (p:R) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
    have hx := congrArg (fun u : Module.End R A => f (u x)) hz
    simp only [LinearMap.add_apply, LinearMap.neg_apply, Module.End.mul_apply,
      Module.End.natCast_apply,ha,hb,map_add,map_neg,map_nsmul,map_smul,nsmul_eq_mul,
      smul_eq_mul,hr] at hx
    simp only [map_add,map_neg,map_smul,smul_eq_mul,hx]
    ring
  rw [LinearMap.comp_apply,hx]
  exact Submodule.smul_mem_smul hπ ⟨_,rfl⟩

private lemma noPrimeTor (G : GS R) (π : R) (hπ : Ideal.span {π} = maximalIdeal R)
    {p : ℕ} (hp : p.Prime) (he : p*π ∣ π^(p-1)) (x : G.pts R)
    (hx : G.extend R (ResidueField R) x = 0) (ho : p • x = 0) : x = 0 := by
  let P := G.space.support (0 : G.pts R)
  let A := G.space.stalk P
  let ξ : G.pts A := G.space.localPt P
  obtain ⟨i,hi,h0,hl⟩ := Sch.exists_map_localPt_of_eq (rfl : G.space.support (0 : G.pts R) = P)
  let f : A →ₐ[R] R := { i with commutes' := RingHom.congr_fun hi }
  have hf : G.mapPts f ξ = 0 := h0
  have hfx : G.mapPts f (ξ + G.extend R A x) = x := by
    rw [map_add, hf, zero_add, GS.mapPts_extend, GS.extend_self]
  have hx' : G.space.support x = P := by
    have s y : G.space.support (G.extend R (ResidueField R) y) = G.space.support y :=
      Sch.support_map (X := G.space) (residue R) rfl y
    rw [← s, hx]
    simpa only [map_zero] using s 0
  have hy : G.space.support (ξ + G.extend R A x) = P :=
    (Sch.support_map (X := G.space) i hi _).symm.trans ((congrArg _ hfx).trans hx')
  obtain ⟨u,hu⟩ := Sch.exists_mapPts_localPt (specializes_of_eq hy)
  change G.mapPts u ξ = ξ + G.extend R A x at hu
  let d : Module.End R A := u.toLinearMap - 1
  have hπ' : π ∈ maximalIdeal R := by rw [← hπ]; exact Ideal.mem_span_singleton_self _
  suffices ∀ a, f (d a) = 0 by
    have e : f.comp u = f := AlgHom.ext fun a => sub_eq_zero.mp ((map_sub f (u a) a).symm.trans (this a))
    rw [← hfx, ← hu, GS.mapPts_mapPts,e,hf]
  refine stiffEval d f.toLinearMap hπ' ?_ hp he ?_
  · let I := Ideal.span {algebraMap R A π}
    let r := Ideal.Quotient.mkₐ R I
    have hπr : algebraMap R (A ⧸ I) π = 0 :=
      (r.commutes π).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    let j : ResidueField R →ₐ[R] A ⧸ I :=
      { Ideal.Quotient.lift _ (algebraMap R (A ⧸ I)) (fun a ha => by
          rw [← hπ] at ha
          obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp ha
          rw [map_mul,hπr,zero_mul]) with
        commutes' := fun _ => rfl }
    have hr : r.comp u = r := G.space.localPt_inj' P (by
      change G.mapPts _ ξ = _
      rw [← G.mapPts_mapPts, hu,map_add, GS.mapPts_extend, ← G.mapPts_extend j,hx,map_zero,add_zero]
      rfl)
    intro a
    have hm : d a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change r (u a - a) = _
      rw [map_sub,sub_eq_zero]
      exact DFunLike.congr_fun hr a)
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
    exact ⟨b, hb.trans (Algebra.smul_def π b).symm⟩
  · have pow (n : ℕ) : G.mapPts (u^n) ξ = ξ + G.extend R A (n • x) := by
      induction n with
      | zero => rw [pow_zero,zero_smul,map_zero,add_zero]; exact G.map_id _
      | succ n ih =>
        rw [pow_succ]
        change G.mapPts ((u^n).comp u) _ = _
        rw [← G.mapPts_mapPts,hu,map_add,ih,GS.mapPts_extend,succ_nsmul,map_add,add_assoc]
    have hp' : u^p = 1 := G.space.localPt_inj' P
      ((pow p).trans (by rw [ho,map_zero,add_zero]; exact (G.map_id _).symm))
    have lin (n : ℕ) : (d+1)^n = (u^n).toLinearMap := by
      induction n with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ n ih => rw [pow_succ,pow_succ,ih,show d+1 = u.toLinearMap by exact sub_add_cancel ..]; rfl
    rw [lin,hp']; rfl

end

open LocalFld
open scoped LocalIntAlgebra

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (G : GS (LocalInt F))

local notation "R" => LocalInt F

private lemma parameter :
    ∃ π : R, Ideal.span {π} = maximalIdeal R ∧ IsAdicComplete (Ideal.span {π}) R := by
  obtain ⟨π,hπ⟩ := exists_uniformizer F
  refine ⟨π, (span_eq_maximalIdeal F).mpr hπ, isAdicComplete_principal_localInt _ ?_ ?_⟩
  · exact fun h => WithZero.exp_ne_zero ((by rw [h,map_zero] at hπ; exact hπ.symm) :
      WithZero.exp (-1 : ℤ) = 0)
  · rw [← val_lt_one,hπ]; rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; decide

lemma liftRed [G.IsSmooth] : Function.Surjective (G.extend R (LocalRes F)) := by
  obtain ⟨π,hπ,ha⟩ := parameter (F := F)
  exact Neron.Congruence.residue_surjective G π hπ

variable (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] F]

private lemma unit_of {k : ℕ} (hk : ¬ p ∣ k) : IsUnit (k : R) := by
  suffices ‖(algebraMap R F) k‖ = 1 from LocalInt.isUnit_iff.mpr this
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F),norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hk)

lemma liftMul [G.IsSmooth] {k : ℕ} (hk : ¬ p ∣ k)
    (x : G.pts R) (hx : G.extend R (LocalRes F) x = 0) :
    ∃ y, k • y = x := by
  obtain ⟨π,hπ,ha⟩ := parameter (F := F)
  obtain ⟨y,hy,_⟩ := Neron.Congruence.residue_nsmul_lift G π hπ (unit_of p hk) x 0
    (hx.trans (smul_zero _).symm)
  exact ⟨y,hy.1⟩

private lemma little (h : Module.finrank ℚ_[p] F < p-1) (π : R)
    (hπ : Ideal.span {π} = maximalIdeal R) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ * π ∣ π^(ℓ-1) := by
  rw [show ℓ - 1 = ℓ - 2 + 1 by have := hℓ.two_le; omega, pow_succ]
  apply mul_dvd_mul_right
  by_cases eq : ℓ = p
  swap
  · exact (unit_of p (fun hd => eq ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp hd).symm)).dvd
  subst ℓ
  have h0 : Ideal.span {(p : LocalInt ℚ_[p])} = maximalIdeal _ := by
    rw [span_eq_maximalIdeal]
    change val _ (algebraMap (LocalInt ℚ_[p]) ℚ_[p] p) = _
    rw [map_natCast,val_padic_p]
  have e := LocalFld.map_maximalIdeal ℚ_[p] F
  rw [← h0, ← hπ, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_pow] at e
  rw [← Ideal.mem_span_singleton, e, Ideal.mem_span_singleton]
  refine pow_dvd_pow π ?_
  have le : localRam ℚ_[p] F ≤ Module.finrank ℚ_[p] F := by
    rw [← localRam_mul_localDeg]; exact Nat.le_mul_of_pos_right _ (localDeg_pos ..)
  omega

lemma noSmallTor (h : Module.finrank ℚ_[p] F < p-1)
    (x : G.pts R) (hx : G.extend R (LocalRes F) x = 0) (ht : IsOfFinAddOrder x) :
    x = 0 := by
  obtain ⟨π,hπ,_⟩ := parameter (F := F)
  obtain ⟨n,hn,ho⟩ := ht.exists_nsmul_eq_zero
  clear ht
  induction n using Nat.recOnMul generalizing x with
  | zero => simp at hn
  | one => simpa using ho
  | prime ℓ hℓ => exact noPrimeTor G π hπ hℓ (little p h π hπ hℓ) x hx ho
  | mul a b ia ib =>
    have ha := Nat.pos_of_mul_pos_right hn
    have hb := Nat.pos_of_mul_pos_left hn
    rw [mul_smul] at ho
    exact ib x hx hb (ia (b • x) (by rw [map_nsmul,hx,smul_zero]) ha ho)

end Wheel.Local
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
