module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
Prime determinant matrices as a free left SL₂-set with explicit representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane CongruenceSubgroup Filter
open scoped ModularForm MatrixGroups Manifold Topology
open Auto
local notation "𝟚" => (2 : ℤ)
namespace Hecke

abbrev Delta (ℓ : ℕ) := FixedDetMatrix (Fin 2) ℤ ℓ

variable {ℓ N : ℕ}

namespace Delta

open Matrix hiding mul_smul

theorem val_smul (γ : SL(2,ℤ)) (A : Delta ℓ) : (γ • A).1 = γ.val * A.1 := rfl

def right (A : Delta ℓ) (γ : SL(2,ℤ)) : Delta ℓ :=
  ⟨A.1 * γ.val, by rw [det_mul,A.2,γ.property,mul_one]⟩

theorem val_right (A : Delta ℓ) (γ) : (right A γ).1 = A.1 * γ.val := rfl

def adj (A : Delta ℓ) : Delta ℓ :=
  ⟨A.1.adjugate, by simpa [det_adjugate] using A.2⟩

theorem adj_adj (A : Delta ℓ) : adj (adj A) = A :=
  FixedDetMatrices.ext' _ _ (by simp [adj, adjugate_adjugate])

variable [NeZero ℓ]

def rat (A : Delta ℓ) : GQ :=
  GQ.mk ((Int.castRingHom ℚ).mapMatrix A.1) (by
    rw [← RingHom.map_det,A.2,map_natCast]; exact_mod_cast NeZero.pos ℓ)

@[simp] theorem rat_apply (A : Delta ℓ) (i j) : rat A i j = A.1 i j := rfl

theorem rat_injective : Function.Injective (rat (ℓ := ℓ)) := by
  intro _ _ e; ext i j
  simpa using congrArg (fun g : GQ => g i j) e

theorem rat_smul (γ : SL(2,ℤ)) (A : Delta ℓ) :
    rat (γ • A) = GQ.int γ * rat A := by
  ext; simp [val_smul,mul_apply,Fin.sum_univ_two,GQ.mul_apply]

theorem rat_right (A : Delta ℓ) (γ) : rat (right A γ) = rat A * GQ.int γ := by
  ext; simp [val_right,mul_apply,Fin.sum_univ_two,GQ.mul_apply]

theorem rat_adj (A : Delta ℓ) :
    rat (adj A) = GQ.scalar (Units.mk0 ℓ (by exact_mod_cast NeZero.ne ℓ)) * (rat A)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  have h : (adj A).1 * A.1 = (ℓ : ℤ) • 1 := by simpa only [adj,A.2] using adjugate_mul A.1
  have e := congrArg (fun B => (B i j : ℚ)) h
  simpa [mul_apply,Fin.sum_univ_two,one_apply,GQ.mul_apply] using e

end Delta

open Delta

abbrev Idx (ℓ : ℕ) := Option (ZMod ℓ)

def rep : Idx ℓ → Delta ℓ
  | none => ⟨!![(ℓ:ℤ), 0; 0, 1], by simp [Matrix.det_fin_two]⟩
  | some b => ⟨!![1, b.val; 0, (ℓ:ℤ)], by simp [Matrix.det_fin_two]⟩

section

variable [NeZero ℓ]

@[simp] theorem rat_none : rat (rep (ℓ := ℓ) none) = vMat ℓ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rep]

@[simp] theorem rat_some (b : ZMod ℓ) : rat (rep (some b)) = uMat ℓ b.val := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rep]

theorem T_sum (f : ℍ → ℂ) :
    T ℓ f = ∑ i : Idx ℓ, f ∣[𝟚] (rat (rep i)) := by
  simp [T_apply,V_apply,U_apply,Fintype.sum_option,add_comm]

end

variable [Fact ℓ.Prime]

theorem exists_rep (A : Delta ℓ) : ∃ i, ∃ γ : SL(2,ℤ), A = γ • rep i := by
  have hp : ℓ.Prime := Fact.out
  have hn : (ℓ:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction A using FixedDetMatrices.induction_on hn with
  | hS _ h | hT _ h =>
    obtain ⟨i,γ,rfl⟩ := h; exact ⟨i,_ , (mul_smul ..).symm⟩
  | h0 A c a b bd =>
    have h : A.1 0 0 * A.1 1 1 = ℓ := by simpa [Matrix.det_fin_two,c] using A.2
    have hh : (A.1 0 0).natAbs ∣ ℓ := by
      exact ⟨(A.1 1 1).natAbs, by rw [← Int.natAbs_mul,h,Int.natAbs_natCast]⟩
    have := hp.eq_one_or_self_of_dvd _ hh
    zify at this
    rw [abs_of_pos a] at this
    rcases this with ha | ha
    · rw [ha, one_mul] at h
      rw [h, abs_of_nonneg b, Nat.abs_cast] at bd
      have hb : ((A.1 0 1 : ZMod ℓ).val : ℤ) = _ :=
        (ZMod.val_intCast _).trans (Int.emod_eq_of_lt b bd)
      refine ⟨some (A.1 0 1),1,?_⟩
      rw [one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rep,ha,c,h,hb]
    · have d : A.1 1 1 = 1 := mul_left_cancel₀ hn (by simpa [ha] using h)
      have hb : A.1 0 1 = 0 := by rw [d,abs_one,abs_of_nonneg b] at bd; omega

      refine ⟨none,1,?_⟩
      rw [one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rep,ha,c,d,hb]

private theorem rep_diff (b : ZMod ℓ) (γ : SL(2,ℤ)) :
    rep (some b) ≠ γ • rep none := by
  intro h
  have := congrArg (fun A => (A.1 0 0 : ZMod ℓ)) h
  simp [rep,val_smul,Matrix.mul_apply,Fin.sum_univ_two] at this

theorem rep_unique {i j : Idx ℓ} {γ : SL(2,ℤ)} (h : rep i = γ • rep j) :
    i = j := by
  cases i <;> cases j
  · rfl
  · exact (rep_diff _ γ⁻¹ (by rw [h,inv_smul_smul])).elim
  · exact (rep_diff _ _ h).elim
  · rename_i x y
    have a := congrArg (fun A => (A.1 0 0 : ZMod ℓ)) h
    have b := congrArg (fun A => (A.1 0 1 : ZMod ℓ)) h
    simp [rep,val_smul,Matrix.mul_apply,Fin.sum_univ_two] at a b
    rw [b,← a,one_mul]


theorem rep_smul_unique {i j : Idx ℓ} {γ δ : SL(2,ℤ)}
    (h : γ • rep i = δ • rep j) : i = j ∧ γ = δ := by
  obtain rfl : i = j :=
    rep_unique (γ := γ⁻¹*δ) (by rw [mul_smul,← h,inv_smul_smul])
  have := congrArg rat h
  rw [rat_smul,rat_smul] at this
  exact ⟨rfl,GQ.int_injective (mul_right_cancel this)⟩

theorem perm_twisted (τ : Idx ℓ → SL(2,ℤ)) (γ : SL(2,ℤ)) :
    ∃ π : Equiv.Perm (Idx ℓ), ∀ i, ∃ δ : SL(2,ℤ),
      right (τ i • rep i) γ = δ • (τ (π i) • rep (π i)) := by
  choose p d h using fun i => exists_rep (right (τ i • rep i) γ)
  have inj : Function.Injective p := by
    intro i j e
    apply (rep_smul_unique (γ := (d i)⁻¹ * τ i) (δ := (d j)⁻¹ * τ j) ?_).1
    rw [mul_smul,mul_smul]
    apply rat_injective
    apply mul_right_cancel (b := GQ.int γ)
    rw [rat_smul,rat_smul (d j)⁻¹,mul_assoc,mul_assoc, ← rat_right, ← rat_right,
      h,h, ← rat_smul, ← rat_smul, inv_smul_smul, inv_smul_smul,e]
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),
    fun i => ⟨d i * (τ (p i))⁻¹,?_⟩⟩
  rw [Equiv.ofBijective_apply,h,mul_smul,inv_smul_smul]

theorem perm (γ : SL(2,ℤ)) :
    ∃ π : Equiv.Perm (Idx ℓ), ∀ i, ∃ δ : SL(2,ℤ),
      right (rep i) γ = δ • rep (π i) := by
  simpa only [one_smul] using perm_twisted (ℓ := ℓ) (fun _ => 1) γ

namespace Delta

omit [Fact ℓ.Prime] in
section

def Borel (N : ℕ) (A : Delta ℓ) : Prop := (A.1 1 0 : ZMod N) = 0

theorem borel_rep (N) (i : Idx ℓ) : Borel N (rep i) := by
  cases i <;> simp [Borel,rep]

variable {A : Delta ℓ} {γ : SL(2,ℤ)}

theorem Borel.unit (h : Borel N A) (hc : N.Coprime ℓ) : IsUnit (A.1 0 0 : ZMod N) := by
  have hu : IsUnit (ℓ : ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
  have e : (A.1 0 0 : ZMod N) * (A.1 1 1 : ZMod N) = ℓ := by
    unfold Borel at h
    simpa [Matrix.det_fin_two,h] using congrArg (fun x : ℤ => (x : ZMod N)) A.2
  exact isUnit_of_mul_isUnit_left (e.symm ▸ hu)

theorem Borel.smul_iff (h : Borel N A) (hc : N.Coprime ℓ) :
    Borel N (γ • A) ↔ γ ∈ Gamma0 N := by
  have hu := h.unit hc
  unfold Borel at *
  simp [val_smul, Matrix.mul_apply,Fin.sum_univ_two,h,hu.mul_left_eq_zero]

theorem Borel.right (h : Borel N A) (hg : γ ∈ Gamma0 N) : Borel N (right A γ) := by
  unfold Borel at *
  simp [val_right,Matrix.mul_apply,Fin.sum_univ_two,h,Gamma0_mem.mp hg]

theorem Borel.adj (h : Borel N A) : Borel N (adj A) := by
  simpa [Borel,Delta.adj,Matrix.adjugate_fin_two] using h

def adjEquiv (N ℓ : ℕ) : Equiv.Perm {A : Delta ℓ // Borel N A} :=
  Function.Involutive.toPerm (fun A => ⟨adj A.1,A.2.adj⟩) (fun _ => Subtype.ext (adj_adj _))

end

/-- Determinant-ℓ Borel matrices parameterized uniquely. -/
def borelEquiv (hc : N.Coprime ℓ) :
    Idx ℓ × Gamma0 N ≃ {A : Delta ℓ // Borel N A} :=
  Equiv.ofBijective (fun (i,γ) =>
    ⟨γ.val • rep i,((borel_rep N i).smul_iff hc).mpr γ.2⟩) (by
      constructor
      · rintro ⟨i,γ⟩ ⟨j,δ⟩ h
        obtain ⟨h,e⟩ := rep_smul_unique (congrArg Subtype.val h)
        exact Prod.ext h (Subtype.ext e)
      · rintro ⟨A,hA⟩
        obtain ⟨i,γ,rfl⟩ := exists_rep A
        exact ⟨⟨i,γ,((borel_rep N i).smul_iff hc).mp hA⟩,rfl⟩)

end Delta


variable {f : ℍ → ℂ}

omit [Fact ℓ.Prime] in
theorem slash_rel [NeZero ℓ] (f : ℍ → ℂ) (k : ℤ) {γ δ : SL(2,ℤ)} {A B : Delta ℓ}
    (h : right A γ = δ • B) :
    (f ∣[k] (rat A)) ∣[k] γ = (f ∣[k] δ) ∣[k] (rat B) := by
  rw [← GQ.slash_int, ← SlashAction.slash_mul, ← rat_right,h,
    rat_smul,SlashAction.slash_mul,GQ.slash_int]

theorem invariant_T (hf : Invariant (Gamma0 N) 2 f) (hc : N.Coprime ℓ) :
    Invariant (Gamma0 N) 2 (T ℓ f) := by
  intro γ hg
  obtain ⟨π,hπ⟩ := perm (ℓ := ℓ) γ
  rw [T_sum,SlashAction.sum_slash]
  refine Fintype.sum_equiv π _ _ fun i => ?_
  obtain ⟨δ,h⟩ := hπ i
  have h' : Borel N (δ • rep (π i)) := h ▸ (borel_rep _ _).right hg
  rw [slash_rel _ _ h, hf δ (((borel_rep _ _).smul_iff hc).mp h')]

theorem form_T (hf : IsForm (Gamma0 N) 2 f) (hc : N.Coprime ℓ) :
    IsForm (Gamma0 N) 2 (T ℓ f) :=
  ⟨hf.controlled.heckeT ℓ,invariant_T hf.invariant hc⟩

theorem cusp_T (hf : IsCuspForm (Gamma0 N) 2 f) (hc : N.Coprime ℓ) :
    IsCuspForm (Gamma0 N) 2 (T ℓ f) :=
  ⟨form_T hf.form hc,hf.vanishing.heckeT ℓ⟩


private theorem u_delta (hd : ℓ ∣ N) {γ δ : SL(2,ℤ)} (hg : γ ∈ Gamma0 N)
    {b : ZMod ℓ} {j : Idx ℓ} (h : right (rep (some b)) γ = δ • rep j) :
    (∃ x, j = some x) ∧ δ ∈ Gamma0 (ℓ*N) := by
  cases j with
  | none =>
    have c := Gamma0_mem.mp (gamma0_mono hd hg)
    have a := congrArg (fun A => (A.1 0 0 : ZMod ℓ)) h
    simp [val_right, val_smul, rep, Matrix.mul_apply,Fin.sum_univ_two,c] at a
    have e := congrArg (fun x : ℤ => (x : ZMod ℓ)) γ.property
    simp only [Matrix.det_fin_two] at e
    simp [c,a] at e
  | some x =>
    refine ⟨⟨x,rfl⟩,?_⟩
    have c := congrArg (fun A => A.1 1 0) h
    simp [val_right,val_smul,rep,Matrix.mul_apply,Fin.sum_univ_two] at c
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
    rw [← c,Nat.cast_mul]
    exact mul_dvd_mul_left _ hg

theorem lower_U (hf : Invariant (Gamma0 (ℓ*N)) 2 f) (hd : ℓ ∣ N) :
    Invariant (Gamma0 N) 2 (U ℓ f) := by
  intro γ hg
  obtain ⟨π,hπ⟩ := perm (ℓ := ℓ) γ
  have h (b) : ∃ x, π (some b) = some x := by
    obtain ⟨δ,hδ⟩ := hπ (some b)
    exact (u_delta hd hg hδ).1
  choose p hp using h
  have hi : Function.Injective p := by
    intro b b' e
    exact Option.some.inj (π.injective (by rw [hp,hp,e]))
  rw [U_apply,SlashAction.sum_slash]
  refine Fintype.sum_equiv (Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi))
    _ _ fun b => ?_
  obtain ⟨δ,hδ⟩ := hπ (some b)
  rw [hp] at hδ
  rw [Equiv.ofBijective_apply, ← rat_some, slash_rel _ _ hδ,
    hf _ (u_delta hd hg hδ).2,rat_some]

theorem lower_of_U (hf : Invariant (Gamma0 (ℓ*N)) 2 f) (hd : ℓ ∣ N)
    {c : ℂ} (hc : c ≠ 0) (he : U ℓ f = c • f) :
    Invariant (Gamma0 N) 2 f := by
  simpa only [he,inv_smul_smul₀ hc] using (lower_U hf hd).smul c⁻¹

/-- Simultaneously lower at all primes with nonzero eigenvalue. -/
theorem lower {N : ℕ} [NeZero N] (hf : Invariant (Gamma0 N) 2 f) :
    ∃ M, M ∣ N ∧ Invariant (Gamma0 M) 2 f ∧ ∀ q : Nat.Primes,
      (∃ c : ℂ, c ≠ 0 ∧ U q f = c • f) → ¬ (q:ℕ)^2 ∣ M := by
  classical
  have h : ∃ M, M ∣ N ∧ Invariant (Gamma0 M) 2 f := ⟨N,dvd_rfl,hf⟩
  obtain ⟨d,i⟩ := Nat.find_spec h
  refine ⟨_,d,i,?_⟩
  rintro q ⟨c,hc,he⟩ ⟨t,ht⟩
  rw [sq,mul_assoc] at ht
  rw [ht] at d i
  have hd := dvd_trans (dvd_mul_left ..) d
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos N)
  have hl := Nat.find_min' h ⟨hd, lower_of_U i (dvd_mul_right ..) hc he⟩
  rw [ht] at hl
  exact (not_lt_of_ge hl) (lt_mul_of_one_lt_left hp q.property.one_lt)

/-! ### Cuspidality at split primes -/

open ModularGroup (coe_T_zpow)

private def twist : Idx ℓ → SL(2,ℤ)
  | none => 1
  | some b => ModularGroup.T ^ (-(b.val : ℤ))

private def rb (i : Idx ℓ) := twist i • rep i

private def red (N) := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin 2)

omit [Fact ℓ.Prime] in
private theorem red_rb (hc : (ℓ : ZMod N) = 1) (i : Idx ℓ) :
    red N (rb i).1 = 1 := by
  ext a b
  change ((rb i).1 a b : ZMod N) = _
  cases i <;> fin_cases a <;> fin_cases b <;>
    simp only [rb,val_smul,twist,coe_T_zpow] <;>
    simp [rep,Matrix.mul_apply,Fin.sum_univ_two,hc]

private theorem T_rb (hf : Invariant (Gamma0 N) 2 f) :
    T ℓ f = ∑ i : Idx ℓ, f ∣[𝟚] (rat (rb i)) := by
  rw [T_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : twist i ∈ Gamma0 N := by
    cases i <;> simp [twist,coe_T_zpow]
  rw [rb,rat_smul,SlashAction.slash_mul,GQ.slash_int,hf _ h]

private theorem slash_split (hf : Invariant (Gamma0 N) 2 f)
    (hc : (ℓ : ZMod N) = 1) (γ : SL(2,ℤ)) :
    (T ℓ f) ∣[𝟚] γ = ∑ i : Idx ℓ, (f ∣[𝟚] γ) ∣[𝟚] (rat (rb i)) := by
  obtain ⟨π,hπ⟩ := perm_twisted (ℓ := ℓ) twist γ
  rw [T_rb hf, SlashAction.sum_slash]
  refine Fintype.sum_equiv π _ _ fun i => ?_
  obtain ⟨δ,h⟩ := hπ i
  change right (rb i) γ = δ • rb (π i) at h
  have e := congrArg (fun A => red N A.1) h
  simp only [val_right,val_smul,map_mul,red_rb hc,one_mul,mul_one] at e
  have de : δ * γ⁻¹ ∈ Gamma N := by
    rw [Gamma_mem', map_mul, map_inv,mul_inv_eq_one]
    exact Subtype.ext e.symm
  rw [slash_rel _ _ h]
  nth_rw 1 [← inv_mul_cancel_right δ γ]
  rw [SlashAction.slash_mul,hf _ (gamma_le_gamma0 _ de)]

private theorem limit_rb {c : ℂ} (hf : Tendsto f atImInfty (𝓝 c)) :
    Tendsto (∑ i : Idx ℓ, f ∣[𝟚] (rat (rb i))) atImInfty (𝓝 ((ℓ+1)*c)) := by
  have v : Tendsto (f ∣[𝟚] (rat (rb (ℓ := ℓ) none))) atImInfty (𝓝 (ℓ*c)) := by
    rw [rb,twist,one_smul,rat_none,funext (slash_vMat f ℓ)]
    exact Tendsto.const_mul _ (hf.comp (tendsto_smul_atImInfty (by simp)))
  have u (b : ZMod ℓ) : Tendsto (f ∣[𝟚] (rat (rb (some b))))
      atImInfty (𝓝 ((ℓ:ℂ)⁻¹*c)) := by
    rw [rb,rat_smul,rat_some,SlashAction.slash_mul,GQ.slash_int,twist,
      slash_T, funext (slash_uMat _ _ _)]
    refine Tendsto.const_mul _ ((hf.comp ?_).comp (tendsto_smul_atImInfty (by simp)))
    rw [atImInfty,tendsto_comap_iff]
    simpa [Function.comp_def] using tendsto_comap
  have s := v.add (tendsto_finsetSum Finset.univ (fun b _ => u b))
  rw [Fintype.sum_option]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne ℓ : (ℓ:ℂ) ≠ 0)] at s
  rw [add_mul,one_mul,Finset.sum_fn]
  exact s

theorem split_cusp [NeZero N] (hf : IsForm (Gamma0 N) 2 f)
    (hc : (ℓ : ZMod N) = 1) :
    IsCuspForm (Gamma0 N) 2 (T ℓ f - ((ℓ:ℂ)+1) • f) := by
  have cp : ℓ.Coprime N := (ZMod.isUnit_iff_coprime ℓ N).mp (by rw [hc]; exact isUnit_one)
  refine ⟨(form_T hf cp.symm).sub (hf.smul _), fun γ => ?_⟩
  have h := ((hf.mono (gamma_le_gamma0 _)).slash_gamma γ).qseries.limit
    (by exact_mod_cast NeZero.pos N)
  rw [sub_eq_add_neg,SlashAction.add_slash, slash_split hf.invariant hc,
    SlashAction.neg_slash, ModularForm.SL_smul_slash, ← sub_eq_add_neg]
  have he := (limit_rb (ℓ := ℓ) h).sub (h.const_mul ((ℓ:ℂ)+1))
  rw [sub_self] at he
  exact he

end Hecke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
