module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mode

/-!
# The unipotent branch
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

variable {p q : Nat.Primes}

lemma cast_add_one_ne (q : Nat.Primes) {R : Type*} [Semiring R] [CharZero R] :
    (q.val + 1 : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q.val

section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

namespace Mat
variable {F N : Mat R}
    (h : F * N = (q.val : R) • (N * F)) (ht : N.trace = 0)
include h ht

lemma right_scale :
    (q.val + 1 : R) • (N * F) = F.trace • N := by
  have hz : (F * N).trace = 0 := by
    have hq : (q.val : R) ≠ 1 := by exact_mod_cast q.2.ne_one
    have he := congrArg Matrix.trace h
    rw [Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm N] at he
    exact (mul_eq_zero.mp (show ((q.val : R) - 1) * (F*N).trace = 0 by linear_combination -he)).resolve_left
      (sub_ne_zero.mpr hq)
  have he := polar F N
  rw [ht,hz,h,zero_smul,mul_zero,sub_self,zero_smul,add_zero,sub_zero] at he
  rwa [add_smul,one_smul]

lemma right_trace (hd : F.det = q.val) (hn : N ≠ 0) :
    F.trace ^ 2 = (q.val + 1 : R)^2 := by
  have he := right_scale h ht
  have h₂ : F.trace • (N * F) = (q.val + 1 : R) • N := by
    have hh := congrArg (· * F) he
    rw [smul_mul_assoc,smul_mul_assoc,mul_assoc,← pow_two,sq,hd,mul_sub,
      mul_smul_comm,mul_smul_comm,mul_one,smul_sub] at hh
    rw [add_smul,one_smul,add_sub_right_comm,add_eq_right,sub_eq_zero,
      smul_comm (q.val + 1 : R)] at hh
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr q.2.ne_zero) hh
  rw [← smul_left_inj hn,pow_two,pow_two,mul_smul,mul_smul,← he,smul_comm,h₂]

lemma right_st {σ : ℤ} (he : F.trace = (σ : R) * (q.val + 1)) :
    (F - (σ : Mat R) * q.val) * N = 0 ∧ N * (F - (σ : Mat R)) = 0 := by
  have h₂ : N * F = (σ : R) • N := by
    have e := right_scale h ht
    rw [he,mul_comm,mul_smul] at e
    exact smul_right_injective _ (cast_add_one_ne q) e
  constructor
  · rw [sub_mul,h,h₂,smul_comm,Algebra.smul_def,Algebra.smul_def,map_intCast,
      map_natCast,mul_assoc,sub_self]
  · rw [mul_sub,h₂,Algebra.smul_def,Algebra.commutes,map_intCast,sub_self]
end Mat

namespace GRep

variable [TopologicalSpace R] [Algebra ℤ_[p] R] {ρ : GRep (Gq q) R}
    (hne : q ≠ p) (hc : ρ.Cyclo p) (h : ρ.Tame)
    {τ : Gq q} (ht : IsTameGen τ) (hu : ρ.tr τ = 2)
include hne hc h ht hu

omit [IsDomain R] [CharZero R] in
private lemma relation :
    ρ (Fq q) * (ρ τ - 1) = (q.val : R) • ((ρ τ - 1) * ρ (Fq q)) ∧ (ρ τ - 1).trace = 0 := by
  rw [mul_sub,tame_conj h ht.mem,Mat.unip_pow (hc.Iq hne ht.mem) hu,
    add_mul,one_mul,smul_mul_assoc,mul_one,add_sub_cancel_left]
  exact ⟨rfl,by rw [Matrix.trace_sub,Mat.trace_one,sub_eq_zero]; exact hu⟩

lemma Tame.st {σ : ℤ} (he : ρ.tr (Fq q) = (σ : R) * (q.val + 1)) :
    ρ.St τ σ := by
  obtain ⟨h₁,h₂⟩ := relation hne hc h ht hu
  obtain ⟨hl,hr⟩ := Mat.right_st h₁ h₂ he
  exact ⟨hu,he,hl,hr⟩

variable [T2Space R] (hr : ¬ ρ.Unram)
include hr

lemma Tame.tr_Fq :
    ρ.tr (Fq q) ^ 2 = (q.val + 1 : R)^2 := by
  obtain ⟨h₁,h₂⟩ := relation hne hc h ht hu
  exact Mat.right_trace h₁ h₂ (hc.Fq hne)
    (sub_ne_zero.mpr fun e => hr (tame_unram ht h e))

lemma Tame.exists_st : ∃ σ : ℤ, σ ^ 2 = 1 ∧ ρ.St τ σ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.tr_Fq hne hc ht hu hr) with he | he
  · exact ⟨1,by decide,h.st hne hc ht hu (by simpa using he)⟩
  · exact ⟨-1,by decide,h.st hne hc ht hu (by simpa using he)⟩
end GRep

end

namespace LocalRestore
variable {r : GRep (Gq q) (ZMod p)} {ρ : GRep (Gq q) ℤ_[p]}
    (h : LocalRestore r ρ) (hp : 2 < p.val) (hne : q ≠ p)
    (hu : r.Unram)
include h hp hne hu

lemma tr_two {τ : Gq q} (ht : τ ∈ Iq q) : ρ.tr τ = 2 :=
  h.tr_unip hp hne hu.tame.abelian ht (hu τ ht)

lemma tr_Fq (hr : ¬ ρ.Unram) :
    ρ.tr (Fq q) ^ 2 = (q.val + 1 : ℤ_[p]) ^ 2 := by
  obtain ⟨τ,ht⟩ := exists_isTameGen q
  exact (h.tame hne hu.tame).tr_Fq hne h.cyclo ht (h.tr_two hp hne hu ht.mem) hr

lemma exists_st {τ : Gq q} (ht : IsTameGen τ) (hr : ¬ ρ.Unram) :
    ∃ σ : ℤ, σ ^ 2 = 1 ∧ ρ.St τ σ :=
  (h.tame hne hu.tame).exists_st hne h.cyclo ht (h.tr_two hp hne hu ht.mem) hr

end LocalRestore

section
variable {R : Type*} [CommRing R] [TopologicalSpace R]

namespace GRep
/-- Kill inertia, preserve Frobenius. -/
@[expose] def calm (ρ : GRep (Gq q) R) : GRep (Gq q) R :=
  ρ.comp (unramProj q)

lemma calm_unram (ρ : GRep (Gq q) R) : ρ.calm.Unram := by
  intro σ hσ; change ρ (unramProj q σ) = _; rw [unramProj_inertia hσ,map_one]
lemma calm_Fq (ρ : GRep (Gq q) R) : ρ.calm (Fq q) = ρ (Fq q) :=
  congrArg ρ unramProj_Fq
lemma calm_Fq_tr (ρ : GRep (Gq q) R) : ρ.calm.tr (Fq q) = ρ.tr (Fq q) :=
  congrArg Matrix.trace ρ.calm_Fq

lemma Unram.st {ρ : GRep (Gq q) R} (h : ρ.Unram) {τ : Gq q} (ht : τ ∈ Iq q) {σ : ℤ}
    (he : ρ.tr (Fq q) = (σ : R) * (q.val + 1)) : ρ.St τ σ :=
  ⟨by rw [tr,h τ ht,Mat.trace_one],he,
    by rw [h τ ht,sub_self,mul_zero],by rw [h τ ht,sub_self,zero_mul]⟩

end GRep
end

lemma LocalRestore.calm {r : GRep (Gq q) (ZMod p)} {ρ : GRep (Gq q) ℤ_[p]}
    (h : LocalRestore r ρ) (hne : q ≠ p) (hu : r.Unram) : LocalRestore r ρ.calm where
  cyclo x := by
    change (ρ (unramProj q x)).det = _
    rw [← h.cyclo]
    conv_rhs =>
      rw [← inv_mul_cancel_right x (unramProj q x),map_mul,Matrix.det_mul,
        h.cyclo.Iq hne (unramProj_mod x),one_mul]
  red := by
    apply DFunLike.ext
    intro x
    change ρ.extend (ZMod p) (unramProj q x) = r x
    rw [h.red]
    conv_rhs => rw [← inv_mul_cancel_right x (unramProj q x),map_mul,hu _ (unramProj_mod x),one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
