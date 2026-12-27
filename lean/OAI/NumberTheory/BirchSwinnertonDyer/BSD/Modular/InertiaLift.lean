module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameAPI

/-!
# Wild rigidity and conjugacy, away from p
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Filter Topology

variable {p q : Nat.Primes} {r : GRep (Gq q) (ZMod p)}

lemma rep_eq {G M : Type*} [Group G] [Monoid M] [TopologicalSpace G] [TopologicalSpace M]
    (ρ : G →ₜ* M) (a b : G) : ρ a = ρ b ↔ ρ (a⁻¹*b) = 1 :=
  ⟨fun he => by rw [map_mul,← he,← map_mul,inv_mul_cancel,map_one], fun he => by
    conv_rhs => rw [← mul_inv_cancel_left a b,map_mul,he,mul_one]⟩

lemma GRep.Unram.tame {R : Type*} [CommRing R] [TopologicalSpace R]
    {ρ : GRep (Gq q) R} (h : ρ.Unram) : ρ.Tame :=
  fun w hw => h w (Wq_le _ hw)

lemma GRep.Tame.abelian {R : Type*} [CommRing R] [TopologicalSpace R]
    {ρ : GRep (Gq q) R} (h : ρ.Tame) : ρ.AbelianInertia := by
  intro a ha b hb
  rw [Commute,SemiconjBy,← map_mul,← map_mul,rep_eq]
  exact h _ (Iq_comm_mod_wild ha hb)

namespace LocalLift
variable {ρ : GRep (Gq q) (Cp p)} (h : LocalLift r ρ)

include h

lemma wild_ker (hne : q ≠ p) {w : Gq q} (hw : w ∈ Wq q) (hr : r w = 1) :
    ρ w = 1 := by
  by_contra hc
  let d := ρ w - 1
  obtain ⟨⟨i,j⟩,hmax⟩ := Finite.exists_max (fun ij : Fin 2 × Fin 2 => ‖d ij.1 ij.2‖)
  let D := ‖d i j‖
  have bd (k l) : ‖d k l‖ ≤ D := hmax (k,l)
  have hD : 0 < D := by
    by_contra! hh
    apply hc
    rw [← sub_eq_zero]
    ext k l
    exact norm_le_zero_iff.mp ((bd k l).trans hh)
  have key (n : ℕ) :
      ‖(ρ (w ^ n) - 1) i j - n * d i j‖ < D := by
    induction n with
    | zero => simpa using hD
    | succ n ih =>
      let A := ρ (w ^ n) - 1
      have hi (k : Fin 2) : ‖A i k * d k j‖ < D := by
        have hz := h.red (w ^ n) i k
        rw [map_pow r,hr,one_pow] at hz
        have ha : ‖A i k‖ < 1 := by
          simp only [A,Matrix.sub_apply,Matrix.one_apply]
          rw [Matrix.one_apply] at hz
          split at hz
          · rw [_root_.ite_eq_left ‹i = k›]
            exact (hz.eq_iff Reduces.one).mp rfl
          · rw [_root_.ite_eq_right ‹¬i = k›]
            exact (hz.eq_iff Reduces.zero).mp rfl
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bd _ _) (norm_nonneg _))
          (mul_lt_of_lt_one_left hD ha)
      have eq : ρ (w ^ (n+1)) - 1 = A * d + A + d := by
        rw [pow_succ,map_mul]
        simp only [A,d,mul_sub,sub_mul,mul_one,one_mul]
        abel
      rw [eq,Matrix.add_apply,Matrix.add_apply,Nat.cast_succ,add_mul,one_mul,
        add_sub_add_right_eq_sub,add_sub_assoc]
      apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
      refine max_lt ?_ ih
      rw [Matrix.mul_apply,Fin.sum_univ_two]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (hi _) (hi _))
  have ht : ∀ᶠ g in 𝓝 (1 : Gq q), ‖(ρ g - 1) i j‖ < D :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hD)
  obtain ⟨n,hn⟩ := ((Wq_tendsto hw).eventually ht).exists
  have hq : ‖(q.val : Cp p)‖ = 1 := (Reduces.natCast _).norm_eq_one fun he =>
    hne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp
      ((CharP.cast_eq_zero_iff _ p.val _).mp he)).symm))
  have hh := key (q.val ^ n)
  rw [norm_sub_rev] at hh
  have := (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hh hn)
  rw [sub_add_cancel,norm_mul,Nat.cast_pow,norm_pow,hq,one_pow,one_mul] at this
  exact lt_irrefl D this

lemma tame (hne : q ≠ p) (hr : r.Tame) : ρ.Tame :=
  fun _ hw => h.wild_ker hne hw (hr _ hw)

lemma abelian (hne : q ≠ p) (hr : r.AbelianInertia) : ρ.AbelianInertia := by
  intro a ha b hb
  rw [Commute,SemiconjBy,← map_mul,← map_mul,rep_eq]
  apply h.wild_ker hne (Iq_comm_mod_wild ha hb)
  rw [← rep_eq,map_mul,map_mul]
  exact hr a ha b hb

end LocalLift

lemma GRep.tame_conj_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    {ρ : GRep (Gq q) R} (h : ρ.AbelianInertia)
    {d : ℕ} (hd : ∀ w ∈ Wq q, ρ w ^ d = 1)
    {τ : Gq q} (ht : τ ∈ Iq q) :
    ρ (Fq q * τ ^ d * (Fq q)⁻¹) = ρ τ ^ (q.val * d) := by
  let w := (τ ^ q.val)⁻¹ * (Fq q * τ * (Fq q)⁻¹)
  have hw : w ∈ Wq q := Fq_conj ht
  have he : Fq q * τ * (Fq q)⁻¹ = τ ^ q.val * w := (mul_inv_cancel_left ..).symm
  rw [← conj_pow,he,map_pow,map_mul,
    (h _ ((Iq q).pow_mem ht _) _ (Wq_le _ hw)).mul_pow, hd w hw,mul_one,map_pow,pow_mul]

lemma LocalLift.tame_conj_pow {ρ : GRep (Gq q) (Cp p)}
    (h : LocalLift r ρ) (hne : q ≠ p) (hr : r.AbelianInertia)
    {d : ℕ} (hd : ∀ w ∈ Wq q, r w ^ d = 1)
    {τ : Gq q} (ht : τ ∈ Iq q) :
    ρ (Fq q * τ ^ d * (Fq q)⁻¹) = ρ τ ^ (q.val * d) := by
  apply GRep.tame_conj_pow (h.abelian hne hr) _ ht
  intro w hw
  rw [← map_pow]
  exact h.wild_ker hne ((Wq q).pow_mem hw d) (by rw [map_pow,hd w hw])

lemma exists_wild_exponent (r : GRep (Gq q) (ZMod p)) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ w ∈ Wq q, r w ^ d = 1 := by
  refine ⟨Nat.card (Mat (ZMod p))ˣ,Nat.card_pos.ne',fun w _ => ?_⟩
  exact congrArg Units.val (show (r.toMonoidHom.toHomUnits w) ^ Nat.card (Mat (ZMod p))ˣ = 1 from pow_card_eq_one')

section
variable {ρ : GRep (Gq q) ℤ_[p]}

lemma zcp_injective (p : Nat.Primes) :
    Function.Injective (algebraMap ℤ_[p] (Cp p)) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_zcp p)).injective

lemma zcp_mat_injective (p : Nat.Primes) :
    Function.Injective ((algebraMap ℤ_[p] (Cp p)).mapMatrix (m := Fin 2)) := by
  intro A B h
  ext i j
  exact zcp_injective p (congrArg (fun M => M i j) h)

lemma tame_extend_iff : (ρ.extend (Cp p)).Tame ↔ ρ.Tame := by
  let f := (algebraMap ℤ_[p] (Cp p)).mapMatrix (m := Fin 2)
  change (∀ w ∈ Wq q, f (ρ w) = 1) ↔ ∀ w ∈ Wq q, ρ w = 1
  simp_rw [map_eq_one_iff f (zcp_mat_injective p)]

lemma unram_extend_iff : (ρ.extend (Cp p)).Unram ↔ ρ.Unram := by
  let f := (algebraMap ℤ_[p] (Cp p)).mapMatrix (m := Fin 2)
  change (∀ w ∈ Iq q, f (ρ w) = 1) ↔ ∀ w ∈ Iq q, ρ w = 1
  simp_rw [map_eq_one_iff f (zcp_mat_injective p)]

lemma LocalRestore.tame (h : LocalRestore r ρ) (hne : q ≠ p) (hr : r.Tame) :
    ρ.Tame :=
  tame_extend_iff.mp (h.lift.tame hne hr)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
