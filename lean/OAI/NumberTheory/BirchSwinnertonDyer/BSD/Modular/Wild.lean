module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Normalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Distance

/-!
# The wild tone in residual characteristic three
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

variable {p q : Nat.Primes}

namespace GRep

lemma Tame.trace_constant {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {r : GRep (Gq q) R} (h : r.Tame)
    {τ : Gq q} (ht : IsTameGen τ) (hd : (r τ).det = 1)
    (d : ℕ) (hu : r.tr (τ ^ d) = 2) {x} (hx : x ∈ Iq q) :
    r.tr (x ^ d) = 2 := by
  refine ht.induction (P := fun y => r.tr (y ^ d) = 2) hx
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro n w hw
  rw [tr,map_pow,map_mul,h w hw,mul_one,map_pow,pow_right_comm]
  rw [tr,map_pow] at hu
  rw [Mat.trace_pow (by rw [Matrix.det_pow,hd,one_pow]),hu,
    Polynomial.Chebyshev.C_eval_two]

variable {r : GRep (Gq q) (ZMod p)}
variable (hne : q ≠ p) (hc : r.Cyclo p) (hm : r.Mild)
include hne hc hm

lemma Mild.tr_ne (h : r.Tame) {τ : Gq q} (ht : IsTameGen τ) : r.tr τ ≠ -2 := by
  intro he
  obtain ⟨σ,hs,hσ⟩ := hm.generator h
  have hu : r.tr (τ ^ 2) = 2 := by
    rw [tr,map_pow,Mat.trace_sq,hc.Iq hne ht.mem,show (r τ).trace = -2 from he]
    ring
  have hs2 := h.trace_constant ht (hc.Iq hne ht.mem) 2 hu hs.mem
  rw [tr,map_pow,Mat.trace_sq,hc.Iq hne hs.mem] at hs2
  have hs1 : r.tr σ = 2 :=
    (Mat.trace_pm (by unfold tr; linear_combination hs2)).resolve_right hσ
  apply hσ
  rw [hs1,← he]
  simpa using (h.trace_constant hs (hc.Iq hne hs.mem) 1 (by simpa using hs1) ht.mem).symm

lemma Mild.not_scalar (h : r.Tame) (hr : ¬ r.Unram)
    {τ : Gq q} (ht : IsTameGen τ) : ¬ (r τ).IsScalar := by
  rintro ⟨t,he⟩
  have hd := hc.Iq hne ht.mem
  rw [he,Mat.det_scalar,sq_eq_one_iff] at hd
  rcases hd with rfl|rfl
  · exact hr (tame_unram ht h (by rw [he,one_smul]))
  · apply hm.tr_ne hne hc h ht
    rw [tr,he,neg_smul,one_smul,Matrix.trace_neg,Mat.trace_one]

private lemma wild_witness (hw : ¬ r.Tame) :
    ∃ w ∈ Wq q, r.tr w ^ 2 ≠ 4 := by
  by_contra! he
  exact hw (hm.tame hc hne he)

lemma Mild.wild_gen (hw : ¬ r.Tame) (ha : r.AbelianInertia) :
    ∃ τ, IsTameGen τ ∧ r.tr τ ^ 2 ≠ 4 := by
  by_contra! hf
  have low {τ} (ht : IsTameGen τ) : r τ ^ (2 * p.val) = 1 := by
    have hd := hc.Iq hne ht.mem
    rw [pow_mul,Mat.unip_pow (by rw [Matrix.det_pow,hd,one_pow]) (by
      rw [Mat.trace_sq,show (r τ).trace ^ 2 = 4 from hf τ ht,hd]; ring)]
    simp
  obtain ⟨w,hwi,hf⟩ := wild_witness hne hc hm hw
  have hwi' := Wq_le _ hwi
  obtain ⟨τ,ht⟩ := exists_isTameGen q
  have hp := low (ht.mul hwi)
  rw [map_mul,(ha _ ht.mem _ hwi').mul_pow,low ht,one_mul,pow_mul] at hp
  obtain ⟨n,hn⟩ := Wq_pow_discrete r hwi
  have h2 := pow_gcd_eq_one.mpr ⟨hp,show (r w ^ 2) ^ (q.val ^ n) = 1 by
    rw [pow_right_comm,hn,one_pow]⟩
  have cp : p.val.Coprime q.val :=
    (Nat.coprime_primes p.2 q.2).mpr fun he => hne (Subtype.ext he.symm)
  rw [(cp.pow_right _).gcd_eq_one,pow_one] at h2
  have he := Mat.trace_sq (r w)
  rw [h2,Mat.trace_one,hc.Iq hne hwi'] at he
  exact hf (by unfold tr; linear_combination -he)

end GRep

private lemma z3_zero (hp : p.val = 3) :
    ∀ x : ZMod p, x ^ 2 ≠ 4 → x = 0 := by rw [show p = ⟨3, by decide⟩ from Subtype.ext hp]; decide +kernel

variable {r : GRep (Gq q) (ZMod p)}
variable (hp : p.val = 3) (hne : q ≠ p) (hc : r.Cyclo p)
include hp hne hc

lemma wild_pow_four (w : Gq q) (hw : w ∈ Wq q) : r w ^ 4 = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by rw [show p = ⟨3, by decide⟩ from Subtype.ext hp]; decide
  by_cases ht : r.tr w ^ 2 = 4
  · rcases GRep.wild_pm hc hne h2 hw ht with he|he
    · rw [he,one_pow]
    · rw [he,show 4=2*2 from rfl,pow_mul,pow_two (-1 : Mat (ZMod p)),neg_mul_neg,one_mul,one_pow]
  have hz : (r w).trace = 0 := z3_zero hp _ ht
  rw [show 4=2*2 from rfl,pow_mul,Mat.sq (r w),hz,hc.Iq hne (Wq_le _ hw),zero_smul,
    one_smul,zero_sub,pow_two,neg_mul_neg,one_mul]

variable (hw : ¬ r.Tame)
include hw

lemma wild_two : q.val = 2 := by
  by_contra hq
  apply hw
  intro w hwi
  obtain ⟨n,hn⟩ := Wq_pow_discrete r hwi
  have h := pow_gcd_eq_one.mpr ⟨hn,wild_pow_four hp hne hc w hwi⟩
  have cp := (Nat.coprime_primes q.2 Nat.prime_two).mpr hq
  rwa [show 4 = 2^2 from rfl, (cp.pow _ _).gcd_eq_one,pow_one] at h

variable (ha : r.AbelianInertia) {τ : Gq q} (ht : τ ∈ Iq q) (hreg : r.tr τ ^ 2 ≠ 4)
include ha ht hreg

lemma LocalLift.wild {ρ : GRep (Gq q) (Cp p)} (h : LocalLift r ρ) :
    ρ.tr τ = 0 ∨ ρ.tr τ ^ 2 = 3 := by
  have red := h.red_tr τ
  rw [z3_zero hp _ hreg] at red
  have hd := h.cyclo.Iq hne ht
  have he := h.echo hne ha (wild_pow_four hp hne hc) ht
  rw [GRep.tr,← Mat.trace_pow hd,← Mat.trace_pow hd] at he
  have hq := wild_two hp hne hc hw
  have heq : (ρ τ ^ (4*2)).trace = (ρ τ ^ 4).trace := by rw [show 4*2=q.val*4 by rw [hq]]; exact he
  rw [show 4 = 2*2 from rfl] at heq
  simp only [pow_mul,Mat.trace_sq,Matrix.det_pow,hd,one_pow] at heq
  let t := ρ.tr τ
  have he' : t ^ 2 * (t ^ 2 - 3) * (t ^ 2 - 4) * (t ^ 2 - 1) = 0 := by
    unfold t GRep.tr; linear_combination heq
  have hr : Reduces (t ^ 2) 0 := by simpa [pow_two,t] using red.mul red
  have h1 : t ^ 2 - 1 ≠ 0 := (hr.sub Reduces.one).ne_zero (by simp)
  have h4 : t ^ 2 - 4 ≠ 0 := by
    have r4 : Reduces (4 : Cp p) 4 := by simpa using Reduces.natCast (p := p) 4
    exact (hr.sub r4).ne_zero (by rw [show p = ⟨3, by decide⟩ from Subtype.ext hp]; decide)
  rwa [mul_eq_zero,or_iff_left h1,mul_eq_zero,or_iff_left h4,mul_eq_zero,
    sub_eq_zero,sq_eq_zero_iff] at he'

lemma LocalRestore.wild {ρ : GRep (Gq q) ℤ_[p]} (h : LocalRestore r ρ) :
    ρ.tr τ = 0 := by
  have hh := h.lift.wild hp hne hc hw ha ht hreg
  rw [GRep.extend_tr] at hh
  rcases hh with hh|hh
  · exact zcp_injective p (by rw [hh,map_zero])
  have he : ρ.tr τ ^ 2 = (p.val : ℤ_[p]) := by
    apply zcp_injective p
    rw [map_pow,hh,map_natCast]
    exact_mod_cast hp.symm
  have hz : algebraMap ℤ_[p] (ZMod p) (ρ.tr τ) = 0 := by
    rw [h.red_tr,z3_zero hp _ hreg]
  have hd := norm_of_red_zero hz
  rw [← he,norm_pow] at hd
  rw [red_eq_zero] at hz
  exact norm_le_zero_iff.mp (by by_contra! hpos; nlinarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
