module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mild
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameCyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.QuadTwo

/-!
# Twisting to mildness

Quadratic local cleanup, assembled by independent Dirichlet factors.
At odd q, scalar wild is trivial; on τ we can flip sign.
At q=2, scalar wild can be killed simultaneously with all unwanted
tame signs by the character δ(σ) on inertia given by comparing
ρ(FσF⁻¹) with ρ(σ)². It is invariant under conjugation and
extends, hence comes on inertia from a Dirichlet factor.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open BSD.Common

variable {p q : Nat.Primes}

namespace GRep
variable {r : GRep (Gq q) (ZMod p)}

private lemma qpow_ne (hne : q ≠ p) (n : ℕ) : ((q.val ^ n : ℕ) : ZMod p) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ fun he => hne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp
    ((CharP.cast_eq_zero_iff _ p.val _).mp he)).symm))

lemma wild_pm (hc : r.Cyclo p) (hne : q ≠ p) (h2 : (2 : ZMod p) ≠ 0)
    {w : Gq q} (hw : w ∈ Wq q) (ht : r.tr w ^ 2 = 4) : r w = 1 ∨ r w = -1 := by
  obtain ⟨n,hn⟩ := Wq_pow_discrete r hw
  exact Mat.plusminus h2 (hc.Iq hne (Wq_le _ hw)) ht (qpow_ne hne n) hn

lemma Mild.tame (h : r.Mild) (hc : r.Cyclo p) (hne : q ≠ p)
    (hw : ∀ w ∈ Wq q, r.tr w ^ 2 = 4) : r.Tame := by
  intro w ha
  obtain ⟨n,hn⟩ := Wq_pow_discrete r ha
  exact Mat.unip_eq (hc.Iq hne (Wq_le _ ha)) ((h hw).1 _ ha) (qpow_ne hne n) hn

lemma Mild.generator (h : r.Mild) (ht : r.Tame) :
    ∃ τ, IsTameGen τ ∧ r.tr τ ≠ -2 :=
  (h fun w hw => by rw [tr,ht w hw, Mat.trace_one]; norm_num).2

private lemma ne_two (h2 : (2 : ZMod p) ≠ 0) : (2 : ZMod p) ≠ -2 := by
  rw [Ne,eq_neg_iff_add_eq_zero,← two_mul]
  exact mul_ne_zero h2 h2

lemma mild_of_unip (h2 : (2 : ZMod p) ≠ 0) (ht : ∀ i ∈ Iq q, r.tr i = 2) : r.Mild := by
  obtain ⟨τ,hτ⟩ := exists_isTameGen q
  exact fun _ => ⟨fun _ hw => ht _ (Wq_le _ hw),τ,hτ, by rw [ht _ hτ.mem]; exact ne_two h2⟩

lemma Unram.mild (h : r.Unram) (h2 : (2 : ZMod p) ≠ 0) : r.Mild :=
  mild_of_unip h2 fun i hi => by rw [tr,h _ hi,Mat.trace_one]

lemma Mild.congr {r' : GRep (Gq q) (ZMod p)} (h : r.Mild)
    (he : ∀ i ∈ Iq q, r'.tr i = r.tr i) : r'.Mild := by
  intro hw
  obtain ⟨h1,τ,hτ,h2⟩ := h fun w ha => by rw [← he w (Wq_le _ ha)]; exact hw w ha
  exact ⟨(fun _ ha => (he _ (Wq_le _ ha)).trans (h1 _ ha)),τ,hτ,
    by rw [he _ hτ.mem]; exact h2⟩

private lemma abelian_sclr
    (hw : ∀ w ∈ Wq q, (r w).IsScalar) : r.AbelianInertia := by
  obtain ⟨τ,hτ⟩ := exists_isTameGen q
  have all {B : Mat (ZMod p)} (hB : Commute (r τ) B) {i : Gq q} (hi : i ∈ Iq q) :
      Commute (r i) B := by
    refine hτ.induction (P := fun i => Commute (r i) B) hi
      ((isClosed_discrete {A | Commute A B}).preimage r.continuous) ?_
    intro n w ha
    rw [map_mul,map_pow]
    exact (hB.pow_left _).mul_left ((hw _ ha).comm B)
  exact fun _ hi _ hj => all (all (Commute.refl _) hj).symm hi

private def Cleans (r : GRep (Gq q) (ZMod p)) (d : ℤ_[q]ˣ →ₜ* ℤˣ) : Prop :=
  ∀ r' : GRep (Gq q) (ZMod p),
    (∀ i ∈ Iq q, r'.tr i = ((d (cyc ℚ_[q] q i)).val : ZMod p) * r.tr i) → r'.Mild

private lemma clean_two (hc : r.Cyclo p) (hne : q ≠ p) (h2 : (2 : ZMod p) ≠ 0)
    (hq : q.val = 2) (hw : ∀ w ∈ Wq q, r w = 1 ∨ r w = -1) :
    ∃ d, Cleans r d := by
  have ab : r.AbelianInertia := abelian_sclr fun w ha => by
    rcases hw w ha with he|he
    · exact ⟨1, by rw [he,one_smul]⟩
    · exact ⟨-1, by rw [he,neg_smul,one_smul]⟩
  let sign (t : ZMod p) : ℤˣ := if t = t ^ 2 - 2 then 1 else -1
  let f (i : Gq q) := sign (r.tr i)
  let c (i : Gq q) := Fq q * i * (Fq q)⁻¹
  have trace (i) : (r (c i)).trace = r.tr i := r.tr_conj' _ _
  have tst (i) (hi : i ∈ Iq q) (s : ℤˣ)
      (e : r (c i) = (s.val : ZMod p) • (r i ^ 2)) :
      r.tr i = (s.val : ZMod p) * (r.tr i ^ 2 - 2) := by
    conv_lhs =>
      rw [← trace,e,Matrix.trace_smul,Mat.trace_sq,hc.Iq hne hi,one_mul]
    rfl
  have uniq (i) (hi : i ∈ Iq q) (s : ℤˣ)
      (e : r (c i) = (s.val : ZMod p) • (r i ^ 2)) : f i = s := by
    have he := tst i hi s e
    rcases Int.units_eq_one_or s with rfl|rfl
    · exact _root_.ite_eq_left (by simpa using he)
    · apply _root_.ite_eq_right
      intro hh
      rw [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one] at he
      have hh' : 2 * r.tr i = 0 := by linear_combination he + hh
      rw [(mul_eq_zero.mp hh').resolve_left h2] at hh
      exact h2 (by linear_combination hh)
  have spec (i) (hi : i ∈ Iq q) :
      r (c i) = ((f i).val : ZMod p) • (r i ^ 2) := by
    have ha : (i ^ 2)⁻¹ * c i ∈ Wq q := by simpa only [hq] using Fq_conj hi
    have he : r (c i) = r i ^ 2 * r ((i ^ 2)⁻¹ * c i) := by
      rw [← map_pow,← map_mul,mul_inv_cancel_left]
    rcases hw _ ha with e|e
    · rw [e,mul_one] at he
      rw [uniq _ hi 1 (by simpa using he)]
      simpa using he
    · rw [e,mul_neg,mul_one] at he
      rw [uniq _ hi (-1) (by simpa using he)]
      simpa using he
  have fc : Continuous f := (continuous_of_discreteTopology (f := sign)).comp r.continuous_tr
  have fo : f 1 = 1 := uniq 1 (Iq q).one_mem 1 (by simp [c])
  have fm : ∀ i ∈ Iq q, ∀ j ∈ Iq q, f (i*j) = f i * f j := by
    intro i hi j hj
    apply uniq _ ((Iq q).mul_mem hi hj)
    rw [show c (i * j) = c i * c j by simp [c,mul_assoc],map_mul,map_mul r i j,
      spec _ hi,spec _ hj,(ab _ hi _ hj).mul_pow,
      smul_mul_assoc,mul_smul_comm,smul_smul,Units.val_mul,Int.cast_mul]
  obtain ⟨χ,_,hχ⟩ := extends_invariant fc fo fm
    (fun g i _ => congrArg sign (r.tr_conj' g i))
  obtain ⟨d,hd⟩ := quad_two hq χ
  refine ⟨d,fun r' he => ?_⟩
  have trace' (i) (hi : i ∈ Iq q) : r'.tr i = r'.tr i ^ 2 - 2 := by
    rw [he _ hi,hd _ hi,hχ _ hi,mul_pow,sign_sq,one_mul]
    conv_lhs => rw [tst _ hi _ (spec _ hi),← mul_assoc,← pow_two,sign_sq,one_mul]
  obtain ⟨τ,hτ⟩ := exists_isTameGen q
  intro hh
  refine ⟨fun w hw => ?_,τ,hτ,fun h => ne_two h2 ?_⟩
  · rw [trace' _ (Wq_le _ hw),hh _ hw]
    ring
  · have ht := trace' _ hτ.mem
    rw [h] at ht
    linear_combination -ht

private lemma cleans (hc : r.Cyclo p) (hne : q ≠ p) (h2 : (2 : ZMod p) ≠ 0)
    (h : ¬ r.Mild) : ∃ d, Cleans r d := by
  have ht : ∀ w ∈ Wq q, r.tr w ^ 2 = 4 := by
    by_contra hh; exact h fun h' => (hh h').elim
  have hw := fun w ha => wild_pm hc hne h2 ha (ht w ha)
  by_cases hq : q.val = 2
  · exact clean_two hc hne h2 hq hw
  have trw (w) (ha : w ∈ Wq q) : r.tr w = 2 := by
    obtain ⟨n,hn⟩ := Wq_pow_discrete r ha
    have odd := (q.2.odd_of_ne_two hq).pow (n := n)
    have he : r w = 1 := by
      rcases hw w ha with e|e
      · exact e
      rw [e, odd.neg_pow,one_pow] at hn
      exact e.trans hn
    rw [tr,he,Mat.trace_one]
  obtain ⟨d,hd,hd'⟩ := quad_odd hq
  obtain ⟨τ,hτ⟩ := exists_isTameGen q
  have hm : r.tr τ = -2 := by
    by_contra hh
    exact h (fun _ => ⟨trw,τ,hτ,hh⟩)
  refine ⟨d, fun r' he _ => ⟨fun w ha => ?_,τ,hτ,?_⟩⟩
  · rw [he _ (Wq_le _ ha),hd _ ha,trw _ ha]
    simp
  · rw [he _ hτ.mem,hd' _ hτ,hm]
    simpa using ne_two h2

end GRep

/-- Twist at precisely those primes away from p failing mildness.
Input any finite set containing all ramification away from p. -/
theorem Start.bend_mild (X : Start p) (S : Finset Nat.Primes)
    (hS : ∀ q, q ≠ p → q ∉ S → X.r.UnramAt q) :
    ∃ D : Quad, (X.bend D).Mild ∧
      (∀ q, q ∈ D.S ↔ q ≠ p ∧ ¬ (X.r.loc q).Mild) ∧ D.S ⊆ S := by
  classical
  let T := S.filter (fun q => q ≠ p ∧ ¬ (X.r.loc q).Mild)
  have he (q) : q ∈ T ↔ q ≠ p ∧ ¬ (X.r.loc q).Mild := by
    rw [Finset.mem_filter]
    refine and_iff_right_of_imp fun h => ?_
    by_contra hn
    exact h.2 (GRep.Unram.mild (hS q h.1 hn) X.two_ne)
  have hex (q : Nat.Primes) : ∃ d : ℤ_[q]ˣ →ₜ* ℤˣ,
      (q ∉ T → ∀ u, d u = 1) ∧ (q ≠ p → GRep.Cleans (X.r.loc q) d) := by
    by_cases h : q ∈ T
    · have hh := (he q).mp h
      obtain ⟨d,hd⟩ := GRep.cleans (X.cyclo.loc q) hh.1 X.two_ne hh.2
      exact ⟨d,fun hn => (hn h).elim,fun _ => hd⟩
    refine ⟨1, fun _ _ => rfl, fun hp r' htr => ?_⟩
    have hm : (X.r.loc q).Mild := by by_contra hn; exact h ((he q).mpr ⟨hp,hn⟩)
    exact hm.congr fun i hi => by simpa using htr i hi
  choose χ hχ hχ' using hex
  let D : Quad := ⟨T,χ,hχ⟩
  refine ⟨D,fun q hp => ?_,he,Finset.filter_subset ..⟩
  apply hχ' _ hp
  intro i hi
  change (X.r.bend D).tr (loc q i) = _
  rw [GRep.bend_tr,D.gal_Iq hi]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
