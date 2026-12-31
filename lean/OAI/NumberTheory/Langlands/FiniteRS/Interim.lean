module

public import OAI.NumberTheory.Langlands.FiniteRS.Padding
public import OAI.NumberTheory.Langlands.FiniteRS.CrossMer

/-!
# Extension to all classes

`interim ψ` is our auxiliary construction of the gamma factor,
normalizing crossing coefficients and extending via generic
constituents. It will be identified with `pairGamma ψ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.MeasureTheory BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ψ : AddCharacter K} {x y : Irr K}

/-- Central value to the rank on the left. -/
def centralPower (a : Kˣ) (x y : Irr K) := MerUnits.const (y.central a ^ x.rank)

lemma power_bichar [GenericTheory K] (a : Kˣ) : Bichar (centralPower a) where
  left _ _ _ h t := by unfold centralPower; rw [h.rank,pow_add,map_mul]
  right _ _ _ h t := by simp [centralPower,h.central,mul_pow]

def minusSign (y : Irr K) := MerUnits.const (y.central (-1))

omit [LocalFld K] [IsUltrametricDist K] in
lemma minus_sq (y : Irr K) : minusSign y * minusSign y = 1 := by
  rw [minusSign, ← map_mul, ← map_mul]
  simp

omit [LocalFld K] [IsUltrametricDist K] in
lemma power_minus (x y : Irr K) : centralPower (-1) x y = minusSign y ^ x.rank := by
  rw [centralPower,minusSign,map_pow]

variable [MeasurableSpace K] [BorelSpace K]

def crossAll (ψ : AddCharacter K) (x y : Irr K) :=
  crossMer ψ (regen x) (regen y)

def interim (ψ : AddCharacter K) (x y : Irr K) :=
  centralPower (-1) x y * crossAll ψ x y


variable [CrossingInput] (hc : ψ ≠ 1)
include hc

lemma crossMer_support (gx : x.Generic) (gy : y.Generic) :
    crossMer ψ x y = (x.support.map fun l => crossMer ψ l.toIrr y).prod := by
  induction hz : x.rank using Nat.strong_induction_on generalizing x with
  | h z ih =>
    subst z
    rcases Nat.eq_zero_or_pos x.rank with hz|pos
    · rw [crossMer_zero (by rw [hz,zero_mul]),Irr.eq_one_of_rank_zero hz,Irr.support_one]
      simp
    by_cases cus : Cuspidal x.rep
    · obtain ⟨_,rfl⟩ := x.exists_letter pos cus
      rw [Letter.support_toIrr,Multiset.map_singleton,Multiset.prod_singleton]
    obtain ⟨a,b,h,ha,hb,π,τ,hπ,hτ,i,hi⟩ := BasicTheory.embeds_prod x.irred cus
    have emb : x.Embeds (prodAt h π τ) := ⟨rfl,i,hi⟩
    obtain ⟨ga,gb,e⟩ := (Irr.occurs_prodAt_iff_of_generic h hπ hτ gx).mp emb.occurs
    have nz : i ≠ 0 := by
      have := x.irred.nontrivial
      rintro rfl
      obtain ⟨_,hne⟩ := exists_ne (0 : x.rep)
      exact hne (hi rfl)
    have eq := crossMer_mul (hab := rev h) (generic_of hτ hc gb) (generic_of hπ hc ga)
      (generic_rep gx hc rfl) hb ha gy nz
    rw [Irr.ofRep_repAt] at eq
    rw [eq,e,Multiset.map_add,Multiset.prod_add,ih b (by omega) gb rfl,ih a (by omega) ga rfl,
      mul_comm]


lemma cross_flip (x y) : crossAll ψ x y = crossAll ψ⁻¹ y x :=
  crossMer_flip hc (Irr.generic_ofSupport _) (Irr.generic_ofSupport _)

private lemma cross_all_left (x y) :
    crossAll ψ x y = (x.support.map fun l => crossMer ψ l.toIrr (regen y)).prod := by
  have h : (regen x).Generic := Irr.generic_ofSupport _
  rw [crossAll,crossMer_support hc h (Irr.generic_ofSupport _), support_regen]

lemma cross_bichar : Bichar (crossAll ψ) where
  left _ _ _ h t := by rw [cross_all_left hc, h,Multiset.map_add,Multiset.prod_add,
    ← cross_all_left hc, ← cross_all_left hc]
  right x y z h t := by
    have hi := inv_ne_one.mpr hc
    rw [cross_flip hc,cross_flip hc t x,cross_flip hc t y,
      cross_all_left hi,h,Multiset.map_add,Multiset.prod_add,
      ← cross_all_left hi, ← cross_all_left hi]

lemma interim_bichar : Bichar (interim ψ) :=
  (power_bichar _).mul (cross_bichar hc)

omit hc

variable {m d : ℕ} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}

lemma generic_all (gx : x.Generic) (gy : y.Generic) :
    crossAll ψ x y = crossMer ψ x y := by
  rw [crossAll, regen, regen, Irr.ofSupport_support gx,Irr.ofSupport_support gy]


/-- Correction factor for use in zeta integrals. -/
def correction (x y : Irr K) : MerUnits :=
  MerUnits.const (y.central (-1) ^ (x.rank - 1))

omit [MeasurableSpace K] [BorelSpace K] [CrossingInput]
  [LocalFld K] [IsUltrametricDist K] in
lemma correction_power (x y : Irr K) (h : 0 < x.rank) :
    correction x y * centralPower (-1) x y = minusSign y := by
  rw [power_minus,correction,map_pow,← minusSign]
  conv_lhs => rhs; rw [← Nat.sub_add_cancel h,pow_succ]
  rw [← mul_assoc, ← mul_pow,minus_sq,one_pow,one_mul]

lemma ratio_interim (hm : 0 < m) (gp : Generic ψ π) (gt : Generic ψ⁻¹ τ) :
    ratio ψ π τ =
      (correction (Irr.ofRep π) (Irr.ofRep τ) * interim ψ (Irr.ofRep π) (Irr.ofRep τ)).val := by
  rw [interim,← mul_assoc,correction_power _ _ (by rw [Irr.rank_ofRep]; omega),
    generic_all gp.generic gt.generic,map_mul,crossMer_val hm gp gt,
    ← Irr.central_ofRep gt.irred, ← mul_assoc]
  change _ = ((minusSign (Irr.ofRep τ)).val * (minusSign (Irr.ofRep τ)).val) * ratio ψ π τ
  rw [← map_mul,minus_sq,map_one,one_mul]

end OAI.NumberTheory.Langlands.FiniteRS
