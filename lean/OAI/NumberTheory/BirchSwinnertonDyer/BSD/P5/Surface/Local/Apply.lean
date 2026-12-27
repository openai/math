module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Focal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Coset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local.Reduction

/-!
# Applications over number fields
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local
open Common NumberField IsLocalRing Cubic P6.Star

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (r : Roots K) {b : K} {e q : ℕ}
variable (hw : r.W = shape e b) (hp : BadPrimes b q)

section

variable (v : FPlace K)

local notation "F" => v.Completion
local notation "i" => algebraMap K F
local notation "O" => LocalInt F
local notation "ι" => algebraMap (LocalInt F) F

include hp in
private lemma lift : ∃ c : O, ι c = i b ∧ IsUnit c := by
  have h : ‖i b‖ = 1 := by rw [← LocalFld.val_eq_one,v.val_algebraMap,hp.unit]
  exact ⟨⟨i b,h.le⟩,rfl,LocalInt.isUnit_iff.mpr h⟩

private lemma lift_shape (c : O) (hc : ι c = i b) (hw : r.W = shape e b) :
    r.W.map i = (shape e c).map ι := by
  rw [hw,map_shape,map_shape,hc]

private lemma two_unit (hv : v.p.val ≠ 2) : IsUnit (2:O) := by
  have := v.charP_localRes
  rw [← isUnit_map_iff (residue O),map_ofNat,isUnit_iff_ne_zero,Ne,
    ← Nat.cast_ofNat, CharP.cast_eq_zero_iff _ v.p,
    Nat.prime_dvd_prime_iff_eq v.p.property Nat.prime_two]
  exact hv

include hw hp in
private lemma fees : Fees (r.W.map i) (if v.p.val = 2 then 2 else 1) := by
  obtain ⟨c,hc,hu⟩ := lift hp v
  have hval : LocalFld.val F (ι (c^e - c^(e+1))) = v.toPrime.valuation K (b - 1) := by
    have : ι (c^e - c^(e+1)) = i (b^e * (1-b)) := by
      rw [pow_succ,map_sub,map_mul,map_pow,hc,map_mul,map_sub,map_one,map_pow]
      ring
    rw [this,v.val_algebraMap,map_mul,map_pow,hp.unit,one_pow,one_mul,
      Valuation.map_sub_swap]
  suffices ∀ [h : (r.W.map i).IsElliptic],
      @Fees F _ _ _ h (if v.p.val = 2 then 2 else 1) from this
  rw [lift_shape r v c hc hw]
  intro ell
  split
  next hv =>
    exact fees_collision _ rfl (hu.pow _) ((LocalFld.span_eq_maximalIdeal F).mpr
      (hval.trans (hp.uniform v hv))).symm
  next hv =>
    have ud : IsUnit (c^e - c^(e+1)) := LocalInt.isUnit_iff.mpr
      ((LocalFld.val_eq_one F).mp (hval.trans (hp.other v hv)))
    have : (shape e c).IsElliptic := by
      refine ⟨?_⟩
      rw [shape,delta_form,show (16:O)=2^4 by ring]
      exact ((((two_unit v hv).pow _).mul ((hu.pow _).pow _)).mul
        ((hu.pow _).pow _)).mul (ud.pow _)
    exact fees_good (shape e c)

include hw in
lemma placeTrace (he : e = 0 ∨ e = 1) {n : ℕ} (hn : n = 2 ∨ n = 3)
    (h7 : v.p.val = 7) {d : ℕ} (hd : v.q = 7^d)
    (hb : v.toPrime.valuation K (b - n) < 1) :
    GoodTrace (r.E.locAV v) (recur (seven e n) 7 d) := by
  have : CharP (LocalRes F) 7 := h7 ▸ v.charP_localRes
  have h : ‖i (b - n)‖ < 1 := by rw [← LocalFld.val_lt_one,v.val_algebraMap]; exact hb
  let z : O := ⟨_,h.le⟩
  exact of_seven he hn d (v.card_localRes.trans hd) (z+n)
    (by rw [map_add,map_natCast,add_eq_right,residue_eq_zero_iff,
          LocalInt.mem_maximalIdeal_iff]; exact h)
    (r.W.map i) (by
      rw [hw,map_shape,map_add,show ι z = i (b - n) from rfl,
        map_sub,map_natCast,map_natCast,sub_add_cancel])

end

include hw hp in
lemma tam : ∏ᶠ v, r.E.tamagawa v = 2 := by
  obtain ⟨v,hv,hu⟩ := hp.dyadic
  rw [finprod_eq_single _ v]
  · exact (fees r hw hp v).1.trans (_root_.ite_eq_left hv)
  · exact fun w h => (fees r hw hp w).1.trans (_root_.ite_eq_right (mt (hu w) h))

open IsDedekindDomain in
private lemma integral (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FPlace K, ‖algebraMap K v.Completion x‖ ≤ 1 := by
  simp only [FPlace.norm_le_one_iff]
  constructor
  · exact fun h v => v.toPrime.valuation_le_one ⟨x,h⟩
  · intro h
    obtain ⟨a,rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
      (FPlace.equivPrime.surjective.forall.mpr h)
    exact a.prop

include hw hp in
lemma lattice (x : r.E.Lie) :
    x ∈ r.E.integralLieZ ↔ IsIntegral ℤ (dt r.W x) := by
  rw [AV.mem_integralLieZ, integral]
  refine forall_congr' fun v => ?_
  rw [← dtOver_extend]
  exact (fees r hw hp v).2 _

omit [Places K] in
private lemma lower : 4 ≤ r.E.torsCount := by
  rw [← r.card_two (.id K), AV.torsCount]
  have := r.E.finite_torsion
  let f (x : {P : r.E.pt (.id K) // 2 • P = 0}) :
      Submodule.torsion ℤ (r.E.pts K) :=
    ⟨x.val,(Submodule.mem_torsion_iff _).mpr
      ⟨⟨(2:ℤ),mem_nonZeroDivisors_of_ne_zero (by decide)⟩,
        by change (2:ℤ) • x.val = 0; simpa only [two_smul] using x.property⟩⟩
  exact Nat.card_le_card_of_injective f
    (fun _ _ h => have z := congrArg Subtype.val h; Subtype.ext z)

include hw hp in
private lemma divides (he : e = 0 ∨ e = 1) {d : ℕ} (hd : q = 7^d)
    (n : ℕ) (hn : n = 2 ∨ n = 3) :
    r.E.torsCount ∣ ((7:ℤ)^d+1-recur (seven e n) 7 d).toNat := by
  obtain ⟨v,h7,hq,he1,hb⟩ := hp.seven n hn
  have ht := (placeTrace r hw v he hn h7 (hq.trans hd) hb).trace
  rw [Gale.av_a,v.card_localRes,hq,hd,Nat.cast_pow,Nat.cast_ofNat] at ht
  rw [← ht,sub_sub_cancel,Int.toNat_natCast]
  apply torsCount_dvd r.E.toAV (algebraMap K v.Completion)
    (⟨7, by decide⟩ : Nat.Primes) (by decide)
  symm
  rw [LocalFld.span_eq_maximalIdeal]
  change LocalFld.val _ (algebraMap (LocalInt v.Completion) v.Completion (↑(7:ℕ))) = _
  rw [map_natCast, ← map_natCast (algebraMap K v.Completion),v.val_algebraMap]
  exact he1

include hw hp in
lemma torsion (h : e = 0 ∧ (q = 7 ∨ q = 343) ∨ e = 1 ∧ q = 7) :
    r.E.torsCount = 4 := by
  apply le_antisymm _ (lower r)
  apply Nat.le_of_dvd (by decide)
  rcases h with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
  · have f := divides r hw hp (.inl rfl) (d := 1) rfl
    exact Nat.dvd_gcd (f 2 (.inl rfl)) (f 3 (.inr rfl))
  · have f := divides r hw hp (.inl rfl) (d := 3) rfl
    have h₂ : r.E.torsCount ∣ 344 := f 2 (.inl rfl)
    have h₃ : r.E.torsCount ∣ 364 := f 3 (.inr rfl)
    exact Nat.dvd_gcd h₂ h₃
  · have f := divides r hw hp (.inr rfl) (d := 1) rfl
    exact Nat.dvd_gcd (f 2 (.inl rfl)) (f 3 (.inr rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Local
