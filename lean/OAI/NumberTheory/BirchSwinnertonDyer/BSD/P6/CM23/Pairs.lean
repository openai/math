module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Pattern
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Descent Two
open Nat (Primes)

section Units

open PadicInt

variable {p : Primes} (odd : p.val ≠ 2)

private lemma norm_one (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ = 1 ↔ toZMod x ≠ 0 := by
  rw [← PadicInt.norm_def, ← isUnit_iff, Ne, ← RingHom.mem_ker, ker_toZMod,
    IsLocalRing.mem_maximalIdeal]
  exact not_not.symm

include odd

private lemma lift_unit (x : ℤ_[p]) (ne : toZMod x ≠ 0) (sq : IsSquare (toZMod x)) :
    sc (x : ℚ_[p]) = 0 := by
  obtain ⟨r,e⟩ := sq
  rw [← sc_sq ((r.val : ℤ_[p]) : ℚ_[p])]
  apply sc_close_odd odd
  rw [(norm_one _).mpr ne, ← coe_pow, ← coe_sub]
  exact lt_of_le_of_ne ((x-(r.val:ℤ_[p])^2).property) (fun h => (norm_one _).mp h (by
    rw [map_sub,map_pow,map_natCast, ZMod.natCast_zmod_val, pow_two,sub_eq_zero,e]))

private lemma rep {x : Sq ℚ_[p]} (hx : parity p x = 0) (nx : x ≠ 0) :
    ∃ a : ℤ_[p], toZMod a ≠ 0 ∧ quadraticChar (ZMod p) (toZMod a) = -1 ∧ sc (a : ℚ_[p]) = x := by
  obtain ⟨a,h,rfl⟩ := (parity_zero_iff p _).mp hx
  let b : ℤ_[p] := ⟨a,h.le⟩
  have ne := (norm_one b).mp h
  exact ⟨b,ne,quadraticChar_neg_one_iff_not_isSquare.mpr (mt (lift_unit odd b ne) nx),rfl⟩

private lemma unit_ext {x y : Sq ℚ_[p]} (hx : parity p x = 0) (hy : parity p y = 0)
    (e : x = 0 ↔ y = 0) : x = y := by
  by_cases nx : x = 0
  · exact nx.trans (e.mp nx).symm
  obtain ⟨a,ha,hqa,rfl⟩ := rep odd hx nx
  obtain ⟨b,hb,hqb,rfl⟩ := rep odd hy (mt e.mpr nx)
  have nz {a : ℤ_[p]} (ha : toZMod a ≠ 0) : (a : ℚ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (((norm_one a).mpr ha).trans_ne one_ne_zero)
  rw [← Sq.add_eq_zero, ← sc_mul (nz ha) (nz hb), ← coe_mul]
  have ne : toZMod (a*b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero ha hb
  apply lift_unit odd _ ne
  rw [← quadraticChar_one_iff_isSquare ne,map_mul,map_mul,hqa,hqb]
  decide

/-- At odd good primes Kummer image is the unit pairs. -/
lemma good (d : ℕ) [NeZero d] (hp : ¬ p.val ∣ d) (x y : Sq ℚ_[p]) :
    (x,y) ∈ im d ℚ_[p] ↔ parity p x = 0 ∧ parity p y = 0 := by
  classical
  have hp' : ¬ p.val ∣ 2*d := by
    rwa [p.prop.dvd_mul, Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two, or_iff_right odd]
  let tag (z : Sq ℚ_[p]) : Bool := decide (z = 0)
  let f (z : im d ℚ_[p]) := (tag z.val.1,tag z.val.2)
  have key {x y} (hx : parity p x = 0) (hy : parity p y = 0) (z : im d ℚ_[p])
      (he : f z = (tag x,tag y)) : z.val = (x,y) := by
    simp [f,tag] at he
    exact Prod.ext
      (unit_ext odd (im_parity1 d _ hp z.property) hx he.1)
      (unit_ext odd (im_parity2 d _ hp' z.property) hy he.2)
  have inj : Function.Injective f := by
    intro z w e
    exact Subtype.ext (key (im_parity1 d _ hp w.property) (im_parity2 d _ hp' w.property) z e)
  have bij : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    exact ⟨inj, by rw [card_im_padic, _root_.ite_eq_right odd]; simp⟩
  refine ⟨fun h => ⟨im_parity1 d _ hp h, im_parity2 d _ hp' h⟩, fun ⟨hx,hy⟩ => ?_⟩
  obtain ⟨z,he⟩ := bij.2 (tag x,tag y)
  rw [← key hx hy z he]; exact z.property

end Units

abbrev XY := Sq ℚ × Sq ℚ
def left (p : Primes) : XY := (sc (p.val : ℚ), 0)
def right (p : Primes) : XY := (0, sc (p.val : ℚ))

namespace Pattern

variable {d : ℕ} [NeZero d] {S : Finset Primes} (s : Pattern d S)
include s

open PadicInt

omit [NeZero d] in
private lemma at_bad {q : Primes} (hq : q ∈ S) :
    sc (-1 : ℚ_[q]) = 0 ∧ sc (2 : ℚ_[q]) = 0 ∧ sc (d : ℚ_[q]) = sc (q.val : ℚ_[q]) ∧
    ∀ p ∈ S, p ≠ q → sc (p.val : ℚ_[q]) = 0 := by
  have o := s.odd hq
  have r := s.one q hq
  have minus := lift_unit o (-1) (by simp)
    (by rw [map_neg,map_one,FiniteField.isSquare_neg_one_iff,ZMod.card]; omega)
  have two_ne : (2 : ZMod q) ≠ 0 := by
    rw [Ne,← Nat.cast_ofNat, CharP.cast_eq_zero_iff _ q.val,
      Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
    exact o
  have two : sc (2 : ℚ_[q]) = 0 := by
    rw [← Nat.cast_ofNat, ← coe_natCast, Nat.cast_ofNat]
    exact lift_unit o 2 (by rw [map_ofNat]; exact two_ne)
      (by rw [map_ofNat,FiniteField.isSquare_two_iff,ZMod.card]; omega)
  have z : ∀ p ∈ S, p ≠ q → sc (p.val : ℚ_[q]) = 0 := by
    intro p hp ne
    simpa using lift_unit o p.val
      (by rw [Ne,map_natCast,CharP.cast_eq_zero_iff _ q.val,prime_dvd]; exact Ne.symm ne)
      (by rw [map_natCast]; exact s.cross q hq p hp)
  refine ⟨by simpa using minus,two,?_,z⟩
  rw [s.eqn,Nat.cast_mul,Nat.cast_ofNat,sc_mul (by norm_num),two,zero_add,sc_product]
  · exact Finset.sum_eq_single_of_mem q hq z
  · exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun p _ => p.prop.ne_zero))

private lemma local_pairs {p : Primes} (hp : p ∈ S) (q : Primes) :
    (sc (p.val : ℚ_[q]),0) ∈ im d ℚ_[q] ∧ (0,sc (p.val : ℚ_[q])) ∈ im d ℚ_[q] := by
  have base : ((0,0) : Sq ℚ_[q] × Sq ℚ_[q]) ∈ im d ℚ_[q] := (im d _).zero_mem
  by_cases hq : q ∈ S
  · obtain ⟨minus,two,eq,z⟩ := s.at_bad hq
    by_cases e : p = q
    · subst p
      constructor
      · refine ⟨Dplus d _,?_⟩
        rw [pair_Dplus,two,eq]
      · refine ⟨D d _,?_⟩
        rw [pair_D,← neg_one_mul (d:ℚ_[q]), sc_mul (by norm_num) (dne d _),minus,eq,zero_add]
    rw [z p hp e]; exact ⟨base,base⟩
  by_cases o : q.val = 2
  · obtain rfl : q = ⟨2,Nat.prime_two⟩ := Subtype.ext o
    have z : sc (p.val : ℚ_[((⟨2,Nat.prime_two⟩ : Primes).val)]) = 0 := s.zero hp
    rw [z]; exact ⟨base,base⟩
  have nd : ¬ q.val ∣ d := by rw [s.bad]; simp [o,hq]
  have np : ¬ q.val ∣ p.val := by rw [prime_dvd]; rintro rfl; contradiction
  rw [good o d nd,good o d nd,parity_nat,padicValNat.eq_zero_of_not_dvd np]
  simp

lemma pairs {p : Primes} (hp : p ∈ S) :
    left p ∈ sel d ∧ right p ∈ sel d := by
  have zr : sc (p.val : ℝ) = 0 := (sc_eq_zero _).mpr (Real.isSquare_iff.mpr (by positivity))
  have base : ((0,0) : Sq ℝ × Sq ℝ) ∈ im d ℝ := (im d _).zero_mem
  simp only [mem_sel,left,right,Sq.pairMap_apply,Sq.map_sc,map_natCast,zr,map_zero]
  exact ⟨⟨fun q => (s.local_pairs hp q).1,base⟩,fun q => (s.local_pairs hp q).2,base⟩

end Pattern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
