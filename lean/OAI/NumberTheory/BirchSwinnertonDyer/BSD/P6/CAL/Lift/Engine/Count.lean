module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Braid
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Shell counting by divisors
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

namespace Braid

attribute [local instance] seven_prime

def ink (n : ℕ) : ℂ := (quadraticChar (ZMod 7) n : ℂ)

theorem ink_mul (m n) : ink (m*n) = ink m * ink n := by
  rw [ink,ink,ink,Nat.cast_mul,map_mul,Int.cast_mul]

variable {p : ℕ} [Fact p.Prime]

theorem flip_seven (hp : p ≠ 2) :
    quadraticChar (ZMod 7) p = quadraticChar (ZMod p) (-7) := by
  by_cases h : p = 7
  · subst p
    have : (7 : ZMod 7) = 0 := by exact_mod_cast ZMod.natCast_self 7
    rw [Nat.cast_ofNat,this,neg_zero]
  rw [quadraticChar_odd_prime (by rw [ZMod.ringChar_zmod_n]; decide)
    hp (by rw [ZMod.ringChar_zmod_n]; exact Ne.symm h), ZMod.card]
  rw [show ZMod.χ₄ (Nat.cast 7) = -1 by decide]
  norm_num

def disc (h : (2 : ZMod p) ≠ 0) :
    Turn (ZMod p) ≃ {t : ZMod p // t^2 = -7} where
  toFun r := ⟨2*r.val+1,by linear_combination 4*r.property⟩
  invFun t := ⟨(t.val-1)/2,by field_simp; linear_combination t.property⟩
  left_inv r := Subtype.ext (by simp; field_simp)
  right_inv t := Subtype.ext (by dsimp; rw [mul_div_cancel₀ _ h]; ring)

private theorem nturn_two : Fintype.card (Turn (ZMod 2)) = 2 := by decide

theorem nturn : (Fintype.card (Turn (ZMod p)) : ℂ) = ink p + 1 := by
  rw [ink]
  by_cases h : p = 2
  · subst p
    rw [nturn_two,Nat.cast_ofNat,Nat.cast_ofNat,
      (quadraticChar_one_iff_isSquare (by decide)).mpr ⟨3,by decide⟩]
    norm_num
  have hp : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [Fintype.card_congr (disc (Ring.two_ne_zero hp)),flip_seven h]
  have k := quadraticChar_card_sqrts hp (-7)
  rw [Set.toFinset_card] at k
  exact_mod_cast k

abbrev Shell (n : ℕ) := {x : L // wt x = n}

variable (n : ℕ)

theorem sides {x : L} (h : wt x = n) :
    x.re ∈ Icc (-(n : ℤ)-1) (n+1) ∧ x.im ∈ Icc (-(n : ℤ)-1) (n+1) := by
  have q := wt_quad x
  rw [h] at q
  constructor <;> constructor
  · nlinarith [sq_nonneg (x.re-x.im),sq_nonneg (x.re+1),sq_nonneg x.im]
  · nlinarith [sq_nonneg (x.re-x.im),sq_nonneg (x.re-1),sq_nonneg x.im]
  · nlinarith [sq_nonneg (x.re-x.im),sq_nonneg (x.im+1),sq_nonneg x.re,sq_nonneg x.im]
  · nlinarith [sq_nonneg (x.re-x.im),sq_nonneg (x.im-1),sq_nonneg x.re,sq_nonneg x.im]

abbrev Wall (n : ℕ) := Icc (-(n : ℤ)-1) (n+1)

def sqBox : Shell n ↪ Wall n × Wall n where
  toFun x := (⟨_,(sides n x.2).1⟩, ⟨_,(sides n x.2).2⟩)
  inj' _ _ h := Subtype.ext (QuadraticAlgebra.ext
    (congrArg (fun w => w.1.val) h) (congrArg (fun w => w.2.val) h))

@[instance_reducible] def shells : Fintype (Shell n) := Fintype.ofInjective _ (sqBox n).injective

attribute [local instance] shells

def buds (n : ℕ) : ℂ := Fintype.card (Shell n)

theorem buds_bound : ‖buds n‖ ≤ (2*n+3 : ℝ)^2 := by
  rw [buds,Complex.norm_natCast]
  have k := Fintype.card_le_of_embedding (sqBox n)
  have w : Fintype.card (Wall n) = 2*n+3 := by
    rw [← Set.toFinset_card]
    simp [Wall]
    omega
  rw [Fintype.card_prod,w, ← sq] at k
  exact_mod_cast k

theorem buds_zero : buds 0 = 1 := by
  rw [buds,Fintype.card_eq_one_iff.mpr, Nat.cast_one]
  exact ⟨⟨0,wt_zero⟩,fun x => Subtype.ext ((wt_eq_zero _).mp x.2)⟩

theorem buds_one : buds 1 = 2 := by
  let a : Shell 1 := ⟨1,wt_one⟩
  let b : Shell 1 := ⟨-1,by rw [wt_neg,wt_one]⟩
  have ne : a ≠ b := fun k => (by decide : (1:ℤ) ≠ -1)
    (congrArg (fun x => x.val.re) k)
  classical
  have e : Finset.univ = {a,b} := by
    ext x
    simp
    rcases wt_eq_one x.2 with h|h
    exact .inl (Subtype.ext h)
    exact .inr (Subtype.ext h)
  simp [buds,Fintype.card,e,ne]

open Classical in
def cut (a : L) (x : L) : ℂ := if a ∣ x then 1 else 0

theorem cut_count {a : L} (ha : 0 < wt a) (m : ℕ) (hn : wt a*m = n) :
    ∑ x : Shell n, cut a x.val = buds m := by
  classical
  let f (y : Shell m) : Shell n := ⟨a*y.val,by rw [wt_mul,y.2,hn]⟩
  have k : Finset.univ.filter (fun x : Shell n => a ∣ x.val) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_image]
    constructor

    · rintro ⟨y,h⟩
      have w := x.property
      rw [h,wt_mul, ← hn] at w
      exact ⟨⟨y,mul_left_cancel₀ ha.ne' w⟩,Subtype.ext h.symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (cancel_wt ha (congrArg Subtype.val h))
  unfold cut
  rw [← Finset.sum_filter,k,Finset.sum_image hf.injOn]
  simp [buds]

def lag (p : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if p ∣ n then f (n/p) else 0

theorem cut_lag :
    ∑ x : Shell (p*n), cut p x.val = lag p buds n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold lag
  split_ifs with h
  · refine cut_count _ (by rw [wt_cast_nat]; exact pow_pos hp _) _ ?_
    rw [wt_cast_nat,sq,mul_assoc,Nat.mul_div_cancel' h]
  · refine Finset.sum_eq_zero (fun x _ => _root_.ite_eq_right ?_)
    rintro ⟨y,e⟩
    have w := x.property
    rw [e,wt_mul,wt_cast_nat,sq,mul_assoc] at w
    exact h ⟨_,(mul_left_cancel₀ hp.ne' w).symm⟩

def hit (r : Turn (ZMod p)) (x : L) : ℂ := if rd r x = 0 then 1 else 0

theorem hit_col (r : Turn (ZMod p)) :
    ∑ x : Shell (p*n), hit r x.val = buds n := by
  obtain ⟨a,w,z⟩ := generator r
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [← cut_count (a := a) (p*n) (by rwa [w]) n (by rw [w])]
  refine Finset.sum_congr rfl fun x _ => ?_
  classical
  exact if_congr (prime_generate r w hp z _) rfl rfl

theorem hit_row (x : Shell (p*n)) :
    ∑ r : Turn (ZMod p), hit r x.val = 1 + ink p * cut p x.val := by
  unfold cut
  split_ifs with h
  · simp only [hit,hits_all _ h,_root_.ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one,nturn,add_comm]
  · obtain ⟨r,z,u⟩ := hits_one (by rw [x.2]; exact dvd_mul_right ..) h
    rw [Finset.sum_eq_single r,hit,_root_.ite_eq_left z,mul_zero,add_zero]
    · exact fun s _ ne => _root_.ite_eq_right (fun k => ne (u s k))
    · exact fun k => (k (Finset.mem_univ _)).elim

theorem buds_step :
    buds (p*n) + ink p * lag p buds n = (ink p + 1) * buds n := by
  have k : (∑ x : Shell (p*n), ∑ r : Turn (ZMod p), hit r x.val) =
      (ink p + 1) * buds n := by
    rw [Finset.sum_comm]
    simp [hit_col,nturn]
  simp only [hit_row,Finset.sum_add_distrib,← Finset.mul_sum,cut_lag] at k
  simpa [buds] using k

def coda (n : ℕ) := 2 * ∑ d ∈ n.divisors, ink d
def spine (p n : ℕ) := 2 * ∑ d ∈ n.divisors with ¬ p ∣ d, ink d

theorem spine_scale : spine p (p*n) = spine p n := by
  have hp : p.Prime := Fact.out
  unfold spine
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter,Nat.mem_divisors,mul_ne_zero_iff,and_iff_right hp.ne_zero]
  constructor
  · rintro ⟨⟨k,nz⟩,h⟩
    exact ⟨⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left k,nz⟩,h⟩
  · rintro ⟨⟨k,nz⟩,h⟩
    exact ⟨⟨dvd_mul_of_dvd_right k _,nz⟩,h⟩

theorem coda_split :
    coda n = ink p * lag p coda n + spine p n := by
  rw [coda, ← Finset.sum_filter_add_sum_filter_not _ (fun d => p ∣ d),mul_add,spine]
  congr 1
  have hp : p.Prime := Fact.out
  unfold lag
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    have e : ((p*m).divisors.filter (p ∣ ·)) = m.divisors.image (p * ·) := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_image,Nat.mem_divisors,mul_ne_zero_iff,
        and_iff_right hp.ne_zero]
      constructor
      · rintro ⟨⟨k,nz⟩,a,rfl⟩
        exact ⟨a,⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp k,nz⟩,rfl⟩
      · rintro ⟨a,⟨k,nz⟩,rfl⟩
        exact ⟨⟨(Nat.mul_dvd_mul_iff_left hp.pos).mpr k,nz⟩,dvd_mul_right ..⟩
    rw [e,Finset.sum_image ((mul_right_injective₀ hp.ne_zero).injOn),
      Nat.mul_div_cancel_left _ hp.pos,coda]
    simp only [ink_mul, ← Finset.mul_sum]
    ring
  · rw [mul_zero,Finset.sum_eq_zero,mul_zero]
    intro d hd
    obtain ⟨k,v⟩ := Finset.mem_filter.mp hd
    exact (h (dvd_trans v (Nat.mem_divisors.mp k).1)).elim

theorem coda_step :
    coda (p*n) + ink p * lag p coda n = (ink p + 1) * coda n := by
  have e : lag p coda (p*n) = coda n := by
    rw [lag,_root_.ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  rw [coda_split (p := p) (p*n),spine_scale,e]
  linear_combination - coda_split (p := p) n

theorem coda_eq (hn : 0 < n) : coda n = buds n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      have : ink 1 = 1 := by rw [ink,Nat.cast_one,map_one,Int.cast_one]
      simp [coda,this,buds_one]
    obtain ⟨q,hq,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have : Fact q.Prime := ⟨hq⟩
    have hm := Nat.pos_of_mul_pos_left hn
    have lt : m < q*m := lt_mul_of_one_lt_left hm hq.one_lt
    have e : lag q coda m = lag q buds m := by
      unfold lag
      split_ifs with d
      · exact ih _ ((Nat.div_le_self ..).trans_lt lt)
          (Nat.div_pos (Nat.le_of_dvd hm d) hq.pos)
      · rfl
    have k := coda_step (p := q) m
    rw [e,ih _ lt hm, ← buds_step] at k
    exact add_right_cancel k

theorem count : normCount n = buds n := by
  unfold normCount
  split_ifs with h
  · rw [h,buds_zero]
  · exact coda_eq n (Nat.pos_of_ne_zero h)

end Braid

theorem normCount_growth : PolyGrowth normCount := by
  refine ((((Poly.const _ 2).mul (.refl _)).add (.const _ 3)).pow 2).of_le fun n => ?_
  rw [abs_norm,Braid.count]
  exact (Braid.buds_bound n).trans (le_abs_self _)

theorem theta_qseries : QSeries 1 theta normCount :=
  normCount_growth.qseries zero_lt_one

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
