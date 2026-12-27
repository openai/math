module
public import Mathlib.LinearAlgebra.Lagrange

/-! # Sampling without replacement and interpolation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Classical Polynomial

/-- An injection assigning labels. Labels in J each get j² places
from upstairs I; some upstairs are unused. -/
abbrev Lottery (I J : Type) (j : ℕ) := J × Fin (j^2) ↪ I

abbrev Seed (I J : Type) := Option (I × J)

namespace Lottery
variable {I J : Type} {j : ℕ} (f : Lottery I J j)

/-- Label given place i, if any. -/
def pin (i : I) : Option J :=
  if h : ∃ x, f x = i then some h.choose.1 else none

lemma hit (x) : pin f (f x) = some x.1 := by
  rw [pin,_root_.dite_eq_left (show ∃ y, f y = f x from ⟨x,rfl⟩)]
  congr 2
  exact f.injective (show ∃ y, f y = f x from ⟨x,rfl⟩).choose_spec

lemma pin_eq (i t) : pin f i = some t ↔ ∃ k, f (t,k) = i := by
  refine ⟨?_, ?_⟩
  · unfold pin
    split
    · rename_i h
      rintro h'
      obtain rfl := Option.some.inj h'
      exact ⟨_,h.choose_spec⟩
    simp
  · rintro ⟨k,rfl⟩
    exact hit f _

variable (l : List (I × J))

def Agrees : Prop := ∀ p ∈ l, pin f p.1 = some p.2

lemma agrees_cons (i t) :
    Agrees f ((i,t)::l) ↔ pin f i = some t ∧ Agrees f l := by
  simp only [Agrees,List.mem_cons,or_imp,forall_and,forall_eq]

def flag : ℚ := if Agrees f l then 1 else 0

lemma flag_append (l') : flag f (l++l') = flag f l * flag f l' := by
  have e : Agrees f (l++l') ↔ Agrees f l ∧ Agrees f l' := by
    simp only [Agrees,List.mem_append,or_imp,forall_and]
  simp only [flag,e]
  split_ifs <;> simp_all

lemma flag_nil : flag f [] = 1 := by simp [flag,Agrees]

variable [Fintype I] [Fintype J]

def count (j : ℕ) (l : List (I × J)) : ℚ :=
  ∑ f : Lottery I J j, flag f l


def Free (l : List (I × J)) (i : I) : Prop :=
  ∀ p ∈ l, p.1 ≠ i

variable (j)

lemma taken (i t) (h : ¬Free l i) :
    count j ((i,t)::l) = if (i,t) ∈ l then count j l else 0 := by
  by_cases k : (i,t) ∈ l
  · rw [_root_.ite_eq_left k]
    apply Finset.sum_congr rfl
    intro f _
    have e : Agrees f ((i,t)::l) ↔ Agrees f l :=
      (agrees_cons ..).trans ⟨And.right,fun hf => ⟨hf _ k,hf⟩⟩
    simp only [flag,e]
  rw [_root_.ite_eq_right k]
  apply Finset.sum_eq_zero
  intro f _
  rw [flag, _root_.ite_eq_right]
  rw [agrees_cons]
  rintro ⟨a,b⟩
  exact h (by
    rintro ⟨i',t'⟩ hp (e : i'=i)
    subst i'
    obtain rfl := Option.some.inj ((b _ hp).symm.trans a)
    exact k hp)

lemma exchange (i i' t) (a : Free l i) (b : Free l i') :
    count j ((i,t)::l) = count j ((i',t)::l) := by
  let s := Equiv.swap i i'
  let e := Equiv.embeddingCongr (Equiv.refl (J × Fin (j^2))) s
  unfold count
  rw [← e.sum_comp (fun f => flag f ((i',t)::l))]
  apply Finset.sum_congr rfl
  intro f _
  have k x y : pin f x = some y ↔ pin (e f) (s x) = some y := by
    rw [pin_eq,pin_eq]
    exact exists_congr fun _ => s.injective.eq_iff.symm

  have r : Agrees f l ↔ Agrees (e f) l := by
    refine forall_congr' (fun p => forall_congr' (fun hp => ?_))
    rw [k p.1 p.2,show s p.1 = p.1 from Equiv.swap_apply_of_ne_of_ne (a _ hp) (b _ hp)]
  have q := k i t
  rw [show s i = i' from Equiv.swap_apply_left ..] at q
  simp only [flag,agrees_cons,r,q]


lemma total (t) :
    ∑ i : I, count j ((i,t)::l) = (j:ℚ)^2 * count j l := by
  unfold count
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases h : Agrees f l
  · have c : (Finset.univ (α := Fin (j^2))).card =
        (Finset.univ.filter (fun i => pin f i = some t)).card := by
      refine Finset.card_bij (fun k _ => f (t,k)) (fun k _ => by simp [hit])
        (fun _ _ _ _ e => congrArg Prod.snd (f.injective e)) ?_
      intro i hi
      obtain ⟨k,rfl⟩ := (pin_eq ..).mp (Finset.mem_filter.mp hi).2
      exact ⟨k,Finset.mem_univ _,rfl⟩
    simp only [flag, agrees_cons,h,and_true,_root_.ite_true,mul_one,Finset.sum_boole]
    rw [← c]
    simp
  simp [flag,agrees_cons,h]

def spare (l : List (I × J)) : ℚ := (Finset.univ.filter (Free l)).card

def fixed (l : List (I × J)) (t : J) : ℚ :=
  (Finset.univ.filter (fun i => (i,t) ∈ l)).card


omit [Fintype J] in
lemma spare_ne (i) (h : Free l i) : spare l ≠ 0 := by
  unfold spare
  exact_mod_cast (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).ne'

/-- The falling-factorial recurrence, vanishing included. -/
lemma falling (i t) (h : Free l i) :
    count j ((i,t)::l) = (spare l)⁻¹ * (((j:ℚ)^2 - fixed l t) * count j l) := by
  rw [eq_inv_mul_iff_mul_eq₀ (spare_ne l i h),sub_mul,eq_sub_iff_add_eq,← total]
  unfold spare fixed
  rw [← Finset.sum_boole,← Finset.sum_boole,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases a : Free l k
  · rw [_root_.ite_eq_left a, _root_.ite_eq_right (fun e => a (k,t) e rfl),zero_mul,add_zero,one_mul]
    exact exchange _ _ _ _ _ h a
  rw [_root_.ite_eq_right a, zero_mul, zero_add,taken _ _ _ _ a]
  split <;> simp


variable (seed : Seed I J)

lemma mass (pos : 0 < j) (room : Fintype.card J * j^2 ≤ Fintype.card I) :
    count j seed.toList ≠ 0 := by
  have : Nonempty (Lottery I J j) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_prod,Fintype.card_fin])
  have pos' : count j ([] : List (I × J)) ≠ 0 := by
    simp [count, flag_nil, (Fintype.card_pos (α := Lottery I J j)).ne']
  rcases seed with _|⟨i,t⟩
  · exact pos'
  have fr : Free ([] : List (I × J)) i := by simp [Free]
  change count j [(i,t)] ≠ 0
  rw [falling _ _ _ _ fr,show fixed ([] : List (I × J)) t = 0 by simp [fixed],sub_zero]
  exact mul_ne_zero (inv_ne_zero (spare_ne _ _ fr)) (mul_ne_zero (by positivity) pos')

/-- Probability of joint label constraints as a polynomial in j.
If not divisible by X² then all labels occur in the seed. -/
lemma probability :
    ∃ p : ℚ[X], p.natDegree ≤ 2*l.length ∧
      (∀ n, count n (l ++ seed.toList) = p.eval (n:ℚ) * count n seed.toList) ∧
      (¬X^2 ∣ p → ∀ z ∈ l ++ seed.toList, seed.map Prod.snd = some z.2) := by
  induction l with
  | nil =>
    refine ⟨1,by simp,by simp,fun _ z hz => ?_⟩
    cases seed <;> simp_all
  | cons hd l ih =>
    obtain ⟨i,t⟩ := hd
    obtain ⟨p,d,e,k⟩ := ih

    simp only [List.length_cons,List.cons_append]
    let a := l ++ seed.toList
    by_cases fr : Free a i
    · refine ⟨C (spare a)⁻¹ * ((X^2-C (fixed a t)) * p),?_,fun n => ?_,?_⟩
      · refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
        have u : (X^2-C (fixed a t)).natDegree ≤ 2 :=
          (natDegree_sub_le ..).trans (by simp)
        omega
      · rw [falling _ _ _ _ fr,e,eval_mul,eval_mul,eval_sub,eval_C,eval_C,
          eval_pow,eval_X,mul_assoc,mul_assoc]
      · intro h
        have v := k (fun g => h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right g _) _))
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · by_contra bad
          have em : fixed a t = 0 := by
            have out (k) : (k,t) ∉ a := fun mem => bad (v (k,t) mem)
            simp [fixed,out]
          apply h
          rw [em,map_zero,sub_zero]
          exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
        exact v _ hz
    by_cases m : (i,t) ∈ a
    · refine ⟨p, by omega, fun n => ?_,fun h z hz => k h z ?_⟩
      · rw [taken _ _ _ _ fr, _root_.ite_eq_left m, e]
      · rcases List.mem_cons.mp hz with rfl|hz
        · exact m
        exact hz
    refine ⟨0,by simp,fun n => ?_,by simp⟩
    rw [taken _ _ _ _ fr,_root_.ite_eq_right m,eval_zero,zero_mul]

end Lottery

namespace Seed
variable {I J : Type} (s : Seed I J)

/-- Target weight for interpolation. -/
def target : Seed I J → ℕ
  | none => 1
  | some _ => 2

/-- Linear vs constant term. -/
def coeff : Seed I J → ℕ
  | none => 1
  | some _ => 0

end Seed

abbrev Deck (I J : Type) (h : ℕ) := (k : Fin (h+1)) × Lottery I J (k.val+1)

namespace Deck
variable {I J : Type} {h : ℕ}

abbrev step (d : Deck I J h) := d.1.val + 1
abbrev scale (d : Deck I J h) : ℚ := d.step
abbrev pin (d : Deck I J h) := Lottery.pin d.2
abbrev flag (l) (d : Deck I J h) := Lottery.flag d.2 l

def mono (b : ℕ) (l) (d : Deck I J h) := d.scale^b * flag l d

abbrev pt (k : Fin (h+1)) : ℚ := ((k.val+1 : ℕ) : ℚ)

def lag (r) (k : Fin (h+1)) := (Lagrange.basis Finset.univ pt k).coeff r

variable [Fintype I] [Fintype J]

def stamp (s : Seed I J) (d : Deck I J h) : ℚ :=
  (lag s.coeff d.1 * (Lottery.count d.step s.toList)⁻¹) * flag s.toList d

def Room (I J : Type) [Fintype I] [Fintype J] (h : ℕ) :=
  Fintype.card J * (h+1)^2 ≤ Fintype.card I


lemma interp (r : ℕ) (p : ℚ[X]) (deg : p.natDegree ≤ h) :
    ∑ k : Fin (h+1), lag r k * p.eval (pt k) = p.coeff r := by
  have inj : Set.InjOn (@pt h) ↑(Finset.univ (α := Fin (h+1))) := by
    intro i _ j _ e
    simp [pt] at e
    exact Fin.ext e
  have lt : p.degree < (Finset.univ (α := Fin (h+1))).card := by
    apply degree_le_natDegree.trans_lt
    norm_cast
    simpa using deg
  conv_rhs => rw [Lagrange.eq_interpolate inj lt]
  rw [Lagrange.interpolate_apply,finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ _ => by rw [coeff_C_mul,mul_comm]; rfl

variable (s : Seed I J) (room : Room I J h)

lemma seed_pin (i : I) (t : J) (d : Deck I J h) (k : stamp (some (i,t)) d ≠ 0) :
    d.pin i = some t := by
  unfold stamp flag Lottery.flag at k
  split at k
  · rename_i a
    exact a (i,t) (by simp)
  · simp at k

include room

lemma eval (x : Deck I J h → ℚ) (p : ℚ[X]) (deg : p.natDegree ≤ h)
    (hx : ∀ k : Fin (h+1), ∑ f, Lottery.flag f s.toList * x ⟨k,f⟩ =
      p.eval (pt k) * Lottery.count (k.val+1) s.toList) :
    ∑ d, stamp s d * x d = p.coeff s.coeff := by
  rw [Fintype.sum_sigma,← interp _ _ deg]
  refine Finset.sum_congr rfl fun k _ => ?_

  simp only [stamp,step,flag]
  simp_rw [mul_assoc (lag _ _ * _),← Finset.mul_sum]
  rw [hx,mul_comm (p.eval _), mul_assoc, ← mul_assoc (_⁻¹), inv_mul_cancel₀, one_mul]
  exact Lottery.mass _ _ (by omega)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_of_lt k.isLt) _)).trans room)

lemma eval_plain (p : ℚ[X]) (deg : p.natDegree ≤ h) :
    ∑ d : Deck I J h, stamp s d * p.eval d.scale = p.coeff s.coeff := by
  apply eval s room _ _ deg
  intro k
  dsimp only [scale,step]
  rw [← Finset.sum_mul]
  exact mul_comm _ _

lemma high (l : List (I × J)) (b : ℕ)
    (deg : b+2*l.length ≤ h) (higher : s.target < b+2*l.length)
    (nz : ∑ d : Deck I J h, stamp s d * mono b l d ≠ 0) :
    b = 0 ∧ ∃ t, 2 < 2*l.length ∧ ∀ z ∈ l, z.2 = t := by
  obtain ⟨p,u,r,v⟩ := Lottery.probability l s
  let q : ℚ[X] := p * X^b
  have qd : q.natDegree ≤ h :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  have a : q.coeff s.coeff ≠ 0 := by
    rw [← eval s room (mono b l) q qd]
    · exact nz
    intro k
    have e (f : Lottery I J (k.val+1)) :
        Lottery.flag f s.toList * mono b l (⟨k,f⟩ : Deck I J h) =
          Lottery.flag f (l ++ s.toList) * pt k^b := by
      rw [Lottery.flag_append]
      unfold mono flag
      rw [mul_comm (_^_), ← mul_assoc,mul_comm (Lottery.flag ..) (Lottery.flag ..)]
    simp_rw [e,← Finset.sum_mul]
    change Lottery.count _ _ * _ = _
    simp only [q, Polynomial.eval_mul, eval_pow,eval_X]
    rw [r, mul_right_comm]
  have small : s.coeff < 2 := by cases s <;> simp [Seed.coeff]
  have n : ¬X^2 ∣ p :=
    fun e => a (X_pow_dvd_iff.mp (dvd_mul_of_dvd_left e _) _ small)
  have lab z (hz : z ∈ l) := v n z (List.mem_append_left _ hz)
  have low : b ≤ s.coeff := by
    by_contra! e

    exact a (X_pow_dvd_iff.mp (dvd_mul_left _ _) _ e)
  rcases s with _|⟨i,t⟩
  · cases l with
    | nil => simp [Seed.target] at higher; omega
    | cons z _ => cases lab z (by simp)
  · change b ≤ 0 at low
    change 2 < b+_ at higher
    exact ⟨by omega,t,by omega, fun z hz => Option.some.inj (lab z hz).symm⟩

end Deck
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
