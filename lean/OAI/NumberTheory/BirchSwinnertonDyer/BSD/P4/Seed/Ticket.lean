module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Helm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Loom.HelmRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Spindle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Unison

/-!
# Sectors in one window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Preadditive P2 P3 SharedCat Adic

section
variable (R : Realization) (p : Nat.Primes)

lemma eyeKill (n : ℕ) (X) :
    p.val ^ n • 𝟙 ((R.eye p n).obj X) = 0 :=
  CoeffMod.map_char (R.eval.flip.obj X) _

lemma eyeRed {m n : ℕ} (h : m ≤ n) (X) :
    IsReduction (p.val ^ m)
      ((R.eval.map (CoeffMod.cast (pow_dvd_pow p.val h))).app X) := by
  let l := pow_dvd_pow p.val h
  exact IsReduction.map (show IsReduction _ (CoeffMod.cast l) from
    ⟨inferInstance,
      ⟨(CoeffMod.seq l).zero,CoeffMod.seq_exact l⟩⟩) (R.eval.flip.obj X)
end

namespace Loom

variable {R : Realization} [R.World] {p : Nat.Primes}
    (w : Loom R p) (n : ℕ) (s : ℝ)

lemma kill : p.val ^ n • 𝟙 (w.see n s) = 0 :=
  eyeKill ..

lemma red_one (hn : 1 ≤ n) : IsReduction p.val (w.red hn s) := by
  simpa only [pow_one] using eyeRed R p hn (w.win s)

lemma act_mul (a b) :
    w.helm n s (a*b) = w.helm n s a ≫ w.helm n s b := by
  rw [mul_comm, map_mul]; rfl

/-- The sector projector. -/
def ticket (K : Skin p) : w.see n s ⟶ w.see n s :=
  w.helm n s (coin K)

lemma ticket_red {m} (le : m ≤ n) (K) :
    w.ticket n s K ≫ w.red le s = w.red le s ≫ w.ticket m s K :=
  w.helm_reduce le s _

lemma ticket_top : w.ticket n s ⊤ = 𝟙 _ := by
  rw [ticket, coin_top, map_one]; rfl

lemma ticket_bot : w.ticket n s ⊥ = 0 := by
  rw [ticket, coin_bot, map_zero]

lemma ticket_inf (K L) :
    w.ticket n s (K ⊓ L) = w.ticket n s K ≫ w.ticket n s L := by
  rw [ticket, coin_inf, act_mul]; rfl


lemma ticket_compl (K : Skin p) :
    w.ticket n s Kᶜ = 𝟙 _ - w.ticket n s K := by
  rw [ticket, coin_compl, map_sub, map_one]; rfl

lemma ticket_more {K L : Skin p} (h : K ≤ L) :
    w.ticket n s K ≫ w.ticket n s L = w.ticket n s K := by
  rw [← ticket_inf, inf_eq_left.mpr h]

lemma ticket_idem (K) : w.ticket n s K ≫ w.ticket n s K = w.ticket n s K :=
  w.ticket_more n s le_rfl

lemma ticket_disjoint {K L : Skin p} (h : Disjoint K L) :
    w.ticket n s K ≫ w.ticket n s L = 0 := by
  rw [← ticket_inf, h.eq_bot, ticket_bot]

lemma ticket_act (K b) :
    w.ticket n s K ≫ w.helm n s b = w.helm n s b ≫ w.ticket n s K := by
  rw [ticket, ← act_mul, ← act_mul, mul_comm]

lemma tick_detect {s t a} (h : Allows p a s t)
    (ha : 0 ≤ a) (ht : t ≤ s) {f : R.OSat w.dir a}
    {I z} (hf : (R.ops w.dir).Plays (PGood p) f.motion I z)
    {K k} (large : w.Large k) (ho : On K k I)
    {b} (hb : Echo K k b z) :
    w.scan 1 s t f ≫ w.ticket 1 t K =
      ((R.eye p 1).map (w.pipe s t) ≫ w.helm 1 t b) ≫ w.ticket 1 t K := by
  rw [assoc, ← ticket_act, ticket, ← act_mul]
  exact w.helm_detect h ha ht hf large ho hb


open Limits

section
variable {A : Type*} [Ring A]

def vote (m : ℕ) (x : A) (i : ℕ) : A :=
  m.choose i • (x^i * (1-x)^(m-i))

def topVotes (n : ℕ) := Finset.Ico n (2*n)


def majority (x : A) := ∑ i ∈ topVotes n, vote (2*n-1) x i

lemma tally (x : A) (m) : ∑ i ∈ Finset.range (m+1), vote m x i = 1 := by
  have e := ((Commute.one_right x).sub_right (.refl x)).add_pow m
  rw [add_sub_cancel,one_pow] at e
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans e.symm
  rw [vote,nsmul_eq_mul']

lemma dvd_majority (x : A) : x^n ∣ majority n x := by
  refine Finset.dvd_sum fun i hi => ?_
  rw [vote,nsmul_eq_mul']
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.mem_Ico.mp hi).1) _) _

lemma dvd_rest (x : A) (hn : 1 ≤ n) : (1-x)^n ∣ 1-majority n x := by
  have e := tally x (2*n-1)
  rw [show 2*n-1+1 = 2*n by omega,← Finset.sum_range_add_sum_Ico _ (show n ≤ 2*n by omega)] at e
  rw [show 1-majority n x = _ from (eq_sub_of_add_eq e).symm]
  refine Finset.dvd_sum fun i hi => ?_
  rw [vote,nsmul_eq_mul',
    (((Commute.one_right x).sub_right (.refl x)).pow_pow ..).eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (by have := Finset.mem_range.mp hi; omega)) _) _


lemma majority_carries {B : Type*} [Ring B] (f : A →+* B) (x : A) (y : B)
    (h : Commute y (f x)) :
    Commute y (f (majority n x)) := by
  rw [majority,map_sum]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [vote,map_nsmul,map_mul,map_pow,map_pow,map_sub,map_one]
  exact ((h.pow_right _).mul_right (((Commute.one_right y).sub_right h).pow_right _)).smul_right _

end


def sieve {C : Type*} [Category* C] [Preadditive C] {X : C} (f : X ⟶ X) : X ⟶ X :=
  majority (A := End X) n f

variable {s n} (hn : 1 ≤ n) (K : Skin p) (f : w.win s ⟶ w.win s)
  (comm : w.ticket n s K ≫ (R.eye p n).map f = (R.eye p n).map f ≫ w.ticket n s K)

include hn comm

lemma ticket_nil (h : (R.eye p 1).map f ≫ w.ticket 1 s K = 0) :
    (R.eye p n).map (Spindle.pow f n) ≫ w.ticket n s K = 0 := by
  let t := w.ticket n s K
  let x := (R.eye p n).map f
  have hzero : Van p.val (x ≫ t) := by
    have r : x ≫ w.red hn s = w.red hn s ≫ (R.eye p 1).map f :=
      (R.eval.map _).naturality f
    rw [Van.iff_reduction (w.red_one n s hn), assoc, ticket_red, ← assoc, r,
      assoc, h, comp_zero]
  have step : t ≫ (x ≫ t) = x ≫ t := by rw [← assoc,comm,assoc,ticket_idem]
  have sq : x ≫ t = t ≫ (x ≫ t) := step.symm
  rw [Spindle.map_pow, Spindle.pow_comp sq]
  have z : Spindle.pow (x ≫ t) n = 0 := Van.eq_zero (Van.pow hzero n) (w.kill n s)
  rw [z,comp_zero]

lemma sieve_zero (h : (R.eye p 1).map f ≫ w.ticket 1 s K = 0) :
    (R.eye p n).map (sieve n f) ≫ w.ticket n s K = 0 := by
  obtain ⟨z,e⟩ := dvd_majority (A := End _) n f
  change sieve n f = z ≫ Spindle.pow f n at e
  rw [e,Functor.map_comp,assoc,w.ticket_nil hn K f comm h,comp_zero]


omit hn in
lemma sieve_comm :
    w.ticket n s K ≫ (R.eye p n).map (sieve n f) =
    (R.eye p n).map (sieve n f) ≫ w.ticket n s K :=
  (majority_carries n ((R.eye p n).mapEndRingHom _) f _ comm.symm).symm


lemma sieve_one (h : (R.eye p 1).map f ≫ w.ticket 1 s K = w.ticket 1 s K) :
    (R.eye p n).map (sieve n f) ≫ w.ticket n s K = w.ticket n s K := by
  obtain ⟨z,e⟩ := dvd_rest (A := End _) n f hn
  have nil := w.ticket_nil hn K (𝟙 _ - f)
    (by rw [Functor.map_sub,CategoryTheory.Functor.map_id,comp_sub,sub_comp,id_comp,comp_id,comm])
    (by rw [Functor.map_sub,CategoryTheory.Functor.map_id,sub_comp,id_comp,h,sub_self])
  rw [show sieve n f = 𝟙 _ - (z ≫ Spindle.pow (𝟙 _ - f) n) from
      eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp e).symm,
    Functor.map_sub,CategoryTheory.Functor.map_id,sub_comp,id_comp,Functor.map_comp,
    assoc,nil,comp_zero,sub_zero]

end Loom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
