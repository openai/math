module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Trail
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Mint

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

namespace Flight
variable (F : Flight t)

open Drum

open LEX LEX.Env LEX.Env.Trace

variable {r : Shard} {P : Source A r}

lemma cards (r) :
    (Nat.card (F.shards r).label : ℝ) = Nat.card r.label * F.m := by
  rw [Nat.card_prod,Nat.cast_mul,Nat.card_fin]

def raw (r) := t.base * (Nat.card (F.shards r).label * F.Z.mass)

lemma raw_lb (r) : t.base * Nat.card r.label * len t ≤ F.raw r := by
  rw [raw,cards, mul_assoc _ (F.m:ℝ), ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Huge.m_lower ..) (by have := base_ge t; positivity)

lemma raw_ub (r) : F.raw r ≤ t.base * Nat.card r.label * ((1+t.s^10) * len t) := by
  rw [raw,cards, mul_assoc _ (F.m:ℝ), ←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Huge.m_upper ..) (by have := base_ge t; positivity)

lemma cost (s : CheapSource P) : len t * P.desk.ht ≤ A.h * t.n * F.raw r :=
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left s.cost (Nat.cast_nonneg _)
    _ = A.h * t.n * (t.base * Nat.card r.label * len t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.raw_lb r) (mul_nonneg s.nn t.n_pos.le)

lemma rate [WAPI] (h : t.House) (s : CheapSource P) :
    (A.e - slack t) * F.raw r ≤
      (F.τ P).H (F.test P) (F.out P) - Nat.card (F.shards r).label * fog t := by
  let v := t.base * Nat.card r.label * len t
  have vn : 0 ≤ v := by unfold v; have := base_ge t; positivity
  have input : (A.e - t.s^10) * v ≤ len t * P.desk.e := by
    apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_left s.rate (Nat.cast_nonneg (α := ℝ) (len t)))
    unfold v; ring
  have top : A.e * F.raw r ≤ A.e * ((1 + t.s^10) * v) :=
    mul_le_mul_of_nonneg_left ((F.raw_ub r).trans (by unfold v; exact le_of_eq (by ring))) A.e_lo
  have a : Nat.card (F.shards r).label * fog t ≤ t.s^5 * v := by
    rw [cards]
    gpay geometry t [base_ge t, show (F.m:ℝ) ≤ _ from Huge.m_bdd _ _ F.lower] unfold [v,fog]
  have b : t.s^5 * (Nat.card r.label * len t) ≤ t.s^5 * v := by
    gpay t [base_ge t] unfold [v]
  have small : A.e * t.s^10 + t.s^10 + t.s^5 + t.s^5 ≤ slack t := by
    gpay t [A.e_le] unfold [slack]
  have m : slack t * v ≤ slack t * F.raw r :=
    mul_le_mul_of_nonneg_left (F.raw_lb r) (by unfold slack; positivity)
  linarith only [input, F.transfer P h, top, a, b, m, mul_le_mul_of_nonneg_right small vn]

lemma land [WAPI] [PrismAPI] (h : t.House) (A : t.Item) : InStock A F.Z := by
  obtain ⟨r,P,s⟩ := source h A
  obtain ⟨α,d,z,c,e,inj,k⟩ := mint_shaded h.estate (F.good_test P) (F.live_out P)
    (k := fun _ => F.Z) (fun i => F.trail P i h)
  have coat (i) : Costume t.frame F.Z A.sku (room t) (cut t) (t.kit.box d)
      (fun u => z u i) := ⟨(k i).2.1,(k i).2.2⟩
  refine ⟨F.shards r, ⟨α,t.kit.box d,z,coat, fun i j =>
    (k i).1.by_eq (fun _ _ => congrArg (fun x : t.Lane → ℤ => (x j : t.R))),
    recover_inj le_rfl (fun i => (coat i).fit.1) inj⟩, ?_, ?_⟩
  · rw [Kit.ht_eq]
    unfold Env.ht at c
    rw [show (space t).lex.Z = 1 from rfl,div_one] at c
    exact c.trans ((F.ht P).trans (F.cost s))
  · rw [Kit.e_eq]
    unfold Env.rate at e
    rw [show (space t).lex.D = 1 from rfl, show (space t).lex.Z = 1 from rfl,div_one,mul_one] at e
    exact (F.rate h s).trans e

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
