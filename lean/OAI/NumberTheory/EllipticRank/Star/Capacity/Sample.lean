module

public import OAI.NumberTheory.EllipticRank.Star.Capacity.Spot
public import OAI.NumberTheory.EllipticRank.Star.Capacity.Contract
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic
public import OAI.NumberTheory.RankCircuits.Modular.Binary

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Capacity
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S T I X : Type}

open OAI.NumberTheory.RankCircuits.Modular
variable [Fintype I] [Nonempty I] {W : Finset S → ℝ} {p : Rate W}
variable {f : I → S} {t : S} {N : ℕ} {D : ℝ}

abbrev Bits (n : ℕ) := Fin n → Bool

lemma log_bits (n : ℕ) : Real.log (Nat.card (Bits n)) = n * Real.log 2 := by
  simp [Bits,Nat.card_eq_fintype_card]

/-- Capacity beyond the D line, with payload at least N bits. -/
def Hit (p : Rate W) (f : I → S) (t : S) (D : ℝ) (N : ℕ) : Prop :=
  ∃ (a b : ℕ), N ≤ b ∧ ∃ v : Bits a → Bits b → ℚ, (∀ i j, Whole (v i j)) ∧
    p.val (Layout.shared f (Bits a)) (shared I _ _) + ↑(b * (D * Real.log 2)) <
    p.val (cvLay f t (Bits a) (Bits b)) (cv I v)

lemma hit_pull (g : T → S) (f : I → T) (t : T) :
    Hit (p.pull g) f t D N ↔ Hit p (g ∘ f) (g t) D N := by
  simp only [Hit, OAI.NumberTheory.ExtendedRiemannHypothesis.Price.pull_val, cvLay, Layout.map_prod, Layout.map_atom, Layout.shared,
    Layout.map_pi, Function.comp_apply]

lemma noHit (h : ¬ Hit p f t D N) {a b : ℕ} (hb : N ≤ b) (v : Bits a → Bits b → ℚ) :
    p.val (cvLay f t (Bits a) (Bits b)) (cv I v) ≤
      p.val (Layout.shared f (Bits a)) (shared I _ _) + ↑(b * (D * Real.log 2)) := by
  by_contra! hz
  obtain ⟨d,hd,g⟩ := Whole.clear (Function.uncurry v)
  have e : cv I (fun i j => v i j * d) = (d : ℚ) • cv I v := by
    ext; simp [cv]; ring
  apply h
  refine ⟨a,b,hb,_,fun i j => g (i,j), ?_⟩
  simpa only [Function.uncurry, e, p.val_smul, trivAV_eq_one (show (d:ℚ) ≠ 0 by positivity),
    logBot_one, zero_add]

variable [Fintype S] [Nonempty S]

private abbrev label (f : I → S) := (Raw.label ℚ (Option.map f) Bool).obj
private abbrev cable (t : S) := (Raw.edge ℚ none (some t) Bool).obj
private def fee (W : Finset S → ℝ) (f : I → S) := Real.exp (W (Finset.univ.image f) * Real.log 2)
private def toll (D : ℝ) := Real.exp (D * Real.log 2)

private lemma soundLarge (h : ¬ Hit p f t D N) {a b : ℕ} {x y : Obj ℚ S}
    (r : (Obj.map some x * label f ^ a * cable t ^ b).Res (Obj.map some y))
    (hb : N ≤ b) :
    (bank p).q y ≤ (bank p).q x * fee W f ^ a * toll D ^ b := by
  unfold label cable at r
  rw [Raw.label_pow, Raw.edge_pow] at r
  obtain ⟨v,g⟩ := contract _ _ _ _ r
  refine ((bank p).res g).trans ?_
  rw [map_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((bank p).nonneg _)
  refine (expBot_le_expBot.mpr (noHit h hb v)).trans_eq ?_
  rw [p.val_shared, log_bits, expBot_add, expBot_coe, expBot_coe, mul_left_comm,
    Real.exp_nat_mul, Real.exp_nat_mul]
  rfl

private lemma rootTest {x y C : ℝ} (hy : 0 < y)
    (h : ∀ n : ℕ, x^n ≤ y^n * C) : x ≤ y := by
  by_contra! g
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hy).mpr g)
  rw [div_pow, lt_div_iff₀ (pow_pos hy _), mul_comm] at hn
  exact hn.not_ge (h n)

private def shelf (h : ¬ Hit p f t D N) : Offers (bank p) some where
  cheap u c := ∃ x a b, x ≠ 0 ∧ u = Obj.map some x * label f ^ a * cable t ^ b ∧
    c = (bank p).q x * fee W f ^ (a:ℕ) * toll D ^ (b:ℕ)
  pos := by
    rintro _ _ ⟨_,_,_,hx,_,rfl⟩
    have := (bank p).pos hx
    unfold fee toll
    positivity
  old {x} hx := ⟨x,0,0,hx,by simp,by simp⟩
  mul := by
    rintro _ _ _ _ ⟨x,a,b,hx,rfl,rfl⟩ ⟨x',a',b',hx',rfl,rfl⟩
    refine ⟨x*x',a+a',b+b',mul_ne_zero hx hx',?_,?_⟩ <;>
      rw [map_mul,pow_add,pow_add] <;> ac_rfl
  sound := by
    rintro _ _ _ ⟨x,a,b,hx,rfl,rfl⟩ r
    have := (bank p).pos hx
    refine rootTest (C := toll D ^ N) (by unfold fee toll; positivity) (fun n => ?_)
    have h' := (r.pow n).mul (Obj.Res.one (pow_ne_zero N (show cable t ≠ 0 from Raw.edge_ne _ _ _ _)))
    rw [mul_one, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add] at h'
    have e := soundLarge h h' (Nat.le_add_left ..)
    rw [mul_pow,mul_pow,mul_assoc,←pow_mul,←pow_mul,←pow_add]
    simpa only [map_pow] using e

abbrev classicalEq (S : Type) : DecidableEq S := inferInstance
attribute [local instance high] classicalEq

theorem sample (h : ¬ Hit p f t D N) :
    ∃ V, ∃ q : Rate (S := Option S) V, q.Extends some p ∧
      V (Finset.univ.image (Option.map f)) ≤ W (Finset.univ.image f) ∧
      q.d (some t) none ≤ D := by
  obtain ⟨s,old,cheap⟩ := (shelf h).extend
  have logB : Real.log (Nat.card Bool) = Real.log 2 := by simp
  refine ⟨_, s.rate, ?_, ?_, ?_⟩
  · intro X _ L z
    apply expBot_injective
    rw [← s.lot_q]
    exact old (lot L z)
  · have e := cheap (label f) (fee W f) ⟨1,1,0,one_ne_zero,by simp,by simp⟩
    change s.q (lot _ _) ≤ _ at e
    rw [s.lot_q,s.rate.val_shared,logB,expBot_coe,fee,Real.exp_le_exp] at e
    exact le_of_mul_le_mul_right e (Real.log_pos one_lt_two)
  · have e := cheap (cable t) (toll D) ⟨1,0,1,one_ne_zero,by simp,by simp⟩
    have wire_d : s.rate.val (.wire none (some t) Bool) (wire Bool ℚ) =
        ↑(s.rate.d none (some t) * Real.log (Nat.card Bool)) :=
      @OAI.NumberTheory.ExtendedRiemannHypothesis.Price.val_wire _ _ _ _ _ _ (Classical.decEq _) _ _ _ _ _
    change s.q (lot _ _) ≤ _ at e
    rw [s.lot_q,wire_d,logB,expBot_coe,toll,Real.exp_le_exp] at e
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.d_comm]
    exact le_of_mul_le_mul_right e (Real.log_pos one_lt_two)

end Capacity
end OAI.NumberTheory.EllipticRank.Star
