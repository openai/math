module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.LiftCurtain
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.MuteSign
public import OAI.NumberTheory.RankCircuits.Rectangle.Sale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

variable [Fintype L] [Fintype J]
variable {s : Stamp} {n : ℕ} {c g v top : ℝ} {u : J → ℝ} {a : Cols K L J} {k : Kit K}

abbrev nilcol (K : Type) [Field K] [NumberField K] (L : Type) :
    Gal(K/ℚ) → Matrix L L K := 0

namespace Loom

variable (r : Loom P k s n c g u v top a 1)

/-- Revealed signal minus column contribution; mask qualifying
for the nil discount. -/
def scratch (i : r.I) (t : r.α) (σ : ΣK) : Rod K L :=
  r.z t i σ - columns a 1 σ (r.rods t i).1

lemma masked (i : r.I) :
    Sale.Masked s.toBand (s.m n) (nilcol K L) r.x (r.scratch i) := by
  refine ⟨0, fun t => (r.rods t i).2, fun σ j => ?_⟩
  have e t : r.scratch i t σ j + (r.rods t i).2 j -
      Track.act (nilcol K L σ) ((0 : r.α → Rod K L) t) j = r.pads t i σ j := by
    simp [scratch,z,Roller.output,form]
    abel
  simp_rw [e]
  exact r.ready.tag i σ j

lemma read_scratch {p : Nat.Primes} {m : ℕ}
    (blur : ∀ j σ, Blurred (a j σ) (p.val ^ m)) (i : r.I) :
    Sale.read k p m ∘ r.scratch i = Sale.read k p m ∘ (fun t => r.z t i) := by
  funext t σ j
  change ((k.coord L (_ - _) j : ℤ) : ZMod (p.val ^ m)) = _
  rw [map_sub,Pi.sub_apply,Int.cast_sub,blurred_coord blur,sub_zero]
  rfl

variable [Grading P] [IsGalois ℚ K]

open Flow (Test)

def refund (h : ℝ) (p : Nat.Primes) (j : FinEmb K p) :=
  h * r.x.H r.z - r.x.ctx.Q (some ⟨p,j⟩) 0 (Test.exact h r.z)

local notation "W" => (curtain k J top g)

lemma one_prime {p : Nat.Primes} {m : ℕ} {h save : ℝ}
    (sale : Sale.Discount P k s.toBand (s.m n) p (nilcol K L) h m save)
    (hh : 0 ≤ h) (fit : m * log p.val ≤ top)
    (blur : ∀ j σ, Blurred (a j σ) (p.val ^ m)) :
    save - h * r.gap ≤ ∑ j, wt K * r.refund h p j / Nat.card r.I := by
  obtain ⟨ex,lower,cost⟩ := sale
  have steps (j : FinEmb K p) : ex j - h * r.gap ≤ r.refund h p j / Nat.card r.I := by
    have unitCost :=
      exact_sequence r.x _ hh r.z (r.supplement (p.val ^ m))
        (fun i => Sale.read k p m ∘ fun t => r.z t i)
        (fun _ _ e reads => r.det (pow_pos p.prop.pos _) e (fun j =>
          congrFun (congrFun (reads j.1) j.2.1) j.2.2))
        (fun i => by rw [← r.read_scratch blur i]; exact cost j r.x _ (r.masked i))
    have rest : g ≤ W - log ((p.val ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_pow,log_pow]
      linarith [show top+g+10 ≤ W from curtain_ge]
    have cost' := unitCost.trans (add_le_add
      (mul_le_mul_of_nonneg_left (r.supply _ rest) hh) le_rfl)
    rw [Nat.cast_pow, log_pow, ← Nat.card_eq_fintype_card (α := L)] at cost'
    have ci : (0 : ℝ) < Nat.card r.I := Nat.cast_pos.mpr Nat.card_pos
    rw [gap, refund, le_div_iff₀' ci, mul_sub h, mul_sub, mul_sub,
      mul_left_comm _ h (_ / _), mul_div_cancel₀ _ ci.ne']
    linarith only [cost']
  have e (x : ℝ) : x = ∑ _ : FinEmb K p, wt K * x := by
    simp [wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']
  apply (sub_le_sub_right lower (h*r.gap)).trans
  rw [e (h*r.gap), ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (steps j) (by unfold wt; positivity)

variable [PrismAPI]

lemma remit {primes : Finset Nat.Primes} {save : Nat.Primes → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (sale : ∀ p ∈ primes, ∃ m,
      Sale.Discount P k s.toBand (s.m n) p (nilcol K L) h m (save p) ∧ m * log p.val ≤ top ∧
      (∀ j σ, Blurred (a j σ) (p.val ^ m))) :
    r.load.price + (∑ p ∈ primes, save p) ≤ C*dutyB k s n c g W + primes.card*(h*r.gap) := by
  let q : Flow.Request P.flow := ⟨primes.sigma (fun p => (Finset.univ : Finset (FinEmb K p))),
    fun _ => h,fun _ _ => hh⟩
  rw [← sub_le_iff_le_add, add_sub_assoc]
  refine le_trans (add_le_add le_rfl ?_) (r.rebate q)
  simp only [Flow.Request.rebate,q,Finset.sum_sigma,Finset.sum_div]
  rw [show primes.card * (h*r.gap) = ∑ _ ∈ primes, h*r.gap by simp, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨m,h1,h2,blur⟩ := sale p hp
  exact r.one_prime h1 hh h2 blur

end Loom

end Rect
end OAI.NumberTheory.EllipticRank.Casting
