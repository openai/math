module
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Flux

/-- Comparator gadget on `Ω`, indexing signed transformations of two rows
  with slots `I` (signed permutations when `I` finite).
  See `Sweep` for braid laws; also require isolating flips of whole rows,
  transitivity on slots and sign flips separating them. -/
structure Rotor (Ω I : Type) (D : ℕ) where
  mute : Bool → Ω → I → Prop  -- negate
  src : Ω → I → I
  low : ℕ → Ω → Prop
  mate : ℕ → Ω → Ω
  braid : Ω → ℕ → Ω → Ω
  onto a : Function.Surjective (src a)
  mate_low {k} : k < D → ∀ a, low k (mate k a) ↔ ¬low k a
  inv {k} : k < D → ∀ a, mate k (mate k a) = a
  mute_start b g a i : ¬mute b (braid g 0 a) i ↔ (mute b g i ↔ mute b a (src g i))
  src_start g a i : src (braid g 0 a) i = src a (src g i)
  done g a : braid g D a = a
  shift g {k} : k < D → ∀ a, braid g (k+1) a = braid g k a ∨
    braid g (k+1) a = mate k (braid g k a)
  flips g {k} : k < D → ∀ a, braid g k (mate k a) = mate k (braid g k a)
  low_next g {k} : k < D → ∀ a, low k (braid g (k+1) a) ↔ low k a
  isolate b : ∃ a, (∀ i, src a i = i) ∧ ∀ c i, mute c a i ↔ c = b
  transit i j : ∃ a, src a i = j
  separate b i j : i ≠ j → ∃ a, (∀ k, src a k = k) ∧ mute b a i ∧ ¬mute b a j

namespace Rotor

def pull {Ω Γ I : Type} {D : ℕ} (p : Rotor Ω I D) (e : Γ ≃ Ω) : Rotor Γ I D where
  mute b a := p.mute b (e a)
  src a := p.src (e a)
  low k a := p.low k (e a)
  mate k a := e.symm (p.mate k (e a))
  braid g k a := e.symm (p.braid (e g) k (e a))
  onto _ := p.onto _
  mate_low h _ := by simp [p.mate_low h]
  inv h _ := by simp [p.inv h]
  mute_start _ _ _ _ := by simp [p.mute_start]
  src_start _ _ _ := by simp [p.src_start]
  done _ _ := by simp [p.done]
  shift g _ h a := by simpa using p.shift (e g) h (e a)
  flips _ _ h _ := by simp [p.flips _ h]
  low_next _ _ h _ := by simp [p.low_next _ h]
  isolate b := by obtain ⟨a,h⟩ := p.isolate b; exact ⟨e.symm a, by simpa using h⟩
  transit i j := by obtain ⟨a,h⟩ := p.transit i j; exact ⟨e.symm a, by simpa⟩
  separate b i j n := by obtain ⟨a,h⟩ := p.separate b i j n; exact ⟨e.symm a, by simpa⟩

/-- Binary addresses. -/
abbrev Bus (D : ℕ) := Fin D → ZMod 2

theorem card (D) : Nat.card (Bus D) = 2 ^ D := by
  simp [Bus,Nat.card_eq_fintype_card,ZMod.card]

private theorem bin (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

end Rotor

namespace BitRotor
open Rotor

variable {D n : ℕ} (h : 2 + n + n ≤ D)

def low (k : ℕ) (a : Bus D) : Prop := ∀ hh : k < D, a ⟨k,hh⟩ = 0
def mate (k : ℕ) (a : Bus D) : Bus D := fun i => if i.val = k then a i+1 else a i

def intercept (a : Bus D) (b : Bool) : ZMod 2 := a ⟨b.toNat,by cases b <;> simp <;> omega⟩
def slope (a : Bus D) : Bus n := fun i => a ⟨2+i, by omega⟩
def shift (a : Bus D) : Bus n := fun i => a ⟨2+n+i, by omega⟩

theorem encode (L : Bool → ZMod 2) (s t : Bus n) :
    ∃ a : Bus D, intercept h a = L ∧ slope h a = s ∧ shift h a = t := by
  refine ⟨fun i =>
    if i.val < 2 then L (i.val == 1)
    else if hu : i.val-2 < n then s ⟨_,hu⟩
    else if hu : i.val-2-n < n then t ⟨_,hu⟩ else 0, ?_,?_,?_⟩
  · funext b; cases b <;> simp [intercept]
  · funext i; simp [slope]; omega
  · funext i; simp [shift, add_assoc]; omega

def dot (s t : Bus n) := ∑ i, s i * t i

/-- Address-bit increments for left composition by `g`; dependence on `a` only
  via strictly later bits (slope bits at intercept update). -/
def delta (g a : Bus D) : Bus D := fun i =>
  if i.val < 2 then g i + dot (slope h a) (shift h g) else g i

/-- Update address bits from `k` onwards. -/
def braid (g : Bus D) (k : ℕ) (a : Bus D) : Bus D :=
  fun i => if k ≤ i.val then a i + delta h g a i else a i

/-- Affine sign exponent as function of slot address. -/
def flip (b : Bool) (a : Bus D) (i : Bus n) : ZMod 2 :=
  intercept h a b + dot (slope h a) i

theorem flip_start b (g a : Bus D) (i : Bus n) :
    flip h b (braid h g 0 a) i = flip h b g i + flip h b a (i + shift h g) := by
  have s : slope h (braid h g 0 a) = slope h a + slope h g := by
    funext j
    have t : ¬ 2 + j.val < 2 := by omega
    simp only [slope,braid,Nat.zero_le,ite_true,delta,t,ite_false,Pi.add_apply]
  have t : b.toNat < 2 := by cases b <;> decide
  rw [flip,s]
  simp only [flip,intercept,braid,Nat.zero_le,ite_true,delta,t,dot,Pi.add_apply,add_mul,mul_add,
    Finset.sum_add_distrib]
  ac_rfl

theorem flips (g : Bus D) (k : ℕ) (a : Bus D) :
    braid h g k (mate k a) = mate k (braid h g k a) := by
  funext i
  by_cases r : k ≤ i.val
  · have e : delta h g (mate k a) i = delta h g a i := by
      unfold delta
      split
      · rw [show slope h (mate k a) = slope h a by
          funext j; simp [slope,mate, show 2 + j.val ≠ k by omega]]
      · rfl
    rw [braid,ite_eq_left r,e]
    simp only [mate,braid,ite_eq_left r]
    split <;> ac_rfl
  · simp [braid,mate,r]

theorem edge_change (g : Bus D) (k : ℕ) (hk : k < D) (a : Bus D) :
    braid h g (k+1) a = braid h g k a ∨ braid h g (k+1) a = mate k (braid h g k a) := by
  have e (i : Fin D) (j : i.val ≠ k) : braid h g (k+1) a i = braid h g k a i := by
    unfold braid
    simp only [show k+1 ≤ i.val ↔ k ≤ i.val by omega]
  rcases bin (delta h g a ⟨k,hk⟩) with b|b
  · left; funext i
    by_cases j : i.val = k
    · rw [show i = ⟨k,hk⟩ by exact Fin.ext j]
      simp [braid,b]
    · exact e i j
  · right; funext i
    by_cases j : i.val = k
    · rw [show i = ⟨k,hk⟩ by exact Fin.ext j]
      simp [mate,braid,b,add_assoc,show (1:ZMod 2)+1=0 by decide]
    · simp [mate,j,e i j]

/-- Gadget: roll address has two intercept bits, slope, shift, padding
  (in that order); trajectory compares pairs differing on the current bit. -/
def rotor : Rotor (Bus D) (Bus n) D where
  mute b a i := flip h b a i = 1
  src a i := i + shift h a
  low := low
  mate := mate
  braid := braid h
  onto a i := ⟨i-shift h a, sub_add_cancel ..⟩
  mate_low {k} hk a := by
    have e : ∀ x : ZMod 2, x+1=0 ↔ x ≠ 0 := by decide
    simp [low,mate,hk,e]
  inv {k} _ _ := by
    funext i
    by_cases z : i.val = k <;> simp [mate,z,add_assoc,show (1:ZMod 2)+1=0 by decide]
  mute_start b g a i := by
    have e : ∀ x y : ZMod 2, x+y ≠ 1 ↔ (x=1 ↔ y=1) := by decide
    rw [flip_start]; exact e ..
  src_start g a i := by
    funext j
    simp only [Pi.add_apply,shift,braid,Nat.zero_le,delta,show ¬2+n+j.val<2 by omega,ite_true,ite_false]
    ac_rfl
  done g a := by funext i; simp [braid,not_le.mpr i.isLt]
  shift g k hk a := edge_change h g k hk a
  flips g k _ a := flips h g k a
  low_next g k _ a := by simp [low,braid]
  isolate b := by
    obtain ⟨a,l,s,t⟩ := encode h (fun c => if c=b then 1 else 0) 0 0
    refine ⟨a,fun i => by simp [t],fun c i => ?_⟩
    simp [flip,l,s,dot]
  transit i j := by
    obtain ⟨a,_,_,t⟩ := encode h 0 0 (j-i)
    exact ⟨a,by simp [t]⟩
  separate b i j hij := by
    obtain ⟨k,w⟩ : ∃ k, i k ≠ j k := by by_contra! c; exact hij (funext c)
    obtain ⟨a,l,s,t⟩ := encode h (fun _ => 1-i k) (fun x => if x=k then 1 else 0) 0
    have e : 1-i k+j k ≠ 1 := by
      rw [add_comm,←add_sub_assoc,add_comm _ 1,add_sub_assoc]
      simpa [sub_eq_zero] using Ne.symm w
    exact ⟨a,fun _ => by simp [t],by simp [flip,l,s,dot],by simp [flip,l,s,dot,e]⟩
