module
public import OAI.NumberTheory.EllipticRank.SAM.Barrier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Barrier

namespace Std
variable {L : ℕ}

def start (b : Fin L → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => start b t + (if h : t < L then if b ⟨t,h⟩ then 2^(L-(t+1)) else 0 else 0)

theorem bounds (b : Fin L → Bool) {s t : ℕ} (h : s ≤ t) (w : t ≤ L) :
    start b s ≤ start b t ∧ start b t + 2^(L-t) ≤ start b s + 2^(L-s) := by
  induction t,h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ t _ ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    rw [show L-t=L-(t+1)+1 by omega,pow_succ] at y
    rw [start]; split_ifs <;> omega

theorem causal (b b' : Fin L → Bool) (t : ℕ)
    (h : ∀ i : Fin L, i.val < t → b i = b' i) : start b t = start b' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [start,start,ih (fun _ l => h _ (by omega))]
    split <;> simp [h]

def target (b : Fin L → Bool) : Fin (2^L) :=
  ⟨start b L, by simpa [start] using (bounds b (Nat.zero_le L) le_rfl).2⟩

def pivot (b : Fin L → Bool) (t : ℕ) : Fin (2^L) :=
  ⟨(start b t + 2^(L-(t+1)) - 1) % _, Nat.mod_lt _ (by positivity)⟩

theorem hit (b b' : Fin L → Bool) (t : ℕ)
    (h : ∀ i : Fin L, i.val < t → b' i = b i) (l : t < L) :
    b ⟨t,l⟩ = true ↔ (pivot b' t).val < (target b).val := by
  obtain ⟨_,u⟩ := bounds b (Nat.zero_le t) l.le
  simp only [start,Nat.sub_zero,zero_add] at u
  rw [show L-t=L-(t+1)+1 by omega,pow_succ] at u
  have : 0 < 2^(L-(t+1)) := by positivity
  have v := bounds b (show t+1 ≤ L from l) le_rfl
  rw [start,dite_eq_left l,Nat.sub_self,pow_zero] at v
  unfold pivot target; dsimp
  rw [causal b' b t h,Nat.mod_eq_of_lt (by omega)]
  cases e : b ⟨t,l⟩ <;> simp [e] at v ⊢ <;> omega

end Std

variable {I J A : NSA.Obj.{0}}

abbrev SplitDeck (L : ℕˢ) (J A : NSA.Obj.{0}) := Deck L (Ticket ((2:ℕˢ)^L) J A)

@[internal] def hit {L : ℕˢ} (x : SplitDeck L J A) : HFin ((2:ℕˢ)^L) :=
  ★(Std.target (fun i => (x i).1.1))

@[internal] def pivot {L : ℕˢ} (x : SplitDeck L J A) (t : ℕˢ) : HFin ((2:ℕˢ)^L) :=
  ★(Std.pivot (fun i => (x i).1.1) t)

variable (p : Net I J)

/-- Bisect the first 2^L walk positions. At each step use gate permutations
at the split to drive gossip; retain side indicated by ticket. Thus
every permutation preserves vertex at final retained position (`keep`). -/
@[internal] def drive (L : ℕˢ) :
    Driver L (Seed ((2:ℕˢ)^L) I J A) (Ticket ((2:ℕˢ)^L) J A) :=
  ★(fun t x => Std.gate p (Std.pivot (fun i => (x i).1.1) t))

theorem drive_eq {L : ℕˢ} (t : ℕˢ) (x : SplitDeck L J A) :
    drive p L t x = gate p (pivot x t) := by standardize; rfl

open Deck

theorem keep {L : ℕˢ} (j : Ticket ((2:ℕˢ)^L) J A) (t : ℕˢ) (l : t < L)
    (x : SplitDeck L J A) (z : Seed ((2:ℕˢ)^L) I J A) :
    vertex p (hval (hit x)) (drive p L t (cap j x t) (get j x t) z) =
      vertex p (hval (hit x)) z := by
  rw [drive_eq]
  apply fixed_vertex
  · generalize hit x = i; standardize; exact i.isLt.le
  · standardize with l
    rw [dite_eq_left l]
    apply Std.hit (fun i => (x i).1.1) _ t _ l
    intro i lt; simp [lt]

end Barrier
end OAI.NumberTheory.EllipticRank.SAM
