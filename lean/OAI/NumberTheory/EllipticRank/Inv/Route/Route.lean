module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

/-- Copies per unit: large batch and clears discount denominator. -/
abbrev stride (P : Palette) := P.s.T^12 * P.s.l

variable (r)

/-- A route, tracking cumulative slow and fast units and fast step count.

A slow step does one unit; a fast step may do more. Each unit
corresponds to T^12·l copies of its job pool.
A step needs all inputs simultaneously and returns all outputs (undiscounted). -/
inductive Route (a : P.Cargo) : P.Cargo → ℕ → ℕ → ℕ → Prop
  | nil : Route a a 0 0 0
  | step {s f i} (fast : Bool) (k : ℕ)
      (pos : 0 < k)
      (slow : fast = false → k = 1)
      (carry : P.Cargo)
      (prev : Route a (carry + (k * (stride P)) • r.load fast) s f i) :
      Route a (carry + (k * (stride P)) • r.unload fast)
        (s + (if fast then 0 else 1))
        (f + (if fast then k else 0))
        (i + (if fast then 1 else 0))

/-- Can deliver at least b. -/
def Can (a b : P.Cargo) (s f i : ℕ) : Prop := ∃ c, b ≤ c ∧ r.Route a c s f i

variable {r}
variable {a b c : P.Cargo} {s f i s' f' i' : ℕ}

theorem Route.trans (p : r.Route a b s f i) (q : r.Route b c s' f' i') :
    r.Route a c (s+s') (f+f') (i+i') := by
  induction q with
  | nil => exact p
  | step fast k pos slow carry _ ih =>
    simpa only [add_assoc] using Route.step fast k pos slow carry ih

theorem Route.carry (p : r.Route a b s f i) (c : P.Cargo) :
    r.Route (c+a) (c+b) s f i := by
  induction p with
  | nil => exact .nil
  | step fast k pos slow d _ ih =>
    rw [← add_assoc] at ih ⊢
    exact Route.step fast k pos slow _ ih

theorem Route.can (p : r.Route a b s f i) : r.Can a b s f i :=
  ⟨_,le_rfl,p⟩

namespace Can

theorem carry (p : r.Can a b s f i) (c : P.Cargo) :
    r.Can (c+a) (c+b) s f i :=
  let ⟨_,h,q⟩ := p
  ⟨_,add_le_add le_rfl h,q.carry c⟩

theorem up (p : r.Can a b s f i) (h : a ≤ c) : r.Can c b s f i := by
  obtain ⟨d,rfl⟩ := exists_add_of_le h
  rw [add_comm]
  obtain ⟨e,g,q⟩ := p.carry d
  exact ⟨_,le_add_self.trans g,q⟩

theorem down (p : r.Can a b s f i) (h : c ≤ b) : r.Can a c s f i :=
  let ⟨_,g,q⟩ := p
  ⟨_,h.trans g,q⟩

theorem nil : r.Can a a 0 0 0 := Route.can .nil

theorem trans (p : r.Can a b s f i) (q : r.Can b c s' f' i') :
    r.Can a c (s+s') (f+f') (i+i') :=
  let ⟨_,h,p'⟩ := p
  let ⟨_,g,q'⟩ := q.up h
  ⟨_,g,p'.trans q'⟩

/-- Repeatedly use c as catalyst. -/
theorem repeat_catalyst (p : r.Can (c+a) (c+b) s f i) (k : ℕ) :
    r.Can (c+k•a) (c+k•b) (k*s) (k*f) (k*i) := by
  induction k with
  | zero => simp only [zero_smul,zero_mul]; exact nil
  | succ k ih =>
    rw [succ_nsmul,succ_nsmul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    rw [show c + (k•a + a) = a + (c + k•a) by ac_rfl]
    refine (ih.carry a).trans ?_
    rw [show a + (c+k•b) = k•b + (c+a) by ac_rfl,
        show c + (k•b + b) = k•b + (c+b) by ac_rfl]
    exact p.carry _

theorem slow (a : P.Cargo) :
    r.Can (a + stride P • r.load false) (a + stride P • r.unload false) 1 0 0 := by
  simpa using (Route.step (r := r) false 1 (by decide) (fun _ => rfl) a .nil).can

theorem fast {q : ℕ} (hq : 0 < q) (a : P.Cargo) :
    r.Can (a + q • stride P • r.load true) (a + q • stride P • r.unload true) 0 q 1 := by
  simpa [mul_smul] using
    (Route.step (r := r) true q hq (by simp) a .nil).can

end Can

theorem Route.vol (p : r.Route a b s f i) :
    volume b = volume a := by
  induction p with
  | nil => rfl
  | step _ _ _ _ _ _ ih => rw [← ih,map_add,map_add,map_nsmul,map_nsmul,r.unload_eq]

theorem Route.on (p : r.Route a b s f i) (h : B.On a) : B.On b := by
  induction p with
  | nil => exact h
  | step _ _ _ _ _ _ ih =>
    exact (ih.sub le_self_add).add ((r.unload_on _).copies _)

theorem Route.card (p : r.Route a b s f i) :
    b.card ≤ a.card + (s+f) * stride P * P.s.T^2 := by
  induction p with
  | nil => simp
  | step fast k pos slow _ _ ih =>
    rw [Multiset.card_add] at ih ⊢
    rw [Multiset.card_nsmul]
    cases fast
    · rw [slow rfl]; simp
      pay [ih,r.unload_card false]
    · simp
      pay (products := 2) [ih,r.unload_card true,k.zero_le]

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
