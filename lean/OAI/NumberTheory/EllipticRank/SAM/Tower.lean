module
public import OAI.NumberTheory.EllipticRank.SAM.Power
public import OAI.NumberTheory.EllipticRank.SAM.DAG

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Zig

namespace Std

def Window (U : Type) : ℕ → Type
  | 0 => Unit
  | i+1 => U × Window U i × Window U i

variable {U J : Type} {k : ℕ}

instance [Nonempty U] (i : ℕ) : Nonempty (Window U i) := by
  induction i <;> rw [Window] <;> infer_instance

instance [Finite U] (i : ℕ) : Finite (Window U i) := by
  induction i <;> rw [Window] <;> infer_instance

theorem card (i : ℕ) : Nat.card (Window U i) = Nat.card U ^ (2^i-1) := by
  induction i with
  | zero => simp [Window]
  | succ i ih =>
    have : 0 < 2^i := by positivity
    rw [Window,Nat.card_prod,Nat.card_prod,ih,←pow_add,←pow_succ',pow_succ 2]
    congr 1; omega

abbrev Key (J : Type) := J × Bool × Bool
abbrev Ticket (k : ℕ) (J : Type) := Fin k × (Fin k → Key J × Bool)

def net (c : J → Equiv.Perm U) (g : U → Ticket k J) :
    (i : ℕ) → U → Equiv.Perm (Window U i)
  | 0, _ => .refl _
  | i+1, u => Path.follow (Path.stepK (move (net c g i) c)) (g u).2 (g u).1.val

abbrev Dice (U J : Type) (k h : ℕ) := Key J × (Fin k × U × Window U h)
abbrev State (U : Type) := Σ i : ℕ, ℕ × Window U i

variable {h : ℕ}

open OAI.NumberTheory.EllipticRank.SAM.Std Classical

def select (i : ℕ) : Dice U J k h → Fin k × U × Window U i :=
  if g : ∃ f : Dice U J k h → Fin k × U × Window U i, OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f then g.choose
  else fun d =>
    have : Nonempty U := ⟨d.2.2.1⟩
    (d.2.1,d.2.2.1,Classical.ofNonempty)

theorem select_balanced [Finite U] {i : ℕ} (l : i ≤ h) :
    OAI.NumberTheory.EllipticRank.SAM.Std.Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) := by
  have e : ∃ f : Dice U J k h → Fin k × U × Window U i, OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f := by
    have d : Nat.card (Window U i) ∣ Nat.card (Window U h) := by
      rw [card,card]; apply pow_dvd_pow; gcongr
    obtain ⟨p,b⟩ := OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.of_dvd d
    exact ⟨_,(OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod (OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod b)).comp OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.snd⟩
  rw [select,dite_eq_left e]
  exact e.choose_spec

def link (c : J → Equiv.Perm U) (g : U → Ticket k J) (b : Bool)
    (s : State U) (d : Dice U J k h) : State U :=
  match s with
  | ⟨i,0,w⟩ =>
    let a := select i d
    ⟨i+1,a.1.val,a.2.1,a.2.2,w⟩
  | ⟨0,_,_⟩ => s
  | ⟨i+1,t+1,w⟩ =>
    ⟨i+1,t, if b then move (net c g i) c d.1 w else w⟩

def project (w : Window U h) (s : State U) : Window U h :=
  if p : s.1 = h then p ▸ s.2.2 else w

end Std

@[internal] def Window (U : NSA.Obj.{0}) (i : ℕˢ) : NSA.Obj.{0} := ★(Std.Window U i)
@[internal] def State (U : NSA.Obj.{0}) : NSA.Obj.{0} := ★(Std.State U)

abbrev Ticket (k : ℕˢ) (J : NSA.Obj.{0}) := TimeTrail k (Key J)
abbrev Dice (U J : NSA.Obj.{0}) (k h : ℕˢ) :=
  Key J ×ᵢ Seat k U (Window U h)

variable {U J : NSA.Obj.{0}} {k h : ℕˢ}

instance [f : HFinite U] (i : ℕˢ) : HFinite (Window U i) := by standardize with f; infer_instance
instance [e : Nonempty U] (i : ℕˢ) : Nonempty (Window U i) := by standardize with e; infer_instance

theorem card (i : ℕˢ) : hcard (Window U i) = hcard U ^ ((2:ℕˢ)^i - 1) := by
  standardize; exact Std.card _

@[internal] def cell (i t : ℕˢ) (w : Window U i) : State U := ★(⟨i,t,w⟩)
@[internal] def priority (U : NSA.Obj.{0}) (k h : ℕˢ) : State U ⟶ᵢ fixed ℕ :=
  ★(fun s => (h-s.1)*(k+1)+s.2.1)

@[internal] def tile (U : NSA.Obj.{0}) (i : ℕˢ) :
    HEquiv (Tile U (Window U i)) (Window U (i+1)) := ★(Equiv.refl _)

@[internal] def project (w : Window U h) : State U ⟶ᵢ Window U h :=
  ★(Std.project w)

@[internal] def select (i : ℕˢ) : Dice U J k h ⟶ᵢ Seat k U (Window U i) :=
  ★(Std.select i)

@[internal] def key : Dice U J k h ⟶ᵢ Key J := ★(Prod.fst)

variable (c : Net U J) (g : U ⟶ᵢ Ticket k J)

@[internal] def link (h : ℕˢ) (b : Bit) : Op (State U) (Dice U J k h) :=
  ★(Std.link c g b)

@[internal] def net (i : ℕˢ) : Net (Window U i) U := ★(Std.net c g i)

theorem net_step (i : ℕˢ) (w : Tile U (Window U i)) (u : U) :
    net c g (i+1) u (tile U i w) =
      tile U i (stroll k (move (net c g i) c) (g u) w) := by
  standardize
  rfl

@[simp] theorem project_cell (w : Window U h) t v :
    project w (cell h t v) = v := by standardize; simp [Std.project]

@[simp] theorem priority_cell (k h i t : ℕˢ) w :
    priority U k h (cell i t w) = (h-i)*(k+1)+t := by standardize; rfl

theorem select_balanced [f : HFinite U] {i : ℕˢ} (l : i ≤ h) :
    Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) := by
  standardize with f l; exact Std.select_balanced l

theorem key_balanced : Balanced (key (U:=U) (J:=J) (k:=k) (h:=h)) := by
  standardize; exact OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.fst

abbrev slot (i t : ℕˢ) (w : Tile U (Window U i)) := cell (i+1) t (tile U i w)

theorem kick_left (i t : ℕˢ) (w : Tile U (Window U i)) (d : Dice U J k h) :
    link c g h (std false) (slot i (t+1) w) d = slot i t w := by
  standardize; rfl

theorem kick_right (i t : ℕˢ) (w : Tile U (Window U i)) (d : Dice U J k h) :
    link c g h (std true) (slot i (t+1) w) d = slot i t (move (net c g i) c (key d) w) := by
  standardize; rfl

theorem pick (i : ℕˢ) (w : Window U i) (d : Dice U J k h) (b : Bit) :
    link c g h b (cell i 0 w) d =
      let s := select i d
      slot i (hval (ifst s)) (point (ifst (isnd s)) (isnd (isnd s)) w) := by
  standardize; rfl

end Zig
end OAI.NumberTheory.EllipticRank.SAM
