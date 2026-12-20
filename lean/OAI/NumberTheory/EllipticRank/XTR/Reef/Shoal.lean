module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Two

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- Cut arrays, preordered by low expected leakage. -/
structure Fish (V : C.Obj) (I : NSA.Obj.{0}) (_ : G.R) where
  cut : I → V.Sub
  legal : Legal cut

namespace Fish
variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {m : G.R}
local notation "F" => Fish V I m

attribute [local legal] legal

def loss (a b : F) := ravg fun i => (a.cut i).leak (b.cut i)

theorem nn (a b : F) : 0 ≤ loss a b := by
  unfold loss; focus_sum; intro; exact Sub.leak_nonneg ..

instance : Preorder F where
  le a b := Small pebble m (loss a b)
  le_refl a := by
    simp [Small,loss]
    trop
  le_trans a b c h k := by
    have t : loss a c ≤ loss a b + loss b c := by
      unfold loss; focus_sum; intro; exact Sub.leak_triangle ..
    rtrop only [h,k,t,nn a c]

theorem mono (a b : F) (h : ∀ i, a.cut i ≤ b.cut i) : a ≤ b := by
  have v : loss a b = 0 := by
    unfold loss; focus_sum; intro i; simpa using h i
  change Small pebble m (loss a b); rw [v,Small,zero_div]; simp; trop

def plus (a b : F) : F := ⟨_, show Legal (fun i => a.cut i ⊔ b.cut i) by legal⟩
def meet (a b : F) : F := ⟨_, show Legal (fun i => a.cut i ⊓ b.cut i) by legal⟩

theorem plus_mono {a b c d : F} (h : a ≤ c) (k : b ≤ d) : plus a b ≤ plus c d := by
  have t : loss (plus a b) (plus c d) ≤ loss a c + loss b d := by
    unfold loss; focus_sum; intro; exact Sub.leak_sup_le ..
  change Small pebble m (loss _ _)
  change Small pebble m (loss _ _) at h k
  rtrop only [h,k,t,nn (plus a b) (plus c d)]

theorem meet_mono {a b c d : F} (h : a ≤ c) (k : b ≤ d) : meet a b ≤ meet c d := by
  have t : loss (meet a b) (meet c d) ≤ loss a c + loss b d := by
    unfold loss; focus_sum; intro; exact Sub.leak_inf_le ..
  change Small pebble m (loss _ _)
  change Small pebble m (loss _ _) at h k
  rtrop only [h,k,t,nn (meet a b) (meet c d)]
end Fish

/-- Quotient lattice: approximate incidence as exact incidence. -/
abbrev Shoal (V : C.Obj) (I : NSA.Obj.{0}) [Testable I] [Nonempty I] (m : G.R) :=
  Antisymmetrization (Fish V I m) (· ≤ ·)

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {m : G.R}

namespace Shoal
open Fish

local notation "F" => Fish V I m
local notation "QF" => Shoal V I m
local notation "q" => toAntisymmetrization (α := Fish V I m) (· ≤ ·)

private theorem onto (x : QF) : ∃ a, q a = x := ⟨_,toAntisymmetrization_ofAntisymmetrization _ _⟩

local macro "fish " x:ident : tactic => `(tactic| (obtain ⟨$x:ident,h⟩ := onto $x; rw [← h]))
instance : Lattice QF where
  sup := Quotient.map₂ plus (fun _ _ h _ _ k => ⟨plus_mono h.1 k.1, plus_mono h.2 k.2⟩)
  inf := Quotient.map₂ meet (fun _ _ h _ _ k => ⟨meet_mono h.1 k.1, meet_mono h.2 k.2⟩)
  le_sup_left a b := by fish a; fish b; exact mono _ (plus a b) (fun _ => le_sup_left)
  le_sup_right a b := by fish a; fish b; exact mono _ (plus a b) (fun _ => le_sup_right)
  sup_le a b c := by
    fish a; fish b; fish c
    change a ≤ c → b ≤ c → plus a b ≤ c
    exact fun h k => (plus_mono h k).trans (mono _ _ (fun _ => sup_le le_rfl le_rfl))
  inf_le_left a b := by fish a; fish b; exact mono (meet a b) _ (fun _ => inf_le_left)
  inf_le_right a b := by fish a; fish b; exact mono (meet a b) _ (fun _ => inf_le_right)
  le_inf a b c := by
    fish a; fish b; fish c
    change a ≤ b → a ≤ c → a ≤ meet b c
    exact fun h k => (mono _ _ (fun _ => le_inf le_rfl le_rfl)).trans (meet_mono h k)

instance : BoundedOrder QF where
  bot := q ⟨fun _ => ⊥, by legal⟩
  top := q ⟨fun _ => ⊤, by legal⟩
  bot_le x := by fish x; exact mono ⟨fun _ => ⊥, by legal⟩ x (fun _ => bot_le)
  le_top x := by fish x; exact mono x ⟨fun _ => ⊤, by legal⟩ (fun _ => le_top)



theorem q_le (a b : F) : q a ≤ q b ↔ a ≤ b := Iff.rfl
theorem qs (a b : F) : q a ⊔ q b = q (plus a b) := rfl
theorem qi (a b : F) : q a ⊓ q b = q (meet a b) := rfl

instance : IsModularLattice QF := by
  constructor; intro x y z h
  rw [show x = x ⊓ z from (inf_eq_left.mpr h).symm]
  fish x; fish y; fish z
  simp only [qi,qs,q_le]
  apply mono; intro i
  exact IsModularLattice.sup_inf_le_assoc_of_le (y.cut i) (show x.cut i ⊓ z.cut i ≤ _ from inf_le_right)

theorem fano (h : Two V) (x y z d : QF) : Fano x y z d := by
  fish x; fish y; fish z; fish d
  simp only [Fano,qi,qs,q_le]
  apply mono; intro i; exact h.fano (x.cut i) (y.cut i) (z.cut i) (d.cut i)

theorem dual (h : Two V) (x y z d : QF) : Fano (L:=OrderDual QF) x y z d := by
  change (x ⊓ y ⊔ z ⊓ d) ⊓ (x ⊓ z ⊔ d ⊓ y) ⊓ (x ⊓ d ⊔ y ⊓ z) ≤ x ⊔ y ⊓ z ⊓ d
  fish x; fish y; fish z; fish d
  simp only [qi,qs,q_le]
  apply mono; intro i; exact h.dual (x.cut i) (y.cut i) (z.cut i) (d.cut i)

def emit (m : G.R) (a : I → V.Sub) (la : Legal a := by legal) : Shoal V I m :=
  toAntisymmetrization (· ≤ ·) ⟨a,la⟩

variable {a b : I → V.Sub} {la : Legal a} {lb : Legal b}
theorem pair_le :
    emit m a la ≤ emit m b lb ↔ Small pebble m (ravg fun i => (a i).leak (b i)) := Iff.rfl

theorem emit_mono (h : ∀ i, a i ≤ b i) : emit m a la ≤ emit m b lb :=
  mono ⟨a,la⟩ ⟨b,lb⟩ h

theorem emit_sup : emit m a la ⊔ emit m b lb = emit m (fun i => a i ⊔ b i) := rfl
theorem emit_inf : emit m a la ⊓ emit m b lb = emit m (fun i => a i ⊓ b i) := rfl

theorem bot : (⊥ : QF) = emit m (fun _ => ⊥) := rfl
theorem top : (⊤ : QF) = emit m (fun _ => ⊤) := rfl


instance : IsModularLattice (QF × OrderDual QF) :=
  ⟨fun y _ h => ⟨IsModularLattice.sup_inf_le_assoc_of_le y.1 h.1,
    IsModularLattice.sup_inf_le_assoc_of_le y.2 h.2⟩⟩
