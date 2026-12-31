module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch.EtchGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Traffic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Uniform panel expressions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
open LatticeModifications PIT Supply Panel Stamping
open scoped Ac

abbrev Act (X : Obj) (A : Tokens) :=
  ∀ w : World, Mor (X w) (w.R.v (deg A) ⊗ₒ X w)

def Spins (P : Set Tokens) (a : Asset) {X : Obj} {A : Tokens} (f : Act X A) :=
  Built P a a (fun w => auto (f w))

variable {P : Set Tokens}

namespace Spins

variable {a b : Asset} {X Y : Obj} {A D W : Tokens}

lemma zero (x : Fits a X) : Spins (X := X) (A := A) P a (fun _ => 0) := by
  simp only [Spins, auto, Mor.zero_seq, AF.map_zero]
  exact .zero x x

lemma still (x : Fits a X) : Spins P a (fun w => still _ (X w)) := by
  simp only [Spins, auto_still]; exact (Built.id x).regrade _

lemma arrow (h : A ∈ P) (m : Bool) :
    Spins P (.coin A) (fun w => arrow (w.x.coin A) m) := by
  cases m
  · exact .still rfl
  · exact Built.mk (.coin _ h)

private lemma wrap_void (w : World) {X Y : w.B.N} (h : deg A + deg D ≠ deg W)
    (f : Mor X (w.R.v (deg A) ⊗ₒ X)) (g : Mor Y (w.R.v (deg D) ⊗ₒ Y)) :
    wrap f g W = 0 := by
  simp [wrap, Palet.swim, Palet.plug, Graded.book, h]

lemma wrap {f : Act X A} {g : Act Y D} (hf : Spins P a f) (hg : Spins P b g) (W) :
    Spins P (a.mul b) (fun w => wrap (f w) (g w) W) := by
  unfold Spins at hf hg
  by_cases h : deg A + deg D = deg W
  · simp only [Spins, auto_wrap _ _ h]
    exact (hf.wr hg.src).seq (hg.wl hf.src) h
  · simp only [wrap_void _ h]
    exact .zero (hf.src.mul hg.src)

end Spins

section

variable {J : Type} (v : J → Tokens)

abbrev panel (w : World) : Panel w.R J Unit :=
  ⟨v, fun _ _ => w.x.coin _⟩

def body : List (J × Unit) → Asset
  | [] => .unit
  | j :: l => (body l).mul (.coin (v j.1))

lemma ped (l) : Fits (body v l) (fun w => (panel v w).ped l) := by
  induction l with
  | nil => rfl
  | cons j _ ih =>
    exact ih.mul (b := .coin (v j.1)) rfl

lemma drive (h : ∀ j, v j ∈ P) (s l A) :
    Spins P (body v l) (fun w => (panel v w).drive () s l A) := by
  induction l generalizing A with
  | nil =>
    simp only [Panel.drive]
    by_cases e : A = ∅
    · subst A; simp only; exact .still rfl
    · simp only [dite_eq_right e]; exact .zero rfl
  | cons j l ih =>
    simp only [Panel.drive]
    exact (ih ((keys l () s).biUnion v)).wrap (.arrow (h j.1) (lit () s j)) _

end

variable (m : Mold) (p : Blueprint)

abbrev board : Board p.n where
  k := m.k
  word := m.word p
  anchor := p.anchor m.face m.plan.l (m.plan.j m.t) m.k
  a := body (m.word p) (all _ _)
  b := .aux (m.fund p)

abbrev run : (board m p).SetUp where
  ped w := ((m.capsule p w.x).frame ()).rack.ped
  fits := ped (m.word p) _
  grab v w := ((m.capsule p w.x).frame ()).rack.grab v

lemma paid (h : ∀ j, m.word p j ∈ P) : (run m p).Paid P :=
  fun v => drive (m.word p) h v (all _ _) (v.biUnion (m.word p))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
