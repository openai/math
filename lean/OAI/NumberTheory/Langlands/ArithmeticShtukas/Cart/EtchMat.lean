module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Uniform expression of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT Supply
open scoped Ac

namespace Diagram

abbrev mul (d e : Diagram) : Diagram where
  idx := .prod d.idx e.idx
  g ij := d.g ij.1 + e.g ij.2
  a ij := .mul (d.a ij.1) (e.a ij.2)

abbrev unit : Diagram := ⟨.one, fun _ => 0, fun _ => .unit⟩

end Diagram

namespace Etch

abbrev PktFam := ∀ w : World, Pkt w.B.N Grade

abbrev MatFam (p q : PktFam) :=
  ∀ w : World, Mat w.R w.B.A (p w) (q w)

abbrev pkt (d : Diagram) : PktFam := fun w => d.obj w.x

abbrev Wrap (d : Diagram) (p : PktFam) := p = pkt d

def Cars (P : Set Tokens) (d e : Diagram)
    (f : MatFam (pkt d) (pkt e)) : Prop :=
  ∀ i j, Built P (d.a i) (e.a j) (g := e.g j - d.g i)
    (X := obj (d.a i)) (Y := obj (e.a j)) (fun w => (f w).at i j)

inductive Made (P : Set Tokens) (d e : Diagram) :
    {p q : PktFam} → MatFam p q → Prop
  | mk {f} : Cars P d e f → Made P d e f

variable {d e c : Diagram} {p q r : PktFam} {P : Set Tokens}

lemma Wrap.mul (x : Wrap d p) (y : Wrap e q) :
    Wrap (d.mul e) (fun w => (p w).mul (q w)) := by
  subst p q; rfl

namespace Made

variable {f f' : MatFam p q}

lemma paint (hf : Made P d e f) :
    ∃ t : Sketch P d e, ∀ w : World, w.x.Paints t (f w) := by
  obtain @⟨f, hf⟩ := hf
  choose t ht using (fun i j => (hf i j).term)
  refine ⟨t, fun w => ?_⟩
  have : f w = w.x.paint t := by
    funext i j
    exact congrFun (ht i j) w
  rw [this]; exact .mk

lemma id (x : Wrap d p) :
    Made P d d (fun w => Mat.id _ _ (p w)) := by
  subst p
  constructor
  intro i j
  by_cases h : i = j
  · subst j; simp only [Mat.id_same]
    exact (Built.id rfl).regrade (sub_self (d.g i)).symm
  · simp (disch := exact h) only [Mat.id_ne]
    exact .zero rfl rfl

lemma zero (x : Wrap d p) (y : Wrap e q) :
    Made (p := p) (q := q) P d e (fun _ => 0) := by
  subst p q; exact .mk (fun _ _ => .zero rfl rfl)

lemma add (hf : Made P d e f) (hf' : Made P d e f') :
    Made P d e (fun w => f w + f' w) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hf'⟩ := hf'
  exact .mk fun i j => (hf i j).add (hf' i j)

lemma smul (hf : Made P d e f) (t : ℚ) :
    Made P d e (fun w => t • f w) := by
  obtain ⟨hf⟩ := hf; exact .mk fun i j => (hf i j).smul _

lemma seq {m : MatFam q r} (hf : Made P d e f) (hm : Made P e c m) :
    Made P d c (fun w => (f w).seq (m w)) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hm⟩ := hm
  constructor
  intro i j
  simp only [Mat.seq_at]
  exact Built.sum Finset.univ rfl rfl fun t =>
    (hf i t).seq (hm t j)
      (show e.g t - d.g i + (c.g j - e.g t) = c.g j - d.g i from by abel)

lemma wl (hf : Made P d e f) (z : Wrap c r) :
    Made P (c.mul d) (c.mul e) (fun w => (f w).wl (r w)) := by
  subst r
  obtain ⟨hf⟩ := hf
  constructor
  rintro ⟨t,i⟩ ⟨u,j⟩
  by_cases h : t = u
  · subst u
    have h : e.g j - d.g i = (c.g t + e.g j) - (c.g t + d.g i) := by abel
    exact (((hf i j).wl (c := c.a t) rfl).regrade h).cong fun _ => Mat.wl_same ..
  · exact (Built.zero rfl rfl).cong fun w => Mat.wl_ne _ (pkt c w) _ _ h

lemma wr (hf : Made P d e f) (z : Wrap c r) :
    Made P (d.mul c) (e.mul c) (fun w => (f w).wr (r w)) := by
  subst r
  obtain ⟨hf⟩ := hf
  constructor
  rintro ⟨i,t⟩ ⟨j,u⟩
  by_cases h : t = u
  · subst u
    have h : e.g j - d.g i = (e.g j + c.g t) - (d.g i + c.g t) := by abel
    exact (((hf i j).wr (c := c.a t) rfl).regrade h).cong fun _ => Mat.wr_same ..
  · exact (Built.zero rfl rfl).cong fun w => Mat.wr_ne _ (pkt c w) _ _ h

end Made

end Etch

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
