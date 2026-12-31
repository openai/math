module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant

/-!
# Small descriptions of listener-indexed states

Size bounds require some uniformity across the possibly very large
families of local scenes and place facets. The principle here is that our
states in the payload are written in a fixed small vocabulary across all
listeners, on a tiny sensor alphabet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements

variable (p : ℕ) [Fact p.Prime]

/-- Listener at a fixed prime. -/
structure Ear where
  N : Type
  [nontrivial : Nontrivial N]
  r : Epoch p N
  e : ℕ → Hopper p

attribute [instance] Ear.nontrivial

abbrev Ear.listener {p} [Fact p.Prime] (a : Ear p) : Listener :=
  ⟨⟨p,Fact.out⟩, a.N, a.r, a.e⟩

abbrev Listener.ear (l : Listener) : Ear l.p :=
  ⟨l.N, l.r, l.e⟩

abbrev Station (k : ℕ) :=
  ℝ ⊕ ((Hopper p → Measurements.Reading p (Fin k)) × (Plane → ℝ))

abbrev Pen (L : Type) :=
  Σ k, (L → Fin k) × Station p k

variable {p} {L K : Type}

def Pen.pull (g : Pen p L) (f : K → L) : Pen p K :=
  ⟨g.1, g.2.1 ∘ f, g.2.2⟩

variable [Finite L] [Finite K] [VerticalSystem]

def Station.mark (s : ℕ) (a : Ear p) {k} :
    Station p k → State (a.r.c s).D.data (Fin k)
  | .inl M => putHeat (a.r.c s) a.r.ap (Fin k) 0 M
  | .inr c => (a.r.c s).test a.r.ap 0 (c.1 (a.e s)) c.2

def Pen.mark (s : ℕ) (a : Ear p) (g : Pen p L) : State (a.r.c s).D.data L :=
  (Station.mark s a g.2.2).pull g.2.1

lemma Pen.pull_mark (s : ℕ) (a : Ear p) (g : Pen p L) (f : K → L) :
    Pen.mark s a (Pen.pull g f) = (Pen.mark s a g).pull f :=
  State.pull_comp f g.2.1 (Station.mark s a g.2.2)

variable (p)

/-- State vocabulary expression. -/
abbrev Scroll (L : Type) := Set (Pen p L)

variable {p}

def draw (s : ℕ) (a : Ear p) (b : Scroll p L) : State (a.r.c s).D.data L :=
  ⨆ g ∈ b, Pen.mark s a g

def Ink (p : ℕ) [Fact p.Prime] (s : ℕ)
    (x : (a : Ear p) → State (a.r.c s).D.data L) : Prop :=
  ∃ b : Scroll p L, ∀ a, draw s a b = x a

namespace Ink

variable {s : ℕ} {x y : (a : Ear p) → State (a.r.c s).D.data L}

lemma pen (g : Pen p L) (h : ∀ a, Pen.mark s a g = x a) : Ink p s x :=
  ⟨{g}, fun a => by simp [draw,h]⟩

lemma sup (hx : Ink p s x) (hy : Ink p s y) : Ink p s (fun a => x a ⊔ y a) := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨d,hd⟩ := hy
  refine ⟨b ∪ d, fun a => ?_⟩
  dsimp only
  rw [← hb, ← hd]
  exact iSup_union ..

lemma join {I : Sort*}
    {z : I → (a : Ear p) → State (a.r.c s).D.data L}
    (h : ∀ i, Ink p s (z i)) :
    Ink p s fun a => ⨆ i, z i a := by
  choose b hb using h
  exact ⟨⋃ i, b i, fun a => by rw [draw,iSup_iUnion]; exact iSup_congr fun _ => hb ..⟩

lemma pull (hx : Ink p s x) (f : K → L) : Ink p s fun a => (x a).pull f := by
  obtain ⟨b,hb⟩ := hx
  refine ⟨(fun g => Pen.pull g f) '' b, fun a => ?_⟩
  dsimp only
  rw [← hb,draw,draw]
  simp only [iSup_image, Pen.pull_mark, State.pull_iSup]

lemma heat (M) : Ink p s fun a => putHeat (a.r.c s) a.r.ap L 0 M := by
  obtain ⟨k,⟨f⟩⟩ := Finite.exists_equiv_fin L
  exact pen ⟨k,f,.inl M⟩ fun a => putHeat_pull _ _ _ _ _ f.injective

lemma test [TestAPI] (r : Hopper p → Measurements.Reading p L)
    (hr : ∀ e, (r e).Valid) {f} (hf : IsDepth f) :
    Ink p s fun a => (a.r.c s).test a.r.ap 0 (r (a.e s)) f := by
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin L
  refine pen ⟨k,e,.inr (fun h => (r h).pull e.symm, f)⟩ fun a => ?_
  unfold Pen.mark
  simp only [Station.mark, LocalScene.test_pull _ _ _ _ (hr _) hf,
    State.pull_sup, ← State.pull_comp, Equiv.symm_comp_self, State.pull_id]
  rw [← putHeat_zero _ a.r.ap, putHeat_pull _ _ _ _ _ e.injective,
    putHeat_zero]
  exact sup_eq_right.mpr (LocalScene.record_le_test ..)

end Ink
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
