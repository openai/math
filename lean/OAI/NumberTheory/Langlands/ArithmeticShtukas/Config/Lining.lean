module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spokes
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ermine
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Spec

/-!
# Ermine coincidence

Against common directions and mosaic, the characteristic symbol of
a marker-free center is independent of scope/donor. In particular
the correction functional is the same.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications Wall Supply

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p)

variable {p' : Nat.Primes} (l' : g.setup.Scope p')

private lemma slot_constant : g.slot l = g.slot l' := by
  apply FieldSetup.QuakeShape.ext
  · funext s; rw [slot_order, slot_order]
  · funext i; rw [slot_step, slot_step]

section
variable {A : Type*} [CommRing A]

private def nPoly (s : g.setup.QuakeShape) (a : Mosaic (s.profile false).word)
    (x : g.clock.Panel → A) (d : A) : A :=
  let xt := x ∘ (s.arr false).panelEquiv ∘ Sum.inl
  a.normal (fun i => if ((s.profile false).word.get i).down then - xt i else xt i) d

private lemma nPoly_eq {s t : g.setup.QuakeShape}
    {a : Mosaic (s.profile false).word} {b : Mosaic (t.profile false).word}
    (h : s = t) (e : HEq a b) (x : g.clock.Panel → A) (d : A) :
    g.nPoly s a x d = g.nPoly t b x d := by
  subst t
  rw [eq_of_heq e]

theorem lining [Algebra ℚ A] (c : (g.arcForm l).Center) (c' : (g.arcForm l').Center)
    (e : HEq c.a c'.a) (x : g.clock.Panel → A) (d : A) :
    c.ermine.normal (x ∘ g.hour l) d =
      c'.ermine.normal (x ∘ g.hour l') d := by
  rw [c.ermine_normal, c'.ermine_normal]
  exact g.nPoly_eq (a := c.a) (b := c'.a) (g.slot_constant l l') e x d

end

theorem lining_correction {σ : Type} [Finite σ]
    (c : (g.arcForm l).Center) (c' : (g.arcForm l').Center)
    (e : HEq c.a c'.a) (v : g.clock.Panel → σ → ℝ) (d : σ → ℝ) :
    c.ermine.correction (v ∘ g.hour l) d =
      c'.ermine.correction (v ∘ g.hour l') d := by
  exact congrArg Regalia.writer (congrArg₂ (· - ·)
    (g.lining l l' c c' e (Regalia.op ∘ v) 0)
    (g.lining l l' c c' e (Regalia.op ∘ v) (Regalia.op d)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
