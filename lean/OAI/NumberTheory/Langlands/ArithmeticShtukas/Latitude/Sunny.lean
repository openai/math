module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Climate

public import OAI.NumberTheory.Langlands.LatticeModifications.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Ordered.Order

/-!
# Sunny actual sites

Blue activation uses Site.Blue. Full activation including gate needs
sunny sites: Red layouts with identical pigment and strict domain.
Sunny is entirely a palette condition; given `Ordered`, it pays for
all actual clearance at that palette.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Mandate Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock} {t : TariffCard} {P : Site l y} {L : Layout P}

structure Sunny (D : Domain S.clock) (L : Layout P) : Prop where
  red : L.Red D
  pigment : P.t.sched.paint P.X L.wx = P.t.sched.paint P.Y L.wy
  strict : D.Strict p (P.s.q.shape.order false)

lemma Ordered.clear (o : Ordered D t) (g : P.Good) (b : P.Blue D) : P.Clear t.g := by
  obtain ⟨_, hp, ht⟩ := o.cert
  exact ht.clear hp g b

namespace Sunny

variable (s : Sunny D L)
include s

lemma blue : P.Blue D := s.red.blue

lemma resize (C) : Sunny D ({L with C} : Layout P) := ⟨s.red.resize C, s.pigment, s.strict⟩

lemma polar : P.polar P.X L.wx = P.polar P.Y L.wy := by
  have := congrArg S.clock.bleed s.pigment
  simp only [Schedule.paint, ClockData.bleed_tint] at this
  exact this

lemma aligned : P.span P.X L.wx = P.span P.Y L.wy :=
  congrArg S.clock.span s.polar

lemma full (h : D.Good) : L.Full D.μ := s.red.full h s.aligned

lemma good (o : Ordered D t) (g : P.Good) (c : L.C = t.C) : L.Good := by
  obtain ⟨_, hp, ht⟩ := o.cert
  exact ht.good hp g s.red c.symm

lemma wide_left (o : Ordered D t) (i) : 2 * (t.g : ℝ) < t.C * L.wx i :=
  o.wide (s.red.left.base i)
lemma wide_right (o : Ordered D t) (i) : 2 * (t.g : ℝ) < t.C * L.wy i :=
  o.wide (s.red.right.base i)

omit s in
lemma twins (r : L.Red D) (k : D.Strict p (P.s.q.shape.order false))
    (e : P.X ≃ P.Y)
    (color : ∀ i : P.X, P.t.colors i.val = P.t.colors (e i))
    (side : ∀ i : P.X, P.t.side i.val = P.t.side (e i))
    (ray : ∀ i, L.hx i = L.hy (e i)) : Sunny D L := by
  refine ⟨r, ?_, k⟩
  let ink (c) := S.clock.ink (P.t.side c) (P.t.colors c)
  change (∑ i, (L.hx i : ℝ) • ink i.val) = ∑ j, (L.hy j : ℝ) • ink j.val
  exact Fintype.sum_equiv e _ _ (fun i => by dsimp [ink]; rw [ray i, side i, color i])

end Sunny

lemma Mild.blue (m : Mild D P.F P.t.colors) (le : ∀ i, D.σ ≤ P.s.w i) : P.Blue D :=
  ⟨m.mem _ (P.left P.i.property), le⟩

lemma Mild.red (m : Mild D P.F P.t.colors) (le : ∀ i, D.σ ≤ P.s.w i)
    (x : Lush D P.X P.t.colors L.hx)
    (y : Lush D P.Y P.t.colors L.hy) : L.Red D :=
  ⟨le, m.mem, x.now, y.now⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
