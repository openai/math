module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SeedBounds

/-!
# Subpower palette prices
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open Nonstandard

section
variable [M : World] [Arith M]

structure SubpowerBound (u : ★ℝ) (x : ★ℕ) : Prop where
  huge : Huge u
  cheap : Subpower u (x : ★ℝ)

namespace SubpowerBound

variable {u : ★ℝ} {x y : ★ℕ}

lemma lower (h : SubpowerBound u x) (l : y ≤ x) : SubpowerBound u y :=
  ⟨h.huge, h.cheap.of_le (NumFacts.monoNR.monotone l)⟩

lemma ofStd (hu : Huge u) (hx : Standard x) : SubpowerBound u x := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨hu, by rw [coeNR,map_natCast]; exact .natCast hu x⟩

lemma add (h : SubpowerBound u x) (g : SubpowerBound u y) : SubpowerBound u (x+y) := by
  refine ⟨h.huge,?_⟩
  rw [coeNR, _root_.map_add]
  exact h.cheap.add g.cheap h.huge

lemma mul (h : SubpowerBound u x) (g : SubpowerBound u y) : SubpowerBound u (x*y) := by
  refine ⟨h.huge,?_⟩
  rw [coeNR, _root_.map_mul]
  refine h.cheap.mul g.cheap ?_ h.huge
  simpa [coeNR] using NumFacts.monoNR.monotone (show 0 ≤ x from zero_le)

end SubpowerBound
end

namespace SubpowerBound

lemma pow : ∀ᵂ M, ∀ {u} {x n : ★ℕ}, SubpowerBound u x → Standard n → SubpowerBound u (x ^ n) := by
  eventually M =>
  rintro u x n h ⟨m,rfl⟩
  exact ⟨h.huge,(h.cheap.pow (by transfer; positivity) m h.huge).of_le (by transfer; simp)⟩

lemma cap : ∀ᵂ M, ∀ {u} {x n : ★ℕ}, SubpowerBound u x → Standard n →
    SubpowerBound u ☆(OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.spanCap n x) := by
  eventually M =>
  intro u x n h hn
  have nf : Standard ☆(n.factorial) :=
    (‡standard_pow hn hn).of_le (by transfer; exact Nat.factorial_le_pow _)
  have o := ofStd h.huge standard_one
  have N := ofStd h.huge hn
  apply (((N.mul (h.add o)).add ((ofStd h.huge nf).mul
    (‡pow ((N.add o).mul (h.add o)) hn))).add o).lower
  transfer; exact le_rfl

lemma yield : ∀ᵂ M, ∀ {u} {x n c : ★ℕ}, SubpowerBound u x → Standard n →
    Standard c → SubpowerBound u ☆(yieldBound n c x) := by
  eventually M =>
  intro u x n c h hn hc
  apply ((‡cap (‡pow h (hc.mul hn)) hn).add
    (‡pow (‡pow h ((hc.mul hn).add hc)) hn)).lower
  transfer; exact le_rfl

lemma fee : ∀ᵂ M, ∀ {u} {n c b : ★ℕ}, Standard n → SubpowerBound u c →
    SubpowerBound u b → SubpowerBound u ☆(TranslateBasis.quote n c b) := by
  eventually M =>
  intro u n c b hn hc hb
  have o := ofStd hc.huge (standard_ofNat 2)
  apply (hc.mul (‡cap ((ofStd hc.huge hn).mul ((o.mul hc).mul hb)) hn)).lower
  transfer; exact le_rfl

lemma budget : ∀ᵂ M, ∀ {u} {n c : ★ℕ}, Standard n → SubpowerBound u c →
    SubpowerBound u ☆(purse n c) := by
  eventually M =>
  intro u n c hn hc
  have o := ofStd hc.huge (standard_ofNat 2)
  have s := ofStd hc.huge standard_one
  apply (((hc.mul (‡cap (o.mul hc) hn)).add (‡fee hn hc s)).add s).lower
  transfer; exact le_rfl

end SubpowerBound

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
