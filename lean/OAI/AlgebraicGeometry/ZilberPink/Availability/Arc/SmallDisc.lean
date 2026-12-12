module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.LaurentField
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Infinitesimal
public import OAI.AlgebraicGeometry.ZilberPink.Availability.AsymptoticCost
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A small external analytic disc

Make the valuation scale p on cost bounds the only parameter.
Any element of our ring of germs has good representatives
on the entire disc of points infinitesimal compared with that scale
(and conversely).

Credits throughout as in the availability directory (including
Manuscript §G8, §L8).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open Nonstandard
variable [M : World] [Arith M]

abbrev notate (f : ★(ℂ → ℂ)) (z : ★ℂ) : ★ℂ := ☆(f z)
abbrev writeD (f : ★(ℂ → ℂ)) (z : ★ℂ) : ★ℂ := ☆(deriv f z)

abbrev InSmallDisc (p : ★ℝ → Prop) (z : ★ℂ) := Holds (Mist p) z

lemma wet_zero (p : ★ℝ → Prop) : InSmallDisc p 0 := by
  rw [InSmallDisc,Holds,map_zero]
  exact Mist.zero

structure Drop (p : ★ℝ → Prop) (f : ★(ℂ → ℂ)) : Prop where
  hol {z} : InSmallDisc p z → ☆(AnalyticAt ℂ f z)
  soft {z} : InSmallDisc p z → Holds p (notate f z)

variable {K : Type} [Field K]

structure SmallDisc (p : ★ℝ → Prop) (σ : K →+* ★ℂ) where
  R : Type
  [comm : CommRing R]
  [domain : IsDomain R]
  [alg : Algebra K R]
  d : Loop K R (★ℂ)
  eval {z} (h : InSmallDisc p z) : R →+* ★ℂ

  center : eval (wet_zero p) = d.ev
  base {z} (h : InSmallDisc p z) (x : K) : eval h (algebraMap K R x) = σ x
  coord {z} (h : InSmallDisc p z) : eval h d.s = z
  model (x : R) : ∃ f, Drop p f ∧ ∀ ⦃z⦄ (h : InSmallDisc p z), eval h x = notate f z
  germ {f} (hf : Drop p f) : ∃ x, ∀ ⦃z⦄ (h : InSmallDisc p z), eval h x = notate f z
  ext {x y} (eq : ∀ ⦃z⦄ (h : InSmallDisc p z), eval h x = eval h y) : x = y
  slope {z} (h : InSmallDisc p z) (x) :
    ∃ u, Holds p u ∧ eval h x - d.ev x = z*u
  write {x} {f} (hf : Drop p f) (eq : ∀ ⦃z⦄ (h : InSmallDisc p z), eval h x = notate f z)
    {z} (h : InSmallDisc p z) : eval h (d.D x) = writeD f z

namespace SmallDisc

attribute [instance] comm domain alg

variable {p : ★ℝ → Prop} {σ : K →+* ★ℂ} (l : SmallDisc p σ)

lemma sigma : l.d.σ = σ := by ext x; rw [← Loop.ev_base, ← l.center]; exact l.base _ _

lemma soft {z} (h : InSmallDisc p z) (x) : Holds p (l.eval h x) := by
  obtain ⟨_,hf,e⟩ := l.model x
  rw [e]
  exact hf.soft h

def probe {z} (h : InSmallDisc p z) (hn : z ≠ 0) : l.d.Probe where
  atPoint := l.eval h
  fixed x := by rw [l.base,l.sigma]
  regular := by rwa [l.coord]

end SmallDisc
end OAI.AlgebraicGeometry.ZilberPink.Availability
