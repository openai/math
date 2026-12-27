module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Matches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage

/-!
# Dictionary assertions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E GF
open scoped LaurentSeries Topology

variable {p : Nat.Primes} {U : Level} {m : ℕ}

/-- Properties at all tags: holomorphic on the upper half plane,
poles at cusps bounded by `m` in units of the standard q-parameter. -/
structure Small (m : ℕ) (f : E U) : Prop where
  hol (k : Khat) : (eval (includeG k) f).Hol
  pole (k : Khat) {d : ℕ} (w : Width U (includeG k) d) :
    -(m * d : ℤ) ≤ (w.series f).order

/-- Properties of a canonical representative at a chosen tag. -/
structure Ticket (y : Kummer m U) (k : Khat) (f : E U) : Prop extends Small m f where
  rep : y.Rep f
  lead {d : ℕ} (w : Width U (includeG k) d) : (w.series f).leadingCoeff = 1
  fixed (σ : ℂ ≃+* ℂ) (hy : σ • y = y) (hk : k⁻¹ * (D σ * k) ∈ U.compact) :
    F.gal σ (eval (includeG k) f) = eval (includeG k) f
  algebraic {d : ℕ} (w : Width U (includeG k) d) (i : ℤ) :
    IsAlgebraic ℚ ((w.series f).coeff i)

/-- The Kummer dictionary at one level, one exponent. -/
structure Entry (p : Nat.Primes) (m : ℕ) (U : Level) : Prop where
  right {x : Raw (PMod p)} (fix : Fixed U x) (kill : m • x = 0) : ∃ y : Kummer m U, Links x y
  left {y : Kummer m U} (hy : y.Clean ℂ) : ∃ x : Raw (PMod p), Links x y
  clean {x : Raw (PMod p)} {y : Kummer m U} (h : Links x y) : y.Clean ℂ
  ticket {y : Kummer m U} (hy : y.Clean ℂ) (k : Khat) : ∃ f, Ticket y k f
  continuous {y : Kummer m U} (hy : y.Clean ℂ) :
    ∀ᶠ g : Gℚ in 𝓝 1, ∀ σ, autRat σ = g → σ • y = y

lemma Kum.Clean.root {y : Kummer m U} (hy : y.Clean ℂ)
    (hm : 0 < m) {f : E U} (r : y.Rep f)
    {t : G} {g : Mer} (he : g ^ m = readAt t f) {d : ℕ} (w : Width U t d) :
    ∃ s, g.HasQ d s := by
  apply root_hasQ hm (s := w.series f)
  · rw [he]; exact w.hasQ f
  · exact hy.order r _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
