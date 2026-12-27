module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MeromorphicBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob

/-!
# Orders of Artin L-functions for finite-level irreducible characters

This definitions file fixes what `signedOrder` and `mult` mean, independently of
any functional equation. We use the meromorphic continuation of the finite-prime
Euler product (in particular including ramified primes, with inertia invariants),
if it exists, and use arithmetic Frobenius.

In fact we will show that the continuation exists, and that `signedOrder` equals
the divisor of the *cleared completed* function on all of ℂ, not just in the strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common

namespace MFunc

/-- Match `F` on the right (`re > 1`). -/
def Matches (F : ℂ → ℂ) (f : MFunc) : Prop :=
  ∀ z, 1 < z.re → f z = F z

open scoped Classical in
/-- Continue from the right, with fallback 1. -/
def continuation (F : ℂ → ℂ) : MFunc :=
  if h : ∃ f, Matches F f then h.choose else 1

open Filter Topology

theorem ext_right {f g : MFunc} (h : ∀ z, 1 < z.re → f z = g z) : f = g := by
  apply ext_germ 2
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have he : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (Complex.continuous_re.tendsto _).eventually (lt_mem_nhds h2)
  exact (he.filter_mono nhdsWithin_le_nhds).mono h

theorem continuation_eq {F} {f} (h : Matches F f) : continuation F = f := by
  have ex := Exists.intro f h
  rw [continuation, _root_.dite_eq_left ex]
  exact ext_right fun z hz => (ex.choose_spec z hz).trans (h z hz).symm

end MFunc

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Euler data via the absolute Galois quotient (using an embedding into ℚ-bar). -/
def irrEuler (r : Irr Gal(K/ℚ)) : Euler (FPlace ℚ) :=
  frobPoly false (r.rep.comp (GalAbs.quotient IsAlgClosed.lift).toMonoidHom)

open scoped Classical in
/-- Signed order in the open strip, zero outside. -/
def signedOrder (r : Irr Gal(K/ℚ)) (s : ℂ) : ℤ :=
  if InStrip s then (MFunc.continuation (irrEuler r).L).ord s else 0

/-- Nonnegative part of the order on the critical line. -/
def mult (r : Irr Gal(K/ℚ)) (y : ℝ) : ℕ :=
  (signedOrder r (center y)).toNat

theorem inStrip_of_signedOrder_ne_zero {r : Irr Gal(K/ℚ)} {s : ℂ}
    (h : signedOrder r s ≠ 0) : InStrip s := by
  by_contra hs; simp [signedOrder, hs] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
