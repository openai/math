module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Pow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato

/-!
# Interfaces from the Tate systems to the Sato–Tate theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Matrix Abelian Filter

variable {K : Type} [Field K] [NumberField K]
  {n : Type} [Fintype n] [DecidableEq n]

/-- Common conditions on clusters of pure (weight w) representations.
Agreement over a cofinite set is enough here (we'll get better
compatibility at *all* good places in the final theorem). -/
structure Glows (F : Frame K) (V : Stack (Galois K) n)
    (ok : F.V → Prop) (w : ℕ) : Prop where
  cofinite : ∀ᶠ v in cofinite, ok v
  ss (c) : (Rho.ofGL (V c)).Semisimple
  weak (c : View) : Weak c.ℓ (Rho.ofGL (V c)).char
  unram (v) (hv : ok v) (c : View) (ne : c.ℓ ≠ F.p v) :
    F.inertia v ≤ (V c).ker
  pureAt (v) (hv : ok v) (c : View) (ne : c.ℓ ≠ F.p v) :
    PureAt ⊥ (F.q v) w ((Rho.ofGL (V c)).roots (F.frob v))
  agree (c c' : View) : AgreeRoots F (Rho.ofGL (V c)) (Rho.ofGL (V c'))

structure Fan (F : Frame K) (V : Stack (Galois K) n)
    (ok : F.V → Prop) (P : Matrix n n ℂ) : Prop extends Glows F V ok 1 where
  det_ne : P.det ≠ 0
  scale (c : View) (g) :
    (V c g).valᵀ * P * (V c g).val = cyclo K c.ℓ g • P

/-- Integral element of all commutants, with common traces against
powers of Frobenius. -/
structure Jewel (F : Frame K) (V : Stack (Galois K) n)
    (ok : F.V → Prop) (t : Matrix n n ℂ) : Prop where
  int : ∃ a : Matrix n n ℤ, t = a.map (Int.castRingHom ℂ)
  comm (c g) : (V c g).val * t = t * (V c g).val
  trace (v) (hv : ok v) (r : ℕ) : ∃ q : ℚ, ∀ (c : View), c.ℓ ≠ F.p v →
    (t * (V c ((F.frob v)^r)).val).trace = q

def Glass (F : Frame K) (V : Stack (Galois K) n) (ok : F.V → Prop) : Prop :=
  ∀ (c : View) (t : Matrix n n ℂ), (∀ g, (V c g).val * t = t * (V c g).val) →
    t ∈ Submodule.span ℂ {x | Jewel F V ok x}

/-- The group over the rationals and the integral spanning sets with
common rational Frobenius pairing in every tensor power. -/
structure Box (F : Frame K) (V : Stack (Galois K) n) (ok : F.V → Prop) : Prop where
  group : ∃ M : Subgroup (GL n ℂ), OverQ M ∧ ∀ c, M = zcl (V c).range
  power (d : ℕ) : Glass F (fun c => tpow d (V c)) ok

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
