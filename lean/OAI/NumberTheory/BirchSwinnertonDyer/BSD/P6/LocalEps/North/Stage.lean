module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings

/-!
# A screen to near the cyclotomic boundary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open Brand

variable {p : Nat.Primes}

/-- Vertical disk at an irrational radius and top-edge field.
Also packages a dummy endpoint substituting X=p, to bring it into
the form expected by the Glow ColumnDisc. -/
structure Lens (p : Nat.Primes) where
  R : Keg p
  [dom : IsDomain R]
  [pid : IsPrincipalIdealRing R]
  X : R
  Xsmall : ‖X‖ < 1
  bot : R →A[ℚ_[p]] ℚ_[p]
  bot_X : bot X = 0
  aux : R →A[ℚ_[p]] ℚ_[p]
  aux_X : aux X = p
  ker (y) : bot y = 0 ↔ X ∣ y
  balance (f) : IsUnit f → pitch p (bot f) = pitch p (aux f)
  F : Type
  [field : NormedField F]
  [alg : NormedAlgebra ℚ_[p] F]
  [ultra : IsUltrametricDist F]
  [complete : CompleteSpace F]
  w : F
  small : ‖w‖ < 1
  top : R →A[ℚ_[p]] F
  top_X : top X = w
  inj : Function.Injective top
  move (n : ℤ) : F →A[ℚ_[p]] F
  move_w (n) : move n w = shift p n w
  ct : F →*₀ ℚ_[p]
  ct_near {ε x y} : ε < 1 → Near ε x y → Near ε (ct x) (ct y)
  ct_top (u : R) : IsUnit u → ct (top u) = bot u

attribute [instance] Lens.dom Lens.pid Lens.field Lens.alg Lens.ultra Lens.complete

abbrev Lens.disc (D : Lens p) : ColumnDisc (base p) (p : ℚ_[p]) where
  R := D.R
  b_ne := Nat.cast_ne_zero.mpr p.2.ne_zero
  b_small := tiny_lt _
  w := D.X
  small := D.Xsmall
  bot := D.bot
  top := D.aux
  bot_w := D.bot_X
  top_w := D.aux_X
  bot_const u := D.bot.commutes u
  top_const u := D.aux.commutes u
  ker_bot := D.ker
  balance := D.balance

/-- Bottom row over ℚp, with points corresponding to the shifts to be used. -/
structure Reel (p : Nat.Primes) (T : Finset ℕ) where
  R : Keg p
  [dom : IsDomain R]
  [pid : IsPrincipalIdealRing R]
  punch (x : R) (hx : Prime x) (n : ℕ) (hn : n ≠ 0) : Nonempty (Punch R (x^n))
  a : Rˣ
  spec (t : ℕ) (ht : t ∈ T) : R →A[ℚ_[p]] ℚ_[p]
  spec_a (t ht) : spec t ht a = (p : ℚ_[p])^t

attribute [instance] Reel.dom Reel.pid

structure SkyRow (D : Lens p) (T : Finset ℕ) where
  R : Keg p
  const : D.F →A[ℚ_[p]] R
  a : Rˣ
  spec (t : ℕ) (ht : t ∈ T) : R →A[ℚ_[p]] D.F
  spec_a (t ht) : spec t ht a = (p : D.F)^t
  spec_const (t ht x) : spec t ht (const x) = x

structure Stage (p : Nat.Primes) (T : Finset ℕ) where
  D : Lens p
  L : Reel p T
  H : SkyRow D T
  R : Keg p
  a : Rˣ
  x : R
  small : ‖x‖ < 1
  low : R →A[ℚ_[p]] L.R
  high : R →A[ℚ_[p]] H.R
  low_a : low a = L.a
  high_a : high a = H.a
  low_x : low x = 0
  high_x : high x = H.const D.w
  col (t : ℕ) (ht : t ∈ T) : R →A[ℚ_[p]] D.R
  col_a (t ht) : col t ht a = (p : D.R)^t
  col_x (t ht) : col t ht x = D.X
  low_eq (t ht y) : L.spec t ht (low y) = D.bot (col t ht y)
  high_eq (t ht y) : H.spec t ht (high y) = D.top (col t ht y)

structure Stage.Deep {T : Finset ℕ} (S : Stage p T) (ε : ℝ) : Prop where
  /-- Factorization and integrality, through accuracy ε. -/
  translate (m : ℤ) (g : S.D.F) (hg : g ≠ 0) :
    ∃ (c : ℚ_[p]) (_ : c ≠ 0) (u : (Λ p)ˣ), ∀ n : ℤ,
      Near ε (S.D.ct (S.D.move (n-m) g)) (c * ev p n u)
  bottom (u : S.L.Rˣ) :
    ∃ (c : ℚ_[p]) (_ : c ≠ 0) (j : ℤ), ∀ t ht,
      Near ε (S.L.spec t ht u) (c * (p : ℚ_[p]) ^ ((t : ℕ) * j : ℤ))
  top (u : S.H.Rˣ) :
    ∃ (c : S.D.F) (_ : c ≠ 0) (j : ℤ), ∀ t ht,
      Near ε (S.H.spec t ht u) (c * (p : S.D.F) ^ ((t : ℕ) * j : ℤ))

def Reach (p : Nat.Primes) : Prop :=
  ∀ (T : Finset ℕ) (ε : ℝ), 0 < ε → ε < 1 →
    ∃ s : ℝ, s < 1 ∧ ∀ r : ℝ, s < r → r < 1 → Solo p r →
      ∃ S : Stage p T, ‖S.D.w‖ = r ∧ S.Deep ε

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
