module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ULog

/-!
# Bloch–Kato exponential and dual exponential

Sign convention: `bkExp` is the **negative** of the boundary for
`0 → ℚp → B_cris^{φ=1} → B_dR / B_dR^+ → 0`
with the canonical (positive) surjection and coboundaries `g x − x`.
This matches our indefinite `HasLog` relation. `bkDual` reads the
coefficient of **positive** log χ in periods.

Definitions total; the intended domain of the exponential is
finite-dimensional representations (natural topology); of the
dual exponential, de Rham representations among these.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge

variable {p : Nat.Primes} (K : Base p)

@[expose] def logChi (g : GalAbs K) : ℚ_[p] := ulog p (tateChar K p ℚ_[p] 1 g)


lemma tateChar_norm (n : ℤ) (g : GalAbs K) :
    ‖tateChar K p ℚ_[p] n g‖ = 1 := by
  rw [tateChar_apply]
  exact PadicInt.isUnit_iff.mp (cyc K p g ^ n).isUnit

lemma tateChar_logUnit (n : ℤ) (g : GalAbs K) :
    IsLogUnit (tateChar K p ℚ_[p] n g) :=
  isLogUnit_of_norm_one (tateChar_norm ..)

lemma continuous_logChi : Continuous (logChi K) :=
  continuous_iff_continuousAt.mpr (fun g =>
    (tateChar_logUnit K 1 g).continuousAt_ulog p |>.comp
      (tateChar K p ℚ_[p] 1).continuous.continuousAt)

lemma logChi_mul (g h : GalAbs K) :
    logChi K (g*h) = logChi K g + logChi K h := by
  rw [logChi, map_mul, ulog_mul p (tateChar_logUnit ..) (tateChar_logUnit ..)]
  rfl

/-- `logChi` as a cocycle. -/
@[expose] def logChiZ : (tateQ K p 0).Z1 :=
  .mk (logChi K) (continuous_logChi K) fun g h => by
    rw [logChi_mul, tateQ_ρ, tateChar_zero, one_mul]

lemma logChiZ_apply (g : GalAbs K) : logChiZ K g = logChi K g := rfl


variable (V : CRep ℚ_[p] (GalAbs K))
open CRep (H1)

/-- Modulo period precision `i`, `z` times the pure lattice agrees with
`log χ` times `y`, modulo a coboundary with regular coefficients. -/
@[expose] def ReadsDual (z : GalAbs K → V) (y : DR K V) (i : ℤ) : Prop :=
  ∃ b : Periods p V, b ∈ Periods.fil p V 0 ∧
    ∀ g, Periods.pure p V (z g) - logChi K g • y.val -
      (Periods.gal K V g b - b) ∈ Periods.fil p V i

@[expose] def GoodExp (e : Tangent K V →ₗ[ℚ_[p]] V.H1) : Prop :=
  ∀ x (z : V.Z1), e x = H1.mk z ↔ HasLog K V z x

@[expose] def GoodDual (l : V.H1 →ₗ[ℚ_[p]] DR.fil K V 0) : Prop :=
  ∀ (z : V.Z1) y, l (H1.mk z) = y ↔ ∀ i, ReadsDual K V z y.1 i

open Classical in
/-- BK exponential (negative fundamental boundary). -/
def bkExp : Tangent K V →ₗ[ℚ_[p]] V.H1 :=
  if h : ∃ e, GoodExp K V e then h.choose else 0

open Classical in
/-- Dual exponential (positive log χ). -/
def bkDual : V.H1 →ₗ[ℚ_[p]] DR.fil K V 0 :=
  if h : ∃ l, GoodDual K V l then h.choose else 0


lemma goodExp_of_exists (h : ∃ e, GoodExp K V e) : GoodExp K V (bkExp K V) := by
  rw [bkExp, _root_.dite_eq_left h]
  exact h.choose_spec

lemma goodDual_of_exists (h : ∃ l, GoodDual K V l) : GoodDual K V (bkDual K V) := by
  rw [bkDual, _root_.dite_eq_left h]
  exact h.choose_spec


end BSD.Common.Hodge

namespace BSD.Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)}
open Module

/-- Mixed BK frame at the base field: exponentials on the positive
weights and lifts under the dual exponential on the rest. -/
structure IsBK {ι : Type*}
    (d : Basis ι ℚ_[p] (DR (base p) V)) (w : ι → ℤ)
    (u : Basis ι ℚ_[p] V.H1) : Prop where
  adapted : DR.Adapted (K := base p) (V := V) d w
  pos (i) : 0 < w i →
    bkExp (base p) V (Tangent.mk (base p) V (d i)) = u i
  nonpos (i) : w i ≤ 0 →
    (bkDual (base p) V (u i)).val = d i

end BSD.Common.Hodge

namespace BSD.Common.Hodge

/-- Input for the jet calculation, isolated to enable separate development. -/
@[expose] def CpLogTheorem (p : Nat.Primes) : Prop :=
  ∀ (K : Base p) (i : ℤ) (c : GalAbs K → Cp p), Continuous c →
  (∀ g h, c (g*h) = c g + tateChar K p ℚ_[p] i g • (K.iota g • c h)) →
  ∃! a : K, (i ≠ 0 → a = 0) ∧ ∃ b : Cp p, ∀ g,
    c g = logChi K g • algebraMap _ _ a +
      (tateChar K p ℚ_[p] i g • (K.iota g • b) - b)

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
