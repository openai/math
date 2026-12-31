module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test

/-!
## BKF kit

Data for the local p-adic lattice steps and aligned transport. This API has no
parameters for periods; (`Wing` adds crystal columns), the existence theorem
in `KitSource` uses actual periods.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u

open TopologicalSpace Matrix

variable (p : ℕ) [Fact p.Prime]

abbrev AQ := AinfQ p (Cp p)
abbrev incQ := algebraMap (AinfC p) (AQ p)
abbrev phiQ (i : ℤ) : AQ p ≃+* AQ p := Witt.Laurent.frob ^ i

structure Kit (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Étale coordinates are columns in this representation. -/
  ρ : Gp p →* Matrix ι ι ℤ_[p]
  wt : ι → ℤ
  /-- Twist exponent (Tate power tensor factor to be *subtracted* from the effective
  representation to get `ρ`). -/
  n : ℕ
  /-- Bound on all effective weights. -/
  w : ℕ
  /-- Change effective cutoff from `i` to `j`. -/
  up : Cut → Cut → Matrix ι ι (AinfC p)
  dn : Cut → Cut → Matrix ι ι (AinfC p)
  /-- De Rham coordinates, only meaningful modulo `ξ ^ w`. Arguments:
  frequency index `f` and common (effective and inverse Tate factor) cutoff `j`. -/
  decode : ℤ → Cut → Matrix ι ι (AQ p)
  /-- Specifies cost for movements. -/
  colors : Finset (Clopens (Gp p))
  /-- If true, no cost for movement (used for Tate). -/
  spotless : Prop

variable {p}

/-- Matrix congruence modulo a scalar. -/
def CongMat {R : Type*} [CommRing R] {ι κ : Type*} (d : R) (a b : Matrix ι κ R) :=
  ∃ c, a - b = d • c

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Kit

open ArithmeticGeometry.Langlands

variable (K : Kit p ι)

/-- Explicit data for the Tate case, in addition to kit laws. -/
structure Tate : Prop where
  ρ (g) : K.ρ g = (cyclo ℚ_[p] p g).val • 1
  wt (k) : K.wt k = 1
  w : K.w = 1
  n : K.n = 0
  up {i j} : i ≤ j → K.up i j = jump p i j • 1
  spotless : K.spotless

abbrev wtNat (k : ι) := (K.wt k + (K.n : ℤ)).toNat

/-- Ingredients for local modifications. **Mixed frame** at cutoffs i, j has
basis vectors in étale coordinates given by columns of
`B(i,j) := (up ⊥ i)⁻¹ * δ_j^n = (dn ⊥ i) * δ_j^n / δ_i^w`.
Effective part upward cutoff map i→i' is thus `up i i'`.
Tate-inverse part downward cutoff map j'→j is `jump j j' ^ n`. -/
structure Basic : Prop where
  continuous : Continuous K.ρ
  n_le : K.n ≤ K.w
  lower (k : ι) : 0 ≤ K.wt k + K.n
  upper (k : ι) : K.wt k + K.n ≤ K.w
  up_self (i) : K.up i i = 1
  up_comp {i j k} : i ≤ j → j ≤ k → K.up j k * K.up i j = K.up i k
  dn_self (i) : K.dn i i = 1
  dn_comp {i j k} : i ≤ j → j ≤ k → K.dn i j * K.dn j k = K.dn i k
  up_dn {i j} : i ≤ j → K.up i j * K.dn i j = (jump p i j) ^ K.w • 1
  dn_up {i j} : i ≤ j → K.dn i j * K.up i j = (jump p i j) ^ K.w • 1
  phi_up {i j} (k : ℤ) : i ≤ j →
    (K.up i j).map (phi p k) = K.up (i + ↑k) (j + ↑k)
  phi_dn {i j} (k : ℤ) : i ≤ j →
    (K.dn i j).map (phi p k) = K.dn (i + ↑k) (j + ↑k)

abbrev leg (f : ℤ) : AQ p := (incQ p (ξ p f)) ^ K.w

def diag (f : ℤ) : Matrix ι ι (AQ p) :=
  diagonal fun k => (incQ p (ξ p f)) ^ (K.wtNat k)

structure Decodes : Prop where
  invertible {f : ℤ} {j : Cut} : ↑f < j →
    ∃ D, CongMat (K.leg f) (K.decode f j * D) 1 ∧ CongMat (K.leg f) (D * K.decode f j) 1
  compat {f : ℤ} {i j : Cut} : ↑f < i → i ≤ j →
    CongMat (K.leg f) (K.decode f j * (K.up i j).map (incQ p))
      ((incQ p (jump p i j)) ^ K.n • K.decode f i)
  step {f : ℤ} {i j : Cut} : i ≤ ↑f → ↑f < j →
    (∃ D, CongMat (K.leg f)
      (K.decode f j * (K.up i j).map (incQ p)) (K.diag f * D)) ∧
    (∃ D, CongMat (K.leg f)
      (K.decode f j * (K.up i j).map (incQ p) * D) (K.diag f))
  covariant {f : ℤ} {i : Cut} (k : ℤ) : ↑f < i →
    CongMat (K.leg (f + k)) ((K.decode f i).map (phiQ p k)) (K.decode (f + k) (i + ↑k))

end Kit

variable {R : Type u} [CommRing R]

abbrev RatR (p : ℕ) (R : Type*) [CommRing R] := Localization.Away (p : R)
abbrev valR (p : ℕ) (R : Type*) [CommRing R] := algebraMap R (RatR p R)

def extendQ (f : AinfC p →+* R) : AQ p →+* RatR p R :=
  IsLocalization.Away.lift (↑p : AinfC p) (g := (valR p R).comp f) (by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit _)

namespace Test

variable (T : Test p R)

abbrev xl := T.loc.comp T.x
abbrev yl := T.loc.comp T.y
abbrev coeff := T.xl.comp (algebraMap ℤ_[p] (AinfC p))

abbrev xQ := extendQ T.x
abbrev yQ := extendQ T.y

end Test

namespace Kit

variable (K : Kit p ι) (T : Test p R)

/-- `Mv` is the comparison on the two aligned mixed frames at a common cutoff
`i`. Its boundary value after mapping to `T.S = R[1/Z]` mod `pⁿ` is
`x(B(i,i))⁻¹ * ρ * y(B(i,i))`. -/
def Moves (i : ℤ) (Mv : Matrix ι ι T.S) : Prop :=
  ∀ (n : ℕ) (U : Clopens (Gp p)) (L : Matrix ι ι ℤ_[p]),
    (∀ g ∈ U, CongMat ((p : ℤ_[p]) ^ n) (K.ρ g) L) →
    CongMat ((p : T.S) ^ n)
      (T.mask U • T.xl (δ p i) ^ K.n • (Mv * (K.up ⊥ i).map T.yl))
      (T.mask U • T.yl (δ p i) ^ K.n • ((K.up ⊥ i).map T.xl * L.map T.coeff))

def Fee (c : R) : Prop :=
  K.spotless ∨ ∃ h g : R, T.RatioBound h ∧ T.MaskBound K.colors g ∧ h * g ∣ c

/-- Aligned comparison. The matrix `Mv` is chosen on `R[1/Z]` itself.
After any pole clearing into `R` it matches rational jets. -/
structure Transports (i : ℤ) (Mv : Matrix ι ι T.S) : Prop where
  moves : K.Moves T i Mv
  clear {c} : K.Fee T c → ∃ F : Matrix ι ι R, F.map T.loc = T.loc c • Mv
  inverse : ∃ M', M' * Mv = 1 ∧ Mv * M' = 1 ∧
    ∀ ⦃c⦄, K.Fee T c → ∃ F : Matrix ι ι R, F.map T.loc = T.loc c • M'
  compare {f : ℤ} {c : R} {F : Matrix ι ι R} :
    f < i → F.map T.loc = T.loc c • Mv →
    ∃ H G, (K.decode f i).map T.xQ * F.map (valR p R)
        - valR p R c • (K.decode f i).map T.yQ
      = T.xQ (K.leg f) • H + T.yQ (K.leg f) • G

structure Sound : Prop extends K.Basic, K.Decodes where
  transport : ∀ {R : Type u} [CommRing R] (T : Test p R), T.Sound →
    ∀ ⦃i⦄, T.Clean i → ∃ Mv, K.Transports T i Mv

end Kit

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

