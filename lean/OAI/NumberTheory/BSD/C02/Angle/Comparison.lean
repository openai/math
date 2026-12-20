module
public import OAI.NumberTheory.BSD.C02.Angle.Stamp
public import OAI.NumberTheory.BSD.C02.Chime.Outcome
public import OAI.NumberTheory.BSD.C02.Charge.Run

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Angle

open Mill Filter
open RankCircuits (Cp)
open scoped NumberField

/-- Context in which stamps are compared. Configuration (without the
box holds or marks); validity including records of box values. -/
structure Context {K : NF} {s : Scale} {ι : Type} [Fintype ι]
    (P : ι → Stamp K s) (g : Grid) (n : ℕ+) (α : Type) where
  x (i : ι) (j : (P i).Occ g n) : α → 𝓞 (P i).t.F
  fits (i j) : BoxFits (P i).basis.basis ((P i).N.val n) (x i j)
  cfg : Config (.cash K) scene K α
  final : cfg.Final
  valid : (cfg + ∑ i, ∑ j, Config.record 0 (x i j)).Valid

namespace Context

variable {K : NF} {s : Scale} {ι : Type} [Fintype ι] {P : ι → Stamp K s}
variable {g : Grid} {n : ℕ+} {α : Type} (A : Context P g n α)

/-- Matrix charge (normalized by field degree). -/
def charge : ℝ := (∑ σ, Config.charge σ A.cfg) / K.deg

variable [Timbre]

/-- Price bell for the endpoint at scale `lam`, box fraction `k`, dilating
the context configuration by `ρ`. -/
def bell (R : Turn) (J L lam k ρ : ℝ) (v : K.Pl) : Bell v.1 (α → Cp v.1) :=
  enc v.2 (Config.scale ρ A.cfg) *
  ∏ i, ∏ j, (((P i).mark j R J L lam k).cart ((P i).color v) (A.x i j) ((P i).order n)).run

def price (PF : Rot.PF K) (R : Turn) (J L lam k ρ : ℝ) (v : K.Pl) (m : PF.Stake v) : ℝ :=
  (PF.market v m).cost (A.bell R J L lam k ρ v) -
    ∑ i, ∑ j : (P i).Occ g n, (P i).baseline j R J L lam k v.1

end Context

/-- Aggregate box comparison. -/
def Compares [Timbre] (C : ℝ) (g : Grid) : Prop :=
  ∀ {K : NF} (PF : Rot.PF K) (S : Finset K.Pl), S.Nonempty →
  ∀ {s : Scale} {ι : Type} [Fintype ι] (P : ι → Stamp K s), (∀ i, (P i).Good S) →
  ∀ J, 2 ≤ J → ∀ L, 0 < L → ∀ lam₂, 0 < lam₂ → ∀ δ, 0 < δ →
  ∀ᶠ n in divF, ∃ R : Turn,
    ∀ {α : Type} [Finite α] [Nonempty α] (A : Context P g n α),
    ∀ lam₁, 0 < lam₁ → ∀ v ∈ S, ∀ m, PF.Part v m →
      let ρ := lam₂ / lam₁
      ∑ v' ∈ S, K.wt v' *
        (A.price PF R J L lam₁ 1 ρ v m / ρ -
          A.price PF R J L lam₂ (kappa J) 1 v' (PF.whole v'))
      ≤ A.charge + feed g s n / J * ((1 + 1/J) * (∑ i, (P i).fee C) + δ)

class Comparison [Timbre] : Prop where
  safe {K : NF} {s : Scale} {ι : Type} [Fintype ι] {P : ι → Stamp K s}
      {g : Grid} {n : ℕ+} {α : Type} [Finite α] [Nonempty α] (A : Context P g n α)
      (R : Turn) (J L lam k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (v : K.Pl) :
      (A.bell R J L lam k ρ v).Safe
  comparison : ∃ C : ℝ, 1 ≤ C ∧ ∃ g : Grid, Compares C g

end OAI.NumberTheory.BSD.C02.Angle
