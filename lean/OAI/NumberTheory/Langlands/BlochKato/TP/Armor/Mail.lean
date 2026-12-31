module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A2Law

/-!
# Coated Gambits for solo Armor
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor


open Studio
open Scale Filter CX Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Stage K} {p : ℕ} [Fact p.Prime]
    {T : Zoom S.E} {D : Finset (Place ℚ)}


/-!
Mail: a packet roll comes equipped with *all* solo recipients at once.
For any second action, a suitable roll is available; any intertwiner
induces the corresponding intertwiner at the fleet level. We say this
in block format to support use in Solo.

Intertwiner coefficients on the fleet are read via an auxiliary
$\mathbb Z_p$-action (constant-row ink). Asking for the action only
at the point of use lets us state the API without defining it here.
-/

open Op
open scoped Kronecker

abbrev PortOp (T : Zoom S.E) (p : ℕ) [Fact p.Prime] (I : Batch) :=
  let F := T.fleet (vaults S p I)
  F.Op F ∅ 0

/-- $p$-adic action with integer ink -/
def ConstantInk (φ : ℤ_[p] →+* PortOp T p I) : Prop :=
  ∀ (x : ℤ_[p]) (z : ℕ → ℤ),
    (∀ n, (z n : digit p (height p n)) = digit.trunc p (height p n) x) →
    T.InksOp (vaults S p I) (vaults S p I) Cart.empty draw_zero
      (φ x) (fun n _ => z n)

variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

/-- Equipment for one roll of the packet game. Last clause is the braid property. -/
def Mailed (D : Finset (Place ℚ)) (ρ : AbsGal ℚ → Matrix (L×J) (L×J) ℤ_[p])
    (M : Roll (T.fleet (vaults S p I)) (L×J)) : Prop :=
  ∀ {J' : Type} [Fintype J'] [DecidableEq J']
    {ρ' : AbsGal ℚ → Matrix (L×J') (L×J') ℤ_[p]}, Sound ρ' D →
    ∃ M' : Roll (T.fleet (vaults S p I)) (L×J'),
      Archive S T D ρ' M' ∧ M'.Glides (Envoy D) ∧
      ∀ {φ : ℤ_[p] →+* PortOp T p I}, ConstantInk φ →
      ∀ π : Matrix J' J ℤ_[p], (∀ g, (1 ⊗ₖ π) * ρ g = ρ' g * (1 ⊗ₖ π)) →
      let C := ml L (π.map φ)
      ∀ x y E r, Envoy D x y E r →
        mcompPay (M'.move x y E r) (mcut C (Set.empty_subset _)) (zero_add r).le =
        mcompPay (mcut C (Set.empty_subset _)) (M.move x y E r) (add_zero r).le

def ArmoryPlus (S : Stage K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (T : Zoom S.E) (I : Batch) {D},
  Safe p D →
  ∀ {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}
    {A : Rotor K p MonoT} {W' : Wind Unit} {V : Rotor K p (L × J)},
  (∀ g j k, V.P g j k = A.P g⁻¹ ((),()) ((),()) * R.P g j k) →
  Sound R.P D → Sound A.P D → Sound V.P D → Chime R W D → Chime A W' D →
  ∃ G : Gambit (T.fleet (vaults S p I)) (L × J), A2 D R A V W W' G ∧
    Mailed D R.P G.r ∧ Mailed D V.P G.v ∧
    ∀ {φ : ℤ_[p] →+* PortOp T p I}, ConstantInk φ → ∀ x, G.Calm D (φ x)

class MailLaw : Prop where
  armoryPlus : ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K],
    Pixel.ReceiptAPI K → ∀ {S : Stage K}, S.Ready → ArmoryPlus S
