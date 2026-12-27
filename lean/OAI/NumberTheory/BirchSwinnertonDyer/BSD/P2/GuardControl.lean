module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCtrlImpl.CtrlImpl

/-!
# Guards for smooth inputs; controlled families
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Rx Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {F : Level} {p q : Profile} {C L s : ℝ}

lemma Profile.Smooth.guard_lip :
    p.Smooth → ∀ g t u,
      |p ⟨t,g⟩ - p ⟨u,g⟩| ≤ 3 * p.decayNorm (1/2) 1 * |t-u| := by
  exact GuardCtrlImpl.Profile.Smooth.guard_lip

lemma Profile.Smooth.guard_sup :
    p.Smooth → ∀ x, |p x| ≤ 3 * p.decayNorm (1/2) 1 := by
  exact GuardCtrlImpl.Profile.Smooth.guard_sup

/-- Guard for a one-sided seam against a pin at one base place.
`C` bounds the raw thickness and is a Lipschitz bound for it.
`L` bounds R on the support. -/
lemma guard_pin :
    0 ≤ p → p.AtLevel F → 0 ≤ L → (∀ x, 0 < p x → x.R ≤ L) →
    0 ≤ C → (∀ x, p x ≤ C) → (∀ g t u, |p ⟨t,g⟩ - p ⟨u,g⟩| ≤ C * |t-u|) →
    0 ≤ s → ∀ v : Place ℚ,
    GuardsAt F (ofSeam p) (ofX (s • Pole.atBase v))
      ((L * (s + 2*C*(1 + log v.size))) • Pole.atBase v) := by
  exact GuardCtrlImpl.guard_pin

lemma guard_pin_decay :
    0 ≤ p → p.AtLevel F → p.Smooth →
    0 ≤ L → (∀ x, 0 < p x → x.R ≤ L) →
    0 ≤ s → ∀ v : Place ℚ,
    GuardsAt F (ofSeam p) (ofX (s • Pole.atBase v))
      ((L * (s + 2 * (3 * p.decayNorm (1/2) 1) * (1 + log v.size))) • Pole.atBase v) := by
  exact GuardCtrlImpl.guard_pin_decay

lemma finiteCosts_smooth : ∀ {P Q : Rx},
    P ⊓ Q = 0 → P.seam.Smooth → Q.seam.Smooth → P.seam.Compact → Q.seam.Compact →
    FiniteCosts F P Q := by
  exact GuardCtrlImpl.finiteCosts_smooth

lemma exists_guards : ∀ {P Q : Rx},
    P ⊓ Q = 0 → P.seam.Smooth → Q.seam.Smooth → P.seam.Compact → Q.seam.Compact →
    ∃ G, Guards P Q G := by
  exact GuardCtrlImpl.exists_guards

lemma finiteCosts_seam :
    p ⊓ q = 0 → p.Smooth → q.Smooth → p.Compact → q.Compact →
    FiniteCosts F (ofSeam p) (ofSeam q) := by
  exact GuardCtrlImpl.finiteCosts_seam

lemma finiteCosts_apart : ∀ {p q : Seam},
    0 ≤ p → 0 ≤ q → apart p q → p.Compact → q.Compact →
    FiniteCosts F (ofSeam p) (ofSeam q) := by
  exact GuardCtrlImpl.finiteCosts_apart

variable {I : Type} {u : I → ℝ}

/-- The `leastGuard` for short controlled seam families is controlled. Any
fixed `F`; to be a guard in the sense of `GuardsAt`, need the level conditions too. -/
lemma controlled_leastGuard : ∀ {p q : I → Seam},
    Controlled u p → Controlled u q →
    Seam.Short u p → Seam.Short u q →
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, apart (p i) (q i)) →
    Controlled u (fun i => leastGuard F (ofSeam (p i)) (ofSeam (q i))) := by
  exact GuardCtrlImpl.controlled_leastGuard

lemma controlled_leastGuard_pin : ∀ {p : I → Seam} {A : I → Pole} {L : I → ℝ},
    Controlled u p → Controlled u A → ExpLin u L →
    (∀ i, 0 ≤ p i) →
    (∀ i x, 0 < p i x → x.R ≤ L i) →
    Controlled u (fun i => leastGuard F (ofSeam (p i)) (ofX (A i))) := by
  exact GuardCtrlImpl.controlled_leastGuard_pin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
