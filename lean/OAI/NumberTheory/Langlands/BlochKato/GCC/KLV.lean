module

public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.CompactUnitary

/-!
# Compact connected Lie groups from characters and powers

A compact variant of KLV with stronger hypothesis than an abstract
semiring isomorphism: here we have two-way trace transport for a
relation stable under powers. Also rigidity of class-preserving automorphisms.
-/

set_option autoImplicit false

public section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

class KLV : Prop where
  intro_klv {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [ConnectedSpace G]
    [Group P] [TopologicalSpace P] [IsCompactLie P] [ConnectedSpace P]
    (r : G → P → Prop)
    (hl : ∀ g, ∃ p, r g p) (hr : ∀ p, ∃ g, r g p)
    (hp : ∀ g p, r g p → ∀ n : ℕ, r (g ^ n) (p ^ n))
    (lr : ∀ X : URep G, ∃ Y : URep P, ∀ g p, r g p → X.char g = Y.char p)
    (rl : ∀ Y : URep P, ∃ X : URep G, ∀ g p, r g p → X.char g = Y.char p) :
    ∃ e : G ≃ₜ* P, ∀ g p, r g p → IsConj (e g) p
  inner {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [ConnectedSpace G]
    (e : G ≃ₜ* G) (h : ∀ g, IsConj g (e g)) :
    ∃ z, ∀ g, e g = z * g * z⁻¹
