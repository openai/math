module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI

/-!
# Marking the contact address

A geometric characterization in the auxiliary spacetime (**before**
resection). The edge on the handoff slice G has a sphere's worth of
addresses on a fixed section in the common core.

* `site (t,m)` runs through the E-chamber horizon: t ≤ 0 is chamber
  time and m labels the generator, marked at t = 0.
* An edge angle n has address A(n). It is characterized exactly by
  being able to go causally along CH from that site to the edge point.
  Thus we are tracing a generator: distinct endpoints in the
  physical part, with no chronological shortcut.
* Use a C¹ address map with Lipschitz inverse on the sphere (thus a
  C¹ diffeomorphism: differential bounded below, apply IFT).
* At contact there is one edge angle at which the auxiliary horizon graph
  touches. We read out *its* address. Use this specification with
  `Deck.Ok`, agreement with backdrop cylinder and backdrop controls
  including height goodness and delay. Thus that graph is genuinely the
  escape threshold (delay access strictly outside; strictly negative
  final gap from nonpositive under any chronological move; gap at Scri
  always positive). Cylinder depth increases inwards.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

set_option autoImplicit false

open SmoothBranching

variable {S : Scene}

structure Addresses (D : Deck S) (site : ℝ × V 3 → S.N) (A : V 3 → V 3) : Prop where
  edge : S.CH ∩ S.G = D.edgeAt '' {n | rad n = 1}
  physical : S.CH ⊆ S.W
  achronal : ∀ x ∈ S.CH, ∀ y ∈ S.CH, ¬ S.h.Chron S.A x y
  early {t m} : t ≤ 0 → rad m = 1 → site (t,m) ∉ S.L
  bij : Set.BijOn A {n | rad n = 1} {n | rad n = 1}
  cd {n} : rad n = 1 → ContDiffAt ℝ 1 A n
  bound : ∃ C > 0, ∀ ⦃n n'⦄, rad n = 1 → rad n' = 1 → dist n n' ≤ C * dist (A n) (A n')
  trace {t m n} : t ≤ 0 → rad m = 1 → rad n = 1 →
    (m = A n ↔ S.h.Causal S.CH (site (t,m)) (D.edgeAt n))

def AtContact (D : Deck S) (d : Backdrop) (site : ℝ × V 3 → S.N) (z : V 3) : Prop :=
  ∃ A, D.Addresses site A ∧
    ∃ n, rad n = 1 ∧ z = A n ∧
      D.f n = d.h (0,n) ∧ ∀ n', rad n' = 1 → n' ≠ n → d.h (0,n') < D.f n'

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
