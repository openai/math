module

public import OAI.NumberTheory.Langlands.BlochKato.Roll
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid

/-!
# Cast theorem API

Admissibility, decoupling, and relative phase recovery.
See also `Cast` for the algebraic API.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit


open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

open _root_.MeasureTheory _root_.Filter TimeGroup

structure Castable (K : Kit F) : Prop where
  close {A} {S : K.Snap A} (h : S.Valid) {C} (hc : Script.Chart.Good C) :
    (S.close C).Admissible
  cast {A} {S : K.Snap A} (h : S.Valid) {C} (hc : Script.Chart.Good C) (z) :
    (S.cast C z).Admissible
  decoupled {A} {S : K.Snap A} (h : S.Valid)
    {P : Plan K.remote A} {L : P.Log} (hl : L.Good) :
    (S.slate L).Decoupled
  rel {A : Lab finiteKit} {w : Place A} {J : K.Job A} (h : J.Valid w)
    {C} (hc : Script.Chart.Good C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᵐ z ∂kappa G, dist
        ((K.radar.rel z).scope.pt ((J n).close C))
        ((K.radar.rel z).scope.sun (K.draw w ((C.script.rel z).state K.X))) ≤
      ε * B.age C.total z

class CastAPI : Prop where
  castable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) : K.Castable

lemma Valid.castable [SecondCountableTopology G] [T2Space G] [CastAPI]
    {K : Kit F} (h : K.Valid) : K.Castable :=
  CastAPI.castable h

end OAI.NumberTheory.Langlands.BlochKato.Kit
