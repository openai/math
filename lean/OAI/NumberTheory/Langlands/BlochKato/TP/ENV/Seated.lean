module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Cushion
public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# The coated frame criterion for decoded operators

This is the single condition on a coat needed for the main constructions
(apart from extension-pattern assertions specific to the Kit). In addition to
crew and cushioning it records decoded maps: the unary raises, light, and
paid moves by a seam Hop; also movement equivariance for any price, including
on extra cuts. Equivariance is in decoded coordinates. Timer list there is
a singleton (either endpoint's pin).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

/-- Every eligible edge has seam hops where the tariff fits. -/
def Shader.Table (S : Shader p I) (D : Finset (Place ℚ)) (c : ℝ) (g : Gleam p X (tack K)) : Prop :=
  ∀ {x y} {E : Seam K} {l h b ax cx ay cy d d'},
    x ≠ y → E.Sash l h b → 0 < b → S.Eligible l h b ax cx ay cy →
    d + tariff K D c x b ≤ d' →
    ∃ H, S.Hop (g.venue x y E) ax cx ay cy (d := d) (d' := d') H

namespace Coat

variable {S : Shader p I} {T : Staff X I}

local notation "t" x:max => timer p (tack K x)

structure Seated (O : Coat S T) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (D : Finset (Place ℚ)) (g : Gleam p X (tack K)) : Prop
    extends O.Crew ρ D, O.Cushioned ρ g where
  raise_cap (x) {A C A' C'} (s : S.Step A C A' C') (m) {J L}
      (q : (X.F m).CapGuard (t x) J L) (d z) :
    O.cabin x A' C' m q d
      (((((T.raise x A C A' C').op m).cut (Set.empty_subset L)).capDiag J d).f z) =
      glide ((g.lit m x).capAct (q.capSeen d)) (S.rise A C A' C') (O.cabin x A C m q d z)
  light_cap (x m) {J L} (q : (X.F m).CapGuard (t x) J L) (d z) :
    O.cabin x 0 0 m q d (((((T.light x).op m).cut (Set.empty_subset L)).capDiag J d).f z) =
      glide ((g.lit m x).capAct (q.capSeen d)) (S.steep ρ 0 m)
        (((X.F m).powSpokes I).capCol J L d z)
  table : S.Table D O.c g
  move_cap {x y E ax cx ay cy l h b fee}
      (e : O.Price D x y E ax cx ay cy l h b fee)
      {d d'} (i : d + fee ≤ d') {H}
      (hop : S.Hop (g.venue x y E) ax cx ay cy (d := d) (d' := d') H)
      (m) (q : (X.F m).CapGuard (t y) [t x] {seam x y E}) (z) :
    O.cab x ax cx m {seam x y E} d'
      ((((T.move x y E ax cx ay cy fee).op m).capMap [t x] i).f z) =
      matVec (H.map (·.f m)) (O.cabin y ay cy m q d z)
  commute {x y E ax cx ay cy l h b fee}
      (e : O.Price D x y E ax cx ay cy l h b fee)
      {d d'} (i : d + fee ≤ d') (m)
      {L} (j : {seam x y E} ⊆ L) {J} (k : J = [t x] ∨ J = [t y])
      (qx : (X.F m).CapGuard (t x) J L)
      (qy : (X.F m).CapGuard (t y) J L)
      {n} (pin : n = x ∨ n = y) (q : (X.F m).CapGuard (t n) J L)
      (u) {z z'}
      (h : O.cabin y ay cy m qy d z' =
        across ((g.lit m n).capAct (q.capSeen d) u) (O.cabin y ay cy m qy d z)) :
    O.cabin x ax cx m qx d'
      (((((T.move x y E ax cx ay cy fee).op m).cut j).capMap J i).f z') =
      across ((g.lit m n).capAct (q.capSeen d') u) (O.cabin x ax cx m qx d'
        (((((T.move x y E ax cx ay cy fee).op m).cut j).capMap J i).f z))

end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
