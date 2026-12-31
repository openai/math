module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Cushion

/-!
# Light action as a relation via cabin decoding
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
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {g : Gleam p X (tack K)}
  {x m n : ℕ} {A C : ℝ}
  {J J' : List (ℝ →+o Paint K)} {L L' : Set (Paint K)} {d d' : Paint K}
  {qx : (X.F m).CapGuard (timer p (tack K x)) J L}
  {q : (X.F m).CapGuard (timer p (tack K n)) J L}
  {u : Light p}

namespace Coat

local notation "Y" => Warp.F (Staff.patch T x A C) m

def LitPair (O : Coat S T) (g : Gleam p X (tack K)) (x A C m)
    (qx : (X.F m).CapGuard (timer p (tack K x)) J L) {n}
    (q : (X.F m).CapGuard (timer p (tack K n)) J L) (u : Light p)
    (d : Paint K) (z z' : ((T.patch x A C).F m).cap J L d) : Prop :=
  O.cabin x A C m qx d z' =
    across ((g.lit m n).capAct (q.capSeen d) u) (O.cabin x A C m qx d z)


theorem cabin_to (O : Coat S T) (qx : (X.F m).CapGuard (timer p (tack K x)) J L)
    (qx' : (X.F m).CapGuard (timer p (tack K x)) J' L')
    (i : (Y).CapTo J L d J' L' d') (j : (X.F m).CapTo J L d J' L' d') (z) :
    O.cabin x A C m qx' d' (i.map.f z) = across j.map (O.cabin x A C m qx d z) :=
  funext fun a => O.decode_to x A C m qx qx' i j a z

namespace LitPair

section
variable {z z' : ((T.patch x A C).F m).cap J L d}
  {qx' : (X.F m).CapGuard (timer p (tack K x)) J' L'}
  {q' : (X.F m).CapGuard (timer p (tack K n)) J' L'}
  (i : ((T.patch x A C).F m).CapTo J L d J' L' d')
  (j : (X.F m).CapTo J L d J' L' d')

local notation "P" => LitPair O g x A C m qx q u d
local notation "P'" => LitPair O g x A C m qx' q' u d'

private theorem iff :
    P' (i.map.f z) (i.map.f z') ↔
      across j.map (O.cabin x A C m qx d z') =
        across j.map (across ((g.lit m n).capAct (q.capSeen d) u) (O.cabin x A C m qx d z)) := by
  have sq (v : I → (X.F m).cap J L d) :
      across j.map (across ((g.lit m n).capAct (q.capSeen d) u) v) =
        across ((g.lit m n).capAct (q'.capSeen d') u) (across j.map v) :=
    funext fun a => (g.lit m n).cap_nat _ _ j _ (v a)
  rw [LitPair,O.cabin_to qx qx' i j,O.cabin_to qx qx' i j,sq]

include j in
theorem lift (a : P z z') : P' (i.map.f z) (i.map.f z') :=
  (iff (qx := qx) (q := q) i j).mpr (congrArg (across j.map) a)

theorem reflect (inj : Function.Injective j.map.f)
    (a : P' (i.map.f z) (i.map.f z')) : P z z' :=
  across_inj _ inj ((iff (qx := qx) (q := q) i j).mp a)

include j in
theorem pull (ok : (O.probe x A C m).OK) (surj : Function.Surjective i.map.f)
    (pin : (Y).CapGuard (timer p (tack K x)) J L)
    (pin' : (Y).CapGuard (timer p (tack K x)) J' L')
    {w w'} (a : P' w w') :
    ∃ u₀ u₁, i.map.f u₀ = w ∧ i.map.f u₁ = w' ∧ P u₀ u₁ := by
  obtain ⟨u₀,rfl⟩ := surj w
  have : ∃ u₁, P u₀ u₁ := (O.cabin_bij x A C m qx ok pin d).surjective _
  obtain ⟨u₁,p⟩ := this
  have k : P' _ _ := lift i j p
  refine ⟨u₀,u₁,rfl,(O.cabin_bij x A C m qx' ok pin' d').injective ?_,p⟩
  exact Eq.trans k (Eq.symm a)
end

theorem reflect_up (l : d ≤ d')
    (inj : Function.Injective ((X.F m).capUp J L l).f)
    {z z'} (a : O.LitPair g x A C m qx q u d' (((Y).capUp J L l).f z) (((Y).capUp J L l).f z')) :
    O.LitPair g x A C m qx q u d z z' :=
  reflect ((Y).capUpTo J L l) ((X.F m).capUpTo J L l) inj a

end LitPair
end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
