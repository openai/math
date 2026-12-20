module

public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.BSD.C07.Melt.Coin
public import OAI.NumberTheory.BSD.Cat.TensorRightComm
public import OAI.NumberTheory.BSD.Central.Point.Good
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Rooted

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

namespace Recipe
open MeasureTheory

variable [RFClosed] {S : ArithSys} {E : Geo} {d d' : Dial}

/-- One trial. The sum of lengths at a fixed quaternion selector `q`
is given by the pure rate against a stable vertical event. This holds
at every good Point and includes the ladder endpoint. -/
structure Ranked (R : Recipe S E d) : Prop where
  sum {ι : Type} [Finite ι] {T : Thermos S E ι} {m : PktMode} {c K : ℝ}
    {i : ι} {a : ι → ℚ} {B : Box} {w : ℝ} {P : S.A.Point} {e : Option ℝ}
    {W : (P.obj (T.Y a B w)).DCut}
    (h : T.Valid m c K) (ha : ∀ k, 0 < a k) (hi : a i = d.aq)
    (hP : P.Good (S.goodEnv E).place) (he : d.Legal B e)
    (hw : T.marks.Rooted P B w i a W)
    (τ : Dyad) (q : Fin 4) :
    ∑ σ, len (P.dbox _ _ W ⊤ ⊓ R.hitAt T i τ a B w P e (q, σ)) =
      2 * (64 * d.c) * ∫ z, d.pulse e z
        ∂boxMass B (fun b => P.dspec _ ((T.X a).slotCut B w b)) W

/-- Two distinct trials. Joint lengths at finite rungs dominate
an array of masses realizing the pair moments, generically. -/
structure Paired (R : Recipe S E d) (R' : Recipe S E d') : Prop where
  lower {ι : Type} [Finite ι] {T : Thermos S E ι} {c K : ℝ}
    {i j : ι} {a : ι → ℚ} {B : Box} {e e' : ℝ}
    (h : T.Valid .full c K) (ha : ∀ k, 0 < a k)
    (hne : i ≠ j) (hi : a i = d.aq) (hj : a j = d'.aq)
    (he : d.Good B e) (he' : d'.Good B e')
    (τ τ' : Dyad) (w : ℝ) :
    ∃ m, PairEq d e d' e'
      (total (R.X T a B w ⊗ᵦ R'.fuel).DCut / B.m) B m ∧
      ∀ k k', m k k' ≤ len (
        R.hit T i τ a B w (some e) k ⊗ᵈ ⊤ ⊓
        (Obj.rightComm ..).hom.dmap (R'.hit T j τ' a B w (some e') k' ⊗ᵈ ⊤))

end Recipe

end OAI.NumberTheory.BSD.C07.Trial
