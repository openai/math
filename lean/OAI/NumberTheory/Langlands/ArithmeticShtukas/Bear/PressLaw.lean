module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty

/-! Issue rows at vertices in a joint unary venue from activation and bounty flags on both axes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Stereo

class PressLaw : Prop where
  press [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {p : x.Buttons} {s : ℕ → ℕ} {m : S.Records}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
    (ready : Tide.Ready U p s t m)
    (sound : σ.Sound)
    (live : Tide.Live (m.station U t.face) r σ.Wide)
    (left : r.Bountiful (m.station U t.face) (x.viewer m) σ.Wide (m.station U t.fx))
    (right : r.Bountiful (m.station U t.face) (x.viewer m) σ.Wide (m.station U t.fy))
    (Ω : M) (v : _) : Press x U t.face m r Ω σ.Wide v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
