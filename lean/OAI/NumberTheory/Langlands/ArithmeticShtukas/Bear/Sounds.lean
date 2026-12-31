module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Far

/-! A width recipe `Sounds` when bearing answers every calibrated probe.
Includes probes on sparse subgraphs (needed for inclusion). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

variable (wide : Qty → Prop) (R : Recipe U (x.lamp m) Z) (z : Z)

/-- Sensor is witnessed on this probe. -/
abbrev Probed {σ : Type} [Fintype σ] {d : σ → ℕ}
    (s : Lab.Stencil σ F) (r : ℝ) (a : Wheel x m d)
    {G : Graph} (f : G.Map (program x U F m).seeds)
    (v : G.Obj) {J} (u : (showSeed x U c F m).obj (f.obj v) ⟶ J) : Prop :=
  Exhibits (H := (tower x U F m).heart) F.cone s (x.venue U c F m).P.price r
    ((showSeed x U c F m).pre f) ((a.roll (program x U F m)).pre f)
    v u (far x U F m wide a (f.obj v)) (cut x U F m R z a (f.obj v))

structure Sounds : Prop where
  broad : Broad F wide
  answers {σ : Type} [Fintype σ] {d : σ → ℕ}
    {s : Lab.Stencil σ F} {r : ℝ} {a : Wheel x m d}
    {G : Graph} {f : G.Map (program x U F m).seeds}
    {v : G.Obj} {J} {u : (showSeed x U c F m).obj (f.obj v) ⟶ J} :
    a.Valid (program x U F m) s r f →
    Bears x U c F m wide R z (f.obj v) u →
    Probed x U c F m wide R z s r a f v u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
