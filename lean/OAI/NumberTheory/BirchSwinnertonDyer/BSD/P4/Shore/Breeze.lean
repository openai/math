module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideGauge

/-!
# Analytic weather
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open P3.Vol

abbrev realA (R : Realization) := Ban.evalRaw R.W.actArchA
abbrev realΛ (R : Realization) := Ban.evalRaw R.W.actArch

lemma realA_eq (R : Realization) : realA R = R.W.extend ⋙ realΛ R := rfl

/-- Underlying real-analytic tide. -/
abbrev spindrift (X : Shore R) := X.toXTide.push (realA R)

/-- Real reflection of a chart. -/
abbrev Chart.real {X : Shore R} (A : X.Chart) : X.spindrift.toTide.Atlas :=
  Tide.Atlas.iter (realΛ R) A

lemma spindrift_regular (X : Shore R) : X.spindrift.Regular :=
  Tide.Regular.iter (Raw.baseChange R.W.aqΛ ⋙ realΛ R) X.regular

variable {I J : Type} {u : I → ℝ} {X : I → Shore R}

lemma Tame.spindrift (t : Tame u X) :
    XTide.Tame (tameSys _) Place.sizeR u (fun i => (X i).spindrift) :=
  XTide.Tame.push R.W.preservesArchA.toPreserves t

abbrev Crosswind (u : I → ℝ) (X : I → Shore R) :=
  XTide.FlexBand (tameSys _) Place.sizeR u (X:=fun i => (X i).spindrift)
    (fun _ => spindrift_regular _)


abbrev Tailwind (u : I → ℝ) (c : ℝ) (X : I → Shore R) :=
  XTide.Charge Place.sizeR u c (fun i => (X i).spindrift)

abbrev Weathercock (u : I → ℝ) (p : ∀ i, (X i).QPilot) :=
  XTide.FlexStep (tameSys _) Place.sizeR u (X:=fun i => (X i).spindrift)
    (fun i => (p i).chart.real)

/-- Analytic hypotheses for inverting cutoff transitions. -/
structure Breeze (u : I → ℝ) (X : I → Shore R) : Prop where
  tame : Tame u X
  crosswind : Crosswind u X
  tailwind : ∃ c, Tailwind u c X

abbrev Breezy (X : Shore R) := Breeze (fun _ : Unit => 0) (fun _ => X)

lemma Breeze.reindex (h : Breeze u X) (r : J → I) : Breeze (u ∘ r) (X ∘ r) :=
  let ⟨c,t⟩ := h.tailwind
  ⟨h.tame.reindex r,h.crosswind.reindex r,c,t.reindex r⟩

lemma Breeze.mono (h : Breeze u X) {w} (m : Poly w u) : Breeze w X :=
  let ⟨c,t⟩ := h.tailwind
  ⟨h.tame.mono m,h.crosswind.mono m,c,t.mono m⟩

lemma Breeze.point (h : Breeze u X) (i : I) : Breezy (X i) :=
  (h.reindex (fun _ => i)).mono (.const ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
