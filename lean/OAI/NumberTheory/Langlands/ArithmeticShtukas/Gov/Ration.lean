module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Afterglow
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainVolume
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Exact ration at a horizontal station

This is the calibrating volume for unary (or multi-slot) Era wire.
Prediction: in *any* eligible palette appointment use its limiting
relative colors, evaluate the canvas on each slot and take the
product. This gives the raw nominal consumption per width; multiply
by year-eye scale for length consumption.

Here we give the credential at PIT worksheet level.
Later, `Serve` will read this as a caloric formula.

Unlike the brightness certificate this prediction gives an exact
fixed volume for all appointments exhibiting the given relative
paint. The crucial point in its proof is not to estimate or
approximate prices by additional inequalities (whose errors might
be amplified by marker normalization), but rather to extract which
center actually occurred in the heater-thermal compact album argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov

open scoped Ac
open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {W : Type} {L : Ac.{0}} [Tensor L]
  (R : Gov g W L)

/-- Nominal raw volume. -/
def raw (g : Config F) (f : Face) (X : Col → g.clock.Color) (z : Col → ℝ) : ℝ :=
  ∏ i ∈ f.slots, g.clock.canvas f (X ∘ Subtype.val) i (Vacuum.restrict z i)

/-- Ration per width, in year length units. -/
def ration (f : Face) (X : Col → g.clock.Color) (z : Col → ℚ) : ℝ :=
  R.year.lamp.eye.scale * raw g f X (fun i => z i)

variable {I : Type}

/-- Raw prediction correct at a station. Implies Calories. -/
structure Portion (U : UFrame I) (m : (R.script.theme I).Records)
    (f : Face) (X : Col → g.clock.Color) : Prop where
  correct : Positive U m.kit f m.scale ((R.years I).machine m).book
    (fun i => ((R.years I).lamp m i).cost) (raw g f X)
  live {z} : f.White z → 0 < raw g f X (fun i => z i)

/-- Regular ration law. -/
def Rationed (R : RGov g K L) : Prop :=
  ∀ ⦃I : Type⦄ ⦃U : UFrame I⦄ ⦃c : County g K I⦄ ⦃x⦄ ⦃D : Deck U⦄ ⦃m⦄ ⦃f : Face⦄ ⦃X⦄,
    c.Eligible U x → D.Under x.shape → (R.rPatch c x).OK D m →
    f.Nonempty → D.Covers f →
    Paints U c.r { x with shape := f } X → R.Portion U m f X

/-- Generic ration law. -/
def GRationed (G : GGov g L) (s : Stage g.d.N) : Prop :=
  ∀ ⦃I : Type⦄ ⦃U : UFrame I⦄ ⦃x⦄ ⦃D : Deck U⦄ ⦃m⦄ ⦃f : Face⦄ ⦃X⦄,
    g.Variegated s U x → D.Under x.shape → (G.gPatch x).OK D m →
    f.Nonempty → D.Covers f →
    Paints U 0 { x with shape := f } X → G.Portion U m f X

section

variable {R} {U : UFrame I} {m : (R.script.theme I).Records}
  {f : Face} {X : Col → g.clock.Color}

lemma Portion.pos (p : R.Portion U m f X) {z} (hz : f.White z) :
    0 < R.ration f X z :=
  mul_pos R.year.lamp.eye.scale_pos (p.live hz)

end

open Telemetry Filter

variable {H : RGov g K L} {U : UFrame I} {f : Face}

lemma Rationed.at_pad (r : H.Rationed)
    {c : County g K I} {x} {m : H.Pad U} {X}
    (hx : c.Eligible U x) (a : H.RApt c x m)
    (ne : f.Nonempty) (sub : f ⊆ x.shape) (paint : Paints U c.r x X) :
    H.Portion U m.data f X := by
  have pal : x.shape ⊆ m.card.shape ∧ m.card.shape ⊆ x.shape := a.pal
  refine r hx ⟨a.valid,Finset.singleton_nonempty _,?_,?_⟩ a.works ne ?_
    (fun i hi => paint i (sub hi))
  · simp only [Finset.mem_singleton, forall_eq]
    exact ne.mono (sub.trans pal.1)
  · simpa using pal.2
  · rintro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact sub.trans pal.1

variable {s : Stage g.d.N} {q : Donor K}
  {x : Afterglow g s q I} {b : Spark g}

lemma paints_afterglow (hx : x.Good U b) : Paints U x.land.r (x.pal b) b.colors := by
  rw [hx.ref]
  intro i _
  refine tendsto_const_nhds.congr (fun j => ?_)
  change _ = g.clock.shift (-x.l.lag j) ((b.atTurn (x.l.lag j)).colors i)
  rw [b.atTurn_colors, ClockData.shift_neg_shift]

lemma Rationed.glow (r : H.Rationed) {m : H.Pad U}
    (hx : x.Good U b) (a : H.RApt x.land (x.pal b) m)
    (ne : f.Nonempty) (sub : f ⊆ b.union) :
    H.Portion U m.data f b.colors :=
  r.at_pad hx.eligible a ne sub (paints_afterglow hx)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov
