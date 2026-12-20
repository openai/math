module
public import OAI.NumberTheory.BSD.C11.C.GrLim.Word
public import OAI.NumberTheory.BSD.C11.E.Init.Garden
public import OAI.NumberTheory.BSD.C11.C.Lift.RawTagLaw
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear

/-!
# Interpolation on W

Assembled interface to Sector C reconstruction and product matching.
For this part we don't need all the W limit hypotheses: from the Print
itself, only its grades' books and its letter-object link; on the input,
the color conditions and the initial garden (gauges and gap loss).
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.C11.RawW.Print

open ShaFiniteness Stage Obj

section
variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]
variable {R : RawW C} {tr : Transport C B} [tr.Exact] [tr.Monoidal]

/-- Matched word over the print and garden. -/
abbrev Interpolates (p : R.Print tr)
    (k₀ : ∀ n, (C n).KLin Kalg) (k : B.KLin Kalg)
    (garden : R.Garden)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (G : Gauge (tensor (fun _ : J => p.Y)) (J × Fin 2)) : Prop :=
  G.Word k.toScalars (fun n => (k₀ n).toScalars) wFilter
    (p.grLimWord J) (garden.word J) ((Offset.letter R.T).power J)
    (tensorProj J p.color)

end

class Interpolation : Prop where
  obtain_gauge
    {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
    {R : RawW C} {tr : Transport C B} [tr.Exact] [tr.Monoidal]
    (p : R.Print tr)
    {k₀ : ∀ n, (C n).KLin Kalg} {k : B.KLin Kalg} {garden : R.Garden}
    {a : ℝ}
    (hu : tr.Ultra wFilter)
    (hk : tr.Linear (fun n => (k₀ n).toScalars) k.toScalars)
    (ht : RawTagLaw wFilter a (fun n => (R.P n).p) R.tag)
    (hg : garden.Good k₀) :
    ∃ g : Gauge p.Y (Fin 2), g.Good k.toScalars ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
        ∃ G : Gauge (tensor (fun _ : J => p.Y)) (J × Fin 2),
          Nonempty (g.Power G) ∧ p.Interpolates k₀ k garden G

end OAI.NumberTheory.BSD.C11.RawW.Print
