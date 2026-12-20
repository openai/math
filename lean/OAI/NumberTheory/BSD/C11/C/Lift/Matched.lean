module

public import OAI.NumberTheory.BSD.C11.C.Lift.Framed
public import OAI.NumberTheory.BSD.C11.C.Lift.TransverseRep
public import OAI.NumberTheory.BSD.C11.Script.QWindows
public import OAI.NumberTheory.BSD.C11.C.GrLim.Interpol
public import OAI.NumberTheory.BSD.C11.H.W.Limit

/-!
# The matched lift

Obtain transverse reps on matched words, with isometric gauges.
Also the key transverse zero raw degree on graded-limit codes.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj Filter AuxGeom
open scoped Matrix

def GrLim.HighZero {C : ℕ → Stage} {B : Stage} [B.Full]
    {W₀ : ∀ n, (C n).Obj} {W : B.Obj} {ℓ J : Type} [Fintype J]
    (g : GrLim W₀ W) (G₀ : ∀ n, Gauge (W₀ n) (J × Fin 2))
    (O : Offset (J × Fin 2) ℓ) (D : QColumn (J × Fin 2) W) : Prop :=
  ∀ w, (∀ i, Prim (atRow w i) ∨ atRow w i = 0) →
    ∀ᶠ d in atTop, O.Positive w d → ∀ t H, Deg H d → ∀ S, O.Large w d S →
      ∀ z, (∀ i, zᴴ * QCol.ofInt (oneRow i (atRow w i)) = 0) →
        ((D.copies S).probe z).extd (g.code G₀ t w H S) = 0

namespace RawW.Print

class MatchedLift : Prop where
  lift
    {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
    {R : RawW C} {tr : Transport C B} [tr.Exact] [tr.Monoidal]
    {p : R.Print tr} {hu : tr.Ultra wFilter} {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    {k₀ : ∀ n, (C n).KLin Kalg} {k : B.KLin Kalg} {garden : R.Garden}
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {G : Gauge (tensor fun _ : J => p.Y) (J × Fin 2)}
    (hp : p.Limit hu a β)
    (hg : garden.Good k₀)
    (hk : tr.Linear (fun n => (k₀ n).toScalars) k.toScalars)
    (hi : p.Interpolates k₀ k garden G) :
    let D := p.ctr.col (.of _ _ J)
    ∃ A, TransverseRep D.win A ∧ G.QFramed A D.port D.win
  highZero
    {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
    {B : Stage} [B.Tensor] [B.Full] [B.TensorFlat] [B.TensorVol]
    {R : RawW C} {tr : Transport C B} [tr.Exact] [tr.Monoidal]
    {p : R.Print tr} {hu : tr.Ultra wFilter} {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    {k₀ : ∀ n, (C n).KLin Kalg} {k : B.KLin Kalg} {garden : R.Garden}
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {G : Gauge (tensor fun _ : J => p.Y) (J × Fin 2)}
    {A : G.F.Rep (p.ctr.col (.of _ _ J)).domain}
    (hp : p.Limit hu a β)
    (hg : garden.Good k₀)
    (hi : p.Interpolates k₀ k garden G)
    (hf : G.QFramed A (p.ctr.col (.of _ _ J)).port (p.ctr.col (.of _ _ J)).win) :
    (p.grLimWord J).HighZero (garden.word J) ((Offset.letter R.T).power J)
      (p.raw.col (.of _ _ J))

end RawW.Print
end OAI.NumberTheory.BSD.C11
