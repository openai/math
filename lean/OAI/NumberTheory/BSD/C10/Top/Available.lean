module

public import OAI.NumberTheory.BSD.C10.Top.Play
public import OAI.NumberTheory.BSD.C10.Indice
public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.C11.B.AtlasNice
public import OAI.NumberTheory.BSD.C11.A.Twin.Defs
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.Script.Warps

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C11

variable {G : PhaseGroup} {D : Deck G}

section
variable {N : Stage} [N.Full] [N.Tensor]
variable {pos row : Type} [Fintype pos] [DecidableEq pos] [Fintype row]
variable (story : D.Story) (k : N.KLin Kalg)
variable (s : Sites N) (L : Letter N pos row) (g : N.Obj)

/-- One variation system. -/
structure Run (P : Patch) (a ε : ℝ) where
  I : Type
  E : D.Shop I
  flashback : Nonempty (E.Flashback story)
  F : AddFun N E.M
  [exact_F : F.Exact]
  [monoidal_F : F.Monoidal]
  [vol_F : F.Vol]
  linear : F.Linear k.toScalars E.kM.toScalars
  b : row → E.M.Obj
  p : Play s L b (F.obj g)
  good : p.Good P a ε
  honors : Honors p.A.toScript F (F.root g)
  warps : p.A.toScript.Warps
  nice : p.A.Nice
  spect : p.A.toScript.Spect
  T : Twins false E (pos × Bool) ((E.M.pi b) ⊗ₒ F.obj g)
  twin : T.Good p.A.toScript
  claims : T.Claims p.A.toScript
  check : T.Check fun w d x {_} i h =>
    Horizontal ((p.A.col w).d d) (p.A.W w d) x i h

attribute [instance] Run.exact_F Run.monoidal_F Run.vol_F

end

def Available (story : D.Story) (a : ℕ) : Prop :=
  ∀ (N : Stage) [N.Full] [N.Bounded] [N.Tensor] [N.TensorFlat] [N.TensorVol]
    (k : N.KLin Kalg)
    (u : Transport (fun _ : Ind => story.M) N) [u.Exact] [u.Monoidal],
    u.Ultra indFilter →
    u.Linear (fun _ => story.kM.toScalars) k.toScalars →
    ∀ ε : ℝ, 0 < ε →
      ∃ (s : Sites N) (P : Patch),
        s.Good ∧ P.Ready a ε ∧
        ∀ (pos row : Type) [Fintype pos] [DecidableEq pos] [Nonempty pos]
          [Fintype row] [DecidableEq row] (L : Letter N pos row),
          L.Good →
          ∀ g : N.Obj, g.vol = 1 → Nonempty (Run story k s L g P a ε)

end OAI.NumberTheory.BSD.C10
