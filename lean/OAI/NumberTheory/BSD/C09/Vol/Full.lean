module

public import OAI.NumberTheory.BSD.C09.Vol.Player
public import OAI.NumberTheory.BSD.C09.Vol.Master
public import OAI.NumberTheory.BSD.C09.Vol.Model
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C09.Mask.Silks
public import OAI.NumberTheory.BSD.C09.Mask.Pressure

/-! # Central multiplicity: output

Also use `SectionAPI`, `VolumeAPI`, `SilkAPI`, `ModelOps` etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09.Player
open HeckeWeil.AR

variable {G : PhaseGroup} {D : Deck G}

class Full (P : Player D) : Prop where
  sound (P) : P.T.Sound
  master (P) : P.N.Master
  model (P) : Model P.T P.N
  code_K (P) (w : ℝ) {p : Profile G} (hp : P.T.cost.Regular p) :
    D.Code (P.T.tape w) (P.T.K w p)
  tr_K (P) (w : ℝ) {p : Profile G} (hp : P.T.cost.Regular p) (z : Z G) :
    D.tr (P.T.tape w) (P.T.K w p) z = P.T.K w (p.tr z)
  silks (P) : Nonempty (Silks P.T)
  pressure (P) : P.M.Pressure
  len_sec_mask (P) {ι : Type} [Fintype ι] [DecidableEq ι]
      (a : Arena P.T ι) (B : WGraph ι) (i : ι) (p : Portion) :
      len (a.sec (B.profile G) ⊓ a.cyl i (P.M.mask (a.w i) p)) =
        P.N.vol B (B.eff a.w - Pi.single i (p.len : ℝ))

export Full (sound master model code_K tr_K silks pressure len_sec_mask)

attribute [instance] Full.sound Full.master

/-- Chosen silk system. -/
def silk (P : Player D) [P.Full] : Silks P.T :=
  Classical.choice P.silks

theorem regular (P : Player D) [P.Full] (p : WaveSum) :
    P.T.cost.Regular (p.profile G) :=
  P.model.regular _

end OAI.NumberTheory.BSD.C09.Player
