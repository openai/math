module

public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Stage.Quadrature
public import OAI.NumberTheory.BSD.C10.Outer.Picture
public import OAI.NumberTheory.BSD.C10.Stage.Slot
public import OAI.NumberTheory.BSD.Cat.External.Wiring
public import OAI.NumberTheory.BSD.Cat.Direct.Tensor
import OAI.NumberTheory.BSD.Cat.NVol

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10
open PConfig

structure Snapshot (e : Engine) {Ω : Sample} (s : XStage .unit Ω)
    (A : e.P.External) (q : Ω.Quad) where
  model (i : q.idx) : s.p.Model (s.X (q.point i))
  wt : q.idx → e.P.External
  vol_wt (i : q.idx) :
    (e.sec (model i).q.cfg).lim.vol * (wt i).lim.vol = q.wt i
  vol_amp : A.lim.vol = 1

namespace Snapshot

variable {Ω : Sample} {e : Engine} {s : XStage .unit Ω} {A : e.P.External}
  {q : Ω.Quad} (v : Snapshot e s A q)

abbrev siteSec (i : q.idx) := e.sec (v.model i).q.cfg

/-- One summand of the raw piece. -/
abbrev part (i : q.idx) := (v.siteSec i ⊗ₓ A) ⊗ₓ v.wt i

variable (I : Idx) (a : I → q.idx) (E : e.P.External)

/-- Weight factor on a word. -/
abbrev wtPow := External.tensor fun j => v.wt (a j)

/-- Block of a word. -/
abbrev block := (External.tensor fun j => v.part (a j)) ⊗ₓ E

abbrev canvas := e.canvas I fun j => (v.model (a j)).q.cfg

@[implicit_reducible]
def merge : (s.pow I).p.Model ((s.pow I).X ((q.pow I).point a)) :=
  Model.merge I fun j => v.model (a j)

abbrev mergedSec := e.sec (v.merge I a).q.cfg

/-- Split isomorphism from merged section to tensor of site sections. -/
def split : v.mergedSec I a ≅ₓ v.canvas I a :=
  e.canvasIso I _

variable (A) in
abbrev ampPow (I : Idx) := External.tensor fun _ : I => A

def zip :
    (v.canvas I a ⊗ₓ ampPow A I) ⊗ₓ v.wtPow I a ≅ₓ
      External.tensor fun j => v.part (a j) :=
  ((External.tensorTens _ _).symm.tens (.refl _)).trans
    (External.tensorTens _ _).symm

/-- Slot to install a painted cut. -/
def mount :
    (v.canvas I a ⊗ₓ ampPow A I ⊗ₓ E).Slot (v.block I a E) :=
  ((External.Slot.of (v.zip I a)).tens (.id E)).comp
    (.iso (External.assoc _ _ _).symm)

/-- Slot to install an evaluated cut. -/
def scope :
    (v.mergedSec I a ⊗ₓ ampPow A I ⊗ₓ E).Slot (v.block I a E) :=
  (v.mount I a E).comp ((External.Slot.iso (v.split I a)).tens (.id _))

/-- The realized cut on a single block. -/
def fragment (t : Formula e (s.pow I).cfg (ampPow A I ⊗ₓ E)) : (v.block I a E).Cut :=
  (v.scope I a E).cut (t.eval (v.merge I a).view.hom)

/-! ### Assembly

Use any direct sum decomposition of a piece into the specified parts,
at the finite level. -/

/-- Standard choice of raw piece. -/
abbrev piece (k : Ind) := e.C.pi fun i => (v.part i).fin k

abbrev Split (k : Ind) (Y : e.C.Obj) := Direct Y fun i => (v.part i).fin k

def direct (k : Ind) : v.Split k (v.piece k) := .pi _

variable {Y : e.C.Obj} (k : Ind) (d : v.Split k Y)

def wordDirect :
    Direct ((Obj.tensor fun _ : I => Y) ⊗ₒ E.fin k)
      (fun a => (v.block I a E).fin k) :=
  (Direct.tensor fun _ : I => d).tensRight _

def render (t : Formula e (s.pow I).cfg (ampPow A I ⊗ₓ E)) :
    ((Obj.tensor fun _ : I => Y) ⊗ₒ E.fin k).Cut :=
  (v.wordDirect I E k d).cut fun a => (v.fragment I a E t).fin k

/-! ### Volumes and backing -/

theorem vol_part (i : q.idx) : (v.part i).lim.vol = q.wt i := by
  dsimp only [part, extproj]
  rw [TensorVol.vol_tens, TensorVol.vol_tens, v.vol_amp, mul_one]
  exact v.vol_wt i

theorem vol_block : (v.block I a E).lim.vol = (q.pow I).wt a * E.lim.vol := by
  change ((Obj.tensor (fun j => (v.part (a j)).lim)) ⊗ₒ E.lim).vol = _
  rw [TensorVol.vol_tens, Obj.vol_tensor]
  simp only [vol_part]

theorem vol_canvas : (v.canvas I a).lim.vol = (v.mergedSec I a).lim.vol :=
  (v.split I a).lim.vol_eq.symm

theorem vol_wtPow :
    (v.mergedSec I a).lim.vol * (v.wtPow I a).lim.vol = (q.pow I).wt a := by
  rw [← vol_canvas]
  dsimp only [wtPow, canvas, Engine.canvas, extproj]
  rw [Obj.vol_tensor, Obj.vol_tensor, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => v.vol_wt _

variable [Slot.Core e.C]

open External.Slot in
theorem backed_mount : (v.mount I a E).Backed (v.wtPow I a) :=
  (((backed_of (v.zip I a)).tens (backed_id E)).iso (v.wtPow I a).unitRight).comp_iso _

theorem backed_scope : (v.scope I a E).Backed (v.wtPow I a) := by
  rw [scope, ← External.Slot.iso_refl, ← External.Slot.iso_tens]
  exact (v.backed_mount I a E).comp_iso _

end Snapshot
end OAI.NumberTheory.BSD.C10
