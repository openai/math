module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Stage
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Film

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet

/-- Width to add when unfreezing this trial. -/
def Draw.vertical (t : Draw) : HMat ℕ := t.w.a • HMat.diagId {t.y}

/-- The external factor as a neutral bundle. -/
abbrev Engine.Extern.bundle
    {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {o : Engine T W P} (h : o.Extern) (t : Draw) : W.N.Ob :=
  (o.x t).narrow (h.neutral .singleton)

structure Rig (T : Tower) [T.CoreBridge] (W : Coh) [W.Coords]
    (P : GoodSet) [W.RRegular P] where
  -- parameters
  Y : Tests T W.N
  K : ℝ
  input : C07.Input P Y K
  o : Engine T W P
  furnished : o.Furnished K Y
  -- design
  y : ℕ → Finset ℕ
  draw : ℕ → Draw
  run : Run (y 0) draw
  axes : PhaseV.Axes (y 0)
  insert_axis (j) : y (j+1) = insert (draw j).y (y j)
  -- markers
  q : ℕ → PacketRF W P T.E
  m : ℕ → MarkMap T (W.R P)
  marked (j) : (q j).Marked (y j) (m j)
  armed (j) : Armed K ((q j).vmark (y j) (m j))
  -- unfreeze
  wake : ℕ → HMat ℕ → (W.R P).Arr
  iso (j) : (q j).Iso (y j)
    (((q (j+1)).shift (draw j).vertical).right (furnished.toExtern.bundle (draw j))) (wake j)
  intertwine (j) : (m j).Intertwine (.rat (y j)) (WallDom.rat (y j)).Valid
    (((m (j+1)).shift (draw j).vertical).right (furnished.toExtern.bundle (draw j))) (wake j)

namespace Rig

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)

abbrev marker (j : ℕ) : VMark T .E W P :=
  (r.q j).vmark (r.y j) (r.m j)

/-- Current trial slot, with current axes and width. -/
def arena (j : ℕ) (A : HMat ℕ) (B : Box) (w : ℝ) : Arena T W P :=
  ⟨r.marker j, A, B, w⟩

/-- Updated width. -/
def grow (j : ℕ) (A : HMat ℕ) : HMat ℕ :=
  (r.draw j).vertical + A

/-- Folding back the unfreezing. -/
def fold (j : ℕ) (A : HMat ℕ) (i : SlotV) : W.C.Arr :=
  (W.vertex P i).arr (r.wake j A).inv

def gfold (j : ℕ) (A : HMat ℕ) (B : Box) (w : ℝ) : W.G.Arr :=
  W.η.arr (r.fold j A (.slot B w))

/-- Win kernel for a permanent trial. -/
def runWin (j : ℕ) (A : HMat ℕ) (B : Box) (w : ℝ) (n : ℕ) (e l : ℝ) (i : Fin 4)
    (s : Bool) : W.G.Cut :=
  Nat.rec (motive := fun _ => ℕ → HMat ℕ → W.G.Cut)
    (fun j A => (r.gfold j A B w).map
      (r.o.win (r.arena (j+1) (r.grow j A) B w) (r.draw j) e l i s))
    (fun _ win j A => (r.gfold j A B w).map
      (win (j+1) (r.grow j A) * (r.o.gx (r.draw j)).full))
    n j A

/-- Permanent trial cell. -/
def cell (j : ℕ) (A : HMat ℕ) (B : Box) (w : ℝ) : Cell W.G where
  box := B
  w n := (r.draw (j+n)).w
  ρ := (r.arena j A B w).ρ
  host := (r.arena j A B w).gslot
  gen
    | .clock b => (r.arena j A B w).clk b
    | .success t i s => r.runWin j A B w t.n t.e t.l i s

lemma win_zero (j A B w e l i s) :
    (r.cell j A B w).win ⟨0,e,l⟩ i s = (r.gfold j A B w).map
      (r.o.win (r.arena (j+1) (r.grow j A) B w) (r.draw j) e l i s) := rfl

lemma win_succ (j A B w n e l i s) :
    (r.cell j A B w).win ⟨n+1,e,l⟩ i s = (r.gfold j A B w).map
      ((r.cell (j+1) (r.grow j A) B w).win ⟨n,e,l⟩ i s * (r.o.gx (r.draw j)).full) := rfl

/-- Cell with an extra trial (at epoch zero). -/
def extra (A : HMat ℕ) (B : Box) (w : ℝ) (t : Draw) : Cell W.G where
  box := B
  w n := Nat.casesOn (motive := fun _ => Width) n t.w (r.cell 0 A B w).w
  ρ := (r.cell 0 A B w).ρ * W.r (r.o.x t)
  host := (r.cell 0 A B w).host * r.o.gx t
  gen
    | .clock b => (r.cell 0 A B w).clk b * (r.o.gx t).full
    | .success ⟨0,e,l⟩ i s => r.o.win (r.arena 0 A B w) t e l i s
    | .success ⟨n+1,e,l⟩ i s => (r.cell 0 A B w).win ⟨n,e,l⟩ i s * (r.o.gx t).full

structure Extra (A : HMat ℕ) (t : Draw) : Prop extends t.At (r.y 0) A where
  avoids (j) : Disjoint (r.draw j).supp t.supp

/-- Phase markers, using cell masks and the decoded film. -/
def phase (j : ℕ) (f : Film) (i : Ink) : PhaseV T W P ⊤ where
  toVMark := r.marker j
  intensity := f.intensity i
  proj A B w m := (r.cell j A B w).proj (i.label ⁻¹' m)
  proj_on _ _ _ _ := Cell.proj_on ..

end Rig
end OAI.NumberTheory.BSD.RADCOM.Trials
