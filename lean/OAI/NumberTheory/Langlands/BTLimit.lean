module

public import OAI.NumberTheory.Langlands.BT.Frame
public import OAI.NumberTheory.Langlands.RankLimit

/-!
# Ultralimits of bounded points in BT lattices (definitions)

Built from rank limits on windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {X : I → Type*} {Y : Type*}
  [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
  [Lattice Y] [Ranked Y] [BT Y]

structure BTLimit (U : UFrame I) (o : ∀ i, X i) (c : I → ℝ) (p : Y) where
  win (w : PosReal) : RankLimit U (fun i => BTWin (o i) w) c (BTWin p w)
  layer_win {w a v} (h : Fits w a v) (x) :
    BTWin.layer a v (win w x) = win v (fun i => BTWin.layer a v (x i))

open Filter BT

def BT.StdBound (U : UFrame I) (o x : ∀ i, X i) : Prop :=
  ∃ f : Frame, ∀ᶠ i in U.f, f.Has (o i) (x i)

namespace BTLimit

variable {U : UFrame I} {o : ∀ i, X i} {p : Y} {c : I → ℝ} (t : BTLimit U o c p)

def Reads (x : ∀ i, X i) (y : Y) : Prop :=
  ∀ f : Frame, (∀ᶠ i in U.f, f.Has (o i) (x i)) →
    y = f.make (t.win f.w (fun i => f.view (o i) (x i)))

def lim (x : ∀ i, X i) : Y :=
  letI : Inhabited Y := ⟨p⟩
  Classical.epsilon (t.Reads x)

end BTLimit
end OAI.NumberTheory.Langlands
