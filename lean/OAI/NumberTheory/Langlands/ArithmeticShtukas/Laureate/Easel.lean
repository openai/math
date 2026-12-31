module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Factory
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Reflect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture
public import OAI.NumberTheory.Langlands.Fock.Hotel

/-!
# A wall to play on
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Fock Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S} [W.Sound]
  {Y : Type} {P : Plate K Y}
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {A T : DGCat.{0}} [Stable A] [Stable T] {J : Type}
  {p : J → Price A.triCat} {q : J → Price (Probe.cat ℚ d T).triCat}
  {v : P.graph.Rep A.Obj} {F : Enh A (Probe.cat ℚ d T)}
  {R : Tincture W T}

structure Easel (R : Tincture W T) (v : P.graph.Rep A.Obj) (F : Enh A (Probe.cat ℚ d T)) where
  pic : Print W P (Level σ)
  time : pic.Clock (Press.Tick d)
  frame : Frame (R.probed d) pic (v.post F.h)
  staff : Staff W P
  chain : P.Chain

def Height (R : Tincture W T) (q : J → Price (Probe.cat ℚ d T).triCat) : Prop :=
  ∃ Q, Venue (len _) Q R.enter ∧
    ∃ V : (σ → ℂ) → Price (Probe.cat ℚ d T).triCat,
      Probe.Model d (Probe.eval ℚ d T) Q V ∧
      ∀ i, ∃ z ∈ Probe.upper, ∃ k : ℝ, 0 < k ∧ ∃ θ : ℝ, q i = (V z).scale k θ

namespace Easel

variable (e : Easel R v F)


structure Prime (p : J → Price A.triCat)
    (q : J → Price (Probe.cat ℚ d T).triCat) : Prop where
  reads : (R.time d).Reads
  ticks : e.frame.Ticks (R.time d) e.time
  staff : e.staff.Clear e.pic
  chain : e.chain.Clear e.pic
  height : Height R q
  cured : Cured .full p q v F
  bright : Bright p v.obj

structure Spins (s : Stock.Tandem S) (a : Reel W.wired A.triCat) : Prop where
  lifts : a.Lifts
  wire : ∃ h : ∀ X i, a X (v.obj i) ≅ v.obj (i.lay (W.off X)),
    ∀ ⦃X Y i j⦄ (f : Mor X Y) (g : P.edge i j),
      a.map f (v.map g) ≫ (h Y j).hom =
        (h X i).hom ≫ v.map (e.staff.send e.chain s (W.realize.map f) g)

structure Runs (p : J → Price A.triCat) (a : Stock.Tandem S → Reel W.wired A.triCat) : Prop where
  spins (s) : e.Spins s (a s)
  projects (s i) : (a s).Projects (p i) (len _)
  pair {Q} (h : ∃ j k, 0 < k ∧ ∃ θ, Q = (p j).scale k θ)
    (s : Stock.Exterior S) (g f) :
    (reelDuo (len _) a s.pair Q g f).Pairable

end Easel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
