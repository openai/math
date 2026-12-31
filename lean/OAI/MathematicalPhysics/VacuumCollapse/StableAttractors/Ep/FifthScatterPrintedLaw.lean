module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterTruss

-- internal

/-!
# Polarization of a printed singleton (Beam.6, Send.8)

Sharp bounds through printing from an emitting gate to a print-cell
point. Input is one screened bare row. Output helicities are read on
a nominal Eulerian polarization frame. The full tensor also obeys
a rough bound.

`printFrame` has Eulerian argument at epoch zero; `printFrameAt`
shifts the argument for fields at an epoch. Use before pulling back
to centered coordinates. Our print patch is cylinder radius
K^(-z) about the print event (in powers).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

/-- Fixed Eulerian polarization frame at print, epoch zero. -/
def printFrame [Epoch] : ℋ (Port → Canon.PolFrame) := /-impl-/
  fun p =>
    ⟨fun x => (Truss.printStage p 0 x).n,
     fun x => (Truss.printStage p 0 x).e⟩

@[expose] section
variable [Epoch]

def printFrameAt [Cur] (p : Port) (i : ℤ) : Canon.PolFrame where
  e x := (printFrame p).e (x - X.cons (mark i) 0)
  n x := (printFrame p).n (x - X.cons (mark i) 0)

structure PrintTetrad (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4)) (E : ℋ Canon.PolFrame) : Prop where
  n : K.Sym z 0 E.n x
  e : K.Sym z 0 E.e x
  norm : Ev ((duct p i).cov x ⬝ᵥ E.n x = 1)
  null : Ev ((ER.tensor g0 x).bil (E.n x) (E.n x) = 0)
  frame : Ev (∀ a b, (ER.tensor g0 x).bil (E.e x a) (E.e x b) = if a = b then 1 else 0)
  ortho : Ev (∀ a, (duct p i).cov x ⬝ᵥ E.e x a = 0)
  ortho' : Ev (∀ a, (ER.tensor g0 x).bil (E.e x a) (E.n x) = 0)

/-- Leaf point for the collision on the virtual screen of an emitting row. -/
def gateStamp (g : Gate) (k : Addr) (τ : X 4) (d : Addr) (w : X 3) : X 3 :=
  (g.label d).proj.mv (((g.label (g.recipe.row k).out).screen τ).mv w)

structure PrintedTT (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4))
    (g : ℋ Gate) (k : ℋ Addr) (τ : ℋ (X 4)) (u : ℋ (Addr → Profile))
    (c : ℝ) (y : ℋ (ER.Ten ℂ)) : Prop where
  rough : K.Bd (0.003 - c) y
  plus : K.Bd (-c) (Canon.plus ((printFrameAt p i).e x) y)
  minus : K.Bd (-0.91 - c) (Canon.minus ((printFrameAt p i).e x) y)
  plus_lower (hc : c = 0)
      (hu : ∀ d : ℋ Addr, Ev (d ∈ (g.recipe.row k).inputs) →
        Fit (g.consumes d) 0.91 (χ / 4) 0 (u d))
      (hl : ∀ d : ℋ Addr, Ev (d ∈ (g.recipe.row k).inputs) →
        K.Lo 0 (g.readPos u d (gateStamp g k τ d (H.val • (duct p i).labels x)))) :
    K.Lo 0 (Canon.plus ((printFrameAt p i).e x) y)

class PrintedLaw : Prop where
  frame {b : ℋ Bool} {p : ℋ Port} (hp : Ev (board.Prints p b))
      (i : ℋ ℤ) {x : ℋ (X 4)} (hx : K.Bd (-z) (x - event (.print b) i)) :
    PrintTetrad p i x (printFrameAt p i)
  tt {b : ℋ Bool} {p : ℋ Port}
      {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hb : Ev (g.Prints (g.recipe.row k).out b))
      (hp : Ev (g.port (g.recipe.row k).out = p))
      (hc : Ev ((g.recipe.row k).n = 3))
      {τ : ℋ (X 4)} (hs : SingleScreen (χ / 4) g k τ)
      {e : ℋ LF} (he : LFGood (χ / 4) 1.001 e)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c
        (fun d q => Fit (g.consumes d) 0.91 (χ / 4) q (u d)))
      (i : ℋ ℤ)
      {v : ℋ Profile} (hv : Ev (v = K.val ^ (χ / 2) • g.bare e i k u))
      {x : ℋ (X 4)} (hx : K.Bd (-z) (x - event (.print b) i)) :
    PrintedTT p i x g k τ u c
      ((Cell.print b i).response e ((Cell.print b i).slot p) 1 v x)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
