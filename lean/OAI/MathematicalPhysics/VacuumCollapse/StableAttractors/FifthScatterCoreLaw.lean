module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterInsertion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterPrintedLaw

/-!
# Principal rule on unit inputs

Main interface to the geometry.
For link (receipt on an ordinary wire): approximation `Correct` with LF
phase, here at subpower labels; also a separate rule for
printing through a print cell. Applies to `UnitInput` (cost zero) only;
`Normalize` extends to general inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Ep.Prism
open Fifth

variable [Epoch]

/-- Integral with `g.weight` at birth labels (in particular for printing rows). -/
def printAmp [Cur] (g : Gate) (k : Addr) (phase : X 4 → ℝ)
    (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.collision k).scatterWith
    (fun z hv ho => Complex.exp (Complex.I * phase z) * g.weight k z hv ho)
    (g.mismatch k) (u ∘ (g.recipe.row k).leaf)

/-- Principal T integral at receipt labels; optional LF phase increment. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.integralWith [Cur] (g : Gate) (k : Addr) (phase : X 4 → ℝ)
    (u : Addr → X 3 → Amp) : X 3 → Amp :=
  printAmp g k phase u ∘ (g.tx (g.recipe.row k).out).back

/-- Each input at unit cost, also without splitting. -/
def UnitInput (g : ℋ Gate) (k : ℋ Addr) (δ w : ℝ)
    (u : ℋ (Addr → Profile)) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
    Split (g.consumes i) δ 0 (u i) ∧ K.Rapid w 0 (u i)

def Correct (g : ℋ Gate) (k : ℋ Addr) (δ w : ℝ)
    (e : ℋ LF) (j : ℋ ℤ) (phase : ℋ (X 4 → ℝ)) : Prop :=
  ∀ u : ℋ (Addr → Profile), UnitInput g k δ w u →
    ∀ y : ℋ (X 3), K.Bd 0 y →
      K.Bd (-δ - 0.009) ((g.receiver k).read (g.bare e j k u) y -
        g.integralWith k phase (g.reads u) y) ∧
      K.Bd (-δ - 0.018) ((g.receiver k).debris (g.bare e j k u) y)

def centralFactor [Cur] (g : Gate) (a : Addr) (ho : Hel) : ℂ :=
  if a ∈ g.links then (g.tx a).coeff ho else 1

def printPol (E : Canon.PolFrame) (x : X 4) (v : ER.Ten ℂ) : Amp
  | .pos => Canon.plus (E.e x) v
  | .neg => Canon.minus (E.e x) v

/-- Approximation on the print patch. -/
structure PrintCorrect (p : ℋ Port) (i : ℋ ℤ) (x : ℋ (X 4))
    (g : ℋ Gate) (k : ℋ Addr)
    (u : ℋ (Addr → Profile)) (y : ℋ (ER.Ten ℂ)) : Prop where
  rough : K.Bd 0.001 y
  tt :
    ∃ (phase : ℋ (X 4 → ℝ)) (z : ℋ ℂ),
      Ev (Continuous phase) ∧ K.Pays 0.001 phase ∧ K.Mag 0 z ∧
      K.Bd (-0.918) (printPol (printFrameAt p i) x y -
        (z * (K.val ^ (χ / 2) : ℝ)) •
          printAmp g k phase (g.reads u) (H.val • (duct p i).labels x))

structure Weights (g : ℋ Gate) (k : ℋ Addr) : Prop where
  weight (hv : ℋ (Fin (g.recipe.row k).n → Hel)) (ho : ℋ Hel) :
    (View.all K (X 4)).Band 0 0 0 (fun z => g.weight k z hv ho)
  weight_close (hv : ℋ (Fin (g.recipe.row k).n → Hel)) (ho : ℋ Hel) :
    K.Pays (0.0001 * Ep.a) (fun z =>
      g.weight k z hv ho -
      centralFactor g (g.recipe.row k).out ho * (g.collision k).coeff hv ho)
  weight_flip :
    Ev (∀ z i, g.weight k z (fun _ => i) i.flip = 0)
  weight_zero :
    Ev (∀ z (i j : Hel), g.weight k z (fun l => if Far.sign l < 0 then i.flip else i) j = 0)

structure Link (g : ℋ Gate) (k : ℋ Addr) : Prop where
  accuracy {δ d w : ℝ} (h : SharpAt δ d w)
      {e : ℋ LF} (he : Ep.LFGood d 1.001 e) (j : ℋ ℤ) :
    ∃ phase : ℋ (X 4 → ℝ), Ev (Continuous phase) ∧ K.Pays 0.001 phase ∧
      Correct g k δ w e j phase
  exact_phase {δ d w : ℝ} (h : SharpAt δ d w) (j : ℋ ℤ) :
    Correct g k δ w 0 j 0
  insertion (j : ℋ ℤ) {e : ℋ LF} (he : Ep.LFGood 0.001 1.001 e)
      (hs : ∀ x : ℋ (X 4), ¬ K.Bd (-Ep.a) (x - (Ep.sillAt g.addr j).x) → Ev (e x = 0)) :
    ∃ M : ℋ (X 4 → ℝ),
      Ev (Continuous M) ∧ K.Pays 0.001 M ∧
      (∀ z : ℋ (X 4), K.Bd 0 z → Ev (M z = Eikonal.increment g k j e z)) ∧
      ∀ t : ℋ ℝ, K.Bd 0 t → Correct g k 0.95 0.001 (t • e) j (t • M)

class CoreLaw : Prop where
  weight {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys)) :
    Weights g k
  rough {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (ho : Ev ((g.recipe.row k).out ∈ g.links ∨ g.Printing (g.recipe.row k).out))
      {e : ℋ LF} (he : LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {n : ℋ ℤ} (hn : Tone n)
      {u : ℋ (Addr → Profile)}
      (hu : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        K.Rapid (0.051 - a) 0 (u i)) :
    K.Rapid (0.051 - a) (-0.0001) (g.rawBare e j k n u)
  link {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hl : Ev ((g.recipe.row k).out ∈ g.links)) :
    Link g k
  frame {b : ℋ Bool} {p : ℋ Port} (hp : Ev (board.Prints p b))
      (i : ℋ ℤ) {x : ℋ (X 4)} (hx : K.Bd (-z) (x - event (.print b) i)) :
    PrintTetrad p i x (printFrameAt p i) ∧
    (Cell.view (Cell.print b i)).has x ∧ K.Bd 0 (H.val • (duct p i).labels x)
  print {b : ℋ Bool} {p : ℋ Port}
      {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hb : Ev (g.Prints (g.recipe.row k).out b))
      (hp : Ev (g.port (g.recipe.row k).out = p))
      {e : ℋ LF} (he : LFGood (χ / 4) 1.001 e)
      {u : ℋ (Addr → Profile)} (hu : UnitInput g k 0.91 (χ / 4) u)
      (i : ℋ ℤ)
      {x : ℋ (X 4)} (hx : K.Bd (-z) (x - event (.print b) i)) :
    PrintCorrect p i x g k u
      ((Cell.print b i).response e ((Cell.print b i).slot p) 1
        (K.val ^ (χ / 2) • g.bare e i k u) x)

end Ep.Prism

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
