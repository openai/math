module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke

/-!
# Single-angle apertures

We specialize the frozen cells of the fast stack solver
to single-angle apertures. Paper III §RD (level elimination).
This file defines geometric data (`SingleAngleGeometry`) and solutions.
Also assumptions, prices and certificates; for the main results
see the files `Return` (`SingleAngleGeometry.Station.slot`) and `Paid` (`SingleAngleGeometry.Paid.bill`).

* At an active position we have an angular character direction of
  this slot. The gates enforce that symbols in use take the same
  value at shifts of current angles in the kernel of that character.
  At an inactive position the gates blank out the whole slot
  (enforce constancy in all the current angles). Thus one can operate different characters on
  different parts of a slot.
* The data include a fixed reference parent deformation.
  The *actual* parent of the frozen slot may differ, but
  only off active apertures.
* Per launch the slip is calculated with a retarded tangent
  solve (instantaneous on Darboux slots); this file uses a smooth,
  masked version on the whole space. The stroke at any point of an
  active aperture gives an intrinsic description.
* Formulas for the pivot and for transmission. Transmission
  includes the whole response to the input stress.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I}

abbrev Venue (I : Type) := AsymptoticVector3 × (I → 𝓡)

/-- Shift supported in the slot. -/
def Score.Here (s : Score w J) (i : Slot J) (a : I → 𝓡) : Prop :=
  ∀ k, s.slot k ≠ i → a k = 0

/-- Gate permits dependence in this slot at this position. -/
def Score.Active (s : Score w J) (i : Slot J) (x : Venue I) : Prop :=
  ∃ a, s.Here i a ∧ x ∉ s.gate i a

abbrev World.pathV (w : World I) (x : Venue I) (f : DifferentialLayer.Vec w.Sym) (t : 𝓡) :=
  A.vec (w.here (t, x)) f

abbrev World.pathM (w : World I) (x : Venue I) (f : DifferentialLayer.Mat3 w.Sym) (t : 𝓡) :=
  A.mat (w.here (t, x)) f

def World.pathF (w : World I) (z : Venue I)
    (F : DifferentialLayer.Defo w.Sym) (t : 𝓡) : DifferentialLayer.Defo 𝓡 :=
  (w.pathM z F.1 t, w.pathM z F.2 t)

/-- Reading skew from a pair. -/
theorem World.path_beta (w : World I) (z : Venue I) (F : DifferentialLayer.Defo w.Sym) (t) :
    w.pathM z (DifferentialLayer.beta F) t = DifferentialLayer.beta (w.pathF z F t) := by
  rw [DifferentialLayer.beta, World.pathM, A.mat_sub,
    A.mat_mul, A.mat_mul, A.mat_transpose, A.mat_transpose]
  rfl

/-! ## Geometry and formulas -/

/-- Single-angle slot geometry. -/
structure SingleAngleGeometry (w : World I) where
  /-- Distinguished coordinate with unit character coefficient. -/
  tick : I
  /-- Effective frequency covector. -/
  k : DifferentialLayer.Vec w.Sym
  /-- Dual to k. -/
  r : DifferentialLayer.Vec w.Sym
  /-- Reference parent deformation pair. -/
  F : DifferentialLayer.Defo w.Sym
  /-- Masked orthogonal projector off K. -/
  P : DifferentialLayer.Mat3 w.Sym
  /-- Stand-in for beta, small or zero; matches it on tangent pairs. -/
  small : DifferentialLayer.Mat3 w.Sym

namespace SingleAngleGeometry

variable (u : SingleAngleGeometry w)

def cof := u.F.1.adjugate.transpose
def K := u.cof *ᵥ u.k

/-- Inverse Gram on tangent pairs (at active apertures). -/
def L := u.cof.transpose * u.P * u.cof

def drift := u.L * u.small

def d := w.daAngle u.tick
def avg : w.Sym →+ w.Sym := A.avg u.tick
def anti := w.anti u.tick

/-! ### Retarded tangent solver

Sets y = L (g − small ∫y). U is fundamental for the integral state. -/

open Filter

def advance (f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym)
    (X) := 1 + (f X).map A.prim

def fund (f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym) :
    DifferentialLayer.Mat3 w.Sym :=
  limUnder atTop (fun n => (advance f)^[n] 0)

def Land (f : DifferentialLayer.Mat3 w.Sym → DifferentialLayer.Mat3 w.Sym) : Prop :=
  Tendsto (fun n => (advance f)^[n] 0) atTop (nhds (fund f))

def U := fund (fun X => - (u.drift * X))
def V := fund (fun X => X * u.drift)

/-- Solve the tangent equation on active apertures. -/
def tangent (g : DifferentialLayer.Vec w.Sym) : DifferentialLayer.Vec w.Sym :=
  let a := u.L *ᵥ g
  a - u.drift *ᵥ (u.U *ᵥ (A.prim ∘ (u.V *ᵥ a)))

def pathSolve (x : Venue I) : Stroke.Op := fun g t =>
  let a (s) := w.pathM x u.L s *ᵥ g s
  a t - w.pathM x u.drift t *ᵥ (w.pathM x u.U t *ᵥ
    intervalIntegral w.start t (fun s => w.pathM x u.V s *ᵥ a s))

/-! ### Covector equation

`linear v` is the linear part. In single-angle form the quadratic
term is parallel to k: `quad v v` times k. -/

def linear (v : DifferentialLayer.Vec w.Sym) :=
  DifferentialLayer.gram u.F *ᵥ v + DifferentialLayer.beta u.F *ᵥ (A.prim ∘ v)

def quad (v w' : DifferentialLayer.Vec w.Sym) : w.Sym :=
  (A.prim ∘ (u.d ∘ v)) ⬝ᵥ
    (DifferentialLayer.gram u.F *ᵥ w' + (1 / 2 : ℚ) • (DifferentialLayer.beta u.F *ᵥ (A.prim ∘ w')))

/-! ### Frozen solution from zero-mean launch -/

variable (m : DifferentialLayer.Vec w.Sym)

/-- Slot velocity (relative labels). -/
def v := u.tangent m

/-- Slot increment per ticking (d of v). -/
def n := u.tangent (u.d ∘ m)

/-- Physical version of n. -/
def N := u.F.1 *ᵥ u.n m

def stroke (x : Venue I) : Stroke :=
  ⟨w.pathM x u.F.1, w.pathV x u.k w.start, w.pathV x (u.n m)⟩

/-- Frozen solution: velocity and pressure. -/
def X : DifferentialLayer.State w.Sym :=
  (u.v m, u.anti (u.r ⬝ᵥ (u.linear (u.v m) - m) + u.quad (u.v m) (u.v m)))

/-- Change in deformation. -/
def offset : DifferentialLayer.Defo w.Sym :=
  let H := vecMulVec (A.prim ∘ (u.n m)) u.k
  (u.F.1 * H, u.F.2 * H + vecMulVec (u.N m) u.k)

/-- Elementary stress. -/
def load : DifferentialLayer.Mat3 w.Sym :=
  vecMulVec (u.F.1 *ᵥ u.v m) (u.F.1 *ᵥ u.v m)

/-! ### Pivot and transmission -/

/-- Normal-motion lift for the determinant equation. -/
def lift (t : w.Sym) := u.anti t • u.r

def wave (z : DifferentialLayer.State w.Sym) := z.1 - (u.avg ∘ z.1)

def response (z : DifferentialLayer.State w.Sym) : DifferentialLayer.Vec w.Sym :=
  u.lift z.2 + u.tangent (u.wave z - u.linear (u.lift z.2))

/-- Pivot inverse. -/
def undo (z : DifferentialLayer.State w.Sym) : DifferentialLayer.State w.Sym :=
  let b := (u.avg ∘ z.1) + u.response z
  let a := u.r ⬝ᵥ (u.linear (u.response z) - u.wave z)
  (b, u.avg z.2 + u.anti (a + u.quad b (u.v m) + u.quad (u.v m) b))

def seat (F : DifferentialLayer.Defo w.Sym) : Seat w.Sym :=
  ⟨F, m, u.X m, fun z => (0, u.undo m z)⟩

def echo (S : DifferentialLayer.Mat3 w.Sym) : DifferentialLayer.Vec w.Sym :=
  u.tangent (A.prim ∘ (u.F.1.transpose *ᵥ (S *ᵥ u.K)))

/-- Stress transmission before averaging. -/
def via (S : DifferentialLayer.Mat3 w.Sym) : DifferentialLayer.Mat3 w.Sym :=
  S + DifferentialLayer.odot (u.N m) (u.F.1 *ᵥ u.echo S)

end SingleAngleGeometry

/-! ## Assumptions for single-angle slots -/

namespace SingleAngleGeometry
variable (u : SingleAngleGeometry w) (s : Score w J) (i : Slot J)

/-- Geometry of a single active aperture.
Everything is at one label, one angular position. -/
structure Here (x : Venue I) : Prop where
  character : ∃ h : I → 𝓡, h u.tick = 1 ∧
    (∀ a, s.Here i a → h ⬝ᵥ a = 0 → x ∈ s.gate i a) ∧
    ∀ t ∈ w.U, ∑ j ∈ s.angles i, h j • w.pathV x (s.wave j) t = w.pathV x u.k t
  dual : ∀ t ∈ w.U, w.pathV x u.k t ⬝ᵥ w.pathV x u.r t = 1
  det : ∀ t ∈ w.U, (w.pathM x u.F.1 t).det = 1
  proj : ∀ t ∈ w.U,
    w.pathM x u.P t = Stroke.projector (w.pathV x u.K t)
  small : ∀ t ∈ w.U, ∀ a b : AsymptoticVector3,
    w.pathV x u.k t ⬝ᵥ a = 0 → w.pathV x u.k t ⬝ᵥ b = 0 →
    a ⬝ᵥ (w.pathM x u.small t *ᵥ b) = a ⬝ᵥ (w.pathM x (DifferentialLayer.beta u.F) t *ᵥ b)

/-- Geometry assumptions: all fields through preceding slots. -/
structure Good : Prop where
  tick : s.slot u.tick = i
  k : DifferentialLayer.VPred (s.stack.pref i.castSucc) u.k
  fixed : A.start ∘ u.k = u.k
  r : DifferentialLayer.VPred (s.stack.pref i.castSucc) u.r
  F : DifferentialLayer.DPred (s.stack.pref i.castSucc) u.F
  P : DifferentialLayer.MPred (s.stack.pref i.castSucc) u.P
  small : DifferentialLayer.MPred (s.stack.pref i.castSucc) u.small
  here {x} : x.1 ∈ w.W → s.Active i x → u.Here s i x

/-- Convergence assumption for the tangent solver. Follows immediately when
`small = 0` and also follows from the quantitative hypotheses below. -/
structure Settles : Prop where
  first : Land (fun X => - (u.drift * X))
  second : Land (fun X => X * u.drift)

/-- Standing assumptions for single-angle solves. -/
structure Station : Prop extends u.Good s i where
  ok : s.OK
  settles : u.Settles

/-- Actual deformation: only agrees at active apertures. -/
structure Suits (F : DifferentialLayer.Defo w.Sym) : Prop where
  pref : DifferentialLayer.DPred (s.stack.pref i.castSucc) F
  agree {x} : x.1 ∈ w.W → s.Active i x → ∀ t ∈ w.U,
    w.pathM x F.1 t = w.pathM x u.F.1 t ∧ w.pathM x F.2 t = w.pathM x u.F.2 t

/-- Conditions on a launch (for solving the frozen system; thus
no requirement of independence of time). -/
structure Launch (m : DifferentialLayer.Vec w.Sym) : Prop where
  loc : DifferentialLayer.VPred (s.stack.compactAt i.succ) m
  mean : (s.cell i).avg ∘ m = 0

/-! ### Price assumptions

c = cheap cost
p = possibly more expensive cost charged to the slot.

`Mild` assumes some auxiliary gauges with a possibly better cheap cost.
For instance they may retain dynamic depth information even if
the stock used by the solver is flat.
-/

variable (g : LayerSplice.Stock w.Sym)

/-- Tolerance for the retarded correction in a tangent solve. -/
structure Fine (t : ℝ) : Prop where
  stock : (Stock.OK g)
  pos : 0 < t
  F : (g.columns 0).B u.F.1 t
  P : (g.test 0 0).mat3.B u.P t
  small (j l) : (g.test (2 + LayerSplice.tilt j + LayerSplice.tilt l) 0).B (u.small j l) (-10 * t)
  prim (a b) : 0 ≤ a + b → (g.test a b).Cost (g.test a b) A.prim t

def Mild (c : ℝ) : Prop :=
  u.small = 0 ∨ ∃ g' : LayerSplice.Stock w.Sym, ∃ t ≤ c, u.Fine g' t ∧
    g.m.Cost g'.m id c ∧ g'.v.Cost g.v id c

/-- Geometry prices. Includes primitive operators and angular costs.
This doesn't need assumptions on the full stack gradients. -/
structure Priced (p c : ℝ) : Prop where
  stock : (Stock.OK g)
  pos : 0 < c
  le : c ≤ p
  k : (g.test 0 0).vec.B u.k p
  r (j) : (g.test (-LayerSplice.tilt j) 0).B (u.r j) p
  F : g.F.B u.F c
  P : (g.test 0 0).mat3.B u.P c
  mild : u.Mild g c
  avg (a b) : (g.test a b).Cost (g.test a b) u.avg c
  prim (a b) : 0 ≤ a + b → (g.test a b).Cost (g.test a b) A.prim c
  anti (a b) : (g.test a b).Cost (g.test a b) u.anti p
  d (a b) : (g.test a b).Cost (g.test a b) (fun x => u.d x) p

/-- Launch price: size; angular derivative times carrier covector. -/
structure Cheap (c : ℝ) (m : DifferentialLayer.Vec w.Sym) : Prop where
  base : g.m.B m c
  fast (j) : g.m.B (u.k j • (u.d ∘ m)) c

end SingleAngleGeometry

/-!
## Cup result: solves the single-angle slot

Facts about:
* a cup in use (`SlotFacts`);
* its intrinsic stroke at any position;
* its price certification (`Bill`).
-/

namespace SingleAngleGeometry
variable (u : SingleAngleGeometry w) (s : Score w J) (i : Slot J) (m : DifferentialLayer.Vec w.Sym)

/-- Exact pivot at any actual deformation suiting. -/
structure Fits (F : DifferentialLayer.Defo w.Sym) : Prop where
  child : (s.cell i).fChild F (u.v m) = F + u.offset m
  sigma : (u.seat m F).sigma (s.cell i) = (u.load m).map (s.cell i).avg
  slip : (s.cell i).fSlip F (u.v m) = u.F.1 *ᵥ u.v m
  zero : (s.cell i).fRes F 0 m (u.X m) = 0
  left {z} : DifferentialLayer.SPred (s.stack.pref i.succ) z →
    u.undo m ((s.cell i).pivot F (u.v m) z) = z
  right {z} : DifferentialLayer.SPred (s.stack.pref i.succ) z →
    (s.cell i).pivot F (u.v m) (u.undo m z) = z
  send {S} : DifferentialLayer.MPred (s.stack.pref i.succ) S →
    (u.seat m F).send (s.cell i) S = (u.via m S).map (s.cell i).avg

/-- Slot outputs. -/
structure SlotFacts : Prop where
  X : DifferentialLayer.SPred (s.stack.compactAt i.succ) (u.X m)
  dv : u.d ∘ u.v m = u.n m
  mean : (s.cell i).avg ∘ u.v m = 0
  offset : DifferentialLayer.DPred (s.stack.compactAt i.succ) (u.offset m)
  load : DifferentialLayer.MPred (s.stack.compactAt i.succ) (u.load m)
  fits {F} : u.Suits s i F → u.Fits s i m F
  undo_pref {z} : DifferentialLayer.SPred (s.stack.pref i.succ) z →
    DifferentialLayer.SPred (s.stack.pref i.succ) (u.undo m z)
  undo_loc {z} : DifferentialLayer.SPred (s.stack.compactAt i.succ) z →
    DifferentialLayer.SPred (s.stack.compactAt i.succ) (u.undo m z)
  via_pref {S} : DifferentialLayer.MPred (s.stack.pref i.succ) S →
    DifferentialLayer.MPred (s.stack.pref i.succ) (u.via m S)
  dormant {x t} : x.1 ∈ w.W → ¬ s.Active i x → t ∈ w.U →
    w.pathV x m t = 0 ∧ w.pathV x (u.d ∘ m) t = 0 ∧
      w.pathV x (u.v m) t = 0 ∧ w.pathV x (u.n m) t = 0

/-- Stroke identifications at any active aperture.
No gate condition is needed on m here. -/
structure StrokeFacts (x : Venue I) : Prop where
  good : (u.stroke m x).Good w.U
  solver :
    (u.stroke m x).Solver w.U w.start (w.pathM x u.F.2) (u.pathSolve x)
  n :
    (u.stroke m x).Tangent w.U w.start (w.pathM x u.F.2)
      (w.pathV x (u.d ∘ m)) (u.stroke m x).n
  v :
    (u.stroke m x).Tangent w.U w.start (w.pathM x u.F.2)
      (w.pathV x m) (w.pathV x (u.v m))
  change : ∀ t ∈ w.U,
    w.pathM x (u.offset m).1 t =
      (u.stroke m x).child w.start t - w.pathM x u.F.1 t ∧
    w.pathM x (u.offset m).2 t =
      (u.stroke m x).rate w.start (w.pathM x u.F.2) t - w.pathM x u.F.2 t
  via (S) : ∀ t ∈ w.U,
    w.pathM x (u.via m S) t =
      (u.stroke m x).via (u.pathSolve x) w.start (w.pathM x S) t

/-- Stroke identifications on an aperture with no ticking launch. -/
structure Quiet (x : Venue I) : Prop where
  n : ∀ t ∈ w.U, w.pathV x (u.n m) t = 0
  change : ∀ t ∈ w.U,
    w.pathM x (u.offset m).1 t = 0 ∧ w.pathM x (u.offset m).2 t = 0
  via (S) : ∀ t ∈ w.U, w.pathM x (u.via m S) t = w.pathM x S t

/-- Bill and upshot for fast stack solver. -/
structure Bill (g : LayerSplice.Stock w.Sym) (p c : ℝ) : Prop where
  v : g.v.B (u.v m) (tax c)
  offset : g.dF.B (u.offset m) (tax c)
  load : g.S.B (u.load m) (tax c)
  via : g.S.Cost g.S (u.via m) (tax c)
  undo {z r} :
    DifferentialLayer.SPred (s.stack.pref i.succ) z → (g.res (s.cell i)).B z r →
    g.X.B (u.undo m z) (r + tax p)
  ready {F p' c'} :
    u.Suits s i F → g.F.B F p' → tax p ≤ p' → tax c ≤ c' →
    (u.seat m F).Ready g (s.cell i) (s.stack.compactAt i.succ) p' c'

/-- Composition of transmissions before taking any averages.
Slot k is not included. S is the initial load, at that slot. -/
def reel (a : Slot J → SingleAngleGeometry w) (n : Slot J → DifferentialLayer.Vec w.Sym)
    (k : Slot J) (S : DifferentialLayer.Mat3 w.Sym) : Node J → DifferentialLayer.Mat3 w.Sym :=
  Fin.reverseInduction S (fun i T => if i < k then (a i).via (n i) T else S)

variable {u s i}

theorem Good.self (h : u.Good s i) : u.Suits s i u.F :=
  ⟨h.F, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

end SingleAngleGeometry
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
