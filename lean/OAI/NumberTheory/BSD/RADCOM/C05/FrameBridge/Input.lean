module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Lane
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Width

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge
open OAI.NumberTheory.HeckeWeil.AR Energy Frames Filter PermCharge
open scoped BigOperators Topology

universe u

/-- One instance of the frame theorem's inputs. -/
structure Data where
  /- Energy degree -/
  L : Type u
  [rankLat : RankLat L]
  B : Blocks
  v : Dims B
  d : Deg L (Form v)
  e : Euler v
  /- Input dimension (each half) and probes on two blocks -/
  r : ℕ
  idx : Bool → B
  vec : (i : Bool) → Param r →ₗ[ℝ] (v (idx i) → ℝ)
  /- Lanes -/
  Λ : Type
  [finite : Fintype Λ]
  lanes : OAI.NumberTheory.ShaFiniteness.Blocks L Λ
  lane : LaneData Λ r
  /- Dispersion input -/
  n : ℕ
  X : OAI.NumberTheory.ShaFiniteness.F L

attribute [instance] Data.rankLat Data.finite

namespace Data
variable (A : Data)

def test (i : Bool) (z : Param A.r) : Form A.v :=
  Form.sq A.v (A.idx i) (A.vec i z)

/-- Trace test for one block. -/
def Kr (i : Bool) : Form A.v :=
  (∑ a : Fin A.r, A.test i (Pi.single a 1, 0)) +
    ∑ a : Fin A.r, A.test i (0, Pi.single a 1)

def K : Form A.v := A.Kr false + A.Kr true

def κ (i : Bool) : ℝ := A.B.κ (A.idx i)

def eError (i j : Bool) (z u : Param A.r) : ℝ :=
  A.e (A.test i z) (A.test j u) - A.lane.model (kij A.κ i j) z u

def pooledWidth : ℝ :=
  𝔼 z : Fin A.n → Signs (Fin A.r),
    A.lanes.width A.X (fun k ↦ pooled (A.lane.π k) z)

/-- Basic input conditions at every index. -/
structure Valid : Prop where
  r_pos : 0 < A.r
  idx_inj : Function.Injective A.idx
  good : A.d.EIGood A.e
  total : OAI.NumberTheory.HeckeWeil.AR.total A.L = 1
  weight (k) : A.lane.w k = len (A.lanes.block k)
  reg (k) : A.d.Reg (A.lanes.block k)
  value (i z k) :
    A.lane.w k * A.lane.c z k ≤ (A.test i z).dot (A.d.deg (A.lanes.block k))
  top (i z) :
    (A.test i z).dot (A.d.deg ⊤) ≤ ∑ k, A.lane.w k * A.lane.c z k
  adm : A.d.Adm A.X

/-- Quantitative input conditions (only eventually). -/
structure Bounds (C γ ε : ℝ) : Prop where
  size : OAI.NumberTheory.HeckeWeil.AR.size A.X ≤ C * √A.n
  width : γ * A.n ≤ A.pooledWidth
  clear (z : Signs (Fin A.r)) :
    ∃ Y, dist A.X Y ≤ C ∧ A.lanes.width Y (fun k ↦ single (A.lane.π k) z) = 0
  upper (Y) : A.d.FinReg Y → A.K.dot (A.d.fd Y) ≤ ε * OAI.NumberTheory.HeckeWeil.AR.size Y
  lower : -(ε * √A.n) ≤ A.K.dot (A.d.fd A.X)
  e_error (i j z u) : |A.eError i j z u| ≤ ε * A.lane.errorScale z u

end Data

/-- Asymptotic input. -/
structure Input (l : Filter ℕ) (κ : Bool → ℝ) (A : ℕ → Data) : Prop where
  valid (n) : (A n).Valid
  kappa (n) (i) : (A n).κ i = κ i
  large : Tendsto (fun n ↦ (A n).n) l atTop
  bounds : ∃ (C γ : ℝ) (ε : ℕ → ℝ), 0 < C ∧ 0 < γ ∧
    Tendsto ε l (𝓝 0) ∧ ∀ᶠ n in l, 0 ≤ ε n ∧ (A n).Bounds C γ (ε n)

end OAI.NumberTheory.BSD.RADCOM.FrameBridge
