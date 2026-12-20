module

public import OAI.NumberTheory.BSD.C05.Frame.Studio
public import OAI.NumberTheory.BSD.C05.Frame.Quad
public import OAI.NumberTheory.BSD.C05.Frame.Opening
public import OAI.NumberTheory.BSD.C05.Frame.Change
public import OAI.NumberTheory.BSD.C05.Wdot

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame
open scoped BSD.GFrame.Studio.Fast

open HeckeWeil.AR Filter
open scoped Topology
open Paints

/-- An instance for simultaneous frames. -/
structure Bench extends Studio where
  ι : Type
  Lane : Type
  [fin : Fintype ι]
  [lanes : Fintype Lane]
  w : Lane → ℝ
  w_nonneg : 0 ≤ w
  w_sum : ∑ i, w i = 1
  block : Bool → P.I
  block_injective : Function.Injective block
  true_one : P.k (block true) = 1
  /-- Comparison flags. -/
  p : (Lane → ℝ) → ShaFiniteness.F L
  ok_p v : toStudio.ok (p v)
  size_p v : size (p v) = wnorm w v
  dist_p_le v v' : dist (p v) (p v') ≤ wnorm w (v - v')
  p_smul {a : ℝ} (ha : 0 ≤ a) (v) : p (a • v) = dil a (p v)
  /-- Probe family, one map in each block. -/
  Z (b : Bool) : Pair ι →ₗ[ℝ] (P.axis (block b) → ℝ)
  /-- Bilinear charges. -/
  cxy : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (Lane → ℝ)
  r (b : Bool) : Pair ι → Lane → ℝ
  quad_r b : Quad (r b)
  lower b z v : wdot w (r b z) v ≤ toStudio.D (p v) (P.probe (block b) (Z b z))

attribute [instance] Bench.fin Bench.lanes

namespace Bench

variable (B : Bench)

def κ (b : Bool) : ℝ := B.P.k (B.block b)

def k (b b' : Bool) : ℝ := if b = b' then B.κ b else 0

def c (z : Pair B.ι) : B.Lane → ℝ :=
  B.cxy z.1 z.2

/-- Polar charge. -/
def cp (z u : Pair B.ι) : B.Lane → ℝ :=
  (2 : ℝ)⁻¹ • (B.cxy z.1 u.2 + B.cxy u.1 z.2)

def test (b : Bool) (z : Pair B.ι) : B.P.Swatch :=
  B.P.probe (B.block b) (B.Z b z)

/-- Probe covariance for one block in a standard Gaussian sample. -/
def trace (b : Bool) : B.P.Swatch :=
  av (base B.ι) (B.test b)

/-- Total covariance (two blocks). -/
def K : B.P.Swatch :=
  B.trace false + B.trace true

def errR (b : Bool) (z : Pair B.ι) : B.Lane → ℝ :=
  B.r b z - B.c z

def errE (b b' : Bool) (z u : Pair B.ι) : ℝ :=
  B.e (B.test b z) (B.test b' u) -
    (wdot B.w (B.c z) (B.c u) - B.k b b' * wnorm B.w (B.cp z u) ^ 2)

end Bench

namespace Bench

variable (B : Bench) {j : Type} [Fintype j] (L : Change B.ι j)

/-- Pull back by a separate pair of linear maps. Studio, lanes and
comparison flags unchanged. -/
abbrev pull : Bench :=
  { B with
    ι := j
    fin := inferInstance
    Z := fun b => (B.Z b).comp L.map
    cxy := B.cxy.compl₁₂ L.x L.y
    r := fun b z => B.r b (L.map z)
    quad_r := fun b => (B.quad_r b).comp L.map
    lower := fun b z => B.lower b (L.map z) }

theorem pull_id : B.pull (Change.id B.ι) = B := rfl

theorem pull_pull {k : Type} [Fintype k] (M : Change j k) :
    (B.pull L).pull M = B.pull (L.comp M) := rfl

theorem pull_Z (b) (z : Pair j) : (B.pull L).Z b z = B.Z b (L.map z) := rfl

theorem pull_r (b) (z : Pair j) : (B.pull L).r b z = B.r b (L.map z) := rfl

theorem pull_c (z : Pair j) : (B.pull L).c z = B.c (L.map z) := rfl

theorem pull_cp (z u : Pair j) : (B.pull L).cp z u = B.cp (L.map z) (L.map u) := rfl

theorem pull_test (b) (z : Pair j) : (B.pull L).test b z = B.test b (L.map z) := rfl

theorem pull_errR (b) (z : Pair j) : (B.pull L).errR b z = B.errR b (L.map z) := rfl

theorem pull_errE (b b') (z u : Pair j) :
    (B.pull L).errE b b' z u = B.errE b b' (L.map z) (L.map u) := rfl

end Bench

section Input
variable (B : ℕ → Bench)

/-- Parameters of the two blocks fixed along the sequence.
(The true-block parameter is always 1.) -/
def Parameters : Prop := ∃ k, ∀ n, (B n).κ false = k

structure Approx : Prop where
  errR (b : Bool) (m : ℕ) (s : Pair (Fin m)) :
    Tendsto (fun n => av (cols (B n).ι m) fun F =>
      wnorm (B n).w ((B n).errR b (run F s)) ^ 2) atTop (𝓝 0)
  errE (b b' : Bool) (m : ℕ) (s t : Pair (Fin m)) :
    Tendsto (fun n => av (cols (B n).ι m) fun F =>
      |(B n).errE b b' (run F s) (run F t)|) atTop (𝓝 0)

/-- Gap at a single bench. The initial flag X around which a gap opens
has size bounded by C times the scale, and is nearly optimal for
covariance degree on this scale (since covariance slope will be small). -/
def Bench.HasOpening (A : Bench) (δ C ε : ℝ) : Prop :=
  ∃ R > 0, ∃ X : ShaFiniteness.F A.L, A.toStudio.ok X ∧ size X ≤ C * R ∧
    -ε * R ≤ A.toStudio.D X A.K ∧ Opening A.toStudio.ok A.p A.c X R δ C

/-- Hypotheses for frame extraction, in addition to those built into `Bench`. -/
structure Inputs : Prop where
  params : Parameters B
  approx : Approx B
  second : ∀ᶠ n in atTop, ∀ i : (B n).Lane,
    av (base (B n).ι) (fun z => (B n).c z i ^ 2) ≤ 4
  slope : Tendsto (fun n => size ((B n).toStudio.G (B n).K)) atTop (𝓝 0)
  gap : ∃ δ > 0, ∃ C > 0, ∀ ε > 0, ∀ᶠ n in atTop, (B n).HasOpening δ C ε

end Input

/-!
## Statistics for frame extraction

At a state we transport comparison flags through grading. The pairing
defect is nonnegative and can only increase with further gradings.
-/

namespace Bench

variable (B : Bench)

def energy : ℝ :=
  av (base B.ι) fun z => wnorm B.w (B.c z) ^ 2

/-- Moment of even order 2k. -/
def moment (k : ℕ) : ℝ :=
  av (base B.ι) fun z => ∑ i, B.w i * B.c z i ^ (2*k)

variable (s : B.State)

/-- Transported comparison flag. -/
def pc (v : B.Lane → ℝ) : s.F :=
  s.push (B.p v)

def defect (v w : B.Lane → ℝ) : ℝ :=
  pair (B.pc s v) (B.pc s w) - wdot B.w v w

def gain : ℝ :=
  av (base B.ι) fun z => B.defect s (B.c z) (-B.c z)

def residue : ℝ :=
  av (base B.ι) fun z => s.res (B.pc s (B.c z)) ^ 2

def slope : ℝ := size (s.G B.K)

end Bench

structure Steady (B : ℕ → Bench) (s : ∀ n, (B n).State) : Prop where
  params : Parameters B
  approx : Approx B
  energy : ∃ C, ∀ᶠ n in atTop, (B n).energy ≤ C
  slope : Tendsto (fun n => (B n).slope (s n)) atTop (𝓝 0)

/-- Target for the perturbation/maximization part of the proof.
Positive gain, zero residue, higher moment bounds. -/
structure Flat (B : ℕ → Bench) (s : ∀ n, (B n).State) : Prop extends Steady B s where
  gain : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ (B n).gain (s n)
  residue : Tendsto (fun n => (B n).residue (s n)) atTop (𝓝 0)
  moment : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ᶠ n in atTop, (B n).moment k ≤ C * (8 * (k : ℝ)) ^ (2*k)

variable {B : ℕ → Bench} {s : ∀ n, (B n).State} {j : ℕ → ℕ}

lemma Parameters.comp (h : Parameters B) (j : ℕ → ℕ) :
    Parameters (fun n => B (j n)) :=
  h.imp fun _ hk n => hk (j n)

lemma Approx.comp (h : Approx B) (hj : Tendsto j atTop atTop) :
    Approx (fun n => B (j n)) where
  errR b m a := (h.errR b m a).comp hj
  errE b b' m a t := (h.errE b b' m a t).comp hj

lemma Steady.comp (h : Steady B s) (hj : Tendsto j atTop atTop) :
    Steady (fun n => B (j n)) (fun n => s (j n)) where
  params := h.params.comp j
  approx := h.approx.comp hj
  energy := h.energy.imp fun _ hC => hj.eventually hC
  slope := h.slope.comp hj

lemma Flat.comp (h : Flat B s) (hj : Tendsto j atTop atTop) :
    Flat (fun n => B (j n)) (fun n => s (j n)) where
  toSteady := h.toSteady.comp hj
  gain := h.gain.imp fun _ hδ => ⟨hδ.1, hj.eventually hδ.2⟩
  residue := h.residue.comp hj
  moment := h.moment.imp fun _ hC => ⟨hC.1, fun k hk => hj.eventually (hC.2 k hk)⟩

/-- Given inputs, we can choose a subsequence, reparameterize,
and grade so as to have positive gain and asymptotic centrality
for typical comparison flags, with control of moments. This interface
feeds the covariance calculation.
-/
class ZeroResidual : Prop where
  obtain_flat (B : ℕ → Bench) (h : Inputs B) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ A : ∀ i, Setup (B (n i)).ι,
      ∃ s : ∀ i, (B (n i)).State,
        Flat (fun i => (B (n i)).pull (A i).change) s

end OAI.NumberTheory.BSD.GFrame
