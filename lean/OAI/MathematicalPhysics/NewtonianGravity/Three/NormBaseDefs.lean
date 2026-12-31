module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.SharpDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Normalized base coordinates (§CF.1)

Replace the energy by allowing `j` to vary independently of the spinor.
Then magnify near the center, in `j` and two mass fractions. In these
coordinates the estimates during processing work on fixed size neighborhoods.

We use extended coordinates including the varying parameters. But the
Poisson tensor `NBScale.tensor` does not wedge the energy with a clock
variable (we estimate elapsed times separately). The parameters
(q, weights, energy) are Casimirs. Equivalently work on the ordinary base
leaf embedded by `NBScale.pack` with fixed parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology Symp

structure NBScale (D : Dim) where
  idx : D.Idx
  center : Alpha
  /-- Width in spin. -/
  ell : ℝ
  /-- Width in mass. -/
  ellμ : ℝ
  /-- Width in λ. -/
  dq : ℝ

namespace Dim

/-- Scaled coupling q, normalized data with three offset coordinates, and spinor. -/
abbrev NB (D : Dim) := (ℝ × D.CF) × Spinor D.d

/-- Parameters: scaled coupling q, weights, energy. -/
abbrev NBPar (D : Dim) := ℝ × D.Weights × ℝ

/-- Working phase coordinates, the pair component dimensionless. -/
abbrev NPhase (D : Dim) := D.NB × D.Z

end Dim

/- Shortcut instances: definitionally equal to the canonical structures. -/
namespace FastCore
variable (D : Dim)
cache_core D.CF
cache_core D.NB
cache_core D.NBPar
cache_core D.NPhase
end FastCore

open scoped FastCore

namespace Dim

def baseTensor (D : Dim) (lam : ℝ) : Bivec D.Base :=
  Sharp.prod (lam • (Y.omega _ _).inverse) (canon _).inverse

variable {D : Dim}

namespace NB

variable (p : D.NB)

abbrev q := p.1.1
abbrev data := p.1.2
abbrev spin := p.2
abbrev alpha : Alpha := p.data.1
abbrev beta := p.data.2.1
abbrev X := p.data.X
abbrev T := p.data.T
abbrev node := p.data.scene.node
abbrev moment := p.data.scene.moment

/-- Yaw (Hamiltonian flow of spin `I`). -/
def yaw (θ : ℝ) : D.NB → D.NB :=
  fun x ↦ ((x.q, x.alpha, x.beta,
    fun i ↦ azimuth D.d (-θ) (x.X i), fun i ↦ azimuth D.d (-θ) (x.T i)),
    Spinor.yaw θ x.spin)

def yawField : D.NB :=
  ((0, 0, 0,
    fun i ↦ -OAI.MathematicalPhysics.NewtonianGravity.spin (north D.d) (p.X i),
      fun i ↦ -OAI.MathematicalPhysics.NewtonianGravity.spin (north D.d) (p.T i)),
    (2 : ℝ)⁻¹ • Spinor.halfTurnGen p.spin)

/-- Straight propagation vector field. -/
def straight : D.NB :=
  ((0, 0, 0, p.T, 0), 0)

structure Mem (p : D.NB) : Prop where
  q : p.q = 0
  data : p.data.Mem
  spin : p.spin ≠ 0

end NB

/-- Domain of centers for analytic germs. -/
def nbDom (D : Dim) : Set D.NB := {p | p.Mem}

def dataDom (D : Dim) : Set D.CF := {p | p.Mem}

namespace Symmetry

variable (g : D.Symmetry)

def nb : D.NB →L[ℝ] D.NB :=
  .prodMap 1 g.spinor

def nbPar : D.NBPar →L[ℝ] D.NBPar :=
  .prodMap 1 (.prodMap 1 (g.energy • 1))

end Symmetry
end Dim

namespace NBScale

variable {D : Dim} (s : NBScale D)

/-- Undo offsets. -/
def raw (a : Alpha) : Alpha := s.center + (s.ell * a.1, s.ellμ • a.2)

def offset (a : Alpha) : Alpha :=
  ((a.1 - s.center.1) / s.ell, s.ellμ⁻¹ • (a.2 - s.center.2))

def rawCF (p : D.CF) : D.CF := (s.raw p.1, p.2)
def offsetCF (p : D.CF) : D.CF := (s.offset p.1, p.2)

variable (p : D.NB)

def cf := s.rawCF p.data
def lam : ℝ := s.dq * p.q
def base : D.Base := (s.cf p).base s.idx p.spin
def w : D.Weights := (s.cf p).w
def j : ℝ := (s.cf p).j
def c : ℝ := (s.cf p).c p.spin
def sc : ℝ := (s.w p).M ^ 2 / s.c p
def time : ℝ := (s.w p).M / s.c p ^ 3

def energy : ℝ :=
  s.idx.Ho ((s.w p).mass s.idx) (s.lam p) (s.base p).1 - (s.w p).M * s.c p ^ 2 / 2

def par : D.NBPar := (p.q, s.w p, s.energy p)

def phys (r : D.NBPar) : D.Inputs := D.phys (s.dq * r.1) r.2.1 r.2.2

def inputs : D.Inputs := s.phys (s.par p)

structure Good (p : D.NB) : Prop where
  cf : (s.cf p).Good
  spin : p.spin ≠ 0

def pack (r : D.NBPar) (b : D.Base) : D.NB :=
  ((r.1, s.offsetCF ((s.phys r).cf s.idx b)), b.2)

def tensor : Bivec D.NB :=
  Sharp.push (D.baseTensor (s.lam p)) (fderiv ℝ (s.pack (s.par p)) (s.base p))

/-- Exterior propagation for one triple unit of time, omitting λ prefactor. -/
def propField : D.NB :=
  s.time p • fderiv ℝ (s.pack (s.par p)) (s.base p)
    (Symp.ham (fun _ ↦ Y.omega _ _) (s.idx.Ho ((s.w p).mass s.idx) (s.lam p)) (s.base p).1, 0)

structure Pos : Prop where
  ell : 0 < s.ell
  ellμ : 0 < s.ellμ
  dq : 0 < s.dq

variable {ι : Type}

structure Valid (s : ι → NBScale D) (l : Filter ι) : Prop where
  idx : ∃ I, ∀ᶠ i in l, (s i).idx = I
  center : ∃ a : Alpha, a.Valid ∧ Tendsto (fun i ↦ (s i).center) l (𝓝 a)
  ell : Tendsto (fun i ↦ (s i).ell) l (𝓝 0)
  ellμ : Tendsto (fun i ↦ (s i).ellμ) l (𝓝 0)
  dq : Tendsto (fun i ↦ (s i).dq) l (𝓝 0)
  pos : ∀ᶠ i in l, (s i).Pos

theorem Valid.reindex {s : ι → NBScale D} {l : Filter ι} (h : Valid s l)
    {κ : Type} {u : Filter κ} {r : κ → ι} (hr : Tendsto r u l) :
    Valid (s ∘ r) u where
  idx := h.idx.imp fun _ e => hr.eventually e
  center := h.center.imp fun _ ⟨h, t⟩ => ⟨h, t.comp hr⟩
  ell := h.ell.comp hr
  ellμ := h.ellμ.comp hr
  dq := h.dq.comp hr
  pos := hr.eventually h.pos

end NBScale
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## Evaluation of normalizing scales -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale
open NC
variable {D : Dim} {ι : Type}

/-- Parameters of the normalization. -/
abbrev Record := Alpha × Alpha

def record (s : NBScale D) : Record := (s.center, s.ell, s.ellμ, s.dq)

def ofRecord (I : D.Idx) (r : Record) : NBScale D :=
  ⟨I, r.1, r.2.1, r.2.2.1, r.2.2.2⟩

lemma ofRecord_record (s : NBScale D) :
    ofRecord s.idx s.record = s := rfl

lemma record_ofRecord (I : D.Idx) (r : Record) :
    (ofRecord I r).record = r := rfl

/-- NC supply of all scales used in the normalization.
(The discrete label index in normalization data is eventually constant
in each installation, not part of the operand.) -/
def Precise (C : Ctx ι) (s : ι → NBScale D) : Prop :=
  RunsR .nc C (fun i => (s i).record)

end OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale

/-! ## Choice of normalization scales for a physical installation (§CF) -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

variable {D : Dim}

abbrev Knobs.X (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ k.A

def Knobs.qPhys (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-1 + 10 * k.A)

open Filter Topology

namespace Knobs
variable (k : Knobs)

lemma X_pos (n) : 0 < k.X n := Real.rpow_pos_of_pos (scaleL.pos n) _

lemma one_le_X (n) : 1 ≤ k.X n := Real.one_le_rpow (scaleL.one_le n) (k.lo_pos _).le

lemma tendsto_X : Tendsto k.X atTop atTop := scaleL.tendsto_rpow (k.lo_pos _)

lemma qPhys_pos (n) : 0 < k.qPhys n := Real.rpow_pos_of_pos (scaleL.pos n) _

lemma tendsto_qPhys {k : Knobs} (hk : k.A < 0.1) : Tendsto k.qPhys atTop (𝓝 0) :=
  scaleL.tendsto_zero (by linarith)

end Knobs

namespace Setup

variable (S : Setup D) (j : ℝ) (k : Knobs) (n : ℕ) (s : Setting D)

def nb : NBScale D where
  idx := S.idx
  center := (j, s.mass k n)
  ell := k.X n ^ (-1.001 : ℝ)
  ellμ := k.X n ^ (-1.00101 : ℝ)
  dq := k.X n ^ (-10 : ℝ)

abbrev pack (w : D.Weights) (e : ℝ) : D.Base → D.NB :=
  (S.nb j k n s).pack (k.qPhys n, w, e)

lemma nb_pos : (S.nb j k n s).Pos :=
  ⟨Real.rpow_pos_of_pos (k.X_pos n) _, Real.rpow_pos_of_pos (k.X_pos n) _,
    Real.rpow_pos_of_pos (k.X_pos n) _⟩

lemma dq_mul_qPhys : (S.nb j k n s).dq * k.qPhys n = (scaleL n)⁻¹ := by
  simp only [nb, Knobs.X, Knobs.qPhys, ← Real.rpow_mul (scaleL.pos n).le,
    ← Real.rpow_add (scaleL.pos n)]
  rw [show k.A * -10 + (-1 + 10 * k.A) = -1 by ring, Real.rpow_neg_one]

lemma nb_phys (w : D.Weights) (e : ℝ) :
    (S.nb j k n s).phys (k.qPhys n, w, e) = D.physical n w e := by
  simp only [NBScale.phys, dq_mul_qPhys]

lemma pack_eq (w : D.Weights) (e : ℝ) (b : D.Base) :
    S.pack j k n s w e b =
      ((k.qPhys n, (S.nb j k n s).offsetCF ((D.physical n w e).cf S.idx b)), b.2) := by
  rw [pack, NBScale.pack, nb_phys]; rfl

section
variable {ι : Type} {l : Filter ι} {n : ι → ℕ} {s : ι → Setting D} {S k j}

lemma tendsto_setting_mass (hn : Tendsto n l atTop)
    (hs : ∀ᶠ i in l, (s i).Good S k (n i)) :
    Tendsto (fun i => (s i).mass k (n i)) l (𝓝 S.w.1) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (hs.mono fun _ h => h.mass)
      ((scaleL.tendsto_zero (mul_neg_of_neg_of_pos (by norm_num) (k.lo_pos _))).comp hn)

lemma nb_valid (hj : 0 < j) (hn : Tendsto n l atTop)
    (hs : ∀ᶠ i in l, (s i).Good S k (n i)) :
    NBScale.Valid (fun i => S.nb j k (n i) (s i)) l where
  idx := ⟨_, .of_forall fun _ => rfl⟩
  center := ⟨(j, S.w.1), ⟨hj, S.pos.mu⟩, tendsto_const_nhds.prodMk_nhds (tendsto_setting_mass hn hs)⟩
  ell := (tendsto_rpow_neg_atTop (by norm_num)).comp (k.tendsto_X.comp hn)
  ellμ := (tendsto_rpow_neg_atTop (by norm_num)).comp (k.tendsto_X.comp hn)
  dq := (tendsto_rpow_neg_atTop (by norm_num)).comp (k.tendsto_X.comp hn)
  pos := .of_forall fun _ => nb_pos ..

end

end Setup
end OAI.MathematicalPhysics.NewtonianGravity.Three
