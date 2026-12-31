module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CartanTetrad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# Slab interface

A single periodic evolution (one side of a door). This file describes
its effective spacetime fields, Cauchy input and actual fields returned,
independent of the weld.

The input (`Slab.Good`) is the periodic closure in Rg2. There is an
auxiliary stress alongside the gas, for closing the conformal equations
(variation: auxiliary stress specified on the *whole slab* as opposed to
using local collars and signed fields). Auxiliary current is conserved
separately since both the gas and the combined stress are conserved.
The realization will replace the gas by waves. See Rf and the modification
using a vector wave for auxiliary matter.

`guard` is a compact region, a thickening of the quiet domain. It contains
all scale zeros modulo periodicity and is free of auxiliary matter.
Its robustness (`Good.step`) enables exact propagation of absence of
auxiliary matter for perturbed metrics. It's also where we recover the
quiet leg from the realized fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed
open CEFE

/-- Effective fields across a slab.

Regular gauges and equations are prescribed with a little time margin.
Support controls involving `guard` are only on `[0,1]`. -/
structure Slab where
  u : V 4 → Raw
  /-- Auxiliary closing stress (covariant, Einstein stress normalization,
  with physical density `Ω² X`). The trace-reversed tensor will play the role
  of a datum in auxiliary wave reduction. -/
  X : V 4 → Mat 4 4
  f : Glow
  guard : Set (V 4)

namespace Slab

def slab : Set (V 4) := {z | z 0 ∈ Icc 0 1}
def margin (δ : ℝ) : Set (V 4) := {z | z 0 ∈ Icc (-δ) (1+δ)}
def periodic {E : Type*} (u : V 4 → E) : Prop :=
  ∀ t, Micro.TPer (fun x => u (tx t x))

variable (s : Slab)

def g : V 4 → Mat 4 4 := (cap s.u).g

def Ω : V 4 → ℝ := (cap s.u).Ω

def e (z : V 4) := (s.u z).cof

def gas (z : V 4) := Render.Gas.tensor (s.g z) (s.f z)

def Y (z : V 4) := current (s.e z) (s.X z)

def gasY (z : V 4) := current (s.e z) (s.gas z)

/-- Auxiliary trace divided by `Ω`. The value zero on scale zeros is OK,
as auxiliary stress vanishes there. -/
def trace (z : V 4) :=
  traceSource (legs (s.u z).A) (s.Y z) / s.Ω z

/-- Pointwise background requirements (used through a margin). -/
structure Solves (n : ℕ) (z : V 4) : Prop where
  cd : ContDiffAt ℝ n s.u z
  cdX : ContDiffAt ℝ n s.X z
  cdGas : ContDiffAt ℝ n s.gas z
  sliced : Sliced (s.g z)
  cof : s.e z = sliceCoframe (s.g z)
  scale (i) : ((s.u z).A i).lam = 0
  spin (i j) :
    pd i (fun x => (s.e x).col j) z + ((s.u z).A i).γ.act ((s.e z).col j) =
      s.e z *ᵥ (fun k => Coord.christ s.g z k i j)
  symm : (s.X z).IsSymm
  radiant : Radiant n s.g s.f z
  field : Exact s.u 0 z (s.Y z + s.gasY z)
  ne : (s.u z).I ≠ 0
  cons : consError (s.u z).I (s.u z).A (s.Y z) (s.trace z) (d₃ (parts s.Y z)) = 0

/-- Effective input to the evolution step. The parameter `δ` is used as
a margin throughout (not necessarily maximal). -/
structure Good (n : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  per : periodic s.u
  perX : periodic s.X
  perF : periodic s.f
  solves {z} : z ∈ margin δ → s.Solves n z
  forbid {z} : z ∈ margin δ → |s.Ω z| ≤ δ → s.X z = 0
  compact : IsCompact s.guard
  sub : s.guard ⊆ slab
  step {z} (g' : V 4 → Mat 4 4) :
    z ∈ s.guard → 0 < z 0 → Sliced (g' z) → dist (s.g z) (g' z) < δ →
    PDE.PastStep g' s.guard z
  safe {z} : z ∈ s.guard → s.X =ᶠ[𝓝 z] 0
  low {t : ℝ} {x : V 3} : t ∈ Icc 0 1 → |s.Ω (tx t x)| ≤ δ →
    ∃ k, tx t (x + Micro.grid k) ∈ s.guard

/-- Macro family. For selection of trace heights; all estimates for the
individual evolution step can take the particular member as given, but
the family gives uniform constants. -/
structure Family (v : ℝ → Slab) (n : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  good {ℓ} : |ℓ| ≤ δ → (v ℓ).Good n δ
  cd {ℓ z} : |ℓ| ≤ δ → z ∈ margin δ →
    ContDiffAt ℝ n (fun p : ℝ × V 4 => (v p.1).u p.2) (ℓ, z)
  cdX {ℓ z} : |ℓ| ≤ δ → z ∈ margin δ →
    ContDiffAt ℝ n (fun p : ℝ × V 4 => (v p.1).X p.2) (ℓ, z)
  cdGas {ℓ z} : |ℓ| ≤ δ → z ∈ margin δ →
    ContDiffAt ℝ n (fun p : ℝ × V 4 => (v p.1).gas p.2) (ℓ, z)
  cdF {ℓ z ξ} : |ℓ| ≤ δ → z ∈ margin δ → ξ ≠ 0 →
    ContDiffAt ℝ n (fun p : ℝ × V 4 × V 3 => (v p.1).f p.2.1 p.2.2) (ℓ, z, ξ)

/-- Cauchy input, after welding. Auxiliary vector field initially
zero in position; `mom` specifies its momentum. -/
structure Bottom where
  sp : V 3 → SplitSp
  mom : V 3 → V 4

/-- Geometric requirements on the Cauchy input. Additional analytic
requirements are imposed separately.

Note: here `sp` means pulled-back fields on the slice, and `mom` is
the **current** in the internal frame. Thus these requirements do not
involve the evolution gauge (choice of temporal components). -/
structure Initial (b : Bottom) (n : ℕ) : Prop where
  cd : ContDiff ℝ n b.sp
  cdMom : ContDiff ℝ n b.mom
  per : Micro.TPer b.sp
  perMom : Micro.TPer b.mom
  norm (x) : (b.sp x).I.dot (b.sp x).I = 0
  cons (x) : SliceCons (rawSpAt b.sp) x (b.mom x)
  zero {x} : tx 0 x ∈ s.guard → b.mom =ᶠ[𝓝 x] 0

def metric (u : V 4 → Split) (z : V 4) :=
  pull (eta 4) (u z).cof

/-- What is needed back from the slab realization for Door assembly.
Only the `guard` region is required. Compare Rg3, Rf9. -/
structure Back (b : Bottom) (k : ℕ) (τ : ℝ) (r : Geometry.Kernel.Scale)
    (u : V 4 → Split) : Prop where
  init (x) : (u (tx 0 x)).spatial = b.sp x
  cd {z} : z ∈ s.guard → ContDiffAt ℝ k u z
  eqn {z} : z ∈ s.guard → resAt u z 0 = 0
  norm {z} : z ∈ s.guard → (u z).I.dot (u z).I = 0
  lowI {z} : z ∈ s.guard → ‖(u z).I - (s.u z).I‖ ≤ τ
  lowU {z} : z ∈ s.guard → ‖(u z).U - (s.u z).A‖ ≤ τ
  coarse {z} : z ∈ s.guard → ‖fderiv ℝ (metric u - s.g) z‖ ≤ r.K
  test {z} : Metric.closedBall z (20 * r.reach) ⊆ s.guard →
    Geometry.Kernel.Test r s.g (metric u) z

/-! ## Dropping regularity and margins -/

variable {s} {n k : ℕ} {δ γ : ℝ} {z : V 4} {v : ℝ → Slab} {b : Bottom}

lemma margin_mono (h : γ ≤ δ) : margin γ ⊆ margin δ :=
  fun _ hz => ⟨(neg_le_neg h).trans hz.1, hz.2.trans (add_le_add le_rfl h)⟩

lemma margin_mem_nhds (h : γ < δ) (hz : z ∈ margin γ) : margin δ ∈ 𝓝 z :=
  ((continuous_apply 0).tendsto z)
    (Icc_mem_nhds ((neg_lt_neg h).trans_le hz.1) (hz.2.trans_lt (by gcongr)))

lemma margin_zero : margin 0 = slab := by simp [margin, slab]

lemma slab_subset_margin (h : 0 ≤ δ) : slab ⊆ margin δ :=
  margin_zero ▸ margin_mono h

lemma Solves.of_le (h : s.Solves n z) (hk : k ≤ n) : s.Solves k z :=
  have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  { h with
    cd := h.cd.of_le hn
    cdX := h.cdX.of_le hn
    cdGas := h.cdGas.of_le hn
    radiant := h.radiant.of_le hk }

lemma Good.mono (h : s.Good n δ) (hk : k ≤ n) (hγ : 0 < γ) (hle : γ ≤ δ) :
    s.Good k γ :=
  { h with
    pos := hγ
    solves := fun hz => (h.solves (margin_mono hle hz)).of_le hk
    forbid := fun hz ho => h.forbid (margin_mono hle hz) (ho.trans hle)
    step := fun g' hz ht hs hd => h.step g' hz ht hs (hd.trans_le hle)
    low := fun ht ho => h.low ht (ho.trans hle) }

lemma Family.mono (h : Family v n δ) (hk : k ≤ n) (hγ : 0 < γ) (hle : γ ≤ δ) :
    Family v k γ :=
  have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  ⟨hγ, fun hℓ => (h.good (hℓ.trans hle)).mono hk hγ hle,
    fun hℓ hz => (h.cd (hℓ.trans hle) (margin_mono hle hz)).of_le hn,
    fun hℓ hz => (h.cdX (hℓ.trans hle) (margin_mono hle hz)).of_le hn,
    fun hℓ hz => (h.cdGas (hℓ.trans hle) (margin_mono hle hz)).of_le hn,
    fun hℓ hz hp => (h.cdF (hℓ.trans hle) (margin_mono hle hz) hp).of_le hn⟩

lemma Initial.of_le (h : s.Initial b n) (hk : k ≤ n) : s.Initial b k :=
  have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  { h with cd := h.cd.of_le hn, cdMom := h.cdMom.of_le hn }

lemma Back.mono {τ τ' : ℝ} {r : Geometry.Kernel.Scale} {u : V 4 → Split}
    (h : s.Back b n τ r u) (hk : k ≤ n) (hle : τ ≤ τ') : s.Back b k τ' r u :=
  { h with
    cd := fun hz => (h.cd hz).of_le (by exact_mod_cast hk)
    lowI := fun hz => (h.lowI hz).trans hle
    lowU := fun hz => (h.lowU hz).trans hle }

end Slab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
