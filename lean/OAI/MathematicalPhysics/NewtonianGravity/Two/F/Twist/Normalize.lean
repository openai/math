module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist.Basics
public import OAI.MathematicalPhysics.NewtonianGravity.CConv.Partial

/-!
# The finite normal form and its twist variation (§F.2)

## The normal form

We have a centered planar map and a matrix cocycle over it. In rotation
bases write through degree two:

```
f(v) = Rv + F₂(v)
n(v) = S + n₁(v) + n₂(v)
```

where subscripts indicate homogeneous degree. Seek `q(v)=v+p(v)`
and `E(v)=I+L(v)+H(v)` with p,H quadratic and L linear, such that

```
f(q(v)) = q(Rv)
n(q(v)) E(v) = E(Rv) S (I+|v|² K)
```

through degree two, with K=aI+bJ central. The twist scalar is b.

These are homological equations:

```
p(Rv) - R p(v)       = F₂(v)
L(Rv) - S L(v) S⁻¹  = n₁(v) S⁻¹
H(Rv) - S H(v) S⁻¹  = T(v) - |v|² K
T(v) := [n₂(v)+n₁(p(v))+n₁(v)L(v)] S⁻¹
```

Thus take K=center(avg T).

We define all the formulas on raw jet data (without determinant or
fixed point assumptions). In particular this defines twist for
auxiliary maps not necessarily preserving area. We prove phrasing
"through degree two" by agreement of curves up to little-o of
the squared parameter.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Pair Filter
open scoped ContDiff Topology

noncomputable section

/-- Planar germ and normal cocycle. -/
abbrev Maps := Pair → Pair × End

/-- The raw jet data in physical bases, including a fixed reference frame. -/
structure Data where
  ref : End
  x : Pair
  A : End
  U : Pair → Pair
  B : End
  V : Pair → End
  W : Pair → End

/-- The quadratic term in an unnormalized map. -/
def quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Pair → E) (x v : Pair) : E :=
  bend f x v v

def jet (ref : End) (h : Maps) (x : Pair) : Data :=
  let f := fun y => (h y).1
  let n := fun y => (h y).2
  ⟨ref, x, fderiv ℝ f x, quadratic f x, n x, fderiv ℝ n x, quadratic n x⟩

lemma quadratic_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Pair → E) (x) : Quad (quadratic f x) :=
  quad_bilin (bend f x) Lin.id Lin.id

lemma quadratic_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Pair → E} {x} (h : f =ᶠ[𝓝 x] g) : quadratic f x = quadratic g x := by
  funext v
  rw [quadratic, quadratic, bend, bend, h.fderiv.fderiv_eq]

lemma jet_congr (ref) {h k : Maps} {x} (e : h =ᶠ[𝓝 x] k) :
    jet ref h x = jet ref k x := by
  have e₁ : (fun y => (h y).1) =ᶠ[𝓝 x] fun y => (k y).1 := e.fun_comp Prod.fst
  have e₂ : (fun y => (h y).2) =ᶠ[𝓝 x] fun y => (k y).2 := e.fun_comp Prod.snd
  dsimp only [jet]
  rw [e.eq_of_nhds, e₁.fderiv_eq, quadratic_congr e₁, e₂.fderiv_eq, quadratic_congr e₂]

/-- The open condition on linear parts near our target rotations. -/
structure Regular (ref A B : End) : Prop where
  basisA : BasisOK ref A
  basisB : BasisOK ref B
  apart : Apart (turn A) (turn B)

lemma Regular.eventually {ι : Type*} {l : Filter ι} {a b : ι → End} {ref A B}
    (h : Regular ref A B) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    ∀ᶠ i in l, Regular ref (a i) (b i) := by
  filter_upwards [ha.eventually h.basisA.eventually, hb.eventually h.basisB.eventually,
    h.apart.eventually ((h.basisA.smooth_turn (n := 0)).continuousAt.tendsto.comp ha)
      ((h.basisB.smooth_turn (n := 0)).continuousAt.tendsto.comp hb)] with i h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

namespace Data

variable (j : Data)

def R : End := turn j.A

def S : End := turn j.B

def C : End := frame j.ref j.A

def D : End := frame j.ref j.B

def F₂ (v : Pair) : Pair := adj j.C (j.U (j.C v))

def n₁ (v : Pair) : End := adj j.D * j.V (j.C v) * j.D

def n₂ (v : Pair) : End := adj j.D * j.W (j.C v) * j.D

def p : Pair → Pair := planeSolve j.R j.F₂

def L : Pair → End := linearSolve j.R j.S (fun v => j.n₁ v * adj j.S)

def T (v : Pair) : End := (j.n₁ (j.p v) + j.n₂ v + j.n₁ v * j.L v) * adj j.S

def H : Pair → End := quadSolve j.R j.S j.T

def K : End := center (avg j.T)

def twist : ℝ := im (avg j.T)

def X (v : Pair) : Pair := j.x + j.C (v + j.p v)

def E (v : Pair) : End := j.D * (1 + j.L v + j.H v)

abbrev OK : Prop := Regular j.ref j.A j.B

structure Terms : Prop where
  U : Quad j.U
  V : Lin j.V
  W : Quad j.W

structure Good : Prop extends Regular j.ref j.A j.B, Terms j where
  detA : j.A.det = 1
  detB : j.B.det = 1

namespace Terms

variable {j} (h : j.Terms)
include h

lemma planar : Quad j.F₂ := (h.U.pre _).post (lin_clm _)

lemma linear : Lin j.n₁ :=
  (Lin.right_mul j.D).comp ((Lin.left_mul (adj j.D)).comp (h.V.comp (lin_clm j.C)))

lemma first : Lin (fun v => j.n₁ v * adj j.S) :=
  (Lin.right_mul (adj j.S)).comp h.linear

lemma second : Quad j.n₂ :=
  ((h.W.pre j.C).post (Lin.left_mul (adj j.D))).post (Lin.right_mul j.D)

lemma p : Quad j.p := planeSolve_quad j.R h.planar

lemma L : Lin j.L := linearSolve_lin _ _ h.first

lemma T : Quad j.T :=
  (((h.p.post h.linear).add h.second).add (quad_mul h.linear h.L)).post (Lin.right_mul _)

lemma H : Quad j.H := quadSolve_quad _ _ h.T

lemma X_zero : j.X 0 = j.x := by rw [X, h.p.map_zero, add_zero, map_zero, add_zero]

lemma E_zero : j.E 0 = j.D := by
  rw [E, h.L.map_zero, h.H.map_zero, add_zero, add_zero, mul_one]

end Terms

lemma detR : j.R.det = 1 := turn_det _

lemma detS : j.S.det = 1 := turn_det _

lemma centerK : j.K * j.S = j.S * j.K := center_rot ..

lemma K_eq : j.K = re (avg j.T) • (1 : End) + j.twist • J := rfl

namespace Good

variable {j} (h : j.Good)
include h

lemma detC : j.C.det = 1 := h.basisA.det
lemma detD : j.D.det = 1 := h.basisB.det
lemma intertwineA : j.A * j.C = j.C * j.R := h.basisA.intertwine h.detA
lemma intertwineB : j.B * j.D = j.D * j.S := h.basisB.intertwine h.detB

lemma planar_eq (v : Pair) :
    j.A (j.C (j.p v)) + j.U (j.C v) = j.C (j.p (j.R v)) := by
  have e : j.p (j.R v) - j.R (j.p v) = j.F₂ v :=
    planeSolve_eq h.apart h.planar v
  rw [← mul_apply_pair, h.intertwineA, mul_apply_pair,
    sub_eq_iff_eq_add.mp e, map_add, F₂, ← mul_apply_pair _ (adj j.C),
    mul_adj_cancel h.detC, one_apply_eq_self, add_comm]

lemma first_eq (v : Pair) :
    j.L (j.R v) * j.S = j.n₁ v + j.S * j.L v := by
  have e := linearSolve_eq h.apart h.first v
  rw [← turn, ← turn, ← R, ← S, ← L] at e
  rw [sub_eq_iff_eq_add.mp e, ad, ← add_mul, mul_assoc, adj_mul_cancel j.detS, mul_one]

lemma quad_eq (v : Pair) :
    j.H (j.R v) * j.S + j.S * (radius v • j.K) =
      j.n₁ (j.p v) + j.n₂ v + j.n₁ v * j.L v + j.S * j.H v := by
  have e := quadSolve_eq h.apart h.T v
  rw [← turn, ← turn, ← R, ← S, ← H, ← K] at e
  have comm : j.S * (radius v • j.K) = (radius v • j.K) * j.S := by
    rw [mul_smul_comm, smul_mul_assoc, j.centerK]
  rw [sub_eq_iff_eq_add.mp e, comm, ← add_mul, add_right_comm, sub_add_cancel,
    T, ad, ← add_mul, mul_assoc, adj_mul_cancel j.detS, mul_one]

lemma normal₁ (v : Pair) : j.D * j.n₁ v = j.V (j.C v) * j.D := by
  rw [n₁, ← mul_assoc, ← mul_assoc, mul_adj_cancel h.detD, one_mul]

lemma normal₂ (v : Pair) : j.D * j.n₂ v = j.W (j.C v) * j.D := by
  rw [n₂, ← mul_assoc, ← mul_assoc, mul_adj_cancel h.detD, one_mul]

lemma first_full (v : Pair) :
    j.D * j.L (j.R v) * j.S = j.V (j.C v) * j.D + j.B * (j.D * j.L v) := by
  rw [mul_assoc, h.first_eq, mul_add, h.normal₁, ← mul_assoc, ← h.intertwineB, mul_assoc]

lemma quad_full (v : Pair) :
    j.D * j.H (j.R v) * j.S + j.D * (j.S * (radius v • j.K)) =
      (j.V (j.C (j.p v)) + j.W (j.C v)) * j.D +
        j.V (j.C v) * (j.D * j.L v) + j.B * (j.D * j.H v) := by
  rw [mul_assoc, ← mul_add, h.quad_eq, mul_add, mul_add, mul_add, h.normal₁, h.normal₂,
    add_mul, ← mul_assoc, h.normal₁, mul_assoc, ← mul_assoc j.D j.S, ← h.intertwineB,
    mul_assoc]

end Good
end Data

lemma jet_terms (ref) (h : Maps) (x) : (jet ref h x).Terms :=
  ⟨quadratic_quad _ _, lin_clm _, quadratic_quad _ _⟩

/-! ## Along radial curves -/

namespace Curve

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma parabola (v : Y) : Curve (fun t => t^2 • v) 0 0 v := by
  have hi : Curve (fun t : ℝ => t) 0 1 0 := by simpa using line (1 : ℝ)
  have h := hi.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (line v)
  simpa only [ContinuousLinearMap.lsmul_apply, sq, smul_smul, smul_zero, zero_smul,
    one_smul, zero_add, add_zero] using h

lemma left_mul (M : End) {f : ℝ → End} {x v w}
    (h : Curve f x v w) :
    Curve (fun t => M * f t) (M*x) (M*v) (M*w) :=
  h.clm (ContinuousLinearMap.mul ℝ End M)

end Curve

namespace Data.Terms

variable {j : Data} (h : j.Terms)
include h

lemma chart (v : Pair) :
    Curve (fun t => j.X (t • v)) j.x (j.C v) (j.C (j.p v)) := by
  simpa only [X, h.p.map_smul, add_zero, map_zero, zero_add] using
    (Curve.const j.x).add (((Curve.line v).add (Curve.parabola (j.p v))).clm j.C)

lemma chart_deriv (hd : ContDiffAt ℝ ∞ j.X 0) :
    fderiv ℝ j.X 0 = j.C :=
  ContinuousLinearMap.ext fun v =>
    (((Curve.line v).map hd).unique (h.chart v)).1

lemma frame (v : Pair) :
    Curve (fun t => j.E (t • v)) j.D (j.D * j.L v) (j.D * j.H v) := by
  simpa only [E, h.L.map_smul, h.H.map_smul, add_zero, mul_one, zero_add] using
    (((Curve.const 1).add (Curve.line (j.L v))).add (Curve.parabola (j.H v))).left_mul j.D

omit h in
lemma model (j : Data) (v : Pair) :
    Curve (fun t => j.S * (1 + radius (t • v) • j.K))
      j.S 0 (j.S * (radius v • j.K)) := by
  simpa only [quad_radius.map_smul, smul_eq_mul, smul_smul, zero_add, add_zero, mul_one,
    mul_zero] using ((Curve.const 1).add (Curve.parabola (radius v • j.K))).left_mul j.S

end Data.Terms

/-- The data have the required jets for an actual pair of germs. -/
structure Models (j : Data) (h : Maps) : Prop extends Data.Good j where
  curvePlane {f : ℝ → Pair} {v w} : Curve f j.x v w →
    Curve (fun t => (h (f t)).1) j.x (j.A v) (j.A w + j.U v)
  curveNormal {f : ℝ → Pair} {v w} : Curve f j.x v w →
    Curve (fun t => (h (f t)).2) j.B (j.V v) (j.V w + j.W v)

lemma jet_models {ref} {h : Maps} {x}
    (hs : ContDiffAt ℝ ∞ h x) (hf : (h x).1 = x)
    (ha : (jet ref h x).A.det = 1) (hb : (jet ref h x).B.det = 1)
    (hr : (jet ref h x).OK) :
    Models (jet ref h x) h where
  toRegular := hr
  toTerms := jet_terms ..
  detA := ha
  detB := hb
  curvePlane {f v w} hc := by
    change Curve f x v w at hc
    have e := hc.map hs.fst
    rw [hf] at e
    exact e
  curveNormal hc := hc.map hs.snd

namespace Models

variable {j : Data} {h : Maps} (m : Models j h)
include m

lemma planar (v : Pair) :
    (fun t => (h (j.X (t • v))).1 - j.X (j.R (t • v))) =o[𝓝 (0 : ℝ)] (fun t => t^2) := by
  have e := m.curvePlane (m.chart v)
  rw [m.planar_eq, ← mul_apply_pair, m.intertwineA, mul_apply_pair] at e
  simp only [map_smul]
  exact e.little (m.chart (j.R v))

lemma normal (v : Pair) :
    (fun t => (h (j.X (t • v))).2 * j.E (t • v) -
      j.E (j.R (t • v)) * (j.S * (1 + radius (t • v) • j.K)))
      =o[𝓝 (0 : ℝ)] (fun t => t^2) := by
  have lhs := (m.curveNormal (m.chart v)).mul (m.frame v)
  have rhs := (m.frame (j.R v)).mul (Data.Terms.model j v)
  simp only [mul_zero, add_zero] at rhs
  simp only [m.first_full, m.quad_full, ← m.intertwineB] at rhs
  simp only [map_smul]
  exact lhs.little rhs

end Models

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

/-!
## Smooth convergence through normalization formulas

We use `CConv ∞` throughout. For convenience with the long
sequence of formulas, `CV` uses families indexed by ℕ plus
a limit index. We also use a predicate `Op` for operators
preserving convergence of such families; this keeps the
pointwise homological formulas pointwise.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Pair Filter
open scoped ContDiff Topology

noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p : P}

/-- Index, with `none` for the limit. -/
abbrev Idx := Option ℕ

/-- Smooth convergence at a point. -/
structure CV (p : P) (f : Idx → P → X) : Prop where
  conv : CConv ∞ atTop p (fun n => f (some n)) (f none)

/-- A pointwise operator preserving CV families. -/
structure Op (p : P) (f : Idx → P → X → Y) : Prop where
  app : ∀ {g}, CV p g → CV p (fun i t => f i t (g i t))

namespace CV

variable {f g : Idx → P → X}

lemma const (x : X) : CV p (fun _ _ => x) := ⟨cConv_const tendsto_const_nhds⟩

lemma id (p : P) : CV p (fun _ t => t) := ⟨cConv_id⟩

lemma fst {f : Idx → P → X × Y} (h : CV p f) :
    CV p (fun i t => (f i t).1) := ⟨h.conv.fst⟩

lemma snd {f : Idx → P → X × Y} (h : CV p f) :
    CV p (fun i t => (f i t).2) := ⟨h.conv.snd⟩

lemma prod {g : Idx → P → Y} (hf : CV p f) (hg : CV p g) :
    CV p (fun i t => (f i t, g i t)) := ⟨hf.conv.prodMk hg.conv⟩

lemma add (hf : CV p f) (hg : CV p g) :
    CV p (fun i t => f i t + g i t) := ⟨hf.conv.add hg.conv⟩

lemma sub (hf : CV p f) (hg : CV p g) :
    CV p (fun i t => f i t - g i t) := ⟨hf.conv.sub hg.conv⟩

lemma clm (hf : CV p f) (A : X →L[ℝ] Y) :
    CV p (fun i t => A (f i t)) := ⟨hf.conv.clm A⟩

lemma partialRight {g : Idx → P × X → Y} {z} (hg : CV z g) :
    CV z (fun i t => fderiv ℝ (fun y => g i (t.1, y)) t.2) :=
  ⟨hg.conv.fderiv_right (by decide)⟩

lemma derivRight {g : Idx → P × ℝ → Y} {z} (hg : CV z g) :
    CV z (fun i t => deriv (fun y => g i (t.1, y)) t.2) :=
  ⟨hg.conv.deriv_right (by decide)⟩

variable [FiniteDimensional ℝ P]

lemma smul {a : Idx → P → ℝ} (ha : CV p a) (hf : CV p f) :
    CV p (fun i t => a i t • f i t) := ⟨ha.conv.smul hf.conv⟩

lemma mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {a b : Idx → P → R} (ha : CV p a) (hb : CV p b) :
    CV p (fun i t => a i t * b i t) := ⟨ha.conv.mul hb.conv⟩

lemma mulEnd {a b : Idx → P → End} (ha : CV p a) (hb : CV p b) :
    CV p (fun i t => a i t * b i t) := ha.mul hb

lemma inv {a : Idx → P → ℝ} (ha : CV p a) (h : a none p ≠ 0) :
    CV p (fun i t => (a i t)⁻¹) := ⟨ha.conv.inv h⟩

lemma app {a : Idx → P → X →L[ℝ] Y} (ha : CV p a) (hf : CV p f) :
    CV p (fun i t => a i t (f i t)) := ⟨ha.conv.clm_apply hf.conv⟩

lemma post {g : Idx → X → Y} (hf : CV p f) (hg : CV (f none p) g) :
    CV p (fun i t => g i (f i t)) := ⟨hf.conv.post hg.conv⟩

lemma thru {g : Idx → X → Y} {x} (hf : CV p f) (hg : CV x g) (he : f none p = x) :
    CV p (fun i t => g i (f i t)) := hf.post (he.symm ▸ hg)

lemma lift (hf : CV p f) (g : X → Y)
    (hg : ∀ᶠ x in 𝓝 (f none p), ContDiffAt ℝ ∞ g x) :
    CV p (fun i t => g (f i t)) := ⟨hf.conv.comp_left hg⟩

lemma quadraticOp {x : Idx → P → Pair} {h : Idx → P × Pair → X}
    (hx : CV p x) (hh : CV (p, x none p) h) :
    Op p (fun i t => quadratic (fun y => h i (t, y)) (x i t)) where
  app {g} hg := by
    have hd := ((id p).prod hx).post hh.partialRight.partialRight
    exact ((((const (2 : ℝ)⁻¹).smul hd).app hg).app hg :)

end CV

variable [FiniteDimensional ℝ P]

namespace Op

variable {f : Idx → P → Pair → X} {R S : Idx → P → End}

lemma avgOp (hf : Op p f) : CV p (fun i t => avg (f i t)) :=
  (CV.const (2 : ℝ)⁻¹).smul ((hf.app (CV.const e₁)).add (hf.app (CV.const e₂)))

lemma radialOp (hf : Op p f) : Op p (fun i t => radial (f i t)) :=
  ⟨fun hv => (((hv.clm area).app (hv.clm J)).smul hf.avgOp :)⟩

lemma harmonicOp (hf : Op p f) : Op p (fun i t => harmonic (f i t)) :=
  ⟨fun hv => ((hf.app hv).sub (hf.radialOp.app hv) :)⟩

lemma waveOp {d k : Idx → P → X → X} (hf : Op p f) (hr : CV p R)
    (hd : Op p d) (hk : Op p k) :
    Op p (fun i t => wave (R i t) (d i t) (k i t) (f i t)) :=
  ⟨fun hv => ((hk.app (hf.app hv)).sub
    (hd.app (hk.app (hf.app ((hr.clm adj).app hv)))) :)⟩

private lemma tauCV (hr : CV p R) : CV p (fun i t => tau (R i t)) :=
  hr.lift tau (Eventually.of_forall fun _ => smooth_tau.contDiffAt)

section

variable {f : Idx → P → Pair → Pair}

lemma planeWaveOp {w : Idx → P → ℝ} (hf : Op p f) (hr : CV p R)
    (hw : CV p w) (h : w none p ≠ tr (R none p)) :
    Op p (fun i t => planeWave (R i t) (w i t) (f i t)) := by
  have gap := (hw.sub (hr.clm tr)).inv (sub_ne_zero.mpr h)
  unfold planeWave
  exact hf.waveOp hr ⟨fun hv => ((hr.clm adj).app hv :)⟩ ⟨fun hv => (gap.smul hv :)⟩

lemma planeOp {s} (hf : Op p f) (hr : CV p R) (ha : Apart (R none p) s) :
    Op p (fun i t => planeSolve (R i t) (f i t)) := by
  have h₁ := hf.radialOp.planeWaveOp hr (CV.const 2) ha.r2.symm
  have h₂ := hf.harmonicOp.planeWaveOp hr (tauCV hr) ha.pr
  exact ⟨fun hv => ((h₁.app hv).add (h₂.app hv) :)⟩

end

section

variable {f : Idx → P → Pair → End}

private lemma adOp (hs : CV p S) : Op p (fun i t => ad (S i t)) :=
  ⟨fun hv => ((hs.mulEnd hv).mulEnd (hs.clm adj) :)⟩

lemma matrixWaveOp {w : Idx → P → ℝ} (hf : Op p f) (hr : CV p R) (hs : CV p S)
    (hw : CV p w) (h : w none p ≠ tau (S none p))
    (h₂ : CV p (fun i t => (w i t - 2)⁻¹)) :
    Op p (fun i t => matrixWave (R i t) (S i t) (w i t) (f i t)) := by
  have gap := (hw.sub (tauCV hs)).inv (sub_ne_zero.mpr h)
  unfold matrixWave
  exact hf.waveOp hr (adOp (hs.clm adj))
    ⟨fun hv => ((h₂.smul (hv.clm center)).add (gap.smul (hv.sub (hv.clm center))) :)⟩

lemma linearOp (hf : Op p f) (hr : CV p R) (hs : CV p S)
    (ha : Apart (R none p) (S none p)) :
    Op p (fun i t => linearSolve (R i t) (S i t) (f i t)) :=
  (hf.matrixWaveOp hr hs (hr.clm tr) ha.rq
    (((hr.clm tr).sub (CV.const 2)).inv (sub_ne_zero.mpr ha.r2)) :)

lemma quadOp (hf : Op p f) (hr : CV p R) (hs : CV p S)
    (ha : Apart (R none p) (S none p)) :
    Op p (fun i t => quadSolve (R i t) (S i t) (f i t)) := by
  have h₁ := hf.radialOp.matrixWaveOp hr hs (CV.const 2) ha.q2.symm (CV.const _)
  have h₂ := hf.harmonicOp.matrixWaveOp hr hs (tauCV hr) ha.pq
    (((tauCV hr).sub (CV.const 2)).inv (sub_ne_zero.mpr ha.p2))
  exact ⟨fun hv => ((h₁.app hv).add (h₂.app hv) :)⟩

end
end Op

structure Family (p : P) (j : Idx → P → Data) : Prop where
  ref : ∀ i t, (j i t).ref = (j none p).ref
  ok : (j none p).OK
  x : CV p (fun i t => (j i t).x)
  A : CV p (fun i t => (j i t).A)
  U : Op p (fun i t => (j i t).U)
  B : CV p (fun i t => (j i t).B)
  V : Op p (fun i t => (j i t).V)
  W : Op p (fun i t => (j i t).W)

lemma jet_family {ref} {x : Idx → P → Pair} {h : Idx → P × Pair → Pair × End}
    (hx : CV p x) (hh : CV (p, x none p) h)
    (hr : (jet ref (fun y => h none (p, y)) (x none p)).OK) :
    Family p (fun i t => jet ref (fun y => h i (t, y)) (x i t)) where
  ref _ _ := rfl
  ok := hr
  x := hx
  A := (((CV.id p).prod hx).post hh.fst.partialRight :)
  U := (hx.quadraticOp hh.fst :)
  B := (((CV.id p).prod hx).post hh.snd :)
  V := ⟨fun hv => ((((CV.id p).prod hx).post hh.snd.partialRight).app hv :)⟩
  W := (hx.quadraticOp hh.snd :)

namespace Family

variable {j : Idx → P → Data} (h : Family p j)
include h

lemma angleA : CV p (fun i t => angle (j i t).A) :=
  h.A.lift angle (h.ok.basisA.eventually.mono fun _ hh => hh.smooth_angle)

lemma angleB : CV p (fun i t => angle (j i t).B) :=
  h.B.lift angle (h.ok.basisB.eventually.mono fun _ hh => hh.smooth_angle)

lemma cvR : CV p (fun i t => (j i t).R) :=
  (h.A.lift turn (h.ok.basisA.eventually.mono fun _ hh => hh.smooth_turn) :)

lemma cvS : CV p (fun i t => (j i t).S) :=
  (h.B.lift turn (h.ok.basisB.eventually.mono fun _ hh => hh.smooth_turn) :)

lemma cvC : CV p (fun i t => (j i t).C) := by
  have e : (fun i t => (j i t).C) = fun i t => frame (j none p).ref (j i t).A := by
    funext i t; rw [Data.C, h.ref i t]
  rw [e]
  exact h.A.lift _ (h.ok.basisA.eventually.mono fun _ hh => hh.smooth_frame)

lemma cvD : CV p (fun i t => (j i t).D) := by
  have e : (fun i t => (j i t).D) = fun i t => frame (j none p).ref (j i t).B := by
    funext i t; rw [Data.D, h.ref i t]
  rw [e]
  exact h.B.lift _ (h.ok.basisB.eventually.mono fun _ hh => hh.smooth_frame)

lemma plane : Op p (fun i t => (j i t).F₂) :=
  ⟨fun hv => ((h.cvC.clm adj).app (h.U.app (h.cvC.app hv)) :)⟩

lemma linear : Op p (fun i t => (j i t).n₁) :=
  ⟨fun hv => (((h.cvD.clm adj).mulEnd (h.V.app (h.cvC.app hv))).mulEnd h.cvD :)⟩

lemma quad : Op p (fun i t => (j i t).n₂) :=
  ⟨fun hv => (((h.cvD.clm adj).mulEnd (h.W.app (h.cvC.app hv))).mulEnd h.cvD :)⟩

lemma opP : Op p (fun i t => (j i t).p) :=
  (h.plane.planeOp h.cvR h.ok.apart :)

lemma opL : Op p (fun i t => (j i t).L) := by
  have e : Op p (fun i t v => (j i t).n₁ v * adj (j i t).S) :=
    ⟨fun hv => (h.linear.app hv).mulEnd (h.cvS.clm adj)⟩
  exact (e.linearOp h.cvR h.cvS h.ok.apart :)

lemma opT : Op p (fun i t => (j i t).T) :=
  ⟨fun hv =>
    ((((h.linear.app (h.opP.app hv)).add (h.quad.app hv)).add
      ((h.linear.app hv).mulEnd (h.opL.app hv))).mulEnd (h.cvS.clm adj) :)⟩

lemma opH : Op p (fun i t => (j i t).H) :=
  (h.opT.quadOp h.cvR h.cvS h.ok.apart :)

lemma cvK : CV p (fun i t => (j i t).K) := (h.opT.avgOp.clm center :)

lemma twist : CV p (fun i t => (j i t).twist) := (h.opT.avgOp.clm im :)

lemma opX : Op p (fun i t => (j i t).X) :=
  ⟨fun hv => (h.x.add (h.cvC.app (hv.add (h.opP.app hv))) :)⟩

lemma opE : Op p (fun i t => (j i t).E) :=
  ⟨fun hv => (h.cvD.mulEnd (((CV.const 1).add (h.opL.app hv)).add (h.opH.app hv)) :)⟩

end Family

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

/-!
## Twist variation from a quadratic dial

In a parameter family of germs, start at affine data (affine planar
map, constant normal matrix B). Suppose as parameter s varies the normal
germ is given by varying a dial in the matrix:

```
normal(x+v) = n(s(ℓ(v)+κ area(Pv,v))),
n'(0)=BP.
```

Here ℓ is linear. Compute the first variation of the twist. As the
starting germ is affine, all contributions to the twist are higher
order except for the pure quadratic normal term. Its variation, in
the original basis, is just BP times the quadratic form κ area(Pv,v).
Averaging and taking rotational component in the rotation bases,
the answer is −κ times the product of the two rotational components
of P in those bases.

Rather than differentiating the normalizing formulas and Hessians,
we evaluate coefficients along curves, obtaining variation factors
directly.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Pair Filter
open scoped ContDiff Topology

noncomputable section

/-- The rotational test in frame C. -/
def test (C P : End) : ℝ := im (adj C * P * C)

/-- Condition on the generator and aimed linear parts. -/
structure Aimed (ref P A B : End) : Prop extends Regular ref A B where
  plane : test (frame ref A) P ≠ 0
  normal : test (frame ref B) P ≠ 0

lemma test_continuous (P) : Continuous (fun C => test C P) :=
  im.continuous.comp ((adj.continuous.mul continuous_const).mul continuous_id)

lemma Aimed.eventually {ι : Type*} {l : Filter ι} {a b : ι → End} {ref P A B}
    (h : Aimed ref P A B) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    ∀ᶠ i in l, Aimed ref P (a i) (b i) := by
  have e {M} (hm : BasisOK ref M) (hn : test (frame ref M) P ≠ 0) :
      ∀ᶠ N in 𝓝 M, test (frame ref N) P ≠ 0 :=
    (hm.smooth_frame (n := 0)).continuousAt.eventually
      ((test_continuous P).continuousAt.eventually_ne hn)
  filter_upwards [h.toRegular.eventually ha hb,
    ha.eventually (e h.basisA h.plane), hb.eventually (e h.basisB h.normal)]
    with i h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

def flat (ref : End) (x : Pair) (A B : End) : Data :=
  ⟨ref, x, A, fun _ => 0, B, fun _ => 0, fun _ => 0⟩

lemma flat_p (ref x A B) : (flat ref x A B).p = fun _ => 0 := by
  have e : (flat ref x A B).F₂ = fun _ => 0 := funext fun _ => map_zero _
  rw [Data.p, e, planeSolve_zero]

lemma flat_L (ref x A B) : (flat ref x A B).L = fun _ => 0 := by
  have e (v) : (flat ref x A B).n₁ v = 0 := by
    simp only [Data.n₁, flat, mul_zero, zero_mul]
  simp only [Data.L, e, zero_mul, linearSolve_zero]

private lemma quadratic_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x) {f : Pair → X} {A} (h : fderiv ℝ f = fun _ => A) :
    quadratic f x = fun _ => 0 := by
  funext v
  simp [quadratic, bend, h]

lemma jet_flat (ref) {x c : Pair} {A B : End} {h : Maps}
    (he : h =ᶠ[𝓝 x] fun y => (c + A y, B)) :
    jet ref h x = flat ref x A B := by
  have hd : fderiv ℝ (fun y => c + A y) = fun _ => A :=
    funext fun _ => (A.hasFDerivAt.const_add c).fderiv
  rw [jet_congr ref he]
  dsimp only [jet]
  have h₀ : fderiv ℝ (fun _ : Pair => B) = fun _ => 0 := fderiv_const B
  rw [quadratic_zero x hd, quadratic_zero x h₀, hd, h₀]
  rfl

/-! ### Twist projection -/

/-- First variation in factored form. -/
def Rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → X) (v : X) : Prop :=
  ∃ g, Tendsto g (𝓝 0) (𝓝 v) ∧ ∀ᶠ s in 𝓝 (0 : ℝ), f s = s • g s

namespace Rate

variable {f g : ℝ → End} {v w : End}

lemma add (hf : Rate f v) (hg : Rate g w) :
    Rate (fun s => f s + g s) (v+w) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  exact ⟨_, ha.add hb, (ea.and eb).mono fun _ h => by dsimp only; rw [h.1, h.2, smul_add]⟩

lemma mul_right (hf : Rate f v) (hg : Tendsto g (𝓝 0) (𝓝 w)) :
    Rate (fun s => f s * g s) (v*w) := by
  obtain ⟨a, ha, ea⟩ := hf
  exact ⟨_, ha.mul hg, ea.mono fun _ h => by dsimp only; rw [h, smul_mul_assoc]⟩

lemma mul_left (hf : Rate f v) (hg : Tendsto g (𝓝 0) (𝓝 w)) :
    Rate (fun s => g s * f s) (w*v) := by
  obtain ⟨a, ha, ea⟩ := hf
  exact ⟨_, hg.mul ha, ea.mono fun _ h => by dsimp only; rw [h, mul_smul_comm]⟩

lemma deriv (hf : Rate f v) : HasDerivAt f v 0 := by
  obtain ⟨a, ha, ea⟩ := hf
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (ha.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, ea.filter_mono nhdsWithin_le_nhds] with s hs he
  rw [ea.self_of_nhds, zero_smul, sub_zero, zero_add, he, inv_smul_smul₀ hs]

end Rate

/-- Data tending to a flat jet; normal variations of specified form. -/
structure Response (j : ℝ → Data) (C D S : End) (v w : Pair → End) : Prop where
  tC : Tendsto (fun s => (j s).C) (𝓝 0) (𝓝 C)
  tD : Tendsto (fun s => (j s).D) (𝓝 0) (𝓝 D)
  tS : Tendsto (fun s => (j s).S) (𝓝 0) (𝓝 S)
  p (z) : Tendsto (fun s => (j s).p z) (𝓝 0) (𝓝 0)
  L (z) : Tendsto (fun s => (j s).L z) (𝓝 0) (𝓝 0)
  V {z x} : Tendsto z (𝓝 0) (𝓝 x) → Rate (fun s => (j s).V (z s)) (v x)
  W {z x} : Tendsto z (𝓝 0) (𝓝 x) → Rate (fun s => (j s).W (z s)) (w x)
  v0 : v 0 = 0

namespace Response

variable {j : ℝ → Data} {C D S : End} {v w : Pair → End}
  (r : Response j C D S v w)
include r

private lemma C_apply {z x} (hz : Tendsto z (𝓝 0) (𝓝 x)) :
    Tendsto (fun s => (j s).C (z s)) (𝓝 0) (𝓝 (C x)) :=
  (((continuous_fst.clm_apply continuous_snd).tendsto (C,x)).comp (r.tC.prodMk_nhds hz) :)

lemma n₁ {z x} (hz : Tendsto z (𝓝 0) (𝓝 x)) :
    Rate (fun s => (j s).n₁ (z s)) (adj D * v (C x) * D) :=
  (((r.V (r.C_apply hz)).mul_left ((adj.continuous.tendsto _).comp r.tD)).mul_right r.tD :)

lemma n₂ (x) :
    Rate (fun s => (j s).n₂ x) (adj D * w (C x) * D) := by
  have h := r.W (r.C_apply (tendsto_const_nhds (x := x)))
  exact ((h.mul_left ((adj.continuous.tendsto _).comp r.tD)).mul_right r.tD :)

lemma T (x) :
    Rate (fun s => (j s).T x) (adj D * w (C x) * D * adj S) := by
  have a := r.n₁ (r.p x)
  have b := (r.n₁ (tendsto_const_nhds (x := x))).mul_right (r.L x)
  have h := ((a.add (r.n₂ x)).add b).mul_right ((adj.continuous.tendsto _).comp r.tS)
  rw [map_zero, r.v0, mul_zero, zero_mul, zero_add, mul_zero, add_zero] at h
  exact h

lemma deriv :
    HasDerivAt (fun s => (j s).twist)
      (im (avg (fun x => adj D * w (C x) * D * adj S))) 0 := by
  have h := ((r.T e₁).deriv.add (r.T e₂).deriv).const_smul (2 : ℝ)⁻¹
  exact (im.hasFDerivAt.comp_hasDerivAt 0 h :)

end Response

lemma im_rot (M : End) (φ : ℝ) :
    im (rot φ * M * adj (rot φ)) = im M := by
  rw [← im_center, adj_rot,
    show rot φ = adj (rot (-φ)) from by rw [adj_rot, neg_neg], center_conj, im_center]

lemma avg_area (C P : End) :
    area (P (C e₁)) (C e₁) + area (P (C e₂)) (C e₂) = -2 * test C P := by
  rw [test, ← im_area, mul_apply_pair, mul_apply_pair, area_adj,
    mul_apply_pair, mul_apply_pair, area_adj]

lemma win {B D : End} {φ : ℝ} (hd : D.det = 1)
    (he : B * D = D * rot φ) (C P : End) (κ : ℝ) :
    im (avg (fun x => adj D * ((κ * area (P (C x)) (C x)) • (B * P)) * D *
          adj (rot φ))) = -κ * test C P * test D P := by
  have ee : adj D * B = rot φ * adj D := by
    calc
      _ = adj D * (B * D) * adj D := by
        rw [mul_assoc, mul_assoc, mul_adj_cancel hd, mul_one]
      _ = _ := by rw [he, ← mul_assoc, adj_mul_cancel hd, one_mul]
  have hi : im (adj D * (B * P) * D * adj (rot φ)) = test D P := by
    rw [← mul_assoc, ee, mul_assoc (rot φ), mul_assoc (rot φ), im_rot, test]
  dsimp only [avg]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [← add_smul, ← mul_add, avg_area, map_smul, map_smul, hi, smul_eq_mul, smul_eq_mul]
  ring

/-! ### Variation of the raw normal jet -/

/-- Radial germ formula for the dial variation. -/
def Signal (x : Pair) (h : ℝ → Maps) (n : ℝ → End) (ℓ : Pair →L[ℝ] ℝ)
    (P : End) (κ : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 0, ∀ v : Pair, ∀ᶠ t in 𝓝 (0 : ℝ),
    (h s (x + t • v)).2 =
      n (t * (s * ℓ v) + t^2 * (s * (κ * area (P v) v)))

open scoped FastNormed in
private lemma curved_rate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : Y →L[ℝ] Y →L[ℝ] X) (D : Y →L[ℝ] X)
    {a b : ℝ → Y} {x y} {f} (ha : Tendsto a (𝓝 0) (𝓝 x)) (hb : Tendsto b (𝓝 0) (𝓝 y))
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), f s = D (s • a s) + B (s • b s) (s • b s)) :
    Rate f (D x) := by
  refine ⟨fun s => D (a s) + s • B (b s) (b s), ?_, ?_⟩
  · simpa only [zero_smul, add_zero] using!
      ((D.continuous.tendsto x).comp ha).add (tendsto_id.smul
        (((B.continuous.clm_apply continuous_id).tendsto y).comp hb))
  · filter_upwards [he] with s hs
    rw [hs, map_smul, map_smul, map_smul, smul_apply, smul_add]

namespace Signal

private lemma read {f : Pair → End} {x} (hf : ContDiffAt ℝ ∞ f x)
    {n : ℝ → End} (hn : ContDiffAt ℝ ∞ n 0)
    (v : Pair) (a b : ℝ)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • v) = n (t * a + t^2 * b)) :
    fderiv ℝ f x v = fderiv ℝ n 0 a ∧
      quadratic f x v = fderiv ℝ n 0 b + bend n 0 a a := by
  have hv := (Curve.const x).add (Curve.line v)
  rw [add_zero, zero_add, zero_add] at hv
  have hp := (Curve.line a).add (Curve.parabola b)
  rw [zero_add, add_zero, zero_add] at hp
  have h := (hv.map hf).unique ((hp.map hn).congr (he.mono fun _ ht => ht.symm))
  rw [map_zero, zero_add] at h
  exact h

variable {x : Pair} {h : ℝ → Maps} {n : ℝ → End} {ℓ : Pair →L[ℝ] ℝ}
  {P : End} {κ : ℝ}
  (he : Signal x h n ℓ P κ) (hn : ContDiffAt ℝ ∞ n 0)
  (hh : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (h s) x)
include he hn hh

lemma V (ref) {v y} (hv : Tendsto v (𝓝 0) (𝓝 y)) :
    Rate (fun s => (jet ref (h s) x).V (v s)) (fderiv ℝ n 0 (ℓ y)) := by
  refine ⟨fun s => fderiv ℝ n 0 (ℓ (v s)),
    ((((fderiv ℝ n 0).continuous.comp ℓ.continuous).tendsto y).comp hv :), ?_⟩
  filter_upwards [he, hh] with s hs hd
  exact (read hd.snd hn _ _ _ (hs (v s))).1.trans (map_smul (fderiv ℝ n 0) s _)

lemma W (ref) {v y} (hv : Tendsto v (𝓝 0) (𝓝 y)) :
    Rate (fun s => (jet ref (h s) x).W (v s)) (fderiv ℝ n 0 (κ * area (P y) y)) := by
  exact curved_rate (bend n 0) (fderiv ℝ n 0)
    (((continuous_const.mul ((area.continuous.comp P.continuous).clm_apply
      continuous_id)).tendsto y).comp hv)
    ((ℓ.continuous.tendsto y).comp hv)
    ((he.and hh).mono fun s h' => (read h'.2.snd hn _ _ _ (h'.1 (v s))).2)

end Signal

private lemma CV.limit_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Idx → ℝ → X} {x} (h : CV 0 f) (he : f none 0 = x) :
    Tendsto (f none) (𝓝 0) (𝓝 x) :=
  he ▸ (h.conv.contDiffAt.continuousAt.tendsto)

lemma Family.response {j : ℝ → Data} {ref A B x}
    (hf : Family 0 (fun _ => j)) (hj : j 0 = flat ref x A B)
    {v w : Pair → End}
    (hv : ∀ {z x}, Tendsto z (𝓝 0) (𝓝 x) → Rate (fun s => (j s).V (z s)) (v x))
    (hw : ∀ {z x}, Tendsto z (𝓝 0) (𝓝 x) → Rate (fun s => (j s).W (z s)) (w x))
    (hz : v 0 = 0) :
    Response j (frame ref A) (frame ref B) (turn B) v w where
  tC := hf.cvC.limit_eq (by rw [hj]; rfl)
  tD := hf.cvD.limit_eq (by rw [hj]; rfl)
  tS := hf.cvS.limit_eq (by rw [hj]; rfl)
  p x := (hf.opP.app (CV.const x)).limit_eq (by rw [hj, flat_p])
  L x := (hf.opL.app (CV.const x)).limit_eq (by rw [hj, flat_L])
  V := hv
  W := hw
  v0 := hz

/-- Nonzero first variation along the dial interpolation. -/
lemma variation {ref P A B : End} {κ : ℝ} {ℓ : Pair →L[ℝ] ℝ}
    {x : Pair} {h : ℝ → Maps} {n : ℝ → End}
    (ha : Aimed ref P A B) (hb : B.det = 1) (hk : κ ≠ 0)
    (hs : ∀ᶠ z in 𝓝 (0, x), ContDiffAt ℝ ∞ (fun z => h z.1 z.2) z)
    (hj : jet ref (h 0) x = flat ref x A B)
    (hn : ContDiffAt ℝ ∞ n 0) (hd : HasDerivAt n (B * P) 0)
    (he : Signal x h n ℓ P κ) :
    deriv (fun s => (jet ref (h s) x).twist) 0 ≠ 0 := by
  have hh : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ (h s) x := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hs] with s hc
    exact (hc.comp x (contDiffAt_const.prodMk contDiffAt_id) :)
  have hf := jet_family (ref := ref) (p := (0 : ℝ))
    (h := fun _ z => h z.1 z.2) (CV.const x) ⟨cConv_fixed hs⟩ (by rw [hj]; exact ha.toRegular)
  have eq (a) : fderiv ℝ n 0 a = a • (B * P) := by
    rw [← hd.deriv, deriv, ← map_smul, smul_eq_mul, mul_one]
  have r := hf.response (v := fun y => fderiv ℝ n 0 (ℓ y))
    (w := fun y => (κ * area (P y) y) • (B * P))
    hj (fun hv => he.V hn hh ref hv) (fun hv => by rw [← eq]; exact he.W hn hh ref hv)
    (by rw [map_zero, map_zero])
  rw [r.deriv.deriv, turn, win ha.basisB.det (ha.basisB.intertwine hb)]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk) ha.plane) ha.normal

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist
