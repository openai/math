module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Current

/-!
# Euclidean-divergence wave energy current

Common algebra used for the gate estimate and for finite propagation. This
is ordinary stress-energy; the nonstandard feature for the gate is
how it is used. At a pinned ray one needs the **equality case** for the
dominant energy condition; also a variable positive definite fiber metric
testing the linearized wave, and the **exact** coefficient-derivative terms
of the divergence as quadratic forms on first jets. All calculations are
in coordinates. In particular, `g` here denotes the *contravariant* metric
(`g a b` = g^{ab}), and is not assumed to be in wave coordinates.
We use plain coordinate divergence (no metric volume factor).

In Aj2.1 of the manuscript, the gate proof uses microlocal wave
estimates. Our gate proof uses a more elementary physical-space energy
argument exploiting the same strict transport damping.

To clarify the link: on a pinned null ray write k for the Hamilton
covector, h = (g k)⁰ > 0, and use coordinate time along the ray.
Let d = ∑ₐ ((∂ₐ g) k)ᵃ. With the pure jet h_jet = (0, k ⊗ v)
and linearized first-order source F(k,v), the formulas below give

    rawbulk / (2 h²) = B'(v,v) + 2 B(v, Lv) ,
    Lv = [F(k,v) + (d + h')v] / (2 h) .

Indeed k'ₐ = - (∂ₐ g)(k,k) / (2 h) accounts for the trace term
of `dStressCoeff`. Thus strict negativity on nonzero pure jets is
just an ODE Lyapunov condition.
L corresponds to the half-density transport generator with weight h
(that is, the level-one choice). To see this, write the usual formal
WKB transport, locally on ray tubes:

    2 h a' + [div(g k)] a = F(k,a) + d a .

Here k is the phase gradient, a the wave amplitude. If J is the slice
Jacobian then div(g k) = h' + h J'/J. The equation for v = √J h a is
v' = Lv. This interpretation isn't needed for the identities below.

The main facts are in `StressAPI` (proved in `StressProof`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-- Hyperbolicity with respect to the time slices. -/
abbrev GoodWave (g : Mat 4 4) := Lorentz g ∧ g 0 0 < 0

/-- Future cone, given the contravariant metric. -/
abbrev waveCone (g : Mat 4 4) := Cone.ofSlice g⁻¹

/-- Chart first jet: value and gradient components. -/
abbrev Jet1 (E : Type) := E × (Fin 4 → E)

/-- Fiber metric on system components; unrelated to the spacetime metric. -/
abbrev Fiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure PosFiber (B : Fiber E) : Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

/-- The first jet of pure characteristic type, with polarization `v`. -/
def pureJet (k : V 4) (v : E) : Jet1 E := (0, fun i => k i • v)

/-- Gradient-part coefficient of the stress current (no symmetrization needed). -/
def stressCoeff (g : Mat 4 4) (a i j : Fin 4) : ℝ :=
  2 * g a i * g 0 j - g 0 a * g i j

/-- Linearization of `stressCoeff`. -/
def dStressCoeff (g dg : Mat 4 4) (a i j : Fin 4) : ℝ :=
  (2 * dg a i * g 0 j + 2 * g a i * dg 0 j) -
    (dg 0 a * g i j + g 0 a * dg i j)

/-- Massive stress current, twice the usual normalization:
`-2 Tᵃ_b nᵇ` for `n=-g⁰·`. `g` denotes the **contravariant** metric matrix. -/
def stress (g : Mat 4 4) (B : Fiber E) (h : Jet1 E) : V 4 := fun a =>
  (∑ i, ∑ j, stressCoeff g a i j * B (h.2 i) (h.2 j)) - g 0 a * B h.1 h.1

/-- Explicit coefficient derivative terms for the `a`-summand of Euclidean divergence,
including the terms differentiating the mass `B h.1 h.1`. -/
def freeTerm (g dg : Mat 4 4) (B dB : Fiber E) (h : Jet1 E) (a : Fin 4) : ℝ :=
  (∑ i, ∑ j,
      (dStressCoeff g dg a i j * B (h.2 i) (h.2 j) +
      stressCoeff g a i j * dB (h.2 i) (h.2 j))) -
    (dg 0 a * B h.1 h.1 + g 0 a * (dB h.1 h.1 + 2 * B (h.2 a) h.1))

def freebulk (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E) (h : Jet1 E) : ℝ :=
  ∑ a, freeTerm g (dg a) B (dB a) h a

/-- Full Euclidean divergence of the stress current, expressed in terms of
first derivatives and the principal part (`source`). -/
def rawbulk (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E) (h : Jet1 E) (source : E) : ℝ :=
  freebulk g dg B dB h + 2 * B (∑ i, g 0 i • h.2 i) source

theorem rawbulk_add (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E) (h : Jet1 E) (source z : E) :
    rawbulk g dg B dB h (source + z) =
      rawbulk g dg B dB h source + 2 * B (∑ i, g 0 i • h.2 i) z := by
  simp only [rawbulk, map_add, mul_add, add_assoc]

private theorem fiber_smul (B : Fiber E) (r : ℝ) (x y : E) :
    B (r • x) (r • y) = r ^ 2 * B x y := by
  simp only [map_smul, smul_apply, smul_eq_mul, sq, mul_assoc]

theorem stress_smul (g : Mat 4 4) (B : Fiber E) (r : ℝ) (h : Jet1 E) :
    stress g B (r • h) = r ^ 2 • stress g B h := by
  funext a
  simp only [stress, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst, fiber_smul,
    smul_eq_mul, ← mul_left_comm (r ^ 2), ← Finset.mul_sum, ← mul_sub]

private theorem freebulk_smul (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E) (r : ℝ) (h : Jet1 E) :
    freebulk g dg B dB (r • h) = r ^ 2 * freebulk g dg B dB h := by
  simp only [freebulk, freeTerm, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst, fiber_smul,
    ← mul_left_comm (r ^ 2), ← Finset.mul_sum, ← mul_add, ← mul_sub]

theorem rawbulk_smul (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E) (r : ℝ) (h : Jet1 E) (source : E) :
    rawbulk g dg B dB (r • h) (r • source) = r ^ 2 * rawbulk g dg B dB h source := by
  simp only [rawbulk, freebulk_smul, Prod.smul_snd, Pi.smul_apply,
    ← smul_comm r, ← Finset.smul_sum, fiber_smul, ← mul_left_comm (r ^ 2), ← mul_add]

theorem contDiffAt_stress {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Mat 4 4} {B : X → Fiber E} {h : X → Jet1 E} {x : X} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g x) (hB : ContDiffAt ℝ n B x) (hh : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ n (fun y => stress (g y) (B y) (h y)) x := by
  unfold stress stressCoeff
  fun_prop

section
variable {X : Type*} [TopologicalSpace X]

theorem continuous_stress {g : X → Mat 4 4} {B : X → Fiber E} {h : X → Jet1 E}
    (hg : Continuous g) (hB : Continuous B) (hh : Continuous h) :
    Continuous (fun y => stress (g y) (B y) (h y)) := by
  unfold stress stressCoeff
  fun_prop

theorem continuous_rawbulk {g : X → Mat 4 4} {dg : X → Fin 4 → Mat 4 4}
    {B : X → Fiber E} {dB : X → Fin 4 → Fiber E} {h : X → Jet1 E} {s : X → E}
    (hg : Continuous g) (hdg : Continuous dg)
    (hB : Continuous B) (hdB : Continuous dB)
    (hh : Continuous h) (hs : Continuous s) :
    Continuous (fun y => rawbulk (g y) (dg y) (B y) (dB y) (h y) (s y)) := by
  unfold rawbulk freebulk freeTerm dStressCoeff stressCoeff
  fun_prop

end

end

/-- Algebraic and differential facts about the stress current. -/
class StressAPI : Prop where
  exists_posFiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ B : Fiber E, PosFiber B

  goodWave_iff {g : Mat 4 4} : GoodWave g ↔ Sliced g⁻¹

  good {g : Mat 4 4} (hg : GoodWave g) : (waveCone g).Good

  /-- Dominant energy condition. -/
  causal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B) (h : Jet1 E) :
    (waveCone g).causal (stress g B h)

  /-- Strict positivity of energy density. -/
  positive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B) {h : Jet1 E} (hn : h ≠ 0) :
    0 < stress g B h 0

  /-- Degeneracy against a null covector forces a pure jet. -/
  null_pure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B) {k : V 4}
    (hnull : bil g k k = 0) (hk : k ≠ 0) {h : Jet1 E} (hzero : k ⬝ᵥ stress g B h = 0) :
    ∃ v, h = pureJet k v

  /-- Current of a pure null jet. -/
  pure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Mat 4 4} (B : Fiber E) {k : V 4} (hnull : bil g k k = 0) (v : E) :
    stress g B (pureJet k v) = (2 * (g *ᵥ k) 0 * B v v) • (g *ᵥ k)

  /-- Euclidean divergence identity. -/
  divergence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 4 → Mat 4 4} {B : V 4 → Fiber E} {u : V 4 → E} {x : V 4}
    (hg : ContDiffAt ℝ 1 g x) (hB : ContDiffAt ℝ 1 B x) (hu : ContDiffAt ℝ 2 u x)
    (hgx : GoodWave (g x)) (hBx : PosFiber (B x)) :
    currentDiv (fun y => stress (g y) (B y) (u y, grad u y)) x =
      rawbulk (g x) (grad g x) (B x) (grad B x) (u x, grad u x) (wavePrincipal (g x) u x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
