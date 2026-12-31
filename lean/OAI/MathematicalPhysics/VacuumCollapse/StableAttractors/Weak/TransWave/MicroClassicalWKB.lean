module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalTransWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalOscillate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# Oscillatory tests for transposed wave equations

Internal tools for propagation and crossing using transposed tests.
The `moment` of an amplitude tests against cosine times the amplitude.
`opMoment` instead applies the operator to this oscillating test; so
it computes the same moment of the source when the equation holds.
`elliptic_substitution` gives the leading moment from the source, with
error estimate, where the symbol does not vanish on the phase gradient.
The integrated-moment `Flight` argument for propagation is independent
of the elliptic argument; both use the WKB operator identity.

Two applications: propagation ([V] I) in `Propagate` and contact
singularity calculation ([V] I4) via `Survey`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est

open Filter Topology MeasureTheory
open scoped ContDiff Real

variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P κ] [Fintype κ]
variable {n : ℕ} {ι A : Type} [Fintype ι]
local notation "E" => X (n + 1)
local notation "V" => (ι → ℝ)

variable {L : TransWave n P ι}
  {U K : Set P} {D S : Set (X (n + 1))}
  {u f : A → 𝒲 (P × X (n + 1) → (ι → ℝ))}
  {p : P}

section
open scoped PD
variable
  {ψ : P × X (n + 1) → ℝ} {α : P × X (n + 1) → (ι → ℝ)}

/-- Stage for oscillatory tests. `p ∈ U`: parameter (for estimates we
take `p ∈ K`, compact subset); `D`: spatial open set. Amplitudes
will be test families supported in the compact set `S ⊆ D`. -/
structure Patch (L : TransWave n P ι) (ψ : P × E → ℝ)
    (U : Set P) (D S : Set E) : Prop where
  openU : IsOpen U
  openD : IsOpen D
  compact : IsCompact S
  sub : S ⊆ D
  a (i j) : COn ⊤ (L.a i j) (U ×ˢ D)
  b (i) : COn ⊤ (L.b i) (U ×ˢ D)
  c : COn ⊤ L.c (U ×ˢ D)
  phase : COn ⊤ ψ (U ×ˢ D)

def grad (ψ : P × E → ℝ) (z : P × E) : E :=
  fun i => pd i (fun y => ψ (z.1, y)) z.2

def ham (L : TransWave n P ι) (ψ : P × E → ℝ) (z : P × E) : ℝ :=
  L.symb z.1 z.2 (grad ψ z)

def osc (ψ : P × E → ℝ) (α : P × E → V) (k t : ℝ) (z : P × E) : V :=
  Real.cos (k * ψ z + t) • α z

/-- Principal-symbol division. -/
def divide (L : TransWave n P ι) (ψ : P × E → ℝ) (α : P × E → V) (z : P × E) : V :=
  (L.ham ψ z)⁻¹ • α z

/-- Unoscillated test operator on an amplitude. -/
def opAmp (L : TransWave n P ι) (α : P × E → V) (z : P × E) : V :=
  L.op z.1 (fun y => α (z.1, y)) z.2

/-- Hamilton velocity, the ξ gradient of the symbol. -/
def vel (L : TransWave n P ι) (p : P) (x ξ : E) : E :=
  ∑ i, ∑ j, L.a i j (p, x) • (ξ i • axis E j + ξ j • axis E i)

/-- Lower-order transport coefficient. -/
def lower (L : TransWave n P ι) (ψ : P × E → ℝ) (z : P × E) : V →L[ℝ] V :=
  (∑ i, ∑ j, L.a i j z •
    (pd i (pd j (fun y => ψ (z.1, y))) z.2 • ContinuousLinearMap.id ℝ V)) +
  ∑ i, grad ψ z i • L.b i z

def transport (L : TransWave n P ι) (ψ : P × E → ℝ) (α : P × E → V) (z : P × E) : V :=
  fderiv ℝ (fun y => α (z.1, y)) z.2 (L.vel z.1 z.2 (grad ψ z)) +
  L.lower ψ z (α z)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem grad_tr (z : P × E) :
    Axes.tr (fderiv ℝ (fun y => ψ (z.1, y)) z.2) 1 = grad ψ z := /-impl-/ by
  ext i
  simpa only [Axes.dot_real, one_mul] using!
    Axes.coord_tr (fderiv ℝ (fun y => ψ (z.1, y)) z.2) 1 i

section
variable {F τ W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {Ff : P × F → W} {z : P × F}

theorem difSlice (h : CAt ⊤ Ff z) :
    CAt ⊤ (fun z : P × F => fderiv ℝ (fun y => Ff (z.1, y)) z.2) z := /-impl-/ by
  exact h.fderiv_snd le_top

variable [Axes F τ]
theorem pdSlice (h : CAt ⊤ Ff z) (i : τ) :
    CAt ⊤ (fun z : P × F => pd i (fun y => Ff (z.1, y)) z.2) z := /-impl-/
  (difSlice h).clm_apply contDiffAt_const

theorem ppSlice (h : CAt ⊤ Ff z) (i j : τ) :
    CAt ⊤ (fun z : P × F => pd i (pd j (fun y => Ff (z.1, y))) z.2) z := /-impl-/
  pdSlice (pdSlice h j) i
end

theorem grad_smooth {z : P × E} (h : CAt ⊤ ψ z) : CAt ⊤ (grad ψ) z := /-impl-/ by
  unfold grad
  est
  exact pdSlice h _

theorem Patch.ham_smooth (h : L.Patch ψ U D S) :
    COn ⊤ (L.ham ψ) (U ×ˢ D) := /-impl-/ by
  intro z hz
  have := grad_smooth (h.phase z hz)
  have ha := h.a
  unfold ham symb
  est

theorem Patch.vel_smooth (h : L.Patch ψ U D S) :
    COn ⊤ (fun z => L.vel z.1 z.2 (grad ψ z)) (U ×ˢ D) := /-impl-/ by
  intro z hz
  have := grad_smooth (h.phase z hz)
  have ha := h.a
  unfold vel
  est

theorem Patch.lower_smooth (h : L.Patch ψ U D S) :
    COn ⊤ (L.lower ψ) (U ×ˢ D) := /-impl-/ by
  intro z hz
  have := grad_smooth (h.phase z hz)
  have ha := h.a
  have hb := h.b
  unfold lower
  est
  exact ppSlice (h.phase z hz) _ _

theorem amp_of_supp (hU : IsOpen U) (hS : IsCompact S)
    (hs : COn ⊤ α (U ×ˢ S))
    (hz : ∀ p ∈ U, ∀ x, x ∉ S → α (p, x) = 0) :
    TestFamily U S α := /-impl-/ by
  refine ⟨?_, S, hS, subset_rfl, fun p hp x h => by_contra fun hn => h (hz _ hp _ hn)⟩
  rintro ⟨p, x⟩ ⟨hp, -⟩
  by_cases h : x ∈ S
  · exact hs _ ⟨hp, h⟩
  · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [(hU.prod hS.isClosed.isOpen_compl).mem_nhds
      (show (p, x) ∈ U ×ˢ Sᶜ from ⟨hp, h⟩)]
    exact fun y hy => hz _ hy.1 _ hy.2

theorem amp_zero (h : TestFamily U S α) (hp : p ∈ U) {x} (hx : x ∉ S) :
    α (p, x) = 0 := /-impl-/ by
  obtain ⟨T, -, ht, hT⟩ := h.supp
  exact by_contra fun hn => hx (ht (hT _ hp _ hn))

theorem Patch.divide_amp (h : L.Patch ψ U D S) (hα : TestFamily U S α)
    (hell : ∀ z ∈ U ×ˢ S, L.ham ψ z ≠ 0) : TestFamily U S (L.divide ψ α) := /-impl-/ by
  refine amp_of_supp h.openU h.compact (fun z hz => ?_) (fun p hp x hx => ?_)
  · exact ((h.ham_smooth z ⟨hz.1, h.sub hz.2⟩).inv (hell z hz)).smul (hα.smooth z ⟨hz.1, trivial⟩)
  · simp [divide, amp_zero hα hp hx]

theorem Patch.smul_amp (h : L.Patch ψ U D S) (hα : TestFamily U S α)
    {g : P × E → ℝ} (hg : COn ⊤ g (U ×ˢ D)) :
    TestFamily U S (fun z => g z • α z) := /-impl-/ by
  refine amp_of_supp h.openU h.compact (fun z hz => ?_) (fun p hp x hx => ?_)
  · exact (hg z ⟨hz.1, h.sub hz.2⟩).smul (hα.smooth z ⟨hz.1, trivial⟩)
  · simp [amp_zero hα hp hx]

theorem Patch.osc_amp (h : L.Patch ψ U D S) (hα : TestFamily U S α) (k t : ℝ) :
    TestFamily U S (osc ψ α k t) := /-impl-/ by
  apply h.smul_amp hα
  have := h.phase
  intro z hz
  est

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem op_zero (L : TransWave n P ι) {x}
    (hz : (fun y => α (p, y)) =ᶠ[𝓝 x] fun _ => 0) : L.opAmp α (p, x) = 0 := /-impl-/ by
  have hs i : pd i (fun y => α (p, y)) =ᶠ[𝓝 x] fun _ => 0 :=
    (pd_congr_ev i hz).trans (Eventually.of_forall fun _ => pd_const ..)
  simp [opAmp, op, fun i j => pd_congr i (hs j), fun i => (hs i).eq_of_nhds, hz.eq_of_nhds]

theorem Patch.amp_vanish (h : L.Patch ψ U D S) (hα : TestFamily U S α)
    (hp : p ∈ U) {x} (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, α (p, y) = 0 := /-impl-/ by
  exact eventually_of_mem (h.compact.isClosed.isOpen_compl.mem_nhds hx) fun _ => amp_zero hα hp

theorem Patch.op_amp (h : L.Patch ψ U D S) (hα : TestFamily U S α) :
    TestFamily U S (L.opAmp α) := /-impl-/ by
  refine amp_of_supp h.openU h.compact (fun z hz => ?_) (fun p hp x hx =>
    op_zero L (h.amp_vanish hα hp hx))
  have hzD : z ∈ U ×ˢ D := ⟨hz.1, h.sub hz.2⟩
  have ha := h.a
  have hb := h.b
  have hc := h.c
  have ha' := hα.smooth z ⟨hz.1, trivial⟩
  unfold opAmp op
  est
  · exact ppSlice ha' _ _
  · exact pdSlice ha' _

theorem Patch.transport_amp (h : L.Patch ψ U D S) (hα : TestFamily U S α) :
    TestFamily U S (L.transport ψ α) := /-impl-/ by
  refine amp_of_supp h.openU h.compact (fun z hz => ?_) (fun p hp x hx => ?_)
  · have hzD : z ∈ U ×ˢ D := ⟨hz.1, h.sub hz.2⟩
    have ha := hα.smooth z ⟨hz.1, trivial⟩
    exact ((difSlice ha).clm_apply (h.vel_smooth z hzD)).add
      ((h.lower_smooth z hzD).clm_apply ha)
  · have hz : (fun y => α (p, y)) =ᶠ[𝓝 x] fun _ => 0 := h.amp_vanish hα hp hx
    simp [transport, hz.fderiv_eq, hz.eq_of_nhds]

-- begin internal

private theorem osc_derivs {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → ℝ} {b : E → G} {x} (hg : CAt ⊤ g x) (hb : CAt ⊤ b x) (k t : ℝ) :
    let W y := Real.cos (k * g y + t) • b y
    let c := Real.cos (k * g x + t)
    let d := Real.cos (k * g x + (t + π / 2))
    (∀ i, pd i W x = c • pd i b x + k • d • pd i g x • b x) ∧
    (∀ i j, pd i (pd j W) x =
      c • pd i (pd j b) x +
      k • d • ((pd i g x • pd j b x + pd j g x • pd i b x) + pd i (pd j g) x • b x) -
      (k ^ 2) • c • pd i g x • pd j g x • b x) := by
  dsimp only
  rw [← add_assoc, Real.cos_add_pi_div_two]
  constructor
  · intro i
    pdiff
    module
  · intro i j
    pdiff
    module

-- end internal

/-- WKB identity: test operator applied to the oscillation. -/
theorem Patch.op_osc (h : L.Patch ψ U D S) (hα : TestFamily U S α)
    (hp : p ∈ U) (k t : ℝ) (x : E) :
    L.opAmp (osc ψ α k t) (p, x) =
      osc ψ (L.opAmp α) k t (p, x) +
      k • osc ψ (L.transport ψ α) k (t + π / 2) (p, x) -
      k ^ 2 • osc ψ (fun z => L.ham ψ z • α z) k t (p, x) := /-impl-/ by
  by_cases hx : x ∈ S
  swap
  · simp [osc,
      amp_zero (h.op_amp (h.osc_amp hα k t)) hp hx, amp_zero (h.op_amp hα) hp hx,
      amp_zero (h.transport_amp hα) hp hx, amp_zero hα hp hx]
  have hs := h.phase (p, x) ⟨hp, h.sub hx⟩
  have ha := hα.smooth (p, x) ⟨hp, trivial⟩
  obtain ⟨e1, e2⟩ := osc_derivs hs.right ha.right k t
  simp only [opAmp, op, osc, e2, e1, transport, lower, vel, ham, symb, grad,
    map_smul, map_sum, map_add,
    add_apply, sum_apply, smul_apply, ContinuousLinearMap.id_apply]
  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, pd]
  simp only [fun i j y (v : V) => smul_comm (L.a i j (p, x)) (Real.cos y) v,
    fun i j (v : V) => smul_comm (L.a i j (p, x)) k v,
    fun i j (v : V) => smul_comm (L.a i j (p, x)) (k ^ 2) v]
  abel

/-! ## Moments -/

def dotPair (v : 𝒲 (E → V)) (b : E → V) : ℝ :=
  wlim (∫ x, v x ⬝ᵥ b x)

def moment (u : A → 𝒲 (P × E → V)) (ψ : P × E → ℝ) (α : P × E → V)
    (k t : ℝ) (a : A) (p : P) : ℝ :=
  dotPair (fun y => u a (p, y)) (fun y => osc ψ α k t (p, y))

def opMoment (L : TransWave n P ι) (u : A → 𝒲 (P × E → V))
    (ψ : P × E → ℝ) (α : P × E → V) (k t : ℝ) (a : A) (p : P) : ℝ :=
  dotPair (fun y => u a (p, y)) (fun y => L.opAmp (osc ψ α k t) (p, y))

-- begin internal

private theorem dotPair_op [DecidableEq ι] (v : 𝒲 (E → V)) :
    dotPair v = fun b => opPair (@v) (fun x => Axes.dotL V (b x)) := by
  funext b
  simp only [dotPair, opPair, Axes.dotL_apply, Axes.dot_pi, dotProduct_comm]

-- end internal

theorem dotPair_action {v : 𝒲 (E → V)} (h : Valid D v) :
    Action D (dotPair v) := /-impl-/ by
  classical
  rw [dotPair_op]
  exact h.opAction.pull (Axes.dotL V)

-- begin internal
-- Pass a balance between two pairs of tests through an action.

private theorem balance {L : (E → V) → ℝ} (h : TestLinear S L)
    {a b c d : E → V} (ha : Test S a) (hb : Test S b) (hc : Test S c) (hd : Test S d)
    {k l : ℝ} (e : ∀ x ∈ S, a x + k • b x = c x + l • d x) :
    L a + k * L b = L c + l * L d := by
  rw [← smul_eq_mul, ← smul_eq_mul l, ← h.smul hb, ← h.smul hd,
    ← h.add ha (hb.const_smul k), ← h.add hc (hd.const_smul l)]
  congr 1; funext x
  by_cases hx : x ∈ S
  · exact e x hx
  have hz {v : E → V} (hv : Test S v) : v x = 0 := not_ne_iff.mp (mt hv.mem hx)
  rw [hz (ha.add (hb.const_smul k)), hz (hc.add (hd.const_smul l))]

-- end internal

variable [FDReal P]

theorem Patch.opMoment_id (h : L.Patch ψ U D S) (hu : PWOn u U D) (hα : TestFamily U S α)
    (hp : p ∈ U) (k t : ℝ) (a : A) :
    L.opMoment u ψ α k t a p =
      moment u ψ (L.opAmp α) k t a p +
      k * moment u ψ (L.transport ψ α) k (t + π / 2) a p -
      k ^ 2 * moment u ψ (fun z => L.ham ψ z • α z) k t a p := /-impl-/ by
  have d := ((dotPair_action (hu.slice a hp)).mono h.sub).toTestLinear
  apply eq_sub_iff_add_eq.mpr
  apply balance d ((h.op_amp (h.osc_amp hα k t)).test hp)
    ((h.osc_amp (h.smul_amp hα h.ham_smooth) k t).test hp)
    ((h.osc_amp (h.op_amp hα) k t).test hp)
    ((h.osc_amp (h.transport_amp hα) k (t + π / 2)).test hp)
  intro x _
  rw [h.op_osc hα hp, sub_add_cancel]

/-! ## Elliptic error bounds: scalar bookkeeping -/

-- begin internal

private theorem seed {k M C g D : ℝ} {m n : ℕ}
    (hg : 0 ≤ g) (hg' : g ≤ D * k ^ n) (h : |M| ≤ C * k ^ m) :
    g * k ^ 2 * |M| ≤ D * C * k ^ (m + 2 + n) := by
  calc
    _ ≤ D * k ^ n * k ^ 2 * (C * k ^ m) := by
      gcongr; exact mul_nonneg (hg.trans hg') (by positivity)
    _ = _ := by ring

private theorem error_bound {k M g A B R Y Z : ℝ} {j : ℕ}
    (hk : 1 ≤ k) (hg : 0 ≤ g) (h : R = Y + k * Z - k ^ 2 * M)
    (hy : g * k ^ 2 * |Y| ≤ A * k ^ j) (hz : g * k ^ 2 * |Z| ≤ B * k ^ j) :
    g * k * |k ^ 2 * M + R| ≤ (A + B) * k ^ j := by
  have hk' := zero_le_one.trans hk
  rw [h, add_sub_cancel, add_mul]
  refine le_trans ?_ (add_le_add hy hz)
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
  rw [abs_mul, abs_of_nonneg hk']
  calc
    _ = g * k * |Y| + g * k ^ 2 * |Z| := by ring
    _ ≤ _ := by gcongr; exact le_self_pow₀ hk (by decide)

private theorem improve {k M g A B R : ℝ} {j : ℕ}
    (hk : 1 ≤ k) (hg : 0 ≤ g)
    (h : g * k * |k ^ 2 * M + R| ≤ A * k ^ (j + 1)) (hR : g * |R| ≤ B) :
    g * k ^ 2 * |M| ≤ (A + B) * k ^ j := by
  have hk' := zero_lt_one.trans_le hk
  have h' : g * |k ^ 2 * M + R| ≤ A * k ^ j := by
    rwa [← mul_le_mul_iff_left₀ hk', mul_right_comm, mul_assoc A, ← pow_succ]
  rw [mul_assoc, show k ^ 2 * |M| = |k ^ 2 * M + R - R| by
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (sq_nonneg k)]]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hg).trans ?_
  rw [mul_add, add_mul]
  exact add_le_add h' (hR.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ g * |R|).trans hR)
    (one_le_pow₀ hk)))

-- end internal

/-! ## Oscillatory moment estimates -/

-- begin internal

omit [FDReal P] in
private theorem amp_dot [DecidableEq ι] (hα : TestFamily U S α) :
    TestFamily U S (fun z => Axes.dotL V (α z)) := by
  refine ⟨fun z hz => (Axes.dotL V).contDiff.comp_contDiffAt z (hα.smooth z hz), ?_⟩
  obtain ⟨T, hT, s, h⟩ := hα.supp
  exact ⟨T, hT, s, fun p hp x hx => h _ hp _ fun he => hx (by rw [he, map_zero])⟩

omit [FDReal P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem moment_op [DecidableEq ι] (k t) (a) :
    moment u ψ α k t a = fun p =>
      seq (opRead .weak (fun y => u a (p, y))
        (fun y => Real.cos (k * ψ (p, y) + t) • Axes.dotL V (α (p, y)))) 0 := by
  funext p
  unfold moment
  rw [dotPair_op]
  simp only [osc, map_smul]
  rfl

-- end internal

theorem moment_bd (hu : PWOn u U D) (hU : IsOpen U) (hD : IsOpen D)
    (cK : IsCompact K) (hK : K ⊆ U) (cS : IsCompact S) (hS : S ⊆ D)
    (hψ : COn ⊤ ψ (U ×ˢ D))
    (w : List κ) :
    ∃ m : ℕ, ∀ α, TestFamily U S α → ∃ C,
      ∀ p ∈ K, ∀ k : ℝ, 1 ≤ k → ∀ t a,
        |pds w (moment u ψ α k t a) p| ≤ C * k ^ m := /-impl-/ by
  classical
  obtain ⟨m, hm⟩ := hu.oscillate_bd (W := ℝ) hU hD .weak cK hK cS hS hψ w
  refine ⟨m, fun α hα => ?_⟩
  obtain ⟨C, hC⟩ := hm (amp_dot hα)
  refine ⟨|C| * 2 ^ m, fun p hp k hk t a => ?_⟩
  rw [moment_op]
  refine le_trans (hC p hp a 0 k t) ?_
  rw [abs_of_nonneg (zero_le_one.trans hk), mul_assoc, ← mul_pow]
  have := zero_le_one.trans hk
  gcongr
  · exact le_abs_self _
  · linarith only [hk]

theorem moment_rapid (hu : PWOn u U D) (hU : IsOpen U) (hD : IsOpen D)
    (cK : IsCompact K) (hK : K ⊆ U) (cS : IsCompact S) (hS : S ⊆ D)
    (hψ : COn ⊤ ψ (U ×ˢ D))
    (hf : ∀ p ∈ K, ∀ x ∈ S, grad ψ (p, x) ≠ 0 ∧ ¬IPWF u p x (grad ψ (p, x)))
    (hα : TestFamily U S α) (w : List κ) (m : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ k : ℝ, 1 ≤ k → ∀ t a,
      k ^ m * |pds w (moment u ψ α k t a) p| ≤ C := /-impl-/ by
  classical
  obtain ⟨C, hC⟩ := hu.oscillate_rapid hU hD .weak cK hK cS hS hψ
    (fun p hp x hx => by dsimp; rw [grad_tr (p, x)]; exact hf _ hp _ hx) w (amp_dot hα) m
  refine ⟨C, fun p hp k hk t a => ?_⟩
  rw [moment_op]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans hk)
      ((le_abs_self k).trans (le_add_of_nonneg_left zero_le_one)) _) (abs_nonneg _))
    (hC p hp a 0 k t)

theorem Patch.moment_smooth (h : L.Patch ψ U D S) (hu : PWOn u U D)
    (hα : TestFamily U S α) (k t) (a : A) :
    COn ⊤ (moment u ψ α k t a) U := /-impl-/ by
  classical
  have hv := ((hu.opRead_action h.openU h.openD .weak).test_family h.openU
    (amp_dot ((h.osc_amp hα k t).mono h.sub))).smooth (a, 0)
  simp only [osc, map_smul] at hv
  rw [moment_op]
  exact hv

/-! ## Elliptic substitution -/

-- begin internal

omit [FDReal P] [Fintype κ] in
private theorem pds_combo {F G H : P → ℝ}
    (w : List κ) (a b : ℝ) (hF : CAt ⊤ F p) (hG : CAt ⊤ G p) (hH : CAt ⊤ H p) :
    pds w (fun q => F q + a * G q - b * H q) p =
      pds w F p + a * pds w G p - b * pds w H p := by
  have aux (a : ℝ) (G : P → ℝ) (h : CAt ⊤ G p) :
      pds w (fun q => a * G q) p = a * pds w G p :=
    pds_clm (a • ContinuousLinearMap.id ℝ ℝ) w (h.lower le_top)
  rw [pds_sub, pds_add, aux _ _ hG, aux _ _ hH] <;> est

-- end internal

/-- WKB substitution in a frequency region where the symbol is elliptic. -/
theorem Patch.divided_moment (h : L.Patch ψ U D S) (hu : PWOn u U D)
    (hell : ∀ z ∈ U ×ˢ S, L.ham ψ z ≠ 0) (hα : TestFamily U S α)
    (hp : p ∈ U) (w : List κ) (k t) (a : A) :
    let β := L.divide ψ α
    pds w (L.opMoment u ψ β k t a) p =
      pds w (moment u ψ (L.opAmp β) k t a) p +
        k * pds w (moment u ψ (L.transport ψ β) k (t + π / 2) a) p -
        k ^ 2 * pds w (moment u ψ α k t a) p := /-impl-/ by
  intro β
  have hβ : TestFamily U S β := h.divide_amp hα hell
  rw [← pds_combo]
  · apply pds_congr
    filter_upwards [h.openU.mem_nhds hp] with q hq
    have e : moment u ψ (fun z => L.ham ψ z • β z) k t a q =
        moment u ψ α k t a q := by
      unfold moment
      refine congrArg _ (funext fun x => ?_)
      unfold osc β divide
      dsimp only
      by_cases hx : x ∈ S
      · rw [smul_inv_smul₀ (hell (q, x) ⟨hq, hx⟩)]
      · simp [amp_zero hα hq hx]
    rw [h.opMoment_id hu hβ hq, e]
  · exact h.moment_smooth hu (h.op_amp hβ) _ _ _ _ hp
  · exact h.moment_smooth hu (h.transport_amp hβ) _ _ _ _ hp
  · exact h.moment_smooth hu hα _ _ _ _ hp

/-- Weighted substitution principle. If moments of the source are bounded
with some polynomial weight, we gain two orders for moments of the unknown.
We also get a leading term (minus the divided source moment, times frequency
to the power -2) with a one-order gain on the remainder. The same holds for
a fixed parameter derivative. -/
theorem Patch.elliptic_substitution (h : L.Patch ψ U D S) (hu : PWOn u U D)
    (hell : ∀ z ∈ U ×ˢ S, L.ham ψ z ≠ 0)
    (cK : IsCompact K) (hK : K ⊆ U) (w : List κ)
    (g : P → ℝ → ℝ)
    (hg : ∃ (n : ℕ) (C : ℝ), ∀ p ∈ K, ∀ k, 1 ≤ k → 0 ≤ g p k ∧ g p k ≤ C * k ^ n)
    (hs : ∀ α, TestFamily U S α → ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      g p k * |pds w (L.opMoment u ψ α k t a) p| ≤ C)
    (hα : TestFamily U S α) :
    (∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      g p k * k ^ 2 * |pds w (moment u ψ α k t a) p| ≤ C) ∧
    (∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      g p k * k * |k ^ 2 * pds w (moment u ψ α k t a) p +
        pds w (L.opMoment u ψ (L.divide ψ α) k t a) p| ≤ C) := /-impl-/ by
  obtain ⟨N, C, hg⟩ := hg
  -- Bootstrap, allowing j lost powers.
  let Bound (j : ℕ) := ∀ α, TestFamily U S α → ∃ B, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      g p k * k ^ 2 * |pds w (moment u ψ α k t a) p| ≤ B * k ^ j
  have err j (b : Bound j) α (hα : TestFamily U S α) :
      ∃ B, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
        g p k * k * |k ^ 2 * pds w (moment u ψ α k t a) p +
          pds w (L.opMoment u ψ (L.divide ψ α) k t a) p| ≤ B * k ^ j := by
    have hβ := h.divide_amp hα hell
    obtain ⟨y, hy⟩ := b _ (h.op_amp hβ)
    obtain ⟨z, hz⟩ := b _ (h.transport_amp hβ)
    exact ⟨y + z, fun p hp k hk t a => error_bound hk (hg p hp k hk).1
      (h.divided_moment hu hell hα (hK hp) w k t a)
      (hy p hp k hk t a) (hz p hp k hk _ a)⟩
  have step j (b : Bound (j + 1)) : Bound j := by
    intro α hα
    obtain ⟨y, hy⟩ := err _ b _ hα
    obtain ⟨z, hz⟩ := hs _ (h.divide_amp hα hell)
    exact ⟨y + z, fun p hp k hk t a => improve hk (hg p hp k hk).1
      (hy p hp k hk t a) (hz p hp k hk t a)⟩
  have b : Bound 0 := by
    obtain ⟨m, hm⟩ := moment_bd hu h.openU h.openD cK hK h.compact h.sub h.phase w
    refine Nat.decreasingInduction' (fun j _ _ => step j) (Nat.zero_le (m + 2 + N)) ?_
    intro α hα
    obtain ⟨B, hB⟩ := hm _ hα
    exact ⟨C * B, fun p hp k hk t a => seed (hg p hp k hk).1 (hg p hp k hk).2
      (hB p hp k hk t a)⟩
  simpa only [pow_zero, mul_one] using And.intro (b _ hα) (err 0 b _ hα)

/-! ## Plane phase and intrinsic regularity -/

def planeMoment (v : 𝒲 (E → V)) (η : E) (b : E → V) (k t : ℝ) : ℝ :=
  dotPair v (fun x => Real.cos (k * (η ⬝ᵥ x) + t) • b x)

theorem not_front_of_plane {x ξ : E} {F : Set (P × E)} (hu : PWOn u U D)
    (hp : p ∈ U) (hF : F ∈ 𝓝 (p, ξ)) (hFU : F ⊆ U ×ˢ Set.univ)
    (hS : S ∈ 𝓝 x) (hSD : S ⊆ D)
    (h : ∀ b : E → V, Test S b → ∀ m : ℕ, ∃ C,
      ∀ q η, (q, η) ∈ F → ∀ k, 1 ≤ k → ∀ t a,
        k ^ m * |planeMoment (fun y => u a (q, y)) η b k t| ≤ C) :
    ¬IPWF u p x ξ := /-impl-/ by
  classical
  obtain ⟨B, hB, G, hG, hBG⟩ := mem_nhds_prod_iff.mp hF
  apply not_front_of_rapid (hu p hp x (hSD (mem_of_mem_nhds hS))) hB hS hG
  intro m φ hφ
  have hi (i : ι) := h (fun y => φ y • axis V i) (hφ.smul_right (fun _ _ => contDiffAt_const)) m
  choose C hC using hi
  refine ⟨‖C‖, fun q hq η hη k hk t a _ => ?_⟩
  have hqη : (q, η) ∈ F := hBG ⟨hq, hη⟩
  have hv := hu.slice a (hFU hqη).1
  have hw : Test D (waveTest φ (k • η) t) := by
    apply (hφ.mono hSD).mul
    simp only [Axes.dot_pi]
    intro y _
    est
  let v : 𝒲 (E → V) := fun y => u a (q, y)
  have eq (i : ι) : pair v (waveTest φ (k • η) t) i =
      planeMoment v η (fun y => φ y • axis V i) k t := by
    refine (hv.pair_clm (Axes.coord i) hw).symm.trans ?_
    change pair (fun y => Axes.coord i (v y)) _ = _
    simp only [pair, probe, planeMoment, dotPair, waveTest, ← Axes.dot_pi, Axes.smul_dot,
      Axes.dot_smul, Axes.dot_axis, smul_eq_mul, mul_assoc, mul_left_comm]
  change k ^ m * ‖pair v _‖ ≤ _
  have hk' : 0 ≤ k ^ m := pow_nonneg (zero_le_one.trans hk) _
  rw [← norm_smul_of_nonneg hk']
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Pi.smul_apply, norm_smul_of_nonneg hk', eq, Real.norm_eq_abs]
  exact (hC i q η hqη k hk t a).trans ((le_abs_self _).trans (norm_le_pi_norm C i))

/-! ## Reparameterized equation -/

variable {Q τ : Type}

def along (L : TransWave n P ι) (ρ : Q → P) : TransWave n Q ι where
  a i j z := L.a i j (ρ z.1, z.2)
  b i z := L.b i (ρ z.1, z.2)
  c z := L.c (ρ z.1, z.2)

def liftField (u : A → 𝒲 (P × E → V)) (ρ : Q → P) : A → 𝒲 (Q × E → V) :=
  fun a => fun z => u a (ρ z.1, z.2)

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q] [Axes Q τ] [Fintype τ]
  {ρ : Q → P} {U' : Set Q} {D' : Set (X (n + 1))}

theorem pw_lift (hu : PWOn u U D) (hU : IsOpen U')
    (hρ : COn ⊤ ρ U') (hR : Set.MapsTo ρ U' U) (hD : D' ⊆ D) :
    PWOn (liftField u ρ) U' D' := /-impl-/
  fun _ hq _ hx => (hu _ (hR hq) _ (hD hx)).reparam (eventually_of_mem (hU.mem_nhds hq) hρ)

theorem not_lift {q : Q} {x ξ : E} (hu : PWAt u (ρ q) x)
    (hρ : ∀ᶠ y in 𝓝 q, CAt ⊤ ρ y)
    (hn : ¬IPWF u (ρ q) x ξ) : ¬IPWF (liftField u ρ) q x ξ := /-impl-/
  fun h => hn (Front.of_reparam h hu hρ)

theorem Eqn.along (h : L.Eqn U D u f) (hU : IsOpen U') (hD : IsOpen D')
    (hρ : COn ⊤ ρ U') (hR : Set.MapsTo ρ U' U) (hS : D' ⊆ D) :
    (L.along ρ).Eqn U' D' (liftField u ρ) (liftField f ρ) := /-impl-/ by
  have hc : COn ⊤ (fun z => (ρ z.1, z.2)) (U' ×ˢ D') :=
    fun z hz => ((hρ _ hz.1).comp z contDiffAt_fst).prodMk contDiffAt_snd
  have hs (z) (hz : z ∈ U' ×ˢ D') : (ρ z.1, z.2) ∈ U ×ˢ D := ⟨hR hz.1, hS hz.2⟩
  exact ⟨hU, hD, pw_lift h.field hU hρ hR hS, pw_lift h.source hU hρ hR hS,
    fun i j z hz => (hc z hz).thenPost (h.a i j _ (hs z hz)),
    fun i z hz => (hc z hz).thenPost (h.b i _ (hs z hz)),
    fun z hz => (hc z hz).thenPost (h.c _ (hs z hz)),
    fun _ hq a φ hφ => h.eqn _ (hR hq) a φ (hφ.mono hS)⟩

omit [Fintype κ] in
theorem Eqn.opMoment (h : L.Eqn U D u f) (l : L.Patch ψ U D S)
    (hα : TestFamily U S α) (hp : p ∈ U) (k t) (a : A) :
    L.opMoment u ψ α k t a p = moment f ψ α k t a p := /-impl-/ by
  unfold TransWave.opMoment moment dotPair opAmp
  exact h.eqn p hp a (fun y => osc ψ α k t (p, y)) (((l.osc_amp hα k t).test hp).mono l.sub)

omit [FDReal P] [Fintype κ] in
theorem Eqn.patch (h : L.Eqn U D u f) (cS : IsCompact S) (hS : S ⊆ D)
    (hψ : COn ⊤ ψ (U ×ˢ D)) : L.Patch ψ U D S := /-impl-/
  ⟨h.U_open, h.D_open, cS, hS, h.a, h.b, h.c, hψ⟩

theorem Eqn.elliptic_rapid (h : L.Eqn U D u f) (l : L.Patch ψ U D S)
    (hell : ∀ z ∈ U ×ˢ S, L.ham ψ z ≠ 0)
    (cK : IsCompact K) (hK : K ⊆ U)
    (hf : ∀ p ∈ K, ∀ x ∈ S, grad ψ (p, x) ≠ 0 ∧ ¬IPWF f p x (grad ψ (p, x)))
    (hα : TestFamily U S α) (m : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      k ^ m * |moment u ψ α k t a p| ≤ C := /-impl-/ by
  obtain ⟨C, hC⟩ := (l.elliptic_substitution h.field hell cK hK [] (fun _ k => k ^ m)
    ⟨m, 1, fun _ _ _ hk => ⟨pow_nonneg (zero_le_one.trans hk) _, by simp⟩⟩
    (fun α hα => by
      obtain ⟨B, hB⟩ := moment_rapid h.source l.openU l.openD cK hK l.compact l.sub
        l.phase hf hα [] m
      exact ⟨B, fun p hp k hk t a => by
        rw [pds_nil, h.opMoment l hα (hK hp)]
        exact hB p hp k hk t a⟩) hα).1
  refine ⟨C, fun p hp k hk t a => le_trans ?_ (hC p hp k hk t a)⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hk) _) (one_le_pow₀ hk)) (abs_nonneg _)

omit [FDReal P] in
theorem amp_const {b : E → V} (hb : Test S b) :
    TestFamily U S (fun z => b z.2) := /-impl-/
  ⟨fun z _ => hb.smooth.comp_contDiffAt z contDiffAt_snd,
    _, hb.compact, hb.supp, fun _ _ _ hx => subset_tsupport _ hx⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P] in
theorem grad_plane (η : P → E) (z : P × E) :
    grad (fun y => η y.1 ⬝ᵥ y.2) z = η z.1 := /-impl-/ by
  ext i
  dsimp [grad, pd]
  simp only [← Axes.dot_pi, ← Axes.dotL_apply]
  rw [ContinuousLinearMap.fderiv, Axes.dotL_apply, Axes.dot_axis]
  rfl

/-- Elliptic regularity of the intrinsic wavefront set. Exhibit a patch
for plane-wave testing (`ξ` varied as an extra parameter) and use
`elliptic_substitution` in its rapid-decay case. -/
theorem Eqn.elliptic_aux (h : L.Eqn U D u f)
    (hp : p ∈ U) {x ξ} (hx : x ∈ D)
    (hf : ¬ IPWF f p x ξ)
    (hu : IPWF u p x ξ) :
    L.symb p x ξ = 0 := /-impl-/ by
  by_contra he
  have hn := hu.ne_zero
  let z : (P × E) × E := ((p, ξ), x)
  have hs : ContinuousAt (fun z => L.symb z.1.1 z.2 z.1.2) z := by
    suffices CAt ⊤ (fun z => L.symb z.1.1 z.2 z.1.2) z from this.continuousAt
    have := h.a
    unfold symb
    est
    exact ⟨hp, hx⟩
  have hr : ContinuousAt (fun z => (z.1.1, z.2, z.1.2)) z := by fun_prop
  obtain ⟨B, hB, C, hC, hbc⟩ := mem_nhds_prod_iff.mp <|
    (hs.eventually_ne he).and <| hr.eventually (not_front_near hf hn)
  obtain ⟨S, hS, sS, cS⟩ := local_compact_nhds (inter_mem hC (h.D_open.mem_nhds hx))
  obtain ⟨U', sU, oU, pU⟩ := mem_nhds_iff.mp <| inter_mem hB <|
    (h.U_open.prod isClosed_singleton.isOpen_compl).mem_nhds
      (show (p, ξ) ∈ U ×ˢ {η | η ≠ 0} from ⟨hp, hn⟩)
  obtain ⟨K, nK, hK, cK⟩ := local_compact_nhds (oU.mem_nhds pU)
  have e := h.along oU h.D_open (ρ := Prod.fst) (fun _ _ => contDiffAt_fst)
    (fun _ hz => (sU hz).2.1) subset_rfl
  have s : S ⊆ D := fun _ hy => (sS hy).2
  apply not_front_of_plane h.field hp nK (fun _ hz => ⟨(sU (hK hz)).2.1, trivial⟩) hS s _ hu
  intro b hb m
  have l := e.patch cS s (ψ := fun z => z.1.2 ⬝ᵥ z.2) (by intro z _; est)
  obtain ⟨M, hM⟩ := e.elliptic_rapid l (fun z hz => by
      unfold ham
      rw [grad_plane Prod.snd]
      exact (hbc (a := z) ⟨(sU hz.1).1, (sS hz.2).1⟩).1)
    cK hK (fun p hp x hx => by
      rw [grad_plane Prod.snd]
      exact ⟨(sU (hK hp)).2.2, not_lift (h.source _ (sU (hK hp)).2.1 x (s hx))
        (Eventually.of_forall fun _ => contDiffAt_fst)
        (hbc (a := (p, x)) ⟨(sU (hK hp)).1, (sS hx).1⟩).2⟩)
    (amp_const hb) m
  exact ⟨M, fun q η => hM (q, η)⟩
end

/-! ## Flight: integrated-moment bootstrap

The analytic argument for propagation, transporting tests in a short
auxiliary time. Here we take as input (later supplied by characteristics)
a smooth Hamilton-Jacobi phase and a transport solution property for a class
of amplitudes. To avoid indexing WKB expansions we improve the estimates
for an **integrated** moment one power at a time, by solving a forced
transport with zero initial data.

Here is the key `transfer` identity. Use auxiliary time `r`, 0 to T,
and solve

```text
∂ᵣ β + transport β = α,     β|₀ = b.
```

Write `u[α]` for the oscillatory moment at amplitude α, `u*[α]` with
cosine angle shifted by −π/2; similarly for the source f.
Then for frequency k:

```text
k ∂ᵣ u[β] = k u[α] − f*[β] + u*[op β].
```

By WKB: in the moment for f the terms at k² and k (symbol and
transport) match those from the time derivative after using the two
auxiliary equations (HJ and amplitude). Integrate 0 to T. If the
source term and final boundary term decay rapidly, this lets us
recursively improve decay of

```text
(∫ u[α]) + (initial plane-wave moment at amplitude b)
```

in terms of decay of the integrated moments. Thus obtain rapid
decay even for the initial plane waves (`Flight.rapid`).
-/

abbrev flightL (L : TransWave n P ι) : TransWave n (P × ℝ) ι := L.along Prod.fst

def timeMoment (u : A → 𝒲 (P × E → V)) (ψ : (P × ℝ) × E → ℝ)
    (α : (P × ℝ) × E → V) (k t : ℝ) (a : A) (p : P) (r : ℝ) : ℝ :=
  moment (liftField u Prod.fst) ψ α k t a (p, r)

/-- A short flight from a plane wave. `W`: admissible amplitudes,
transport solvable within class, with initial data supported in `F`.
At final time the phase over possible supports avoids the intrinsic front. -/
structure Flight (L : TransWave n P ι) (u f : A → 𝒲 (P × E → V))
    (U K : Set P) (I : Set ℝ) (T : ℝ) (D S F : Set E)
    (η : P → E) (ψ : (P × ℝ) × E → ℝ) (W : ((P × ℝ) × E → V) → Prop) : Prop where
  eqn : L.Eqn U D u f
  openI : IsOpen I
  time : Set.uIcc 0 T ⊆ I
  compactK : IsCompact K
  subK : K ⊆ U
  compact : IsCompact S
  sub : S ⊆ D
  smooth : COn ⊤ ψ ((U ×ˢ I) ×ˢ D)
  plane : ∀ p ∈ U, ∀ x ∈ D, ψ ((p, 0), x) = η p ⬝ᵥ x
  hj : ∀ p ∈ U, ∀ r ∈ I, ∀ x ∈ D,
    deriv (fun s => ψ ((p, s), x)) r = - L.flightL.ham ψ ((p, r), x)
  zero : W 0
  amp {α} : W α → TestFamily (U ×ˢ I) S α
  op {α} : W α → W (L.flightL.opAmp α)
  solve {α} : W α → ∀ b, Test F b →
    ∃ β, W β ∧
      (∀ p ∈ U, ∀ x, β ((p, 0), x) = b x) ∧
      (∀ p ∈ U, ∀ r ∈ I, ∀ x ∈ D, deriv (fun s => β ((p, s), x)) r =
        α ((p, r), x) - L.flightL.transport ψ β ((p, r), x))
  source : ∀ p ∈ K, ∀ r ∈ I, ∀ x ∈ S,
    grad ψ ((p, r), x) ≠ 0 ∧ ¬IPWF f p x (grad ψ ((p, r), x))
  final : ∃ G, IsCompact G ∧ G ⊆ D ∧
    (∀ α, W α → ∀ p ∈ U, ∀ x, α ((p, T), x) ≠ 0 → x ∈ G) ∧
    (∀ p ∈ K, ∀ x ∈ G,
      grad ψ ((p, T), x) ≠ 0 ∧ ¬IPWF u p x (grad ψ ((p, T), x)))

namespace Flight

variable [FDReal P] {I : Set ℝ} {T : ℝ} {F : Set (X (n + 1))} {η : P → X (n + 1)}
  {ψ : (P × ℝ) × X (n + 1) → ℝ} {W : ((P × ℝ) × X (n + 1) → (ι → ℝ)) → Prop}
  {α β : (P × ℝ) × X (n + 1) → (ι → ℝ)}
variable (h : L.Flight u f U K I T D S F η ψ W)
include h

-- begin internal

private theorem lifted :
    L.flightL.Eqn (U ×ˢ I) D (liftField u Prod.fst) (liftField f Prod.fst) :=
  h.eqn.along (h.eqn.U_open.prod h.openI) h.eqn.D_open (fun _ _ => contDiffAt_fst)
    (fun _ hz => hz.1) subset_rfl

private theorem patch : L.flightL.Patch ψ (U ×ˢ I) D S :=
  h.lifted.patch h.compact h.sub h.smooth

private theorem endpoint (hα : W α) (m : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      k ^ m * |timeMoment u ψ α k t a p T| ≤ C := by
  obtain ⟨G, cG, sG, hs, hf⟩ := h.final
  have hT := h.time Set.right_mem_uIcc
  have slice z : CAt ⊤ (fun z : P × E => ((z.1, T), z.2)) z := by est
  have hp : COn ⊤ (fun z => ψ ((z.1, T), z.2)) (U ×ˢ D) :=
    fun z hz => (slice z).thenPost (h.smooth _ ⟨⟨hz.1, hT⟩, hz.2⟩)
  have ha : TestFamily U G (fun z => α ((z.1, T), z.2)) :=
    ⟨fun z hz => (slice z).thenPost ((h.amp hα).smooth _ ⟨⟨hz.1, hT⟩, hz.2⟩),
      G, cG, subset_rfl, hs _ hα⟩
  exact moment_rapid h.eqn.field h.eqn.U_open h.eqn.D_open
    h.compactK h.subK cG sG hp hf ha [] m

private theorem sliced (hp : p ∈ U) (hβ : W β) (k t : ℝ) :
    TestFamily I S (fun z => osc ψ β k t ((p, z.1), z.2)) := by
  have ha := h.patch.osc_amp (h.amp hβ) k t
  obtain ⟨G, cG, sG, hs⟩ := ha.supp
  refine ⟨?_, G, cG, sG, fun r hr => hs (p, r) ⟨hp, hr⟩⟩
  intro z hz
  have slice : CAt ⊤ (fun z => ((p, z.1), z.2)) z := by est
  exact slice.thenPost (ha.smooth _ ⟨⟨hp, hz.1⟩, hz.2⟩)

omit h in
private theorem deriv_calc {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : ℝ → G} {g : ℝ → ℝ} {r H : ℝ} {a c : G}
    (hB : DifferentiableAt ℝ B r) (hg : DifferentiableAt ℝ g r)
    (he : deriv B r = a - c) (hj : deriv g r = -H) (k t : ℝ) :
    let e := Real.cos (k * g r + t)
    let d := Real.cos (k * g r + (t - π / 2))
    k • e • c - k ^ 2 • d • H • B r + k • deriv (fun s => Real.cos (k * g s + t) • B s) r =
      k • e • a := by
  dsimp only
  rw [(((hg.hasDerivAt.const_mul k).add_const t).cos.fun_smul hB.hasDerivAt).deriv,
      he, hj, ← add_sub_assoc, Real.cos_sub_pi_div_two]
  module

private theorem evolution (hp : p ∈ U) (hα : W α) (hβ : W β)
    {r} (hr : r ∈ I)
    (he : ∀ x ∈ D, deriv (fun s => β ((p, s), x)) r =
        α ((p, r), x) - L.flightL.transport ψ β ((p, r), x))
    (k t : ℝ) (a : A) :
    HasDerivAt (fun r => k * timeMoment u ψ β k t a p r)
      (k * timeMoment u ψ α k t a p r - timeMoment f ψ β k (t - π / 2) a p r +
        timeMoment u ψ (L.flightL.opAmp β) k (t - π / 2) a p r) r := by
  have d := (dotPair_action (h.eqn.field.slice a hp)).mono h.sub
  have sl := h.sliced hp hβ k t
  have dh := d.smooth_test h.openI sl r hr
  have hd := (dh.diff (by simp)).hasDerivAt.const_mul k
  rw [← pd_real, d.pd_test h.openI sl hr] at hd
  let b := fun x => pd () (fun s => osc ψ β k t ((p, s), x)) r
  have tb : Test S b := (sl.pd h.openI ()).test hr
  have pr : (p, r) ∈ U ×ˢ I := ⟨hp, hr⟩
  have t₁ := (h.patch.osc_amp (h.amp hα) k t).test pr
  have t₂ := (h.patch.op_amp (h.patch.osc_amp (h.amp hβ) k (t - π / 2))).test pr
  have t₃ := (h.patch.osc_amp (h.amp (h.op hβ)) k (t - π / 2)).test pr
  apply hd.congr_deriv
  unfold timeMoment
  rw [← h.lifted.opMoment h.patch (h.amp hβ) pr,
    sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm, add_comm (k * moment ..)]
  apply balance d.toTestLinear t₂ tb t₃ t₁
  intro x hx
  rw [h.patch.op_osc (h.amp hβ) pr, sub_add_cancel, add_sub_assoc, add_assoc]
  congr 1
  have hs := h.smooth ((p, r), x) ⟨pr, h.sub hx⟩
  have hb := (h.amp hβ).smooth ((p, r), x) ⟨pr, trivial⟩
  unfold b; rw [pd_real]
  apply deriv_calc (he := he x (h.sub hx)) (hj := h.hj p hp r hr x (h.sub hx))
  all_goals exact CAt.diff (by est) le_top

private def im (u : A → 𝒲 (P × E → V)) (ψ : (P × ℝ) × E → ℝ)
    (α : (P × ℝ) × E → V) (k t : ℝ) (a : A) (p : P) (T : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..T, timeMoment u ψ α k t a p r

private theorem integrable {g : A → 𝒲 (P × E → V)}
    (hg : PWOn (liftField g Prod.fst) (U ×ˢ I) D)
    (hα : W α) (hp : p ∈ U) (k t : ℝ) (a : A) :
    IntervalIntegrable (timeMoment g ψ α k t a p) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  intro r hr
  exact ((h.patch.moment_smooth hg (h.amp hα) k t a (p, r) ⟨hp, h.time hr⟩).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem transfer (hα : W α) {b} (hb : Test F b) :
    ∃ β, W β ∧ ∀ p ∈ U, ∀ k t a,
      k * (im u ψ α k t a p T + planeMoment (fun y => u a (p, y)) (η p) b k t) =
      k * timeMoment u ψ β k t a p T + im f ψ β k (t - π / 2) a p T -
        im u ψ (L.flightL.opAmp β) k (t - π / 2) a p T := by
  obtain ⟨β, hβ, h0, he⟩ := h.solve hα b hb
  refine ⟨β, hβ, fun p hp k t a => ?_⟩
  have e0 : planeMoment (fun y => u a (p, y)) (η p) b k t = timeMoment u ψ β k t a p 0 := by
    unfold timeMoment moment planeMoment liftField
    refine congrArg _ (funext fun x => ?_)
    dsimp [osc]
    rw [← h0 p hp]
    by_cases hx : x ∈ S
    · rw [h.plane p hp x (h.sub hx)]
    · have hz := amp_zero (h.amp hβ) (p := (p, 0)) ⟨hp, h.time Set.left_mem_uIcc⟩ hx
      rw [hz, smul_zero, smul_zero]
  have i₁ := (h.integrable h.lifted.field hα hp k t a).const_mul k
  have i₂ := h.integrable h.lifted.source hβ hp k (t - π / 2) a
  have i₃ := h.integrable h.lifted.field (h.op hβ) hp k (t - π / 2) a
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => h.evolution hp hα hβ (h.time hr) (he p hp r (h.time hr)) k t a)
    ((i₁.sub i₂).add i₃)
  rw [intervalIntegral.integral_add (i₁.sub i₂) i₃, intervalIntegral.integral_sub i₁ i₂,
      intervalIntegral.integral_const_mul] at e
  unfold im
  rw [e0]
  linear_combination e

private theorem initial :
    ∃ m : ℕ, ∀ α, W α → ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      |im u ψ α k t a p T| ≤ C * k ^ m := by
  obtain ⟨m, hm⟩ := moment_bd h.lifted.field h.patch.openU h.patch.openD
    (h.compactK.prod isCompact_uIcc) (Set.prod_mono h.subK h.time) h.compact h.sub h.smooth []
  refine ⟨m, fun α hα => ?_⟩
  obtain ⟨C, hC⟩ := hm α (h.amp hα)
  refine ⟨C * |T - 0|, fun p hp k hk t a => ?_⟩
  rw [mul_right_comm, im, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun r hr => hC (p, r) ⟨hp, Set.uIoc_subset_uIcc hr⟩ k hk t a

private theorem forcing (hα : W α) (m : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      k ^ m * |im f ψ α k t a p T| ≤ C := by
  obtain ⟨C, hC⟩ := moment_rapid h.lifted.source h.patch.openU h.patch.openD
    (h.compactK.prod isCompact_uIcc) (Set.prod_mono h.subK h.time) h.compact h.sub h.smooth
    (fun z hz x hx =>
      let e := h.source z.1 hz.1 z.2 (h.time hz.2) x hx
      ⟨e.1, not_lift (h.eqn.source _ (h.subK hz.1) _ (h.sub hx))
        (Eventually.of_forall fun _ => contDiffAt_fst) e.2⟩)
    (h.amp hα) [] m
  refine ⟨C * |T - 0|, fun p hp k hk t a => ?_⟩
  have hn := pow_nonneg (zero_le_one.trans hk) m
  rw [← Real.norm_eq_abs, ← norm_smul_of_nonneg hn, im, ← intervalIntegral.integral_smul]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [norm_smul_of_nonneg hn, Real.norm_eq_abs]
  exact hC (p, r) ⟨hp, Set.uIoc_subset_uIcc hr⟩ k hk t a

omit h in
private theorem gain {k X Y Z M A B C : ℝ} {m j : ℕ} (hk : 1 ≤ k)
    (he : k * M = k * X + Y - Z)
    (hx : k ^ (j + 1) * |X| ≤ A) (hy : k ^ j * |Y| ≤ B) (hz : k ^ j * |Z| ≤ C * k ^ m) :
    k ^ (j + 1) * |M| ≤ (A + B + C) * k ^ m := by
  have hk' := zero_le_one.trans hk
  rw [pow_succ, mul_assoc, show k * |M| = |k * M| by rw [abs_mul, abs_of_nonneg hk'], he]
  calc
    _ ≤ k ^ j * ((|k * X| + |Y|) + |Z|) :=
      mul_le_mul_of_nonneg_left ((abs_sub ..).trans (by gcongr; exact abs_add_le ..))
        (by positivity)
    _ ≤ (A + B) + C * k ^ m := by
      rw [mul_add, mul_add, abs_mul, abs_of_nonneg hk', ← mul_assoc, ← pow_succ]
      exact add_le_add (add_le_add hx hy) hz
    _ ≤ _ := by
      have : 0 ≤ A + B := add_nonneg (le_trans (by positivity) hx) (le_trans (by positivity) hy)
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right this (one_le_pow₀ hk)) le_rfl

-- end internal

theorem rapid {b} (hb : Test F b) (n' : ℕ) :
    ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      k ^ n' * |planeMoment (fun y => u a (p, y)) (η p) b k t| ≤ C := /-impl-/ by
  obtain ⟨m, hm⟩ := h.initial
  let Bound (j : ℕ) := ∀ α, W α → ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
      k ^ j * |im u ψ α k t a p T| ≤ C * k ^ m
  have step j (ih : Bound j) α (hα : W α) b (hb : Test F b) :
      ∃ C, ∀ p ∈ K, ∀ k, 1 ≤ k → ∀ t a,
        k ^ (j + 1) * |im u ψ α k t a p T + planeMoment (fun y => u a (p, y)) (η p) b k t| ≤
          C * k ^ m := by
    obtain ⟨β, hβ, e⟩ := h.transfer hα hb
    obtain ⟨x, hx⟩ := h.endpoint hβ (j + 1)
    obtain ⟨y, hy⟩ := h.forcing hβ j
    obtain ⟨z, hz⟩ := ih _ (h.op hβ)
    exact ⟨x + y + z, fun p hp k hk t a => gain hk (e p (h.subK hp) k t a)
      (hx p hp k hk t a) (hy p hp k hk _ a) (hz p hp k hk _ a)⟩
  have dz (p : P) (hp : p ∈ K) (a : A) : dotPair (fun y => u a (p, y)) (fun _ => 0) = 0 :=
    (dotPair_action (h.eqn.field.slice a (h.subK hp))).toTestLinear.zero
  have bound j : Bound j := by
    induction j with
    | zero => simpa only [Bound, pow_zero, one_mul] using hm
    | succ j ih =>
      intro α hα
      obtain ⟨C, hC⟩ := step j ih α hα 0 Test.zero
      refine ⟨C, fun p hp k hk t a => ?_⟩
      simpa only [planeMoment, Pi.zero_apply, smul_zero, dz p hp a, add_zero]
        using hC p hp k hk t a
  obtain ⟨C, hC⟩ := step (n' + m) (bound _) _ h.zero b hb
  refine ⟨C, fun p hp k hk t a => ?_⟩
  have e : im u ψ 0 k t a p T = 0 := by
    simp only [im, timeMoment, moment, liftField, osc, Pi.zero_apply, smul_zero,
      dz p hp a, intervalIntegral.integral_zero]
  specialize hC p hp k hk t a
  rw [e, zero_add] at hC
  rw [← mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le hk) m),
    mul_right_comm, ← pow_add]
  exact le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (Nat.le_succ _)) (abs_nonneg _)) hC

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave
