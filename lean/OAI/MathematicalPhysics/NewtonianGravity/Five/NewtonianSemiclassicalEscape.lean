module

public import Mathlib
public import OAI.MathematicalPhysics.NewtonianGravity.Five
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Observable

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace OAI.MathematicalPhysics.NewtonianQuantum

open scoped ENNReal NNReal InnerProductSpace Real SchwartzMap LineDeriv

abbrev Lab (n d : ℕ) := PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
abbrev Wave (X : Type) [MeasureSpace X] := Lp (α := X) ℂ 2

variable {n d : ℕ}

/-- In mass-weighted coordinates xᵢ = √mᵢ qᵢ, the kinetic energy is Euclidean. -/
def positions (m : Fin n → ℝ) (x : Lab n d) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i => (√(m i))⁻¹ • x i

/-- The potential energy is -V, in units with G = 1. -/
def potential (m : Fin n → ℝ) (x : Lab n d) : ℝ :=
  (∑ i, ∑ j, m i * m j / ‖positions m x i - positions m x j‖) / 2

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Grad (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  PiLp 2 (fun _ : Fin (Module.finrank ℝ E) => Wave E)

/-- The H¹ graph obtained by closing the gradient on compactly supported tests. -/
def HasGrad (x : Wave E) (dx : Grad E) : Prop :=
  (x, dx) ∈ closure ((fun f : 𝓢(E, ℂ) => (f.toLp 2 volume, WithLp.toLp 2
    (fun i => (∂_{(stdOrthonormalBasis ℝ E) i} f).toLp 2 volume))) ''
    {f | HasCompactSupport f})

/-- The graph of -h²Δ/2 - V, specified by its quadratic form. -/
def Hamiltonian (V : E → ℝ) (h : ℝ) (x y : Wave E) : Prop :=
  ∃ dx, HasGrad x dx ∧ ∀ z dz, HasGrad z dz →
    (h ^ 2 / 2 : ℝ) * ⟪dz, dx⟫_ℂ - (∫ a, V a * ⟪z a, x a⟫_ℂ) = ⟪z, y⟫_ℂ

/-- A strongly continuous unitary group solving Schrödinger's equation. -/
structure Schrodinger (V : E → ℝ) (h : ℝ) (U : ℝ → Wave E ≃ₗᵢ[ℂ] Wave E) : Prop where
  zero (x : Wave E) : U 0 x = x
  add (s t : ℝ) (x : Wave E) : U (s + t) x = U s (U t x)
  continuous (x : Wave E) : Continuous (fun t => U t x)
  comm {x y} : Hamiltonian V h x y → ∀ t, Hamiltonian V h (U t x) (U t y)
  equation {x y} : Hamiltonian V h x y →
    ∀ t, HasDerivAt (fun s => U s x) ((-Complex.I / h) • U t y) t

/-- Gaussian coherent state centered at position x and momentum p. -/
def packet (h : ℝ) (x p y : E) : ℂ :=
  Complex.exp (↑(⟪p, y - x⟫_ℝ / h) * Complex.I) *
    (((π * h) ^ (-(Module.finrank ℝ E : ℝ) / 4) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * h)) : ℝ) : ℂ)

/-- Husimi measure of a possibly mixed state represented by an ensemble.
The mixture weights are the squared norms of its components. -/
def husimi (h : ℝ) (ψ : ℕ → Wave E) : Measure (E × E) :=
  volume.withDensity fun z =>
    ENNReal.ofReal (((2 * π * h) ^ Module.finrank ℝ E)⁻¹ *
      ∑' i, ‖∫ y, ⟪packet h z.1 z.2 y, ψ i y⟫_ℂ‖ ^ 2)

end

def acceleration (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin d)) : Lab n d :=
  WithLp.toLp 2 fun i =>
    √(m i) • ∑ j, m j • ((‖q j - q i‖ ^ 3)⁻¹ • (q j - q i))

def SolvesAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (t s : ℝ) : Prop :=
  HasDerivWithinAt f v (Icc 0 t) s

/-- The classical trajectory survives until t and lands in B. -/
def reaches (m : Fin n → ℝ) (t : ℝ) (B : Set (Lab n d × Lab n d)) :
    Set (Lab n d × Lab n d) :=
  {z | ∃ f : ℝ → Lab n d × Lab n d, f 0 = z ∧ f t ∈ B ∧
    ∀ s ∈ Icc 0 t, let q := positions m (f s).1
      Function.Injective q ∧ SolvesAt f ((f s).2, acceleration m q) t s}

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem husimi_eq {h : ℝ} (hh : 0 < h) (ψ : NewtonianGravity.Five.State E) :
    husimi h ψ.vec = (NewtonianGravity.Five.husimi h ψ).toMeasure := by
  rw [NewtonianGravity.Five.husimi_withDensity hh]
  unfold husimi
  congr 1
  funext z
  let g := NewtonianGravity.Five.Packet.packet h
    (NewtonianGravity.Five.Packet.gaussian h) z
  have hg : g =ᵐ[volume] packet h z.1 z.2 :=
    NewtonianGravity.Five.Packet.packet_rep h _ _ _
      (NewtonianGravity.Five.Packet.gaussian_ae hh)
  have he (i : ℕ) : (∫ y, ⟪packet h z.1 z.2 y, ψ.vec i y⟫_ℂ) = ⟪g, ψ.vec i⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    rw [hy]
  simp only [he]
  rw [(ψ.hasSum_density_diag g).tsum_eq]

end

def labGravity (hn : 2 ≤ n) (hd : 2 ≤ d) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    NewtonianGravity.Five.Gravity (Fin n) d (Lab n d) where
  mass := m
  frame := NewtonianGravity.Frame.lab m d hm
  G := 1
  G_pos := one_pos
  count := by simpa only [Fintype.card_fin] using hn
  dim := hd

section

variable (hn : 2 ≤ n) (hd : 2 ≤ d) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)

theorem labEvolution {h : ℝ} (hh : 0 < h) :
    Schrodinger (potential m) h
      (NewtonianGravity.Five.Hamilton.evolution (labGravity hn hd m hm).system.pot h) := by
  let P := labGravity hn hd m hm
  have e : (potential m : Lab n d → ℝ) = P.system.pot := by
    funext x
    rw [P.pot]
    change _ = 1 * _
    rw [one_mul]
    have eq : P.frame.pos x = positions m x :=
      funext fun i => NewtonianGravity.Frame.lab_pos_apply m d hm x i
    rw [eq]
    rfl
  rw [e]
  have hU := (P.system.wellPosed hh).isEvolution
  exact ⟨hU.zero, hU.add, hU.continuous, hU.comm, hU.equation⟩

private theorem reaches_eq {t : ℝ} (ht : 0 < t) (B : Set (Lab n d × Lab n d)) :
    let X := (labGravity hn hd m hm).system.vf
    reaches m t B = X.source t ∩ X.flow t ⁻¹' B := by
  intro X
  let P := labGravity hn hd m hm
  have pos (x : Lab n d) : P.frame.pos x = positions m x :=
    funext fun i => NewtonianGravity.Frame.lab_pos_apply m d hm x i
  have dom (w : Lab n d × Lab n d) :
      w ∈ X.dom ↔ Function.Injective (positions m w.1) := by
    rw [← pos]
    exact P.reg w.1
  have vec (w : Lab n d × Lab n d) (hw : w ∈ X.dom) :
      X.vec w = (w.2, acceleration m (positions m w.1)) := by
    change (w.2, P.system.force w.1) = _
    rw [P.force hw, pos]
    change (w.2, (1 : ℝ) • P.frame.embed _) = _
    rw [one_smul]
    exact Prod.ext rfl (PiLp.ext fun i => NewtonianGravity.Frame.lab_embed_apply m d hm
      (NewtonianGravity.Mass.accel m (positions m w.1)) i)
  ext z
  unfold reaches SolvesAt
  rw [← uIcc_of_le ht.le]
  constructor
  · rintro ⟨f, h0, hB, hf⟩
    have hs : X.SolvesOn f (uIcc 0 t) := by
      refine ⟨fun s h => (dom _).mpr (hf s h).1, ?_⟩
      intro s h
      rw [vec _ ((dom _).mpr (hf s h).1)]
      exact (hf s h).2
    obtain ⟨hz, he⟩ := hs.flow_end h0
    exact ⟨hz, show X.flow t z ∈ B from he.symm ▸ hB⟩
  · rintro ⟨hz, hB⟩
    have hs := X.solvesOn_flow_segment hz
    refine ⟨fun s => X.flow s z, X.flow_zero z, hB, fun s h => ⟨(dom _).mp (hs.mem h), ?_⟩⟩
    have h' := hs.deriv h
    rw [vec _ (hs.mem h)] at h'
    exact h'

end

/-- At fixed radius the semiclassical limit counts classical survivors in the ball.
Taking the radius to infinity first gives one. For a launch law equivalent to
volume the two answers differ exactly from six bodies on. -/
theorem semiclassicalEscape (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d),
      (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∀ (μ : ProbabilityMeasure (Lab n d × Lab n d)), μ.toMeasure ≪ volume →
      ∀ (ψ : ℝ → ℕ → Wave (Lab n d)), (∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) →
      ∀ μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d),
      (∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) →
      Tendsto μ₀ (𝓝[>] 0) (𝓝 μ) → ∀ t : ℝ, 0 < t →
        let detect := fun r h : ℝ =>
          (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal
        let classical := fun r => μ (reaches m t (Metric.ball 0 r))
        let survival := μ (reaches m t univ)
        (∀ r, Tendsto (detect r) (𝓝[>] 0) (𝓝 (classical r))) ∧
        Tendsto classical atTop (𝓝 survival) ∧
        (∀ h > 0, Tendsto (fun r => detect r h) atTop (𝓝 1)) ∧
        (volume ≪ μ.toMeasure → (survival ≠ 1 ↔ 6 ≤ n)) := by
  let P := labGravity hn (show 2 ≤ d by omega) m hm
  refine ⟨NewtonianGravity.Five.Hamilton.evolution P.system.pot,
    fun _ hh => labEvolution hn (by omega) m hm hh, ?_⟩
  intro μ hac ψ hψ μ₀ he hi t ht detect classical survival
  let φ : ℝ → NewtonianGravity.Five.State (Lab n d) := fun h => ⟨ψ h, hψ h⟩
  have init : Tendsto (fun h => NewtonianGravity.Five.husimi h (φ h)) (𝓝[>] 0) (𝓝 μ) := by
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact Subtype.ext ((he h hh).trans (husimi_eq hh (φ h)))
  have diagram := NewtonianGravity.Five.limitsDiagram P hac init
  have path := diagram.paths t
  have obs (r : ℝ) {h : ℝ} (hh : 0 < h) :
      detect r h = P.system.detected φ t r h := by
    change (husimi h (P.system.evolve h t (φ h)).vec (Metric.ball 0 r)).toNNReal = _
    rw [husimi_eq hh]
    rfl
  have cl : classical = P.system.survivalDetection μ t := by
    funext r
    dsimp only [classical]
    rw [reaches_eq hn (by omega) m hm ht]
    rfl
  have surv : survival = μ (P.system.vf.source t) := by
    dsimp only [survival]
    rw [reaches_eq hn (by omega) m hm ht, preimage_univ, inter_univ]
  rw [cl, surv]
  refine ⟨fun r => (path.finite r).congr' ?_, path.large,
    fun h hh => (path.other h).congr' (Eventually.of_forall fun r => (obs r hh).symm),
    fun hr => diagram.differs hd hr ht⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (obs r hh).symm

end OAI.MathematicalPhysics.NewtonianQuantum
