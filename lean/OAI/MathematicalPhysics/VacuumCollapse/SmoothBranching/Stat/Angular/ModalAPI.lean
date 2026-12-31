module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs

/-!
# Dividing a spatial quadratic vertex (V.D1.5; Rf)

Common angular normal form for a triple of modes. Time is an ordinary
parameter. Space variables are 3-dimensional and we use torus quantization.

Consider smooth symbols at three frequencies `ξ`, `η`, `ζ`, of scales
`p,q,r` respectively. A quadratic vertex has these three slots; `ζ` is the
output. Each slot also has an evolution generator; here with scalar symbol.

* `Triad`: these data.
* `Triad.Good`: analytic assumptions. Frequencies high, slot geometry
  consistent with a wave equation (or damped mode at input), and a wave
  angle cancellation condition.
* `Triad.normal`: explicit normal form exchanging the original vertex
  for a commutator and a smaller vertex (`Triad.error`). Uses a
  regularized phase division. We keep the **larger** input slot first.
* `ModalAPI`: both `normal` and `error` gain the **smallest** frequency,
  in two kinds of estimates (comprising `Fee`):
  * oriented tensor-ℓ² estimates with sharp budget;
  * deterministic estimates (one input in sup norm, other in L²),
    up to subpower losses.

We use natural angular scales down to `1/√(min q r)`; the calculation
includes an ordinary-symbol calculus above the angular cutoff and a
tangency cancellation in the composition with the generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Data -/

abbrev TriMatrix (I J K : Type) := Matrix K (I × J) ℂ
abbrev TriSym (I J K : Type) := ℝ → V 3 → V 3 → V 3 → V 3 → TriMatrix I J K
abbrev Gen := ℝ → PS 3 → ℂ

/-- Three scales and evolution generators (output last); vertex symbol.
(All actual formulas are on ordinary data, assumptions on families.) -/
structure Triad (I J K : Type) where
  p : ℝ
  q : ℝ
  r : ℝ
  f : Gen
  g : Gen
  h : Gen
  /-- Arguments: time, space, first and second input frequencies, output frequency. -/
  m : TriSym I J K

variable {I J K : Type}

/-- Smallest scale (assuming `q ≤ p`). -/
def Triad.s (d : Triad I J K) := min d.q d.r

/-! ## Conditions on smooth data -/

/-- Generator compact symbol. -/
structure GenGood (b : Budget) (p : Hy ℝ) (f : Hy Gen) : Prop where
  per : Ev (∀ t ξ, TPer (fun x => f t (x, ξ)))
  good (t : Hy ℝ) (x ξ : Hy (V 3)) : TGoodAt b 1 p 1 p f t x ξ
  supp ⦃t : Hy ℝ⦄ ⦃x ξ : Hy (V 3)⦄ : Ev (f t (x, ξ) ≠ 0) → ‖ξ‖ ≐[b] p

abbrev TriPoint := ℝ × V 3 × V 3 × V 3 × V 3

def locus (m : TriSym I J K) : Set TriPoint :=
  tsupport fun z => m z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

section
variable [Fintype I] [Fintype J] [Fintype K]

/-- Vertex compact symbol of size `A`. -/
structure TriGood (b : Budget) (p q r A : Hy ℝ) (m : Hy (TriSym I J K)) : Prop where
  per : Ev (∀ t ξ η ζ, TPer (fun x => m t x ξ η ζ))
  good (t : Hy ℝ) (x ξ η ζ : Hy (V 3)) :
    AllJetAt b A (fun z : TriPoint =>
      m (t + z.1) (x + z.2.1) (ξ + p • z.2.2.1) (η + q • z.2.2.2.1) (ζ + r • z.2.2.2.2)) 0
  supp ⦃t : Hy ℝ⦄ ⦃x ξ η ζ : Hy (V 3)⦄ : Ev ((t, x, ξ, η, ζ) ∈ locus m) →
    ‖ξ‖ ≐[b] p ∧ ‖η‖ ≐[b] q ∧ ‖ζ‖ ≐[b] r

end

/-! ## Wave geometry -/

/-- True for positive branch. -/
def sgn (σ : Bool) : ℝ := if σ then 1 else -1

def direction (σ : Bool) (ξ : V 3) : V 3 := (sgn σ / eucl ξ) • ξ

abbrev Disp := V 3 × Matrix (Fin 3) (Fin 3) ℝ

def rho (D : Disp) (ξ : V 3) : ℝ := Real.sqrt (ξ ⬝ᵥ (D.2 *ᵥ ξ))

def phase (D : Disp) (σ : Bool) (ξ : V 3) : ℝ :=
  (D.1 ⬝ᵥ ξ) + sgn σ * rho D ξ

/-- Wave sign or (at input) damped mode. -/
inductive Mode
  | wave (sign : Bool)
  | damp

def Mode.orient : Mode → Bool
  | .wave σ => σ
  | .damp => true

/-- Generator on an active region: damped, or a wave. -/
def Coherent (b : Budget) (mode : Mode) (p : Hy ℝ)
    (D : Hy (ℝ × V 3 → Disp)) (f : Hy Gen) (t : Hy ℝ) (x ξ : Hy (V 3)) : Prop :=
  match mode with
  | .wave σ => Ev (∀ᶠ z : ℝ × PS 3 in 𝓝 (t, x, ξ),
      f z.1 z.2 = Complex.I * phase (D (z.1, z.2.1)) σ z.2.2)
  | .damp => Ev ((f t (x, ξ)).re < 0) ∧ p ≲[b] (f t (x, ξ)).re

/-- Wave angular cancellation to order two. -/
def Cancels [Fintype I] [Fintype J] [Fintype K] (σ τ ω : Bool) (m : TriSym I J K) : Prop :=
  ∀ t x ξ η, ξ ≠ 0 → η ≠ 0 → ξ + η ≠ 0 →
    direction σ ξ = direction ω (ξ + η) →
    direction τ η = direction ω (ξ + η) →
    m t x ξ η (ξ + η) = 0 ∧
    HasFDerivAt (𝕜 := ℝ) (fun z : V 3 × V 3 => m t x z.1 z.2 (z.1 + z.2)) 0 (ξ, η)

namespace Triad

/-- Consistency on the support at a point with output frequency equal to
the input frequency sum. No geometry required away from these points. -/
def Agrees (b : Budget) (a c : Mode) (ω : Bool) (d : Hy (Triad I J K))
    (t : Hy ℝ) (x ξ η : Hy (V 3)) : Prop :=
  ∃ D : Hy (ℝ × V 3 → Disp),
    AllJetAt b 1 D (t, x) ∧
    (∀ u : Hy (V 3), ‖u‖ ≲[b] rho (D (t, x)) u) ∧
    Coherent b a d.p D d.f t x ξ ∧
    Coherent b c d.q D d.g t x η ∧
    Coherent b (.wave ω) d.r D d.h t x (ξ + η)

section
variable [Fintype I] [Fintype J] [Fintype K] [Freq]

/-- Full assumptions: input modes (each wave or damped), output a wave
of the given sign. Wave-wave-wave requires the angular cancellation. -/
structure Good (b : Budget) (a c : Mode) (ω : Bool)
    (d : Hy (Triad I J K)) (A : Hy ℝ) : Prop where
  budget : b ≤ subpow
  hp : High d.p
  hq : High d.q
  hr : Scale d.r
  large : 1 ≺[b] d.r
  order : Ev (d.q ≤ d.p)
  tame : Tame A
  fst : GenGood b d.p d.f
  snd : GenGood b d.q d.g
  out : GenGood b d.r d.h
  vertex : TriGood b d.p d.q d.r A d.m
  agrees ⦃t : Hy ℝ⦄ ⦃x ξ η : Hy (V 3)⦄ :
    Ev ((t, x, ξ, η, ξ + η) ∈ locus d.m) → Agrees b a c ω d t x ξ η
  cancels (σ τ : Bool) (ha : a = .wave σ) (hc : c = .wave τ) :
    Ev (Cancels σ τ ω d.m)
end

/-! ## Phase division -/

variable (d : Triad I J K)

/-- On the summation plane `ζ = ξ + η` we use `u = η` and `v = ζ`
as independent frequencies. -/
def gap (t : ℝ) (x u v : V 3) : ℂ :=
  d.f t (x, v - u) + d.g t (x, u) - d.h t (x, v)

def regularize (z : ℂ) : ℂ := conj z / ((1 + Complex.normSq z : ℝ) : ℂ)

/-- Regularized phase division at the symbol level. -/
def core (t : ℝ) (x u v : V 3) : TriMatrix I J K :=
  regularize (d.gap t x u v) • d.m t x (v - u) u v

end Triad

/-! ## Vertex quantization -/

/-- Quantize a trilinear symbol with an optional shift multiplier.
All three frequencies are given by the actual ports of the vertex. -/
def emit (m : TriSym I J K) (mask : Λ 3 → ℂ) (t : ℝ) : FVertex I J K :=
  liftK (fun k z =>
    let i := z.1
    let j := z.2
    let l := k.1 - i.1 - j.1
    mask l * analyze (fun x => m t x (freq i.1) (freq j.1) (freq k.1) k.2 (i.2, j.2)) l)

def smallShift (p : ℝ) (l : Λ 3) : ℂ :=
  if ‖freq l‖ ≤ Real.sqrt p then 1 else 0

/-- Quantization of a scalar generator with a hard cap.
We use left quantization on input and right on output. -/
def genOp (I : Type) [Fintype I] (cap θ : ℝ) (f : Gen) (t : ℝ) : FOp 3 I I := by
  classical
  exact op cap θ (fun z => f t z • 1)

/-- Commutator with `∂ₜ - generator`. -/
def comm (f : ℝ → FOp 3 I I) (g : ℝ → FOp 3 J J) (h : ℝ → FOp 3 K K)
    (n : ℝ → FVertex I J K) (t : ℝ) : FVertex I J K :=
  dop n t + (n t ∘ₗ onFst _ (f t)) + (n t ∘ₗ onSnd _ (g t)) - (h t ∘ₗ n t)

namespace Triad

variable (d : Triad I J K)

/-- Original vertex. -/
def vertex : ℝ → FVertex I J K := emit d.m 1

/-- Normal form. First frequency is dependent. This choice and a distant
cutoff of the total frequency shift make commutation convenient. -/
def normal : ℝ → FVertex I J K :=
  emit (fun t x _ u v => d.core t x u v) (smallShift d.p)

/-- Error of replacing the vertex by a commutator. -/
def error [Fintype I] [Fintype J] [Fintype K] (cap t : ℝ) : FVertex I J K :=
  d.vertex t - comm (genOp I cap 0 d.f) (genOp J cap 0 d.g) (genOp K cap 1 d.h) d.normal t

end Triad

/-! ## Angular jets -/

def width (τ ω : Bool) (s : ℝ) (u v : V 3) : ℝ :=
  (Real.sqrt s)⁻¹ + ‖direction τ u - direction ω v‖

/-- Test plot at a pair of independent frequencies. The direction difference
must be controlled smoothly down to the indicated width. -/
structure WarmPlot {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Budget) (τ ω : Bool) (q r : Hy ℝ) (u v : Hy (X → V 3)) (x : Hy X) : Prop where
  size_u : ‖u x‖ ≐[b] q
  size_v : ‖v x‖ ≐[b] r
  good_u : AllJetAt b q u x
  good_v : AllJetAt b r v x
  directions : AllJetAt b (width τ ω (min q r) (u x) (v x))
    (fun z => direction τ (u z) - direction ω (v z)) x

/-- Symbol adapts to the angular scale. -/
def Warm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (τ ω : Bool) (q r A : Hy ℝ)
    (c : Hy (ℝ → V 3 → V 3 → V 3 → E)) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (t : Hy (X → ℝ)) (x u v : Hy (X → V 3)) (y : Hy X),
    AllJetAt b 1 (fun z => t z - t y) y →
    AllJetAt b 1 (fun z => x z - x y) y →
    WarmPlot b τ ω q r u v y →
    AllJetAt b A (fun z => c (t z) (x z) (u z) (v z)) y

/-! ## Estimates -/

/-- Unit-scale regularity in time of the matrix coefficients. -/
def EntryNice {X Y : Type} (b : Budget) (A : Hy ℝ) (T : Hy (ℝ → Op X Y)) : Prop :=
  ∀ (x : Hy X) (y : Hy Y) (r : Hy ℝ), AllJetAt b A (fun t => mat (T t) y x) r

namespace Triad

variable [Fintype I] [Fintype J] [Fintype K] [Freq]

/-- Conclusion of the division theorem. -/
structure Estimates (b : Budget) (τ ω : Bool) (d : Hy (Triad I J K)) (A : Hy ℝ) : Prop where
  warm : Warm b τ ω d.q d.r (A / d.s) d.core
  nice_vertex : EntryNice b A d.vertex
  nice_normal : EntryNice b (A / d.s) d.normal
  nice_error : ∃ B : Hy ℝ, Tame B ∧ EntryNice subpow B (d.error capFreq)
  fee_normal (t : Hy ℝ) : Fee b d.p d.q d.r (d.normal t) (A / d.s)
  fee_error (t : Hy ℝ) : Fee b d.p d.q d.r (d.error capFreq t) (A / d.s)

end Triad

/-- Scalar-mode angular division theorem. -/
class ModalAPI : Prop where
  estimates [Freq] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {b : Budget} {a c : Mode} {ω : Bool} {d : Hy (Triad I J K)} {A : Hy ℝ}
      (h : Triad.Good b a c ω d A) :
      Triad.Estimates b c.orient ω d A

namespace Triad.Good
export ModalAPI (estimates)
end Triad.Good

/-! ## Quantization formulas and support -/

attribute [irreducible] Triad.core genOp comm Triad.normal Triad.vertex Triad.error

theorem mat_emit (m : TriSym I J K) (mask : Λ 3 → ℂ) (t : ℝ)
    (i : Port I) (j : Port J) (k : Port K) :
    mat (emit m mask t) k (i, j) =
      mask (k.1 - i.1 - j.1) *
        analyze (fun x => m t x (freq i.1) (freq j.1) (freq k.1) k.2 (i.2, j.2))
          (k.1 - i.1 - j.1) := mat_liftK _ _ _

theorem box_emit {m : TriSym I J K} {mask : Λ 3 → ℂ} {t : ℝ}
    {a : Set (Port I)} {b : Set (Port J)} {c : Set (Port K)}
    (h : ∀ (i : Port I) (j : Port J) (k : Port K) (x : V 3),
      mask (k.1 - i.1 - j.1) ≠ 0 → m t x (freq i.1) (freq j.1) (freq k.1) ≠ 0 →
      i ∈ a ∧ j ∈ b ∧ k ∈ c) :
    Box (a ×ˢ b) c (emit m mask t) := by
  have aux (i : Port I) (j : Port J) (k : Port K) (h' : ¬(i ∈ a ∧ j ∈ b ∧ k ∈ c)) :
      mat (emit m mask t) k (i, j) = 0 := by
    rw [mat_emit, mul_eq_zero]
    refine or_iff_not_imp_left.mpr fun hx => ?_
    have e (x) : m t x (freq i.1) (freq j.1) (freq k.1) = 0 :=
      not_ne_iff.mp fun g => h' (h i j k x hx g)
    simp only [e]
    exact congrFun (map_zero analyze) _
  unfold emit at *
  simp only [mat_liftK] at aux
  exact ⟨inSupp_by_lift fun k ij hn => aux ij.1 ij.2 k (fun g => hn ⟨g.1, g.2.1⟩),
    outSupp_by_lift fun k hn ij => aux ij.1 ij.2 k (fun g => hn g.2.2)⟩

attribute [irreducible] emit

namespace Triad

variable (d : Triad I J K) (t : ℝ) (i : Port I) (j : Port J) (k : Port K)

theorem mat_vertex :
    mat (d.vertex t) k (i, j) =
      analyze (fun x => d.m t x (freq i.1) (freq j.1) (freq k.1) k.2 (i.2, j.2))
        (k.1 - i.1 - j.1) := by
  rw [vertex, mat_emit, Pi.one_apply, one_mul]

theorem mat_normal :
    mat (d.normal t) k (i, j) =
      smallShift d.p (k.1 - i.1 - j.1) *
        analyze (fun x => d.core t x (freq j.1) (freq k.1) k.2 (i.2, j.2))
          (k.1 - i.1 - j.1) := by
  rw [normal, mat_emit]

variable {d t} {a : Set (Port I)} {b : Set (Port J)} {c : Set (Port K)}

theorem box_vertex
    (h : ∀ (i : Port I) (j : Port J) (k : Port K) (x : V 3),
      d.m t x (freq i.1) (freq j.1) (freq k.1) ≠ 0 → i ∈ a ∧ j ∈ b ∧ k ∈ c) :
    Box (a ×ˢ b) c (d.vertex t) := by
  rw [vertex]
  exact box_emit fun i j k x _ => h i j k x

theorem box_normal
    (h : ∀ (i : Port I) (j : Port J) (k : Port K) (x : V 3),
      ‖freq (k.1 - i.1 - j.1)‖ ≤ Real.sqrt d.p →
      d.m t x (freq k.1 - freq j.1) (freq j.1) (freq k.1) ≠ 0 → i ∈ a ∧ j ∈ b ∧ k ∈ c) :
    Box (a ×ˢ b) c (d.normal t) := by
  rw [normal]
  refine box_emit fun i j k x hs hm => h i j k x ?_ ?_
  · exact not_not.mp fun g => hs (ite_eq_right g)
  · rw [core] at hm
    exact fun g => hm (by rw [g, smul_zero])

theorem division [Fintype I] [Fintype J] [Fintype K] (d : Triad I J K) (cap t : ℝ) :
    d.vertex t =
      comm (genOp I cap 0 d.f) (genOp J cap 0 d.g) (genOp K cap 1 d.h) d.normal t +
      d.error cap t := by
  rw [error, add_sub_cancel]

end Triad

/-! ## Entry derivatives -/

namespace EntryNice
variable {X Y : Type} {b : Budget} {A : Hy ℝ} {T : Hy (ℝ → Op X Y)}

theorem contDiff (h : EntryNice b A T) (n : ℕ) :
    Ev (∀ y x, ContDiff ℝ n (fun t => mat (T t) y x)) := by
  refine Testable.ev_all fun y => Testable.ev_all fun x => ?_
  exact (Testable.ev_all fun t => (h x y t n).cd).mono fun g => contDiff_iff_contDiffAt.mpr g

theorem continuous (h : EntryNice b A T) :
    Ev (∀ y x, Continuous (fun t => mat (T t) y x)) :=
  (h.contDiff 0).mono fun g y x => (g y x).continuous

theorem hasDerivAt (h : EntryNice b A T) :
    Ev (∀ y x t, HasDerivAt (fun s => mat (T s) y x) (mat (dop T t) y x) t) := by
  refine (h.contDiff 1).mono fun g y x t => ?_
  change HasDerivAt _ (tdiff t (fun s => mat (T s) y x)) t
  have h' := (g y x).differentiable (by simp) t
  rw [tdiff_eq h']
  exact h'.hasDerivAt

protected theorem dop (h : EntryNice b A T) : EntryNice b A (dop T) := by
  intro x y t
  have hd : AllJetAt b A (fun r => deriv (fun s => mat (T s) y x) r) t := by
    simpa only [one_mul, deriv] using (h x y t).fderiv.clm_apply_const (c := 1) (.const _)
  exact hd.congr (h.hasDerivAt.mono fun g =>
    Filter.Eventually.of_forall (fun r => (g y x r).deriv.symm))

end EntryNice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular
