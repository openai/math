module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.RealmsOfAngularSymbols
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.Integer


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

/-- Slot system and shift, with geometric price data.
Validity (`Valid`) includes ruling out lattice zeros. -/
structure Packet (R : Realm X ι) where
  /-- First slot of the encounter; constraints at `b` include the mean. -/
  b : ℕ
  /-- Shift (radians); zero at fast slots. -/
  ξ : ℕ → Vec R.A
  /-- Phase gradients in each slot's units. -/
  k : ι → Vec R.A
  /-- Global geometry price. -/
  C : ℝ
  /-- Frequency lower bound (in slot units). -/
  freq : ℕ → ℝ
  /-- Lattice test window (some slack on angle rate). -/
  width : ℕ → ℝ

variable {R : Realm X ι}

/-- Divergence for a triple of operators. -/
def div (D : Vec R.Op) : Vec R.A →ₗ[𝓒] R.A where
  toFun a := ∑ i, D i (a i)
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]

theorem div_apply (D : Vec R.Op) (a) : div D a = ∑ i, D i (a i) := rfl

/-- Gradient. -/
def grad (D : Vec R.Op) : R.A →ₗ[𝓒] Vec R.A := LinearMap.pi D

@[simp] theorem grad_apply (D : Vec R.Op) (a i) : grad D a i = D i a := rfl

/-- Vanishing curl. -/
def ClosedFor (D : Vec R.Op) (b : Vec R.A) : Prop := ∀ i j, D i (b j) = D j (b i)

/-- Parameter covector is real and independent of angles and of time along each tube. -/
structure Fixed (k : Vec R.A) : Prop where
  real (x θ) : star (R.ve x θ k) = R.ve x θ k
  free : R.freeV 0 k
  tube {T} (hT : T ∈ R.tubes) {t} (ht : t ∈ T.I) (θ) :
    R.ve (T.path t) θ k = R.ve (T.path T.o) θ k

def Realm.slot (R : Realm X ι) (q : ℕ) := Finset.univ.filter (R.lev · = q)

namespace Packet

variable (p : Packet R)

abbrev slots := Ico p.b R.n
abbrev proj (q : ℕ) := R.part p.b q

/-- Slot derivative without shift. -/
def D₀ (q : ℕ) : Vec R.Op := fun j =>
  ∑ i ∈ R.slot q, (LinearMap.mulLeft 𝓒 (p.k i j)).comp (R.d i)

/-- Shifted slot derivative triple, in slot units. -/
def D (q : ℕ) : Vec R.Op := fun j =>
  LinearMap.mulLeft 𝓒 (cI • p.ξ q j) + p.D₀ q j

theorem D₀_apply (q i a) : p.D₀ q i a = ∑ j ∈ R.slot q, p.k j i * R.d j a := by
  simp only [D₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

theorem D_eq (q i a) : p.D q i a = cI • (p.ξ q i * a) + p.D₀ q i a := by
  rw [D, LinearMap.add_apply, LinearMap.mulLeft_apply, smul_mul_assoc]

theorem D_apply (q j a) :
    p.D q j a = cI • (p.ξ q j * a) +
      ∑ i ∈ R.slot q, p.k i j * R.d i a := by
  rw [D_eq, D₀_apply]

/-- Divergence-free at the packet derivative, read detail by detail. -/
def Sol (a : Vec R.A) : Prop := ∀ q ∈ p.slots, div (p.D q) (vec (p.proj q) a) = 0

/-- Curl-free at the packet derivative, read detail by detail. -/
def Grad (a : Vec R.A) : Prop := ∀ q ∈ p.slots, ClosedFor (p.D q) (vec (p.proj q) a)

/-- Modes tested in the lattice condition (irrespective of apertures). -/
structure Mode (q : ℕ) (m : Θ ι) : Prop where
  integer : ∀ i, m i ∈ cInt
  bound : ‖m‖ ≤ p.width q
  here (i) (hi : R.lev i ≠ q) : m i = 0
  active : q = p.b ∨ m ≠ 0

/-- Wave covector in slot units (still in label coordinates). -/
def freqVec (q : ℕ) (m : Θ ι) :=
  p.ξ q + ∑ i ∈ R.slot q, ((2 * cpi * m i : 𝓡) : 𝓒) • p.k i

/-- Pointwise reciprocal is a symbol too. Used on nonvanishing denominators. -/
def Reciprocal (a : R.A) : Prop :=
  (fun x θ => (R.eval x θ a)⁻¹) ∈ R.alg

/-- Lattice condition and basic prices. Note `Mode` can test modes outside
apertures as well; reciprocals must still be symbols in this realm. -/
structure Valid : Prop where
  b_lt : p.b < R.n
  slot_cap : R.n ≤ 1000
  angle_cap : Fintype.card ι ≤ 1000
  price : 1 < p.C
  width_gt {q} (hq : q ∈ p.slots) : R.rate q < p.width q
  width_le {q} (hq : q ∈ p.slots) : p.width q ≤ p.C
  freq_pos {q} (hq : q ∈ p.slots) : 0 < p.freq q
  fixed_ξ {q} (hq : q ∈ p.slots) : Fixed (p.ξ q)
  fast {q} (hq : q ∈ p.slots) (gt : p.b < q) : p.ξ q = 0
  fixed_k (i) (hi : R.lev i ∈ p.slots) : Fixed (p.k i)
  lower {q m} (hq : q ∈ p.slots) (hm : p.Mode q m) (x θ) :
    p.freq q ≤ ‖R.ve x θ (p.freqVec q m)‖
  recip {q m} (hq : q ∈ p.slots) (hm : p.Mode q m) :
    Reciprocal (p.freqVec q m ⬝ᵥ p.freqVec q m)

/-- The basic assumptions while working at a slot. -/
structure Here (q : ℕ) : Prop where
  valid : p.Valid
  mem : q ∈ p.slots

/-- Degree −1 operator at one slot, encoded as a tuple to contract with.
Includes projection to the given detail; local in non-angle parameters. -/
structure Homotopy (q : ℕ) (h : Vec R.Op) : Prop where
  before (i a) : h i (p.proj q a) = h i a
  after (i a) : p.proj q (h i a) = h i a
  comm (i j a) : h i (p.D q j a) = p.D q j (h i a)
  natural (L : R.Op) (hL : ∀ a, p.proj q (L a) = L (p.proj q a))
    (hc : ∀ i a, p.D q i (L a) = L (p.D q i a)) (i a) : h i (L a) = L (h i a)
  contraction (a) : ∑ i, p.D q i (h i a) = p.proj q a
  bound (i) {x a B} (ha : R.At x a B) :
    R.At x (h i a) (p.C ^ 10000 * B / p.freq q)

end Packet

/-! ### Frame stack -/

/-- Label frame `F` and skew coefficient `B` (skew in the application,
not needed in general). -/
structure Frame (R : Realm X ι) where
  F : Mat R.A
  B : Mat R.A

namespace Frame
variable (N : Frame R)
def G := N.Fᵀ * N.F
/-- Cofactor. -/
def C := N.F.adjugateᵀ
/-- Principal operator (equation modulo gradients). -/
def act : Vec R.A →ₗ[𝓒] Vec R.A :=
  (N.G.mulVecLin.restrictScalars 𝓒) +
    (N.B.mulVecLin.restrictScalars 𝓒).comp (vec R.P)

theorem act_apply (a) : N.act a = N.G *ᵥ a + N.B *ᵥ vec R.P a := rfl
end Frame

/-- Pointwise coercivity, typically a consequence of sector control.
Only the inequalities in sharp norm are needed, besides a sign. -/
structure Sector (F : Mat 𝓒) : Prop where
  pos (a : Vec 𝓒) : 0 ≤ cre (star a ⬝ᵥ ((Fᵀ * F) *ᵥ a))
  lower (a : Vec 𝓒) : ‖F *ᵥ a‖ ^ 2 ≤ ‖cre (star a ⬝ᵥ ((Fᵀ * F) *ᵥ a))‖
  dual_lower (d : Vec 𝓒) (hd : star d = d) :
    let k := F.adjugateᵀ *ᵥ d
    ‖k‖ ^ 2 ≤ ‖k ⬝ᵥ k‖

/-- Differentiation along tubes, recorded via primitive. -/
def Moves (f g : R.A) : Prop :=
  ∀ T ∈ R.tubes, ∀ t ∈ T.I, ∀ θ, R.eval (T.path t) θ f - R.eval (T.path T.o) θ f =
    intervalIntegral T.o t fun s => T.speed s * R.eval (T.path s) θ g

/-- Pointwise row condition in label space. -/
def Row (A : Mat 𝓒) (k : Vec 𝓒) := ∃ l, A = Matrix.vecMulVec l k

/-- Stack of frames indexed by slot. At slot `q` the frame before applying
its shear, the shear increments `H` and their time derivatives `J`.
See `Packet.Layer` for the law going from node `q` to `q + 1`. -/
structure Stack (R : Realm X ι) where
  N : ℕ → Frame R
  H : ℕ → Mat R.A
  J : ℕ → Mat R.A

namespace Packet
variable (p : Packet R)

structure Framed (q : ℕ) (n : Frame R) : Prop where
  freeF : R.freeM q n.F
  freeB : R.freeM q n.B
  sizeF (x θ) : ‖R.me x θ n.F‖ ≤ p.C
  sizeB (x θ) : ‖R.me x θ n.B‖ ≤ p.C
  det (x θ) : (R.me x θ n.F).det = 1
  sector (x θ) : Sector (R.me x θ n.F)

/-- Oscillatory matrix, through the slot, trace free and row-closed. -/
structure Ripple (q : ℕ) (A : Mat R.A) : Prop where
  free : R.freeM (q + 1) A
  trace : A.trace = 0
  row (i) : ClosedFor (p.D₀ q) (A i)
  mean (i j) : R.cut q (A i j) = 0

/-- Exact shear update of the label frame and skew coefficient. -/
structure Layer (s : Stack R) (q : ℕ) : Prop where
  here : p.Here q
  parent : p.Framed q (s.N q)
  child : p.Framed (q + 1) (s.N (q + 1))
  rippleH : p.Ripple q (s.H q)
  rippleJ : p.Ripple q (s.J q)
  rank (x θ) : ∃ k, star k = k ∧ Row (R.me x θ (s.H q)) k ∧ Row (R.me x θ (s.J q)) k
  moves (i j) : Moves (s.H q i j) (s.J q i j)
  frame : (s.N (q + 1)).F = (s.N q).F * (1 + s.H q)
  skew :
    let A := 1 + s.H q; let J := s.J q; let G := (s.N q).G
    (s.N (q + 1)).B = Aᵀ * (s.N q).B * A + Aᵀ * G * J - Jᵀ * G * A

/-- Basic geometry through the stack; for further conditions see `RR`, `RX`. -/
structure Stage (s : Stack R) : Prop where
  valid : p.Valid
  layer : ∀ {q}, q ∈ p.slots → p.Layer s q

theorem Stage.nodes {p : Packet R} {s} (h : p.Stage s)
    (q) (hq : q ∈ Icc p.b R.n) : p.Framed q (s.N q) := by
  rcases le_or_gt q p.b with le | gt
  · exact (h.layer ⟨hq.1, le.trans_lt h.valid.b_lt⟩).parent
  · cases q with
    | zero => exact False.elim (Nat.not_lt_zero _ gt)
    | succ q => exact (h.layer ⟨Nat.le_of_lt_succ gt, hq.2⟩).child

end Packet

/-! ### Geometry on a fiber

No near-internal dependence of the case split (or the longitudinal
direction, estimated constants etc.) on the fiber is needed.
-/

/-- Fix a slot `q`. One tube at all its times; vary only the slot angles. -/
structure Fiber (p : Packet R) (q : ℕ) (T : Tube X) where
  center : Θ ι

section

variable {p : Packet R} {q : ℕ} {T : Tube X} (f : Fiber p q T)

namespace Fiber

def circle : Set (Θ ι) :=
  {θ | ∀ i, R.lev i ≠ q → θ i = f.center i}

abbrev xi := R.ve (T.path T.o) f.center (p.ξ q)

abbrev ev (_f : Fiber p q T) t := R.eval (T.path t)
abbrev ve (_f : Fiber p q T) t := R.ve (T.path t)
abbrev me (_f : Fiber p q T) t := R.me (T.path t)

/-- Scalar plane-through-origin condition eliminating a cross term (normal b;
allow zero for no constraint). Written without Fourier support, often
immediate from ξ and slope geometry or from longitudinal dependence. -/
def Kills (t : 𝓡) (b : Vec 𝓒) : Prop :=
  ∀ θ ∈ f.circle, ∀ a, R.free (q + 1) a →
    b ⬝ᵥ (fun j => f.ev t θ (p.D q j a)) = 0

/-- Early part (complement of `late`) handled by an absorbable energy.
`late` can be all of the tube, or empty. -/
def Early (n : Frame R) (late : Set 𝓡) : Prop :=
  (∀ t ∈ T.I, t ∉ late → ∀ r ∈ Icc T.o t, r ∉ late) ∧
  ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ w : 𝓡 → ℝ, ∀ t ∈ T.I, t ∉ late →
    w t ∈ Icc 1 p.C ∧
    ∀ r ∈ Icc T.o t, ∀ θ ∈ f.circle,
      ‖f.me t θ n.C * f.me t θ n.B * (f.me r θ n.C)ᵀ‖ ≤ δ * w t / w r

/-- Weak fiber, either leaf or fast slot. -/
def Weak (n : Frame R) : Prop :=
  ∃ late, f.Early n late ∧
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ T.I ∩ late, ∃ b, f.Kills t b ∧
      ∀ r ∈ Icc T.o t ∩ late, ∀ θ ∈ f.circle,
        ‖f.me t θ n.C * (f.me t θ n.B - crossHat b) * (f.me r θ n.C)ᵀ‖ ≤ δ

/-- Slot differentiation on arbitrary symbols through this slot is effectively
one-dimensional. In RX can use aperture invariance for **all** symbols. -/
structure Line (i : ι) (k : Vec 𝓒) : Prop where
  slot : R.lev i = q
  eq : ∀ t ∈ T.I, ∀ θ ∈ f.circle, ∀ a, R.free (q + 1) a → ∀ j,
    f.ev t θ (p.D₀ q j a) = k j * f.ev t θ (R.d i a)

/-- Parent skew term drops out of energy, up to tolerance. -/
def Planar (s : Stack R) : Prop :=
  ∀ t ∈ T.I, ∃ b, f.Kills t b ∧
    ‖f.me t f.center (s.N q).B - crossHat b‖ ≤ (p.C ^ 10000)⁻¹

/-- One-dimensional fast case. -/
def Slim (s : Stack R) : Prop :=
  f.Planar s ∧ ∃ i k, f.Line i k

/-- Late submotions. -/
def Travels (n : Frame R) (late : Set 𝓡) (γ : ℝ) : Prop :=
  ∀ t ∈ T.I ∩ late, ∀ r ∈ T.I ∩ late, ∀ θ ∈ f.circle,
    ‖f.me t θ n.F * (f.me r θ n.C)ᵀ‖ ≤ γ

end Fiber

/-- Physical prices needed on a late fiber. -/
structure Breeze (n : Frame R) (L : Set 𝓡) (γ : ℝ) : Prop where
  travels : f.Travels n L γ
  curl : ∀ t ∈ T.I ∩ L, ∀ θ ∈ f.circle,
    ‖f.me t θ n.C * f.me t θ n.B * (f.me t θ n.C)ᵀ‖ ≤ γ

/-- Tangential vanishing at shift. -/
def Plan (n : Frame R) (L : Set 𝓡) : Prop :=
  ∀ t ∈ T.I ∩ L, ∀ θ ∈ f.circle,
    ∀ a b, f.xi ⬝ᵥ a = 0 → f.xi ⬝ᵥ b = 0 →
      a ⬝ᵥ (f.me t θ n.B *ᵥ b) = 0

namespace Fiber

/-- Large shift: angular derivative is small in the dual metric compared
with frequency. -/
structure Large (n : Frame R) (late : Set 𝓡) (γ : ℝ) : Prop extends Breeze f n late γ where
  plan : Plan f n late
  ratio : ∃ i k, f.Line i k ∧
    ∀ t ∈ T.I ∩ late, ∀ θ ∈ f.circle, ∀ η ∈ f.circle,
      R.rate q * ‖f.me t θ n.C *ᵥ k‖ ≤ ‖f.me t η n.C *ᵥ f.xi‖ / γ ^ 100

end Fiber

end

/-- Global phase for the change of variables through the shear.
Usually `U=exp(-i ξ·h)` for a displacement `h`.
`α` is the logarithmic time derivative. -/
structure Gauge (p : Packet R) (s : Stack R) where
  U : R.A
  V : R.A
  α : R.A
  freeU : R.free (p.b + 1) U
  freeV : R.free (p.b + 1) V
  freeα : R.free (p.b + 1) α
  UV : U * V = 1
  boundU : ‖U‖ ≤ p.C
  boundV : ‖V‖ ≤ p.C
  boundα : ‖α‖ ≤ p.C ^ 10
  movesU : Moves U (α * U)
  movesV : Moves V (-α * V)
  gradU (j) : p.D₀ p.b j U = - cI • (U * ((s.H p.b)ᵀ *ᵥ p.ξ p.b) j)
  gradα (j) : p.D₀ p.b j α = - cI • (((s.J p.b)ᵀ *ᵥ p.ξ p.b) j)
  tangentH (a) (ha : R.free (p.b + 1) a) : (s.H p.b)ᵀ *ᵥ (fun j => p.D₀ p.b j a) = 0
  tangentJ (a) (ha : R.free (p.b + 1) a) : (s.J p.b)ᵀ *ᵥ (fun j => p.D₀ p.b j a) = 0

namespace Fiber

variable {p : Packet R} {s : Stack R} {T : Tube X} (f : Fiber p p.b T)

/-- Physical size of the velocity gradient, and size with slot slope
replaced by tilt error. Formula adapted to slopes normalized to vertical
component 1: takes the range vector to be the last column. -/
def Shear (s : Stack R) (γ : ℝ) (k : Vec 𝓒) (η : 𝓒) (t : 𝓡) : Prop :=
  ∀ θ ∈ f.circle,
    let F := f.me t θ (s.N p.b).F
    let C := f.me t θ (s.N p.b).C
    let J := f.me t θ (s.J p.b)
    let l := Jᵀ 2
    J = Matrix.vecMulVec l k ∧
    ‖F *ᵥ l‖ * ‖C *ᵥ k‖ ≤ γ ∧
    ‖F *ᵥ l‖ * ‖C *ᵥ (f.xi - η • k)‖ ≤ (γ ^ 100)⁻¹

/-- Late tilt estimate in longitudinal covariant coordinates. We budget
how close the shift is to a multiple η of the slope (in physical units,
weighted by shear). In Moderate, η may depend on fiber but must
work simultaneously over its late times and whole circle. -/
structure Tilt (g : Gauge p s) (γ : ℝ) (i : ι) (k : Vec 𝓒) (η : 𝓒) (t : 𝓡) : Prop where
  phase : ∀ θ ∈ f.circle, ‖f.ev t θ g.α‖ ≤ (γ ^ 100)⁻¹ ∧
    ‖f.ev t θ (R.d i g.α)‖ ≤ (γ ^ 100)⁻¹
  mean (r) : Still i (s.J p.b r 2)
  shear : f.Shear s γ k η t

structure Moderate (g : Gauge p s) (late : Set 𝓡) (γ : ℝ) : Prop where
  planar : f.Planar s
  travels : f.Travels (s.N p.b) late γ
  tilted : ∃ i k η, f.Line i k ∧ ‖η‖ ≤ p.C ∧
    ∀ t ∈ T.I ∩ late, f.Tilt g γ i k η t

end Fiber

/-! ### One-dimensional ticket

This additional RR option lets the geometry supplier bring a specialized
stability analysis, e.g. for an amplifying final shear. -/

structure Ribbon {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (I : Set 𝓡) (f : 𝓡 → 𝓡 → E) : Prop where
  reg : ∀ t ∈ I, Regular (f t)
  periodic : ∀ t ∈ I, Function.Periodic (f t) 1
  ni : NearlyInternalOn (uncurry f) (I ×ˢ univ)

theorem Ribbon.pi {I} {a : 𝓡 → 𝓡 → Vec 𝓒}
    (h : ∀ i, Ribbon I (fun t y => a t y i)) : Ribbon I a where
  reg t ht := .pi fun i => (h i).reg t ht
  periodic t ht y := funext fun i => (h i).periodic t ht y
  ni := .pi fun i => (h i).ni

/-- One-dimensional stability. Scalars for the memory kernel can be
real or complex. Period one; angular normal `k`; shift `ξ` in radians.
Memory `q` already includes any discount and speed factors. -/
def Ribbon.Stable {K : Type} [SMul K (Vec 𝓒)]
    (I : Set 𝓡) (o : 𝓡) (μ : 𝓡 → 𝓡 → K) (w : 𝓡 → ℝ) (price : ℝ)
    (k ξ : Vec 𝓒) (G B : 𝓡 → 𝓡 → Mat 𝓒) : Prop :=
  ∀ (a q r : 𝓡 → 𝓡 → Vec 𝓒) (φ : 𝓡 → 𝓡 → 𝓒),
    Ribbon I a → Ribbon I q → Ribbon I r → Ribbon I φ →
    (∀ t ∈ I, ∀ y, q t y = intervalIntegral o t fun s => μ t s • a s y) →
    (∀ t ∈ I, ∀ y, cI * (ξ ⬝ᵥ a t y) + k ⬝ᵥ deriv (a t) y = 0) →
    (∀ t ∈ I, ∀ y, G t y *ᵥ a t y + B t y *ᵥ q t y +
      ((cI * φ t y) • ξ + deriv (φ t) y • k) = r t y) →
    ∀ M : ℝ, (∀ t ∈ I, ∀ y, ‖r t y‖ ≤ M * w t) →
      ∀ t ∈ I, ∀ y, ‖a t y‖ ≤ price * M * w t

def Ticket {T : Tube X} (w : T.Weight) (price : ℝ)
    (k ξ : Vec 𝓒) (G B : 𝓡 → 𝓡 → Mat 𝓒) : Prop :=
  Ribbon.Stable T.I T.o (fun t s => T.δ t s * T.speed s) w.w price k ξ G B

namespace Fiber

variable {p : Packet R} {T : Tube X}

def HasTicket (f : Fiber p p.b T) (w : T.Weight) (n : Frame R) : Prop :=
  ∃ i k, f.Line i k ∧
    ∃ y₀ : 𝓡,
      let θ y := f.center + (y - y₀) • axis i
      Ticket w p.C k f.xi (fun t y => f.me t (θ y) n.G) (fun t y => f.me t (θ y) n.B)

end Fiber

/-! ### Encounter hypotheses -/

namespace Packet
variable (p : Packet R)

/-- RR certificate on a single tube. -/
structure RR (s : Stack R) {T : Tube X} (w : T.Weight) : Prop where
  leaf (f : Fiber p p.b T) :
    let n := s.N (p.b + 1)
    f.HasTicket w n ∨ f.Weak n ∨
    ∃ late, f.Early n late ∧ ∃ γ ∈ Ioc 1 p.C,
      (f.Large n late γ ∨ ∃ g : Gauge p s, f.Moderate g late γ)
  fast (q : ℕ) (hq : q ∈ Ioo p.b R.n) (f : Fiber p q T) :
    f.Weak (s.N (q + 1)) ∨ f.Slim s

/-- A blank or very weak RX leaf. -/
structure Blank (s : Stack R) : Prop where
  gram (x θ) :
    ‖R.me x θ ((s.N (p.b + 1)).G - (s.N p.b).G)‖ ≤ (p.C ^ 10000)⁻¹
  skew (x θ) :
    ‖R.me x θ ((s.N (p.b + 1)).B - (s.N p.b).B)‖ ≤ (p.C ^ 10000)⁻¹
  planar : ∀ T ∈ R.tubes, ∀ f : Fiber p p.b T, f.Planar s

/-- RX certificate (all tubes), for a late inverse with complex strips.
No early excursion or exceptional ticket needed. Must choose the inversion
strategy globally in parameters. -/
structure RX (s : Stack R) : Prop where
  recip : ∀ q ∈ p.slots, ∀ m, p.Mode q m →
    let K := (s.N q).C *ᵥ p.freqVec q m
    Reciprocal (K ⬝ᵥ K)
  leaf : p.Blank s ∨
    ∃ γ ∈ Ioc 1 p.C,
      let n := s.N (p.b + 1)
      let K := n.C *ᵥ p.ξ p.b
      (Reciprocal (K ⬝ᵥ K) ∧ ∀ T ∈ R.tubes, ∀ f : Fiber p p.b T, f.Large n univ γ) ∨
      (∃ g : Gauge p s, ∀ T ∈ R.tubes, ∀ f : Fiber p p.b T, f.Moderate g univ γ)
  fast (q : ℕ) (hq : q ∈ Ioo p.b R.n) :
    ∀ T ∈ R.tubes, ∀ f : Fiber p q T, f.Slim s

end Packet

/-! ### Conclusions -/

def Tube.Weight.Cost {T : Tube X} (w : T.Weight) (a : Vec R.A) (B : ℝ) : Prop :=
  ∀ t ∈ T.I, ∀ θ, ‖R.ve (T.path t) θ a‖ ≤ B * w.w t

namespace Packet
variable (p : Packet R)

abbrev price := p.C ^ 1000000000

/-- The principal label equation at top of stack. -/
structure Solves (s : Stack R) (r a b : Vec R.A) : Prop where
  sol : p.Sol a
  grad : p.Grad b
  eq : (s.N R.n).act a + b = r

/-- Stability estimate (in RX, also gives tube support preservation). -/
def Stable (s : Stack R) {T : Tube X} (w : T.Weight) : Prop :=
  ∀ r a b, p.Solves s r a b → ∀ M, w.Cost r M →
    w.Cost a (p.price * M) ∧ w.Cost b (p.price * M)

/-- Variant: oscillation of a single fast weak slot. -/
def WeakStable (q : ℕ) (n : Frame R) {T : Tube X} (w : T.Weight) : Prop :=
  ∀ a r, R.freeV (q + 1) a → R.freeV (q + 1) r →
    vec (R.cut q) a = 0 → div (p.D q) a = 0 →
    ClosedFor (p.D q) (r - n.act a) →
    ∀ M, w.Cost r M → w.Cost a (p.price * M)

end Packet

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
