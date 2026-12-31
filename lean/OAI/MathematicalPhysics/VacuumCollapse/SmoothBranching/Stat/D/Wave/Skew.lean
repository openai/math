module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Link
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Tactic.Module

/-!
# Half-wave principal algebra and skew completion

Pointwise first-order calculation underlying the skew transport generator
(V.D1). Here we keep the differentiated fluxes intact. The
`Skew.source` formula is what left quantization produces with chart damping.
`Transport.skew` is a cancellation using the divergence identity between
the principal and first order coefficients of the reduced equation. It also
uses a projector sandwich: only the physical part of the frame compression
has symmetric part zero; the complementary rows are free and can be filled
to make the whole correction skew.

We then derive an exact solver for the step improving the residual in
first-order form. It gives a skew generator correction at subprincipal
order. Later the same algebraic step will be run also on rougher inserted
data, to deeper orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix EAlg Render Render.Gravity Bichar _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "N" => Mat 10 10

namespace Skew

@[expose] public section

/-- Time differential. -/
def e : T := Pi.single 0 1

section

variable (A : Ix → Ix → N) (B : Ix → N) (ζ : T) (τ : ℝ)
  (U : N) (dU : Ix → N) (dζ : Ix → T)

/-- Expansion for Hessian jets. Ambient derivatives are physical
differentiation scaled by R, with frequency drift included at i=0.
a is scalar ordering correction, τ is damping. When differentiating
ζ (scaled physical covector) we subtract out the scale derivative. -/
def hess (a : ℝ) (i j : Ix) : N :=
  let o k := dU k + e k • (a-τ) • U
  (ζ i • o j + ζ j • o i) + (dζ i j - e i * τ * ζ j) • U

/-- First-order coefficient of the equation symbol on shell. First-order
equation coefficients B have been rescaled to R normalization. -/
def source (a : ℝ) : N :=
  (∑ i, ∑ j, A i j * hess ζ τ U dU dζ a i j) + ∑ j, B j * (ζ j • U)

def op : N :=
  ∑ i, ∑ j, (ζ i * ζ j) • A i j

def FL (i : Ix) : N :=
  ∑ j, ζ j • (A i j + A j i)

end

/-- Correction for the generator.

No conjugate on the transpose. In particular the rule complexifies. -/
def correct {R : Type} [Ring R] (P r : Matrix SymIx SymIx R) :=
  r - (1 - P) * rᵀ

end

theorem correct_skew {P r : N} (hp : P * r = r) (ht : Pᵀ = P)
    (hs : P * (r + rᵀ) * P = 0) :
    correct P r + (correct P r)ᵀ = 0 := by
  have ht' : rᵀ * P = rᵀ := by rw [← ht, ← transpose_mul, hp]
  rw [Matrix.mul_add, hp, Matrix.add_mul, Matrix.mul_assoc, ht'] at hs
  rw [correct, transpose_sub, transpose_mul, transpose_transpose, transpose_sub,
    ht, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  rw [← hs]
  abel

private theorem time_eval (F : Ix → N) : ∑ i, e i • F i = F 0 := by
  simp [e, Pi.single_apply]

section

variable (A : Ix → Ix → N) (B : Ix → N) (ζ : T) (τ : ℝ)
  (U : N) (dU : Ix → N) (dζ : Ix → T)

private theorem flux_sum (o : Ix → N) :
    (∑ i, ∑ j, A i j * (ζ i • o j + ζ j • o i)) = ∑ i, FL A ζ i * o i := by
  simp only [FL, Matrix.sum_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, add_comm]

private def weight : N :=
  (∑ i, ∑ j, (dζ i j - e i * τ * ζ j) • A i j) + ∑ j, ζ j • B j

private theorem source_eq (a : ℝ) :
    source A B ζ τ U dU dζ a =
    (∑ i, FL A ζ i * dU i) + FL A ζ 0 * ((a-τ) • U) +
      weight A B ζ τ dζ * U := by
  let o := fun k => dU k + e k • ((a-τ) • U)
  have s : ∑ i, ∑ j, A i j * hess ζ τ U dU dζ a i j =
      (∑ i, FL A ζ i * o i) +
      (∑ i, ∑ j, (dζ i j - e i * τ * ζ j) • A i j) * U := by
    rw [← flux_sum]
    simp only [hess, Matrix.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [source, s, weight, Matrix.add_mul _ _ U]
  simp only [o, Matrix.sum_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, time_eval, add_assoc]

private theorem transpose_FL (ha : ∀ i j, (A i j)ᵀ = A j i) (i : Ix) :
    (FL A ζ i)ᵀ = FL A ζ i := by
  rw [FL, transpose_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [transpose_smul, transpose_add, ha, ha, add_comm]

end

/-! ## Flux balance -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Four directional derivatives. -/
@[expose] def der (x : X) (Y : Ix → X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (i : Ix) :=
  fderiv ℝ f x (Y i)

variable {x : X} {Y : Ix → X}

section

variable {f g : X → N} {ζ : X → T}

private theorem der_mul (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ g x) (i : Ix) :
    der x Y (fun y => f y * g y) i = der x Y f i * g x + f x * der x Y g i :=
  isBoundedBilinearMap_matrix_mul.fderiv_comp_apply h k _

private theorem der_transpose (h : DifferentiableAt ℝ f x) (i : Ix) :
    der x Y (fun y => (f y)ᵀ) i = (der x Y f i)ᵀ := by
  change fderiv ℝ (transposeL ∘ f) x _ = _
  rw [fderiv_comp x transposeL.differentiableAt h, transposeL.fderiv]
  rfl

private theorem der_smul (h : DifferentiableAt ℝ ζ x) (k : DifferentiableAt ℝ f x) (i j : Ix) :
    der x Y (fun y => ζ y j • f y) i = ζ x j • der x Y f i + der x Y ζ i j • f x := by
  rw [der, fderiv_fun_smul (differentiableAt_pi.mp h j) k, fderiv_apply h]
  rfl

private theorem der_neg (f : X → N) (i : Ix) :
    der x Y (fun y => -f y) i = -der x Y f i := by
  rw [der, fderiv_fun_neg]
  rfl

private theorem der_sum {f : Ix → X → N} (h : ∀ j, DifferentiableAt ℝ (f j) x) (i : Ix) :
    der x Y (fun y => ∑ j, f j y) i = ∑ j, der x Y (f j) i := by
  rw [der, fderiv_fun_sum (fun j _ => h j), _root_.sum_apply]
  rfl

private theorem der_congr (h : f =ᶠ[𝓝 x] g) (i : Ix) : der x Y f i = der x Y g i :=
  DFunLike.congr_fun h.fderiv_eq _

end

/-- Principal and first-order coefficients obeying the divergence relation. -/
structure Balanced (x : X) (Y : Ix → X)
    (A : X → Ix → Ix → N) (B : Ix → N) : Prop where
  smooth (i j : Ix) : DifferentiableAt ℝ (fun y => A y i j) x
  symm (i j : Ix) : (A x i j)ᵀ = A x j i
  div (j : Ix) : B j + (B j)ᵀ = ∑ i, der x Y (fun y => A y i j + A y j i) i

variable {A : X → Ix → Ix → N} {B : Ix → N} {ζ : X → T}

namespace Balanced

variable (h : Balanced x Y A B) (hz : DifferentiableAt ℝ ζ x)
include h hz

theorem diff_FL (i : Ix) : DifferentiableAt ℝ (fun y => FL (A y) (ζ y) i) x :=
  DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_pi.mp hz j).smul ((h.smooth i j).add (h.smooth j i))

private theorem fluxDiv :
    (∑ i, der x Y (fun y => FL (A y) (ζ y) i) i) =
    (∑ j, ζ x j • (B j + (B j)ᵀ)) +
      ∑ i, ∑ j, der x Y ζ i j • (A x i j + A x j i) := by
  have s (i) : der x Y (fun y => FL (A y) (ζ y) i) i =
      ∑ j, (ζ x j • der x Y (fun y => A y i j + A y j i) i +
        der x Y ζ i j • (A x i j + A x j i)) := by
    unfold FL
    have k (j) := (h.smooth i j).fun_add (h.smooth j i)
    rw [der_sum (fun j => (differentiableAt_pi.mp hz j).fun_smul (k j))]
    exact Finset.sum_congr rfl fun _ _ => der_smul hz (k _) _ _
  simp only [s, Finset.sum_add_distrib, h.div, Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem weight_add (τ : ℝ) :
    weight (A x) B (ζ x) τ (der x Y ζ) +
    (weight (A x) B (ζ x) τ (der x Y ζ))ᵀ =
      (∑ i, der x Y (fun y => FL (A y) (ζ y) i) i) - τ • FL (A x) (ζ x) 0 := by
  rw [h.fluxDiv hz, weight, transpose_add, add_add_add_comm, add_comm, add_sub_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [transpose_sum, transpose_smul, smul_add, Finset.sum_add_distrib]
  · rw [← time_eval (fun i => τ • FL (A x) (ζ x) i)]
    simp only [transpose_sum, transpose_smul, h.symm, FL, Finset.smul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [← smul_add, sub_smul, mul_smul, mul_smul]

end Balanced

variable {U P : X → N}

private theorem current_one (hu : DifferentiableAt ℝ U x)
    {L : X → N} (hl : DifferentiableAt ℝ L x) (hs : (L x)ᵀ = L x) (i : Ix) :
    let a := (U x)ᵀ * (L x * der x Y U i)
    der x Y (fun y => (U y)ᵀ * L y * U y) i =
      a + aᵀ + (U x)ᵀ * der x Y L i * U x := by
  dsimp only
  rw [der_mul (hu.matrix_transpose.matrix_mul hl) hu, der_mul hu.matrix_transpose hl,
    der_transpose hu, transpose_mul, transpose_mul, hs, transpose_transpose,
    Matrix.add_mul, ← Matrix.mul_assoc]
  abel

private theorem collect (A : Ix → Ix → N) (B : Ix → N) (ζ : T) (τ : ℝ)
    (U : N) (dU : Ix → N) (dζ : Ix → T) (a : ℝ)
    (ha : ∀ i j, (A i j)ᵀ = A j i) :
    let F i := Uᵀ * (FL A ζ i * dU i)
    let L := Uᵀ * FL A ζ 0 * U
    let W := weight A B ζ τ dζ
    let C := Uᵀ * source A B ζ τ U dU dζ a
    C + Cᵀ = (∑ i, (F i + (F i)ᵀ)) + (2 * (a - τ)) • L + Uᵀ * (W + Wᵀ) * U := by
  intro F L W C
  have hc : C = (∑ i, F i) + (a - τ) • L + Uᵀ * W * U := by
    dsimp only [C]
    rw [source_eq, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_sum, ← Matrix.mul_assoc _ (FL _ _ 0), ← Matrix.mul_assoc _ _ U]
  have hl : Lᵀ = L := by
    unfold L
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_FL _ _ ha, Matrix.mul_assoc]
  rw [hc, transpose_add, transpose_add, transpose_sum, transpose_smul, hl,
    transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, Finset.sum_add_distrib, two_mul, add_smul]
  abel

theorem Balanced.balance (h : Balanced x Y A B)
    (hz : DifferentiableAt ℝ ζ x) (hu : DifferentiableAt ℝ U x)
    (τ a : ℝ) :
    let L (y : X) := FL (A y) (ζ y)
    let Q (i : Ix) (y : X) := (U y)ᵀ * L y i * U y
    let r := source (A x) B (ζ x) τ (U x) (der x Y U) (der x Y ζ) a
    (U x)ᵀ * r + ((U x)ᵀ * r)ᵀ =
      (∑ i, der x Y (Q i) i) + (2*a - 3*τ) • Q 0 x := by
  have hi (i : Ix) := current_one (Y := Y) hu (h.diff_FL hz i)
    (transpose_FL _ _ h.symm i) i
  dsimp only at hi ⊢
  rw [collect _ _ _ _ _ _ _ _ h.symm, h.weight_add hz, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [hi, Finset.sum_add_distrib]
  rw [show 2*a - 3*τ = 2*(a-τ) - τ by ring, sub_smul]
  abel

/-! ## Transport and skew -/

private theorem idempotent_der (hp : DifferentiableAt ℝ P x)
    (hs : ∀ᶠ y in 𝓝 x, P y * P y = P y) (i : Ix) :
    P x * der x Y P i * P x = 0 := by
  have h := der_congr (Y := Y) (f := fun y => P y * P y) hs i
  rw [der_mul hp hp] at h
  have h' := congrArg (· * P x) h
  rw [Matrix.add_mul, Matrix.mul_assoc, hs.self_of_nhds] at h'
  exact add_left_cancel (h'.trans (add_zero _).symm)

/-- Data for skew cancellation at the normalized phase point. `Y` = lifted
coordinate directions, `t` = ray velocity, `P` = polarization projector.
`a` is the scalar ordering correction. -/
structure Transport (x : X) (Y : Ix → X)
    (A : X → Ix → Ix → N) (B : Ix → N) (ζ t : X → T)
    (τ a : ℝ) (U P : X → N) : Prop extends Balanced x Y A B where
  dz : DifferentiableAt ℝ ζ x
  dt : DifferentiableAt ℝ t x
  du : DifferentiableAt ℝ U x
  dp : DifferentiableAt ℝ P x
  sq : ∀ᶠ y in 𝓝 x, P y * P y = P y
  proj : U x * P x = U x
  symmP : (P x)ᵀ = P x
  flux (i : Ix) : ∀ᶠ y in 𝓝 x, (U y)ᵀ * FL (A y) (ζ y) i * U y = -(t y i • P y)
  time : t x 0 = 1
  dilatation : ∑ i, der x Y t i i = 3*τ - 2*a

variable {t : X → T} {τ a : ℝ}

/-- Skew correction. -/
theorem Transport.skew (h : Transport x Y A B ζ t τ a U P) :
    let r := source (A x) B (ζ x) τ (U x) (der x Y U) (der x Y ζ) a
    let C := correct (P x) ((U x)ᵀ * r)
    C + Cᵀ = 0 := by
  dsimp only
  have ht : P x * (U x)ᵀ = (U x)ᵀ := by rw [← h.symmP, ← transpose_mul, h.proj]
  refine correct_skew (by rw [← Matrix.mul_assoc, ht]) h.symmP ?_
  have hi (i : Ix) :
      der x Y (fun y => (U y)ᵀ * FL (A y) (ζ y) i * U y) i =
        -(t x i • der x Y P i + der x Y t i i • P x) := by
    rw [der_congr (g := fun y => -(t y i • P y)) (h.flux i), der_neg, der_smul h.dt h.dp]
  rw [h.balance h.dz h.du]
  dsimp only
  rw [(h.flux 0).self_of_nhds, h.time, one_smul]
  simp only [hi, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, h.dilatation,
    ← neg_sub (3*τ) (2*a), neg_smul, smul_neg, neg_neg,
    neg_add, add_assoc, neg_add_cancel, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_sum, Matrix.sum_mul, neg_eq_zero]
  exact Finset.sum_eq_zero fun _ _ => by
    rw [Matrix.mul_smul, Matrix.smul_mul, idempotent_der h.dp h.sq, smul_zero]

/-! ## Use at a characteristic -/

theorem op_eq (g : G) (b : Block) (ζ : T) : op (linA g b) ζ = sym g b ζ := by
  rw [op, sym_eq]

theorem FL_eq (g : G) (b : Block) (ζ : T) (i : Ix) :
    FL (linA g b) ζ i = flux g b ζ (Pi.single i 1) := by
  simp only [FL, flux_eq, add_smul, Finset.sum_add_distrib, smul_add]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  simp [Pi.single_apply, add_comm]

variable [PolarBase]

/-- Convenience assembling transport hypotheses from smooth parameter data.
Here k is normalized spatial frequency, so that ζ = wav(k) is at
the normalization radius R. -/
theorem transport_wave {g : X → G} {b : X → Block} {k : X → V 3}
    (hg : ContDiffAt ℝ 1 g x) (hb : ContDiffAt ℝ 1 b x)
    (hk : ContDiffAt ℝ 1 k x)
    (h : GoodPair (g x) (b x)) (ne : k x ≠ 0)
    (hB : Balanced x Y (fun y => linA (g y) (b y)) B)
    (ht : DifferentiableAt ℝ (fun y => tang (mat (g y)) (k y)) x)
    (hd : ∑ i, der x Y (fun y => tang (mat (g y)) (k y)) i i = 3*τ - 2*a) :
    Transport x Y (fun y => linA (g y) (b y)) B
      (fun y => wav (mat (g y)) (k y)) (fun y => tang (mat (g y)) (k y))
      τ a
      (fun y => amplitude (g y) (b y) (k y))
      (fun y => proj (g y) (b y) (wav (mat (g y)) (k y))) := by
  have hz : ContDiffAt ℝ 1 (fun y => wav (mat (g y)) (k y)) x :=
    ContDiffAt.fun_comp (f := fun y => (g y, k y))
      (g := fun z : G × V 3 => wav (mat z.1) z.2) x
      ((PolarBase.cd_wav h.sliced ne).of_le le_top) (hg.prodMk hk)
  have ec : ∀ᶠ y in 𝓝 x, GoodPair (g y) (b y) :=
    (hg.prodMk hb).continuousAt (PolarBase.open_pair.mem_nhds h)
  have eg := ec.and (hk.continuousAt.eventually_ne ne)
  refine {
    toBalanced := hB
    dz := hz.differentiableAt one_ne_zero
    dt := ht
    du := (amplitude_cd hg hb hk h ne).differentiableAt one_ne_zero
    dp := (proj_cd hg hb hz (h.root ne)).differentiableAt one_ne_zero
    sq := eg.mono fun _ p => (p.1.root p.2).proj_sq
    proj := h.amp_proj ne
    symmP := h.transpose_proj _
    flux := fun i => eg.mono fun y p => ?_
    time := rfl
    dilatation := hd }
  rw [FL_eq, p.1.amp_flux_slot p.2, neg_smul]

end Skew

/-! ## Elimination of jet slots -/

namespace Chief

local notation "W" => Matrix SymIx JetIx ℝ

@[expose] public section

variable (A : Ix → Ix → N) (ρ : ℝ) (ζ : T)

/-- Leading part of the panel. -/
def top : Square ℝ :=
  pack fun
    | .val => ∑ i, ∑ j, A i j * pick (.hess i j)
    | .grad i => -pick (.grad i)
    | .hess i j => -pick (.hess i j)

/-- First-order part of the panel; here B at physical radius. -/
def lower (B : Ix → N) (v : T) : Square ℝ :=
  pack fun
    | .val => ∑ i, B i * pick (.grad i)
    | .grad _ => 0
    | .hess i j => -(v i • pick (.grad j))

/-- Principal matrix of first-order system, on a phase. -/
def K : Square ℝ :=
  top A + ∑ i, (ρ * ζ i) • post i

/-- Multiplies propagation defect, or time covector variation. -/
def Q : Square ℝ := ρ • post 0

def sheet : Lift ℝ :=
  pack fun
    | .val => 1
    | .grad i => (ρ * ζ i) • 1
    | .hess i j => (ρ * ζ i) • (ρ * ζ j) • 1

/-- Shifted slot for back-substitution. -/
def plus (i j : Ix) : W :=
  pick (.hess i j) + (ρ * ζ i) • pick (.grad j)

/-- Triangular block inverse, negated. -/
def tri : Square ℝ :=
  pack fun
    | .val => 0
    | .grad i => pick (.grad i)
    | .hess i j => plus ρ ζ i j

def red : W :=
  pick .val + ∑ i, ∑ j, A i j * plus ρ ζ i j

def reduce : W := (ρ^2)⁻¹ • red A ρ ζ

/-- Solver if Z solved the reduced problem, with extra columns QJ.
Here b is QJ times the evolution solver; thus we want K times
this matrix to be 1+b. -/
def repair (Z : N) (b : Square ℝ) : Square ℝ :=
  sheet ρ ζ * Z * reduce A ρ ζ - tri ρ ζ * (1 + b)

end

section

variable (A : Ix → Ix → N) (ρ : ℝ) (ζ : T)

theorem val_K : pick .val * K A ρ ζ = ∑ i, ∑ j, A i j * pick (.hess i j) := by
  simp only [K, top, Matrix.mul_add, pick_pack, Matrix.mul_sum, Matrix.mul_smul, post,
    smul_zero, Finset.sum_const_zero, add_zero]

theorem grad_K (i : Ix) :
    pick (.grad i) * K A ρ ζ = -pick (.grad i) + (ρ * ζ i) • pick .val := by
  simp [K, top, Matrix.mul_add, pick_pack, Matrix.mul_sum, Matrix.mul_smul, post]

theorem hess_K (i j : Ix) :
    pick (.hess i j) * K A ρ ζ = -pick (.hess i j) + (ρ * ζ i) • pick (.grad j) := by
  simp [K, top, Matrix.mul_add, pick_pack, Matrix.mul_sum, Matrix.mul_smul, post]

theorem K_sheet :
    K A ρ ζ * sheet ρ ζ = feed * (ρ^2 • Skew.op A ζ) := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, feed, pick_pack]
  cases d with
  | val =>
    rw [val_K, Matrix.one_mul, Skew.op]
    simp only [Matrix.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [Matrix.mul_assoc, sheet, pick_pack, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul, smul_smul]
      congr 1
      ring
  | grad =>
    rw [grad_K, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, sheet, pick_pack,
      pick_pack, Matrix.zero_mul, neg_add_cancel]
  | hess =>
    rw [hess_K, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, sheet, pick_pack,
      pick_pack, Matrix.zero_mul, neg_add_cancel]

theorem K_tri :
    K A ρ ζ * tri ρ ζ = feed * red A ρ ζ - 1 := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, feed, pick_pack]
  cases d with
  | val =>
    rw [val_K, Matrix.one_mul, red, add_sub_cancel_left]
    simp only [Matrix.sum_mul, Matrix.mul_assoc, tri, pick_pack]
  | grad =>
    rw [grad_K, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, tri, pick_pack,
      pick_pack, Matrix.zero_mul, smul_zero, add_zero, zero_sub]
  | hess =>
    rw [hess_K, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, tri, pick_pack,
      pick_pack, Matrix.zero_mul]
    dsimp only
    rw [plus, neg_add, add_assoc, neg_add_cancel, add_zero, zero_sub]

private theorem red_post (k : Ix) :
    red A ρ ζ * (post k * sheet ρ ζ) = ρ • Skew.FL A ζ k := by
  rw [red, Matrix.add_mul, ← Matrix.mul_assoc, post, pick_pack, Matrix.zero_mul, zero_add]
  simp only [Matrix.sum_mul, Matrix.mul_assoc]
  have h (i j) : A i j * (plus ρ ζ i j * (post k * sheet ρ ζ)) =
      (if i = k then (ρ * ζ j) • A i j else 0) +
        if j = k then (ρ * ζ i) • A i j else 0 := by
    rw [plus, ← Matrix.mul_assoc (_ + _), Matrix.add_mul, Matrix.smul_mul, post,
      pick_pack, pick_pack]
    dsimp only
    rw [Matrix.add_mul, Matrix.mul_add]
    congr 1
    · split
      · rw [sheet, pick_pack, Matrix.mul_smul, Matrix.mul_one]
      · rw [Matrix.zero_mul, Matrix.mul_zero]
    · split
      · rw [Matrix.smul_mul, sheet, pick_pack, Matrix.mul_smul, Matrix.mul_one]
      · rw [smul_zero, Matrix.zero_mul, Matrix.mul_zero]
  change (∑ i, ∑ j, A i j * (plus ρ ζ i j * (post k * sheet ρ ζ))) = _
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [Skew.FL, Finset.smul_sum, smul_add, smul_smul, Finset.sum_add_distrib]

private theorem red_Q :
    red A ρ ζ * (Q ρ * sheet ρ ζ) = ρ^2 • Skew.FL A ζ 0 := by
  rw [Q, Matrix.smul_mul, Matrix.mul_smul, red_post, smul_smul, sq]

theorem repair_eq (hr : ρ ≠ 0) {Z H : N}
    (hf : Skew.op A ζ * Z = 1 + Skew.FL A ζ 0 * H) :
    let b := Q ρ * sheet ρ ζ * H * reduce A ρ ζ
    K A ρ ζ * repair A ρ ζ Z b = 1 + b := by
  intro b
  have hp :
      ρ^2 • ((Skew.op A ζ * Z) * reduce A ρ ζ) = red A ρ ζ * (1+b) := by
    rw [hf, Matrix.add_mul, Matrix.one_mul, smul_add, Matrix.mul_add _ 1 b, Matrix.mul_one]
    congr 1
    · rw [reduce, smul_inv_smul₀ (pow_ne_zero _ hr)]
    · unfold b
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ _ H, red_Q, Matrix.smul_mul, Matrix.smul_mul]
  rw [repair, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K_sheet,
    ← Matrix.mul_assoc, K_tri, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc feed _ Z, Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul, hp,
    ← Matrix.mul_assoc, sub_sub_cancel]

end

theorem elliptic [PolarBase] {g : G} {b : Block} (h : GoodPair g b)
    {ρ : ℝ} (hr : ρ ≠ 0) {κ : T} (hne : κ ≠ 0)
    (he : quadChar g κ ≠ 0) :
    ∃ x : Square ℝ, K (linA g b) ρ κ * x = 1 := by
  have hf :
      Skew.op (linA g b) κ * ((quadChar g κ)⁻¹ • res g b κ) =
        1 + Skew.FL (linA g b) κ 0 * 0 := by
    rw [Skew.op_eq, Matrix.mul_smul, h.sym_res hne, inv_smul_smul₀ he,
      Matrix.mul_zero, add_zero]
  have he := repair_eq _ _ _ hr hf
  dsimp only at he
  rw [Matrix.mul_zero, Matrix.zero_mul, add_zero] at he
  exact ⟨_, he⟩

/-! ## Principal frame and solver -/

@[expose] public section

variable (g : G) (b : Block) (ρ : ℝ) (k : V 3)

local notation "A" => linA g b
local notation "ζ" => wav (mat g) k
local notation "U" => amplitude g b k

def J : Lift ℝ := sheet ρ ζ * U

def P : N := proj g b ζ

def L : W := (U)ᵀ * reduce A ρ ζ

def S : Square ℝ :=
  repair A ρ ζ (complement g b ζ Skew.e) (Q ρ * J g b ρ k * L g b ρ k)

end

/-- Identities for the principal data at one phase point, also after
complexification. They encode a right inverse for the frozen residual
change. -/
structure Span {R : Type} [Ring R] (K Q : Square R) (J : Lift R)
    (P : Matrix SymIx SymIx R) (L : Matrix SymIx JetIx R) (S : Square R) : Prop where
  phase : K * J = 0
  proj : J * P = J
  solve : K * S = 1 + Q * J * L

section

variable {R : Type} [Ring R] {K Q : Square R} {J : Lift R}
    {P : Matrix SymIx SymIx R} {L : Matrix SymIx JetIx R} {S : Square R}

theorem Span.step (h : Span K Q J P L S) (r : Lift R) :
    r - K * (S * r) + Q * J * Skew.correct P (L * r) = 0 := by
  rw [← Matrix.mul_assoc, h.solve, Matrix.add_mul, Matrix.one_mul,
    Skew.correct, Matrix.mul_sub, ← Matrix.mul_assoc _ (1-P),
    Matrix.mul_assoc Q J (1-P), Matrix.mul_sub, Matrix.mul_one, h.proj]
  rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.mul_assoc]
  abel

theorem Span.map {R' : Type} [Ring R'] (h : Span K Q J P L S) (f : R →+* R') :
    Span (K.map f) (Q.map f) (J.map f) (P.map f) (L.map f) (S.map f) where
  phase := by rw [← Matrix.map_mul, h.phase, Matrix.map_zero _ f.map_zero]
  proj := by rw [← Matrix.map_mul, h.proj]
  solve := by
    rw [← Matrix.map_mul, h.solve, Matrix.map_add _ f.map_add,
      Matrix.map_one _ f.map_zero f.map_one, Matrix.map_mul, Matrix.map_mul]

end

theorem span [PolarBase] {g : G} {b : Block} (h : GoodPair g b)
    {ρ : ℝ} (hr : ρ ≠ 0) {k : V 3} (hk : k ≠ 0) :
    Span (K (linA g b) ρ (wav (mat g) k)) (Q ρ) (J g b ρ k) (P g b k) (L g b ρ k) (S g b ρ k) where
  phase := by
    rw [J, ← Matrix.mul_assoc, K_sheet, Matrix.mul_assoc, Matrix.smul_mul,
      Skew.op_eq, h.sym_amp hk, smul_zero, Matrix.mul_zero]
  proj := by rw [J, Matrix.mul_assoc, P, h.amp_proj hk]
  solve := by
    rw [S, J, L, ← Matrix.mul_assoc, ← Matrix.mul_assoc (Q ρ),
      Matrix.mul_assoc _ _ (amplitude g b k)ᵀ]
    refine repair_eq _ _ _ hr ?_
    rw [Skew.op_eq, Skew.FL_eq, ← Matrix.mul_assoc]
    exact sub_eq_iff_eq_add.mp (h.amp_factor hk)

section

variable (ρ : ℝ) (ζ : T) (U : N)

theorem sheet_val : pick .val * (sheet ρ ζ * U) = U := by
  rw [← Matrix.mul_assoc, sheet, pick_pack, Matrix.one_mul]

theorem sheet_grad (i : Ix) :
    pick (.grad i) * (sheet ρ ζ * U) = (ρ * ζ i) • U := by
  rw [← Matrix.mul_assoc, sheet, pick_pack]
  dsimp only
  rw [Matrix.smul_mul, Matrix.one_mul]

theorem sheet_hess (i j : Ix) :
    pick (.hess i j) * (sheet ρ ζ * U) = (ρ * ζ i) • (ρ * ζ j) • U := by
  rw [← Matrix.mul_assoc, sheet, pick_pack]
  dsimp only
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

theorem sheet_col (l : SymIx) :
    (sheet ρ ζ * U).col l = Jets.plane (ρ • ζ) (U.col l) := by
  funext ⟨d, i⟩
  change (sheet ρ ζ * U) (d,i) l = _
  rw [← pick_mul _ (sheet ρ ζ * U)]
  cases d with
  | val => rw [sheet_val]; exact (one_mul _).symm
  | grad => rw [sheet_grad]; rfl
  | hess => rw [sheet_hess]; exact (mul_assoc ..).symm

theorem polarJet_eq (c : Chart) (d : Core) (j : ℤ) (g : Tensor) (y : T) (ξ : V 3) :
    polarJet c d j g y ξ =
      J (g (c.phys j y)) (d.block (c.phys j y)) (c.rho y) (c.B⁻¹ • ξ) :=
  Matrix.ext fun i _ => congrFun (sheet_col ..).symm i

end

/-! ## First defect -/

open Skew (e der)

/-- First-order defect in the first-order system. Here B at physical radius,
v the radial unit vector.

`dJ` is along lifted directions on phase space, already including a
left-quantization term. Thus if the evolution symbol at first order is
simply scalar a, and damping is τ, this is the defect. -/
@[expose] def first (B : Ix → N) (v : T) (ρ τ a : ℝ) (J : Lift ℝ)
    (dJ : Ix → Lift ℝ) : Lift ℝ :=
  lower B v * J + ρ • ∑ i, post i * (dJ i + e i • (a-τ) • J)

section

variable (B : Ix → N) (v : T) (ρ τ a : ℝ) (J : Lift ℝ) (dJ : Ix → Lift ℝ)

local notation "r" => first B v ρ τ a J dJ

private theorem first_val :
    pick .val * r = ∑ i, B i * (pick (.grad i) * J) := by
  rw [first, Matrix.mul_add, ← Matrix.mul_assoc, lower, pick_pack,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, post, pick_pack, Matrix.zero_mul, Finset.sum_const_zero,
    smul_zero, add_zero]

private theorem first_grad (i : Ix) :
    pick (.grad i) * r = ρ • (pick .val * (dJ i + e i • (a-τ) • J)) := by
  rw [first, Matrix.mul_add, ← Matrix.mul_assoc, lower, pick_pack, Matrix.zero_mul,
    zero_add, Matrix.mul_smul, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, post, pick_pack]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl]
  exact fun _ _ h => by rw [ite_eq_right (Ne.symm h), Matrix.zero_mul]

private theorem first_hess (i j : Ix) :
    pick (.hess i j) * r =
      -(v i • (pick (.grad j) * J) : N) +
        ρ • (pick (.grad j) * (dJ i + e i • (a-τ) • J)) := by
  rw [first, Matrix.mul_add, ← Matrix.mul_assoc, lower, pick_pack]
  dsimp only
  rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, post, pick_pack]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), ite_eq_left rfl]
  exact fun _ _ h => by rw [ite_eq_right (Ne.symm h), Matrix.zero_mul]

end

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {Y : Ix → X}

private theorem pick_der {J : X → Lift ℝ} (hj : DifferentiableAt ℝ J x)
    (d : DiffSlot) (i : Ix) :
    pick d * der x Y J i = der x Y (fun y => pick d * J y) i := by
  unfold der
  rw [isBoundedBilinearMap_matrix_mul.fderiv_comp_apply (differentiableAt_const _) hj,
    fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, Matrix.zero_mul, zero_add]

section

variable {ρ : X → ℝ} {ζ : X → T} {U : X → N}
  (hr : DifferentiableAt ℝ ρ x) (hz : DifferentiableAt ℝ ζ x)
  (hu : DifferentiableAt ℝ U x)
include hr hz hu

private theorem der_slot (i j : Ix) :
    der x Y (fun y => (ρ y * ζ y j) • U y) i =
      (ρ x * ζ x j) • der x Y U i +
        (ρ x * der x Y ζ i j + ζ x j * der x Y ρ i) • U x := by
  have hj := differentiableAt_pi.mp hz j
  rw [der, fderiv_fun_smul (hr.fun_mul hj) hu, fderiv_fun_mul hr hj, fderiv_apply hz]
  rfl

local notation "lifted" => (fun y => sheet (ρ y) (ζ y) * U y)

variable (hj : DifferentiableAt ℝ (fun y => sheet (ρ y) (ζ y) * U y) x)
    (B : Ix → N) {v : T} {τ : ℝ}
    (hv : ∀ i, der x Y ρ i = v i - e i * τ * ρ x)
    (a : ℝ)
include hj hv

local notation "r" => first B v (ρ x) τ a (lifted x) (der x Y lifted)

private theorem plus_first (i j : Ix) :
    plus (ρ x) (ζ x) i j * r =
      ρ x ^ 2 • Skew.hess (ζ x) τ (U x) (der x Y U) (der x Y ζ) a i j := by
  rw [plus, Matrix.add_mul, Matrix.smul_mul, first_hess, first_grad]
  simp only [Matrix.mul_add, Matrix.mul_smul, pick_der hj, sheet_val, sheet_grad]
  rw [der_slot hr hz hu, hv]
  dsimp only [Skew.hess]
  module

theorem reduce_first (A : Ix → Ix → N) (hne : ρ x ≠ 0) :
    reduce A (ρ x) (ζ x) * r =
    Skew.source A (fun i => (ρ x)⁻¹ • B i) (ζ x) τ (U x) (der x Y U) (der x Y ζ) a := by
  rw [reduce, Matrix.smul_mul, inv_smul_eq_iff₀ (pow_ne_zero _ hne), Skew.source,
    red, Matrix.add_mul, first_val, add_comm, smul_add]
  simp only [Matrix.sum_mul, Matrix.mul_assoc, plus_first hr hz hu hj B hv a,
    Matrix.mul_smul, Finset.smul_sum, sheet_grad, Matrix.smul_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [sq, mul_smul (ρ x) (ρ x), smul_comm (ζ x i) (ρ x)⁻¹, smul_inv_smul₀ hne, mul_smul]

end

theorem skew
    {g : X → G} {b : X → Block} {ρ : X → ℝ} {k : X → V 3} {t : X → T}
    {B : Ix → N} {τ a : ℝ} {v : T}
    (h : Skew.Transport x Y (fun y => linA (g y) (b y)) (fun i => (ρ x)⁻¹ • B i)
      (fun y => wav (mat (g y)) (k y)) t τ a
      (fun y => amplitude (g y) (b y) (k y)) (fun y => P (g y) (b y) (k y)))
    (hr : DifferentiableAt ℝ ρ x) (hne : ρ x ≠ 0)
    (hv : ∀ i, der x Y ρ i = v i - e i * τ * ρ x)
    (hj : DifferentiableAt ℝ (fun y => J (g y) (b y) (ρ y) (k y)) x) :
    let j y := J (g y) (b y) (ρ y) (k y)
    let r := first B v (ρ x) τ a (j x) (der x Y j)
    let d := Skew.correct (P (g x) (b x) (k x)) (L (g x) (b x) (ρ x) (k x) * r)
    d + dᵀ = 0 := by
  dsimp only [J]
  rw [L, Matrix.mul_assoc, reduce_first hr h.dz h.du hj B hv _ _ hne]
  exact h.skew

/-! ## Homogeneity -/

/-- Equation-side weight. -/
@[expose] def grade : DiffSlot → ℕ
  | .val => 2
  | .grad _ => 1
  | .hess .. => 2

@[expose] def twirl (a : ℝ) : Square ℝ :=
  pack fun d => a ^ grade d • pick d

theorem pick_twirl (d : DiffSlot) (a : ℝ) :
    pick d * twirl a = a ^ grade d • pick d :=
  pick_pack ..

theorem twirl_inv {a : ℝ} (ha : a ≠ 0) : twirl a * twirl a⁻¹ = 1 := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, pick_twirl, Matrix.smul_mul, pick_twirl, Matrix.mul_one,
    inv_pow, smul_inv_smul₀ (pow_ne_zero _ ha)]

theorem twirl_feed (a : ℝ) : twirl a * feed = a^2 • feed := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, pick_twirl, Matrix.smul_mul, Matrix.mul_smul, feed, pick_pack]
  cases d <;> simp [grade]

section

variable (A : Ix → Ix → N) (ρ : ℝ) (ζ : T) (a : ℝ)

private theorem val_order : DiffSlot.val.order = 0 := rfl
private theorem grad_order (i : Ix) : (DiffSlot.grad i).order = 1 := rfl
private theorem hess_order (i j : Ix) : (DiffSlot.hess i j).order = 2 := rfl

theorem post_spin (i : Ix) :
    twirl a * post i = a • (post i * spin a) := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, pick_twirl, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, post, pick_pack]
  cases d <;> dsimp only
  · simp only [smul_zero, Matrix.zero_mul]
  · split
    · rw [pick_spin, grade, val_order, pow_one, pow_zero, one_smul]
    · simp
  · split
    · rw [pick_spin, grade, grad_order, pow_one, sq, mul_smul]
    · simp

theorem Q_spin : twirl a * Q ρ = a • (Q ρ * spin a) := by
  rw [Q, Matrix.mul_smul, Matrix.smul_mul, post_spin, smul_comm]

theorem top_spin : top A * spin a = twirl a * top A := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pick_twirl, Matrix.smul_mul, top, pick_pack]
  cases d <;> dsimp only
  · simp only [Matrix.sum_mul, Matrix.mul_assoc, pick_spin, Matrix.mul_smul,
      Finset.smul_sum, hess_order, grade]
  · rw [Matrix.neg_mul, pick_spin, grade, grad_order, smul_neg]
  · rw [Matrix.neg_mul, pick_spin, grade, hess_order, smul_neg]

theorem K_spin : K A ρ (a • ζ) * spin a = twirl a * K A ρ ζ := by
  rw [K, K, Matrix.add_mul, Matrix.mul_add, top_spin, Matrix.sum_mul, Matrix.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, post_spin, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_assoc, mul_comm a]

theorem sheet_scale : sheet ρ (a • ζ) = spin a * sheet ρ ζ := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, pick_spin, Matrix.smul_mul, sheet, sheet, pick_pack, pick_pack]
  cases d <;> dsimp only
  · rw [val_order, pow_zero, one_smul]
  · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_smul a, grad_order, pow_one]
  · simp only [Pi.smul_apply, smul_eq_mul, smul_smul, hess_order]
    congr 1
    ring

theorem plus_twirl (i j : Ix) :
    plus ρ (a • ζ) i j * twirl a = a^2 • plus ρ ζ i j := by
  rw [plus, plus, Matrix.add_mul, Matrix.smul_mul, pick_twirl, pick_twirl, grade, grade, pow_one,
    smul_add, smul_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
  congr 2
  ring

theorem tri_twirl :
    tri ρ (a • ζ) * twirl a = spin a * tri ρ ζ := by
  refine pick_ext fun d => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pick_spin, Matrix.smul_mul,
    tri, tri, pick_pack, pick_pack]
  cases d <;> dsimp only
  · rw [Matrix.zero_mul, smul_zero]
  · rw [pick_twirl, grade, grad_order]
  · rw [plus_twirl, hess_order]

theorem reduce_twirl :
    reduce A ρ (a • ζ) * twirl a = a^2 • reduce A ρ ζ := by
  rw [reduce, reduce, Matrix.smul_mul, smul_comm (a^2), red, red, Matrix.add_mul,
    pick_twirl, grade]
  simp only [smul_add, Matrix.sum_mul, Matrix.mul_assoc, plus_twirl, Matrix.mul_smul, Finset.smul_sum]

theorem repair_twirl (ha : a ≠ 0) (Z : N) {b b' : Square ℝ}
    (hb : b' * twirl a = twirl a * b) :
    repair A ρ (a • ζ) ((a^2)⁻¹ • Z) b' * twirl a = spin a * repair A ρ ζ Z b := by
  have hb' : (1 + b') * twirl a = twirl a * (1 + b) := by
    rw [Matrix.add_mul, Matrix.mul_add, hb, Matrix.one_mul, Matrix.mul_one]
  rw [repair, repair, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, reduce_twirl,
    Matrix.mul_assoc (tri _ _), hb', ← Matrix.mul_assoc (tri _ _), tri_twirl,
    Matrix.mul_assoc _ _ (1+b), sheet_scale, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_inv_smul₀ (pow_ne_zero _ ha)]
  simp only [Matrix.mul_assoc]

end

section

variable [PolarBase] {g : G} {b : Block} {ρ : ℝ} {k : V 3} {a : ℝ}
    (h : GoodPair g b) (hk : k ≠ 0) (ha : 0 < a)
include h hk ha

theorem J_scale :
    J g b ρ (a • k) = (√a)⁻¹ • (spin a * J g b ρ k) := by
  rw [J, J, PolarBase.wav_smul h.sliced hk ha, sheet_scale, amplitude_smul h.sliced hk ha,
    Matrix.mul_smul, Matrix.mul_assoc]

theorem P_scale : P g b (a • k) = P g b k := by
  rw [P, P, PolarBase.wav_smul h.sliced hk ha, proj_smul ha.ne']

theorem L_twirl :
    L g b ρ (a • k) * twirl a = (√a * a) • L g b ρ k := by
  rw [L, L, Matrix.mul_assoc, PolarBase.wav_smul h.sliced hk ha, reduce_twirl,
    amplitude_smul h.sliced hk ha, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr ha).ne', ← mul_assoc,
    Real.mul_self_sqrt ha.le, sq]

theorem S_twirl :
    S g b ρ (a • k) * twirl a = spin a * S g b ρ k := by
  rw [S, S, PolarBase.wav_smul h.sliced hk ha, complement_smul _ _ ha.ne']
  refine repair_twirl _ _ _ _ ha.ne' _ ?_
  rw [Matrix.mul_assoc, L_twirl h hk ha, J_scale h hk ha, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, show √a * a * (√a)⁻¹ = a by
      rw [mul_comm (√a), mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha).ne', mul_one]]
  rw [← Matrix.mul_assoc (Q ρ), ← Matrix.mul_assoc, ← Matrix.mul_assoc (twirl a), Q_spin,
    Matrix.smul_mul, Matrix.smul_mul]

theorem L_scale :
    L g b ρ (a • k) = (√a * a) • (L g b ρ k * twirl a⁻¹) := by
  rw [← Matrix.smul_mul, ← L_twirl h hk ha, Matrix.mul_assoc, twirl_inv ha.ne', Matrix.mul_one]

theorem S_scale :
    S g b ρ (a • k) = spin a * S g b ρ k * twirl a⁻¹ := by
  rw [← S_twirl h hk ha, Matrix.mul_assoc, twirl_inv ha.ne', Matrix.mul_one]

end

/-! ## Smooth dependence -/

variable {n : ℕ∞ω}

theorem pack_cd {ι : Type} [Fintype ι] {f : X → DiffSlot → Matrix SymIx ι ℝ}
    (hf : ∀ d, ContDiffAt ℝ n (fun y => f y d) x) :
    ContDiffAt ℝ n (fun y => pack (f y)) x :=
  contDiffAt_matrix.mpr fun i j => contDiffAt_matrix.mp (hf i.1) i.2 j

theorem spin_cd {a : X → ℝ} (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y => spin (a y)) x :=
  pack_cd fun _ => (ha.pow _).smul contDiffAt_const

theorem top_cd {A : X → Ix → Ix → N} (ha : ContDiffAt ℝ n A x) :
    ContDiffAt ℝ n (fun y => top (A y)) x := by
  refine pack_cd ?_
  rintro (_|_|_)
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j).matrix_mul contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const

theorem lower_cd {B : X → Ix → N} {v : X → T}
    (hb : ContDiffAt ℝ n B x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => lower (B y) (v y)) x := by
  refine pack_cd ?_
  intro d
  cases d with
  | val =>
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hb i).matrix_mul contDiffAt_const
  | grad => exact contDiffAt_const
  | hess i j => exact ((contDiffAt_pi.mp hv i).smul contDiffAt_const).neg

section

variable {A : X → Ix → Ix → N} {ρ : X → ℝ} {ζ : X → T}
    (ha : ContDiffAt ℝ n A x) (hr : ContDiffAt ℝ n ρ x) (hz : ContDiffAt ℝ n ζ x)
include hr

theorem Q_cd : ContDiffAt ℝ n (fun y => Q (ρ y)) x :=
  hr.smul contDiffAt_const

include hz

include ha in
theorem K_cd : ContDiffAt ℝ n (fun y => K (A y) (ρ y) (ζ y)) x :=
  (top_cd ha).add (ContDiffAt.sum fun i _ =>
    (hr.mul (contDiffAt_pi.mp hz i)).smul contDiffAt_const)

theorem sheet_cd : ContDiffAt ℝ n (fun y => sheet (ρ y) (ζ y)) x := by
  have hp i := hr.mul (contDiffAt_pi.mp hz i)
  refine pack_cd ?_
  intro d
  cases d with
  | val => exact contDiffAt_const
  | grad i => exact (hp i).smul contDiffAt_const
  | hess i j => exact (hp i).smul ((hp j).smul contDiffAt_const)

private theorem plus_cd (i j : Ix) : ContDiffAt ℝ n (fun y => plus (ρ y) (ζ y) i j) x :=
  contDiffAt_const.add ((hr.mul (contDiffAt_pi.mp hz i)).smul contDiffAt_const)

private theorem tri_cd : ContDiffAt ℝ n (fun y => tri (ρ y) (ζ y)) x := by
  refine pack_cd ?_
  intro d
  cases d with
  | val => exact contDiffAt_const
  | grad => exact contDiffAt_const
  | hess i j => exact plus_cd hr hz i j

include ha

theorem reduce_cd (hne : ρ x ≠ 0) :
    ContDiffAt ℝ n (fun y => reduce (A y) (ρ y) (ζ y)) x :=
  ((hr.pow _).inv (pow_ne_zero _ hne)).smul (contDiffAt_const.add (ContDiffAt.sum fun i _ =>
    ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j).matrix_mul (plus_cd hr hz i j)))

theorem repair_cd {Z : X → N} {b : X → Square ℝ}
    (hZ : ContDiffAt ℝ n Z x) (hb : ContDiffAt ℝ n b x) (hne : ρ x ≠ 0) :
    ContDiffAt ℝ n (fun y => repair (A y) (ρ y) (ζ y) (Z y) (b y)) x :=
  (((sheet_cd hr hz).matrix_mul hZ).matrix_mul (reduce_cd ha hr hz hne)).sub
    ((tri_cd hr hz).matrix_mul (contDiffAt_const.add hb))

end

section

variable {g : X → G} {b : X → Block} {ρ : X → ℝ} {k : X → V 3}
    (hg : ContDiffAt ℝ n g x) (hb : ContDiffAt ℝ n b x) (hr : ContDiffAt ℝ n ρ x)
    (hk : ContDiffAt ℝ n k x)
    (h : GoodPair (g x) (b x)) (hne : ρ x ≠ 0) (hn : k x ≠ 0)

include hg hb h in
theorem A_cd : ContDiffAt ℝ n (fun y => linA (g y) (b y)) x :=
  linA_cd hg hb h.regular

variable [PolarBase]
include hg hk hn

theorem wav_cd (hs : Sliced (mat (g x))) :
    ContDiffAt ℝ n (fun y => wav (mat (g y)) (k y)) x :=
  ContDiffAt.fun_comp (f := fun y => (g y, k y))
    (g := fun z : G × V 3 => wav (mat z.1) z.2) x
    ((PolarBase.cd_wav hs hn).of_le le_top) (hg.prodMk hk)

include hb h

theorem P_cd : ContDiffAt ℝ n (fun y => P (g y) (b y) (k y)) x :=
  proj_cd hg hb (wav_cd hg hk hn h.sliced) (h.root hn)

include hr

theorem J_cd : ContDiffAt ℝ n (fun y => J (g y) (b y) (ρ y) (k y)) x :=
  (sheet_cd hr (wav_cd hg hk hn h.sliced)).matrix_mul (amplitude_cd hg hb hk h hn)

include hne

theorem L_cd : ContDiffAt ℝ n (fun y => L (g y) (b y) (ρ y) (k y)) x :=
  (amplitude_cd hg hb hk h hn).matrix_transpose.matrix_mul
    (reduce_cd (A_cd hg hb h) hr (wav_cd hg hk hn h.sliced) hne)

theorem S_cd : ContDiffAt ℝ n (fun y => S (g y) (b y) (ρ y) (k y)) x := by
  have hz := wav_cd hg hk hn h.sliced
  refine repair_cd (A_cd hg hb h) hr hz
    (complement_cd hg hb hz contDiffAt_const h (h.root hn).ne (h.crossing_zero_neg hn).ne)
    ?_ hne
  exact ((Q_cd hr).matrix_mul (J_cd hg hb hr hk h hn)).matrix_mul
    (L_cd hg hb hr hk h hne hn)

end

-- From here treat the principal data as black boxes.

attribute [irreducible] J P L S

end Chief

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
