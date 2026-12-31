module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Canonical

/-!
# Linking the symbol and wave operators (V.D1)

First-order form of the inserted equation. A vector of unknowns
in the jet coordinates (with powers of i stripped). A square
system: value row the equation, other rows jet compatibility.

Also records the symbolic identities sought on the true zone
(with cutoff). The propagation operator in the same chart can be
used to synthesize jets and the resulting forcing will be purely
algebraic in the first-order evolution defect (to high accuracy,
and apart from the prescribed fee). With an elliptic supplement,
this is the symbol ingredient for a parametrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

/-! ## Jet array notation -/

abbrev Rows (ι R : Type) := Matrix JetIx ι R

abbrev Lift (R : Type) := Rows SymIx R

abbrev Square (R : Type) := Rows JetIx R

section

variable {R ι : Type}

def pick [Zero R] [One R] (d : DiffSlot) : Matrix SymIx JetIx R :=
  of fun i j => if (d, i) = j then 1 else 0

def pack (f : DiffSlot → Matrix SymIx ι R) : Rows ι R :=
  of fun i j => f i.1 i.2 j

def feed [Zero R] [One R] : Lift R :=
  pack fun | .val => 1 | _ => 0

variable [Semiring R]

def spin (a : R) : Square R := pack fun d => a ^ d.order • pick d

/-- System derivative coefficient (normalize the derivative by scaling
`−i ε r`). -/
def post (i : Ix) : Square R :=
  pack fun
    | .val => 0
    | .grad j => if j = i then pick .val else 0
    | .hess j k => if j = i then pick (.grad k) else 0

theorem pick_mul (d : DiffSlot) (m : Rows ι R) (i : SymIx) (j : ι) :
    (pick (R := R) d * m) i j = m (d, i) j := by
  simp [mul_apply, pick]

theorem pick_pack (d : DiffSlot) (f : DiffSlot → Matrix SymIx ι R) :
    pick d * pack f = f d :=
  Matrix.ext fun i j => pick_mul d (pack f) i j

theorem pick_ext {a b : Rows ι R}
    (h : ∀ d, pick d * a = pick d * b) : a = b :=
  Matrix.ext fun ⟨d, i⟩ j => by rw [← pick_mul d a, ← pick_mul d b, h]

theorem pick_spin (d : DiffSlot) (a : R) :
    pick d * spin a = a ^ d.order • pick d :=
  pick_pack ..

theorem pick_vec (d : DiffSlot) (u : Jets R) :
    pick d *ᵥ u = u.part d := by
  funext i
  simp [mulVec, dotProduct, pick, Jets.part]

theorem spin_vec (a : R) (u : Jets R) :
    spin a *ᵥ u = u.scale a := by
  suffices ∀ d, Jets.part (spin a *ᵥ u) d = (u.scale a).part d from
    funext fun i => congrFun (this i.1) i.2
  intro d
  rw [← pick_vec, mulVec_mulVec, pick_spin, smul_mulVec, pick_vec]
  rfl

end

theorem strip_eq (A : Lift ℂ) :
    strip A = spin (-Complex.I) * A := by
  refine Matrix.ext fun ⟨d, i⟩ j => ?_
  rw [← pick_mul d (_ * A), ← Matrix.mul_assoc, pick_spin, Matrix.smul_mul, Matrix.smul_apply]
  rw [pick_mul]
  rfl

/-! ## First-order system -/

def ih (p : ℝ) : ℂ := p⁻¹ • (-Complex.I)

/-- Encode a row in the stripped jet basis. -/
def seat (q : C1) : Matrix SymIx JetIx ℂ :=
  ∑ d, Complex.I ^ d.order • ((q.slot d).map Complex.ofReal * pick d)

/-- Zeroth order matrix. `tᵢ=−iε ∂ᵢr`. -/
def block (q : C1) (t : Ix → ℂ) : Square ℂ :=
  pack fun
    | .val => seat q
    | .grad j => -pick (.grad j)
    | .hess i j => -pick (.hess i j) - t i • pick (.grad j)

/-- For use on the cylinder (including in a chart). -/
def panel (p : ℝ) (d : Core) (w : Tensor) (x : T) : Square ℂ :=
  block (weight₁ p⁻¹ (insertLin (d.row x) (jPhys w x)))
    (fun i => dir x i • ih p)

/-- Physical first-order system. -/
def system (p : ℝ) (d : Core) (w : Tensor) (u : T → Jets ℂ) (x : T) : Jets ℂ :=
  panel p d w x *ᵥ u x + ∑ i, post i *ᵥ (ih p • Cyl.rpd i u x)

theorem seat_vec (q : C1) (u : Jets ℂ) :
    seat q *ᵥ u = act₁ q (u.scale Complex.I) := by
  rw [seat, sum_mulVec, act₁_slots]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_mulVec, ← mulVec_mulVec, pick_vec, Jets.part_scale, mulVec_smul]
  rfl

section
variable (p : ℝ) (d : Core) (w : Tensor) (u : T → Jets ℂ) (x : T)

theorem system_val :
    (system p d w u x).part .val =
      act₁ (weight₁ p⁻¹ (insertLin (d.row x) (jPhys w x))) ((u x).scale Complex.I) := by
  rw [← pick_vec, system, mulVec_add, mulVec_mulVec, panel, block, pick_pack, seat_vec]
  simp only [mulVec_sum, mulVec_mulVec, post, pick_pack, zero_mulVec,
    Finset.sum_const_zero, add_zero]

theorem system_grad (i : Ix) :
    (system p d w u x).part (.grad i) =
      -(u x).part (.grad i) + ih p • (Cyl.rpd i u x).part .val := by
  rw [← pick_vec, system, mulVec_add, mulVec_mulVec, panel, block, pick_pack, neg_mulVec, pick_vec]
  simp only [mulVec_sum, mulVec_mulVec, post, pick_pack]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left rfl, mulVec_smul, pick_vec]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_mulVec]

theorem system_hess (i j : Ix) :
    (system p d w u x).part (.hess i j) =
      -(u x).part (.hess i j) - (dir x i • ih p) • (u x).part (.grad j) +
        ih p • (Cyl.rpd i u x).part (.grad j) := by
  rw [← pick_vec, system, mulVec_add, mulVec_mulVec, panel, block, pick_pack,
    sub_mulVec, neg_mulVec, smul_mulVec, pick_vec, pick_vec]
  simp only [mulVec_sum, mulVec_mulVec, post, pick_pack]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left rfl, mulVec_smul, pick_vec]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zero_mulVec]

end

/-! ## In a chart -/

/-- The system in a chart has differential
`C + ∑ Qᵢ (−i/p) ∂ᵢ`.
All coefficients already include a cutoff. -/
structure Guide where
  mask : T → ℝ
  C : T → Square ℂ
  Q : Ix → T → Square ℂ

def Guide.on (G : Guide) (p : ℝ) (u : T → Jets ℂ) (y : T) : Jets ℂ :=
  G.C y *ᵥ u y + ∑ i, G.Q i y *ᵥ (ih p • pd i u y)

def pad (c : Chart) (y : T) : ℝ := c.cut (1/10) (11/100) (Cyl.wrap y)

/-- Chart expression accounting for damping. -/
def guide (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (w : Tensor) : Guide where
  mask := pad c
  C y :=
    let z := Cyl.wrap y
    pad c y • (panel p d w (c.phys j z) -
      (c.rho z * c.tau (z 0)) • ih p • post 0)
  Q k y :=
    let z := Cyl.wrap y
    pad c y • (∑ i, (c.rho z * c.J z i k * c.rate k) • post i)

/-- Total symbol. -/
def Guide.P (G : Guide) (p : ℝ) (y ξ : T) : Square ℂ :=
  G.C y + ∑ i, (p⁻¹ * ξ i) • G.Q i y

/-- Equation symbol on a synthesized solution; plus a target in the
value row (so the desired synthesized output solves with opposite sign).
Time differentiation along propagation uses the left product with
the generator, through `n` terms. -/
def Guide.pass (G : Guide) (p : ℝ) (J : Synth) (F L : Gen) (n : ℕ) : Synth :=
  fun t z =>
    let y := tx t z.1
    G.P p y (tx 0 z.2) * J t z +
      ih p • (∑ i, G.Q i y * yd i J t z) +
      ih p • (G.Q 0 y * (∑ k ∈ Finset.range n, mixTerm (.comp 0 0 0) k (J t) (F t) z)) +
      (p⁻¹ ^ 2 * G.mask y) • (feed * L t z)

/-! ## Link properties -/

def Frame.U (f : Frame) (w : Tensor) : Synth :=
  fun t z => strip (f.J w t z)

/-- Elliptic supplement. For a source we generate `V` as defect
(scaled by `−i/p`) of the first-order evolution, and add `E`
to the synthesized field. We thereby expect to solve up to errors
on that part of the source allocated by a real multiplier symbol
`share`. -/
structure Spoke where
  E : MSym 4 SymIx JetIx
  V : MSym 4 SymIx SymIx
  share : PS 4 → ℝ

def Guide.back (G : Guide) (p : ℝ) (J : Synth) (s : Spoke) (z : PS 4) : Lift ℂ :=
  G.P p z.1 z.2 * s.E z + G.Q 0 z.1 * asJoint J z * s.V z -
    s.share z • feed

section

variable [Freq]

def Steady {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Hy ℝ) (f : Hy (T → E)) : Prop :=
  Ev (TPer f) ∧ Nice subpow q 1 f

/-- Symbolic intertwining to high accuracy on mid frequencies. The
expansion order is a fixed integer such that the Taylor gain also
suffices for the accuracy. -/
structure Linked (c : Hy Chart) (p q : Hy ℝ) (G : Hy Guide)
    (J : Hy Synth) (F L : Hy Gen) : Prop where
  mask : Steady q G.mask
  C : Steady q G.C
  Q (i : Ix) : Steady q (G.Q i)
  error : ∃ n : ℕ, (q/p)^n ≲ₛ (p^580)⁻¹ ∧
    ∀ (t : Hy ℝ) (x ξ : Hy X), ‖ξ‖ ≐[Chart.mid c] p →
      GoodAt subpow p q ((p^580)⁻¹) (G.pass p J F L n t) x ξ

structure Turns (c : Hy Chart) (p : Hy ℝ) (G : Hy Guide)
    (J : Hy Synth) (s : Hy Spoke) : Prop where
  E : CompactBand p 1 1 s.E
  V : CompactBand p 1 1 s.V
  share : CompactBand p 1 1 s.share
  freq (y ξ : Hy T) : ‖ξ‖ ≐[Chart.mid c] p →
    Ev (s.V (y,ξ) ≠ 0) → ‖sp ξ‖ ≐[Chart.mid c] p
  sym (y ξ : Hy T) : ‖ξ‖ ≐[Chart.mid c] p →
    Ev (s.share (y,ξ) + s.share (y,-ξ) = G.mask y)
  error (y ξ : Hy T) : ‖ξ‖ ≐[Chart.mid c] p →
    GoodAt subpow p 1 p⁻¹ (G.back p J s) y ξ

end

local notation "N" => Freq.N

abbrev Choices := ℝ → Core → ℤ → Spoke

structure WheelPlan [Data] (s : Chart → Choices) : Prop where
  scroll (c : Chart) (p : ℝ) (d : Core) (j k : ℤ) :
    s c p (scroll k d) j = s c p d (j+k)
  rows {c : Chart} (hc : c.Works) (p : ℝ) {d d' : Core} {j : ℤ}
      (h : ∀ x, j ∈ c.rowsAt x → d.row x = d'.row x) :
    s c p d j = s c p d' j
  turns [Freq] [Later] {c : Hy Chart} {p : Hy ℝ} {d : Hy Core} :
    Chart.Valid c → High p → Background d →
    ∀ j : Hy ℤ, Turns c p (guide c p d j 0) ((make c p d j 0).U 0) (s c p d j)
  nudge [Freq] [Later] {c : Hy Chart} {p : Hy ℝ} {d d' : Hy Core} :
    Chart.Valid c → High p → Background d → Background d' →
    Nudge d d' → ∀ j : Hy ℤ,
      (s c p d j).E ≋ (s c p d' j).E ∧ (s c p d j).V ≋ (s c p d' j).V

/-- The symbol input for the high frequency solver. -/
class Link [Data] : Prop where
  launch [Freq] [Later] {c : Hy Chart} {d : Hy Core} {m : Hy MassSym} {w : Hy Tensor} :
    Ready c N d m → CNice subpow (knee N) N⁻¹ w →
    ∀ j : Hy ℤ, Linked c N (knee N) (guide c N d j w)
      ((make c N d j m).U (enter c j w)) ((make c N d j m).F (enter c j w)) (fee c N m)
  base [Freq] [Later] {c : Hy Chart} {p : Hy ℝ} {d : Hy Core} :
    Chart.Valid c → High p → Background d →
    ∀ j : Hy ℤ, Linked c p 1 (guide c p d j 0)
      ((make c p d j 0).U 0) ((make c p d j 0).F 0) 0
  wheel : ∃ s, WheelPlan s

/-- Interface for supplying a solver given canonical ray hypotheses. -/
class Solver : Prop where
  solver [Freq] [Later] {c : Hy Chart} {K : Hy (Set Core)} : Chart.Valid c →
    (∀ d : Hy Core, Ev (d ∈ K) → Background d ∧ Chart.Pilot c d.g) →
    ∃ R : Hy (Core → Tensor →ₗ[ℝ] Tensor), Solves K R

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
