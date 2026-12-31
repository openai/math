module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Recipes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Beams
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Families
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume


open OAI.Analysis OAI.LinearAlgebra.CrossProduct
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

namespace Lamp

/-- Dual probe. -/
def dualW (l : Lamp) (i : Fin 3) : AsymptoticVector3 :=
  crossProduct l.n (l.G.col i)

/-- Length of the hub tangent. -/
def size (l : Lamp) : 𝓡 := clen (l.w (asymptoticUnitVec 0))

/-- Unit hub tangent. -/
def p (l : Lamp) : AsymptoticVector3 := l.size⁻¹ • l.w (asymptoticUnitVec 0)

/-- Complementary unit tangent. -/
def q (l : Lamp) : AsymptoticVector3 := crossProduct l.n l.p

end Lamp

namespace Scatter

/-- Palette of coefficients for the broadcasts. -/
inductive Ink where
  | const (c : ℝ)
  | size
  | recip
  | n (k : Fin 3)
  | p (k : Fin 3)
  | q (k : Fin 3)
  | w (i k : Fin 3)
  | dual (i k : Fin 3)
  | add (f g : Ink)
  | mul (f g : Ink)

def Ink.eval (l : Lamp) : Ink → 𝓡
  | .const c => AsymptoticField.fixed c
  | .size => l.size
  | .recip => l.size⁻¹
  | .n k => l.n k
  | .p k => l.p k
  | .q k => l.q k
  | .w i k => l.w (asymptoticUnitVec i) k
  | .dual i k => l.dualW i k
  | .add f g => f.eval l + g.eval l
  | .mul f g => f.eval l * g.eval l

/-- Desired broadcast. -/
inductive Tone where
  | potential
  | gradient (j : Fin 3)

def Tone.order : Tone → ℕ
  | .potential => 4
  | .gradient _ => 3

def Tone.value (s : Shot) (Ω : Set AsymptoticVector3)
    (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : Tone → 𝓡
  | .potential => s.pot Ω f x
  | .gradient j => s.newt Ω j f x

/-- One gate to a chosen station. -/
structure Arrow where
  dest : Station
  axis : Fin 3 → ℝ
  pre : Ink × Ink
  post : Ink × Ink

def color (l : Lamp) (ig : Ink × Ink) : Duo := (ig.1.eval l, ig.2.eval l)

def mask (s : Shot) (u : AsymptoticVector3 → 𝓡) (ig : Ink × Ink) (x : AsymptoticVector3) : Duo :=
  u x • color (s x).L ig

/-- Single gate with cutoffs `u` and `v` and prescribed coefficients. -/
def Arrow.send (a : Arrow) (s : Shot) (Ω : Set AsymptoticVector3)
    (u v : AsymptoticVector3 → 𝓡) (b : Tone) (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 → 𝓡 :=
  s.gate Ω (fun _ => fixed 0) (fun _ => fixed a.dest)
    (mask s u a.pre) (mask s v a.post) (fun i => AsymptoticField.fixed (a.axis i)) b.order f

end Scatter

/-! ## Two frames -/

open Matrix

/-- Complete a duality calculation in dimension three. -/
theorem basis_three (x y z X Y Z : AsymptoticVector3)
    (h₀ : X ⬝ᵥ x = 1) (h₁ : X ⬝ᵥ y = 0) (h₂ : X ⬝ᵥ z = 0)
    (h₃ : Y ⬝ᵥ x = 0) (h₄ : Y ⬝ᵥ y = 1) (h₅ : Y ⬝ᵥ z = 0)
    (h₆ : Z ⬝ᵥ x = 0) (h₇ : Z ⬝ᵥ y = 0) (h₈ : Z ⬝ᵥ z = 1) :
    vecMulVec x X + vecMulVec y Y + vecMulVec z Z = 1 := by
  let A : AsymptoticMatrix3 := (of ![x, y, z])ᵀ
  let B : AsymptoticMatrix3 := of ![X, Y, Z]
  have h : B * A = 1 := by
    ext i j
    change (![X, Y, Z] i) ⬝ᵥ (![x, y, z] j) = _
    fin_cases i <;> fin_cases j <;> assumption
  rw [← (mul_eq_one_comm.mp h)]
  ext i j
  rw [mul_apply, Fin.sum_univ_three]
  rfl

theorem triple_expansion {x y z X Y Z : AsymptoticVector3}
    (h : vecMulVec x X + vecMulVec y Y + vecMulVec z Z = 1)
    (a : AsymptoticVector3) :
    (X ⬝ᵥ a) • x + (Y ⬝ᵥ a) • y + (Z ⬝ᵥ a) • z = a := by
  simp only [← outer_mulVec, ← add_mulVec, h, one_mulVec]

namespace Lamp

variable (l : Lamp)

theorem w_add (u v) : l.w (u + v) = l.w u + l.w v := by
  simp [w, mulVec_add]

theorem w_smul (c : 𝓡) (u) : l.w (c • u) = c • l.w u := by
  simp [w, mulVec_smul]

theorem station_eq (d : Station) : fixed d =
    asymptoticUnitVec 0 + (d.val : 𝓡) • asymptoticUnitVec 1 := by
  ext i; fin_cases i <;> simp [fixed, asymptoticUnitVec]

theorem w_fixed (d) : l.w (fixed d) = l.w (asymptoticUnitVec 0) +
    (d.val : 𝓡) • l.w (asymptoticUnitVec 1) := by
  rw [station_eq, w_add, w_smul]

theorem n_dot_dual (i) : l.n ⬝ᵥ l.dualW i = 0 :=
  dot_self_cross ..

theorem p_dot_n : l.p ⬝ᵥ l.n = 0 := by simp [p, w_dot_n]

theorem p_dot_q : l.p ⬝ᵥ l.q = 0 :=
  dot_cross_self ..

theorem n_dot_q : l.n ⬝ᵥ l.q = 0 :=
  dot_self_cross ..

namespace OK

variable {l} (h : l.OK)
include h

theorem dual_dot_w (i) {u} (hu : Horizontal u) :
    l.dualW i ⬝ᵥ l.w u = u i := by
  rw [dualW, w, cross_dot_cross, h.n_dot, h.n_dot_V hu, one_mul, zero_mul, sub_zero]
  exact congrFun (h.undo u) i

theorem dual_w (i) {j} (hj : j ≠ 2) :
    l.dualW i ⬝ᵥ l.w (asymptoticUnitVec j) = (if i = j then 1 else 0) :=
  (h.dual_dot_w i (by simp [Horizontal, asymptoticUnitVec, hj.symm])).trans
    (by simp [asymptoticUnitVec, Pi.single_apply])

theorem basis_w :
    vecMulVec (l.w (asymptoticUnitVec 0))
      (l.dualW 0) + vecMulVec (l.w (asymptoticUnitVec 1)) (l.dualW 1) +
      vecMulVec l.n l.n = 1 := by
  apply basis_three
  all_goals first
    | exact h.n_dot
    | rw [dotProduct_comm, l.w_dot_n]
    | rw [dotProduct_comm, l.n_dot_dual]
    | (rw [h.dual_w _ (by decide)]; rfl)

theorem w_zero_ne : l.w (asymptoticUnitVec 0) ≠ 0 := by
  have e := h.dual_w 0 (j := 0) (by decide)
  intro k
  simp [k] at e

theorem size_ne : l.size ≠ 0 := (clen_pos.mpr h.w_zero_ne).ne'

theorem size_p : l.size • l.p = l.w (asymptoticUnitVec 0) :=
  smul_inv_smul₀ h.size_ne _

theorem p_dot : l.p ⬝ᵥ l.p = 1 := unit_dot h.w_zero_ne

theorem q_dot : l.q ⬝ᵥ l.q = 1 := by
  rw [q, cross_dot_cross, h.n_dot, h.p_dot, l.p_dot_n, mul_zero, sub_zero, one_mul]

theorem basis_p : vecMulVec l.p l.p + vecMulVec l.q l.q + vecMulVec l.n l.n = 1 :=
  basis_three _ _ _ _ _ _ h.p_dot l.p_dot_q l.p_dot_n
    ((dotProduct_comm ..).trans l.p_dot_q) h.q_dot ((dotProduct_comm ..).trans l.n_dot_q)
    ((dotProduct_comm ..).trans l.p_dot_n) l.n_dot_q h.n_dot

end OK
end Lamp

namespace Scatter
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem reg_eval {L : X → Lamp} {U} (hL : RegularOn L U) (h : ∀ x ∈ U, (L x).OK) (i : Ink) :
    RegularOn (fun x => i.eval (L x)) U := by
  have v := hL.fst.fst
  have t := hL.snd.snd.snd
  have a j := t.cross (v.mulVec (.const (asymptoticUnitVec j)))
  have b := (a 0).clen (fun x hx => (h x hx).w_zero_ne)
  have c := b.inv (fun x hx => (h x hx).size_ne)
  have d := c.smul (a 0)
  induction i with
  | const => exact RegularOn.const _
  | size => exact b
  | recip => exact c
  | n k => exact t.apply k
  | p k => exact d.apply k
  | q k => exact (t.cross d).apply k
  | w j k => exact (a j).apply k
  | dual j k => exact (t.cross (v.adjugate.transpose.col j)).apply k
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

end Scatter

open Scatter

theorem Shot.OK.mask_source {s : Shot} {Ω} (hs : s.OK Ω) {u : AsymptoticVector3 → 𝓡}
    (hu : Source Ω u) (ig) : Source Ω (mask s u ig) :=
  let r := reg_eval hs.regL (fun x hx => (hs.spot x hx).lamp)
  hu.smul_right ((r ig.1).prod (r ig.2))

/-! ## Station moments -/

def pairM (S : AsymptoticMatrix3) (a b : AsymptoticVector3) : 𝓡 := a ⬝ᵥ (S *ᵥ b)

theorem pairM_comm {S : AsymptoticMatrix3} (hs : Sᵀ = S)
    (a b : AsymptoticVector3) : pairM S a b = pairM S b a := by
  rw [pairM, pairM, dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]

/-- Symmetrized dyad. -/
def twins (a b : AsymptoticVector3) : AsymptoticMatrix3 := vecMulVec a b + vecMulVec b a

private theorem block (a A b B : AsymptoticVector3) (S : AsymptoticMatrix3) :
    vecMulVec a A * S * (vecMulVec b B)ᵀ = pairM S A B • vecMulVec a b := by
  rw [transpose_vecMulVec, mul_vecMulVec, ← mulVec_mulVec, outer_mulVec, smul_vecMulVec]
  rfl

/-- Expansion in a dual frame. -/
theorem symmetric_expansion {S : AsymptoticMatrix3} (hs : Sᵀ = S) {x y z X Y Z : AsymptoticVector3}
    (h : vecMulVec x X + vecMulVec y Y + vecMulVec z Z = 1) :
    pairM S X X • vecMulVec x x + pairM S X Z • twins x z +
      (pairM S X Y • twins x y + pairM S Y Z • twins y z) +
      pairM S Y Y • vecMulVec y y + pairM S Z Z • vecMulVec z z = S := by
  conv_rhs =>
    rw [← one_mul S, ← mul_one (1 * S)]
    arg 2
    rw [← transpose_one]
  rw [← h]
  simp only [transpose_add, add_mul, mul_add, block, pairM_comm hs Y X, pairM_comm hs Z X,
    pairM_comm hs Z Y, twins, smul_add]
  abel

namespace Lamp

variable (l : Lamp)

/-- Strip off normal tensor to achieve trace zero. -/
def strip (S : AsymptoticMatrix3) := S - S.trace • l.normal

theorem strip_add (S T) : l.strip (S + T) = l.strip S + l.strip T := by
  simp only [strip, trace_add, add_smul]; abel

theorem strip_smul (a : 𝓡) (S) : l.strip (a • S) = a • l.strip S := by
  simp [strip, smul_sub, smul_smul]

theorem strip_square (u) :
    l.strip (vecMulVec (l.w u) (l.w u)) = l.modeD u := by
  rw [strip, trace_vecMulVec]; rfl

theorem strip_twins (u) :
    l.strip (twins (l.w u) l.n) = l.modeM u := by
  rw [strip, twins, trace_add, trace_vecMulVec, trace_vecMulVec, w_dot_n,
    dotProduct_comm, w_dot_n, add_zero, zero_smul, sub_zero]; rfl

def crossD (u v) := l.strip (twins (l.w u) (l.w v))

theorem modeD_biform (u v) (a b : 𝓡) :
    l.modeD (a • u + b • v) =
      a ^ 2 • l.modeD u + (a * b) • l.crossD u v + b ^ 2 • l.modeD v := by
  simp only [← strip_square, w_add, w_smul, vecMulVec_add, add_vecMulVec,
    vecMulVec_smul, smul_vecMulVec, crossD, twins, strip_add, strip_smul, sq, smul_smul, smul_add]
  rw [mul_comm b a]
  abel

theorem modeM_biform (u v) (a b : 𝓡) :
    l.modeM (a • u + b • v) = a • l.modeM u + b • l.modeM v := by
  simp only [modeM, w_add, w_smul, vecMulVec_add, add_vecMulVec, vecMulVec_smul, smul_vecMulVec,
    smul_add]
  abel

theorem birth_blend (u v) (a : 𝓡) (c) :
    l.birth (u + a • v) c = l.birth u c +
      a • (c.1 • l.crossD u v + c.2 • l.modeM v) + a ^ 2 • c.1 • l.modeD v := by
  unfold birth
  rw [← one_smul 𝓡 u, modeD_biform, modeM_biform]
  simp only [one_pow, one_mul, one_smul, smul_add, smul_smul]
  rw [mul_comm a c.1, mul_comm a c.2, mul_comm (a ^ 2) c.1]
  abel

/-- Coefficients in the birth tensor as a function of station. -/
def pen (k : Fin 3) (c : Duo) : AsymptoticMatrix3 :=
  ![l.birth (asymptoticUnitVec 0) c,
    c.1 • l.crossD (asymptoticUnitVec 0) (asymptoticUnitVec 1) + c.2 • l.modeM (asymptoticUnitVec 1),
    c.1 • l.modeD (asymptoticUnitVec 1)] k

/-- Coordinates of an STF tensor in the pen basis. -/
def serif (k : Fin 3) (S : AsymptoticMatrix3) : Duo :=
  let x := l.dualW 0
  let y := l.dualW 1
  ![(pairM S x x, pairM S x l.n), (pairM S x y, pairM S y l.n), (pairM S y y, 0)] k

theorem expansion (c) (d : Station) :
    l.birth (fixed d) c = ∑ k, Scatter.tag d k • l.pen k c := by
  rw [Fin.sum_univ_three]
  change _ = (1 : 𝓡) • _ + _ + _
  rw [one_smul, station_eq, birth_blend]
  rfl

/-- Expand in five STF coordinates from an arbitrary tangential frame. -/
theorem OK.expand {l : Lamp} (h : l.OK) {S : AsymptoticMatrix3}
    (hs : STF S) {x y X Y : AsymptoticVector3}
    (basis : vecMulVec x X + vecMulVec y Y + vecMulVec l.n l.n = 1) :
    pairM S X X • l.strip (vecMulVec x x) + pairM S X l.n • l.strip (twins x l.n) +
      (pairM S X Y • l.strip (twins x y) + pairM S Y l.n • l.strip (twins y l.n)) +
      pairM S Y Y • l.strip (vecMulVec y y) = S := by
  have normal : l.strip (vecMulVec l.n l.n) = 0 := by
    rw [strip, trace_vecMulVec, h.n_dot, one_smul]; exact sub_self _
  have clean : l.strip S = S := by rw [strip, hs.2, zero_smul, sub_zero]
  simpa only [clean, strip_add, strip_smul, normal, smul_zero, add_zero] using
    congrArg l.strip (symmetric_expansion hs.1 basis)

theorem OK.printing {l : Lamp} (h : l.OK) {S : AsymptoticMatrix3} (hs : STF S) :
    ∑ k, l.pen k (l.serif k S) = S := by
  have e := h.expand hs h.basis_w
  rw [strip_square, strip_square, strip_twins, strip_twins] at e
  rw [Fin.sum_univ_three]
  exact e

end Lamp

/-! ## Price and application of station decoding -/

namespace Bill

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {ι : Type} [Index ι] {b : Box X} {P A : ℝ}

theorem adjugate {M : ι → X → AsymptoticMatrix3} (h : Bill b M P) :
    Bill b (fun i x => (M i x).adjugate) (P ^ 2) :=
  ⟨h.store.joint.adjugate, fun i => (h.tab i).adjugate⟩

theorem cross {u v : ι → X → AsymptoticVector3} (hu : Bill b u P) (hv : Bill b v A) :
    Bill b (fun i x => crossProduct (u i x) (v i x)) (P * A) :=
  ⟨hu.store.joint.cross hv.store.joint, fun i => (hu.tab i).cross (hv.tab i)⟩

theorem serif {L : ι → X → Lamp} {M : ι → X → AsymptoticMatrix3}
    (hL : Bill b L P) (hM : Bill b M A) (hP : 1 ≤ P) (k : Fin 3) :
    Bill b (fun i x => (L i x).serif k (M i x)) (P ^ 6 * A) := by
  have g := hL.fst.fst.adjugate.transpose
  have n := hL.snd.snd.snd
  have u (j) := n.cross (g.col j)
  have n' := n.mono (le_mul_of_one_le_right n.nonneg (one_le_pow₀ hP (n := 2)))
  have hx (j l) := (u j).dot (hM.mulVec (u l))
  have hy (j) := (u j).dot (hM.mulVec n')
  rw [show P ^ 6 * A = P * P ^ 2 * (A * (P * P ^ 2)) by ring]
  fin_cases k
  · exact ((hx 0 0).prod (hy 0)).mono (max_self _).le
  · exact ((hx 0 1).prod (hy 1)).mono (max_self _).le
  · exact ((hx 1 1).prod .zero).mono (max_le le_rfl (hx 1 1).nonneg)

end Bill

theorem Lamp.serif_zero (l : Lamp) (k) : l.serif k 0 = 0 := by
  fin_cases k <;> simp [serif, pairM]

/-- Scalar recipe with prescribed moments used for a stress delivery. -/
theorem Lamp.print_sum (l : Lamp) (k : Fin 3) (c : Duo)
    {α : Type} [Fintype α] (d : α → Station) (w : α → 𝓡) (z : 𝓡)
    (h : z • asymptoticUnitVec k = ∑ i, w i • tag (d i)) :
    z • l.pen k c = ∑ i, w i • l.birth (fixed (d i)) c := by
  simp only [Lamp.expansion, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have aux j : ∑ i, w i * tag (d i) j = z * asymptoticUnitVec k j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h.symm j
  simp_rw [← Finset.sum_smul, aux]
  simp [asymptoticUnitVec, Pi.single_apply]

/-- Combine three such recipes. -/
theorem Lamp.OK.engrave {l : Lamp} (hl : l.OK) {S : AsymptoticMatrix3} (hs : STF S)
    {α : Fin 3 → Type} [∀ k, Fintype (α k)]
    (d : ∀ k, α k → Station) (w : ∀ k, α k → 𝓡) (z : 𝓡)
    (h : ∀ k, z • asymptoticUnitVec k = ∑ i, w k i • tag (d k i)) :
    z • S = ∑ k, ∑ i, w k i • l.birth (fixed (d k i)) (l.serif k S) := by
  refine (congrArg (z • ·) (printing hl hs).symm).trans ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => l.print_sum k _ _ _ z (h k)

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
