module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Rows

/-!
# Core waves (V.D2–3)

A `Troupe` holds the first-chaos fields for the statistical wave construction.
Its two parts are

* `wave` = A in the notes, and
* `mass` = μ, its equation correction (“mass insertion”).

Both are real, indexed by noise and depending polynomially on a seed perturbation.
`spray` is the quadratic source form including variation by a low correction.
`mean` contracts the source of two wave slots.

We give definitions and basic algebra including the variation of the
equation (for a further insertion) and relating source contractions
to the variation of `mean`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Spray -/

/-- Shifted quadratic coefficient. -/
def quadShift (g w : Jets ℝ) : C2 :=
  quad g + (3 : ℝ) • contract (cubic g) w

theorem quadShift_zero (g : Jets ℝ) : quadShift g 0 = quad g := by
  rw [quadShift, contract_zero, smul_zero, add_zero]

/-- Q and its first variation by w. -/
def spray (d : Core) (w a b : Tensor) : Tensor :=
  quadOp d a b + (3 : ℝ) • cubicOp d w a b

def sprayL (d : Core) (w : Tensor) : Tensor →ₗ[ℝ] Tensor →ₗ[ℝ] Tensor :=
  quadOpL ℝ d + (3 : ℝ) • cubicOpL ℝ d w

section

variable (d : Core) (w a b : Tensor)

theorem sprayL_apply : sprayL d w a b = spray d w a b := rfl

theorem spray_zero : spray d 0 a b = quadOp d a b := by
  rw [spray, cubicOp_zero_left, smul_zero, add_zero]

theorem spray_comm : spray d w a b = spray d w b a := by
  rw [spray, quadOp_comm, cubicOp_comm_right]
  rfl

theorem spray_apply (x : V 4) :
    spray d w a b x = act₂ (quadShift (d.row x).g (jPhys w x)) (jPhys a x) (jPhys b x) := by
  simp only [spray, Pi.add_apply, Pi.smul_apply, quadOp_apply, cubicOp_apply,
    quadShift, add_act₂, smul_act₂]
  rw [← act₃_injectVec_left]
  rfl

theorem quadShift_graded (g v : Jets ℝ) : Graded₂ (quadShift g v) := by
  intro i j hij
  simp only [quadShift, Pi.add_apply, Pi.smul_apply, quad_graded g i j hij,
    (cubic_graded g).contract_left v i j hij, smul_zero, add_zero]

theorem weight_quadShift (r : ℝ) (g v : Jets ℝ) :
    weight₂ r (quadShift g v) = quadShift (g.scale r) (v.scale r) := by
  rw [quadShift, quadShift, ← weight_quad, ← weight_cubic, ← (cubic_graded g).weight_contract]
  funext i j
  simp only [weight₂, Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm _ (3 : ℝ)]

/-- Scale-normalized coefficient. -/
def sprayRow (d : Core) (w : Tensor) (r : ℝ) (x : V 4) : C2 :=
  quadShift ((d.row x).g.scale r) ((jPhys w x).scale r)

theorem spray_scaled (r : ℝ) (x : V 4) :
    r^2 • spray d w a b x =
      act₂ (sprayRow d w r x) ((jPhys a x).scale r) ((jPhys b x).scale r) := by
  rw [spray_apply, sprayRow, ← weight_quadShift, (quadShift_graded _ _).act_weight]

end

/-! ## Troupes -/

inductive PartRole
  | wave
  | mass
  deriving DecidableEq, Inhabited

/-- First-chaos fields. -/
structure Troupe (Ω : Type) where
  field : PartRole → Seed → Ω → Tensor

namespace Troupe

variable {Ω : Type}

abbrev wave (t : Troupe Ω) := t.field .wave
abbrev mass (t : Troupe Ω) := t.field .mass

structure Exact (P n : ℕ) (t : Troupe Ω) : Prop where
  poly (r : PartRole) : LinePoly n (t.field r)
  echo : ∀ (r : PartRole) (k : ℤ), (P : ℤ) ∣ k → ∀ u s,
    t.field r (scroll k u) s = scroll k (t.field r u s)

def defect (t : Troupe Ω) (d : Core) (u : Seed) (s : Ω) : Tensor :=
  insertOp d u.1 (t.wave u s) + t.mass u s

/-- Wave stress mean, including first variation by `w`.
Use with `w = u.1`, or `w = 0` to avoid the cubic term. -/
def mean [Fintype Ω] (t : Troupe Ω) (d : Core) (w : Tensor) (u : Seed) : Tensor :=
  ∑ s, spray d w (t.wave u s) (t.wave u s)

namespace Exact

variable {t : Troupe Ω} {P n : ℕ} (h : Exact P n t)

private theorem slot_fst : LinePoly 1 (fun u : Seed => u.1) :=
  .linear (LinearMap.fst ℝ Tensor Launch)

private theorem diff_slot_fst (u v : Seed) : linDiff (fun x : Seed => x.1) u v = v.1 :=
  linDiff_linear (LinearMap.fst ℝ Tensor Launch) ..

private theorem linDiff_smul {f : Seed → Tensor} (hf : LinePoly n f)
    (r : ℝ) (u v : Seed) :
    linDiff (fun x => r • f x) u v = r • linDiff f u v :=
  hf.diff_map (r • LinearMap.id) u v

include h

theorem poly_slot (r : PartRole) (s : Ω) : LinePoly n (fun u => t.field r u s) :=
  (h.poly r).map (LinearMap.proj s)

theorem diff_slot (r : PartRole) (s : Ω) (u v : Seed) :
    linDiff (fun x => t.field r x s) u v = linDiff (t.field r) u v s :=
  (h.poly r).diff_map (LinearMap.proj s) u v

variable (d : Core)

theorem poly_defect : LinePoly (2+n) (t.defect d) := by
  apply LinePoly.pi
  intro s
  have hw := h.poly_slot .wave s
  have hm := h.poly_slot .mass s
  exact ((((poly_lhs d hw).mono (by omega : n ≤ 2+n)).add
    (((poly_quadOp d slot_fst hw).const_smul 2).mono (by omega))).add
    ((poly_cubicOp d slot_fst slot_fst hw).const_smul 3)).add (hm.mono (by omega))

theorem diff_defect (u v : Seed) (s : Ω) :
    linDiff (t.defect d) u v s =
      insertOp d u.1 (linDiff t.wave u v s) + linDiff t.mass u v s +
        (2 : ℝ) • spray d u.1 v.1 (t.wave u s) := by
  have hw := h.poly_slot .wave s
  have he : linDiff (fun x => t.defect d x s) u v = linDiff (t.defect d) u v s :=
    (h.poly_defect d).diff_map (LinearMap.proj s) ..
  rw [← he]
  unfold defect wave mass insertOp spray
  rw [linDiff_add, linDiff_add, linDiff_add,
    diff_lhs d hw, linDiff_smul (poly_quadOp d slot_fst hw),
    linDiff_smul (poly_cubicOp d slot_fst slot_fst hw),
    diff_quadOp d slot_fst hw, diff_cubicOp d slot_fst slot_fst hw,
    h.diff_slot, h.diff_slot, diff_slot_fst,
    cubicOp_comm_left d v.1 u.1]
  module

variable [Fintype Ω]

theorem poly_mean (w : Tensor) : LinePoly (n+n) (t.mean d w) :=
  LinePoly.sum _ fun s _ =>
    (h.poly_slot .wave s).map₂ (h.poly_slot .wave s) (sprayL d w)

theorem poly_mean_diag : LinePoly (1+n+n) (fun u => t.mean d u.1 u) :=
  LinePoly.sum _ fun s _ =>
    ((poly_quadOp d (h.poly_slot .wave s) (h.poly_slot .wave s)).mono
      (by omega : n+n ≤ 1+n+n)).add
      ((poly_cubicOp d slot_fst (h.poly_slot .wave s) (h.poly_slot .wave s)).const_smul 3)

theorem diff_mean (w : Tensor) (u v : Seed) :
    linDiff (t.mean d w) u v =
      (2 : ℝ) • ∑ s, spray d w (t.wave u s) (linDiff t.wave u v s) := by
  unfold mean
  rw [linDiff_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine ((h.poly_slot .wave s).diff_map₂ (h.poly_slot .wave s) (sprayL d w) u v).trans ?_
  rw [sprayL_apply, sprayL_apply, h.diff_slot, spray_comm, two_smul]

end Exact

end Troupe

/-! ## Contraction against a pair matrix -/

section

variable {K : Type} [RCLike K]

def pairJets : C2 →ₗ[ℝ] Matrix JetIx JetIx K →ₗ[ℝ] EAlg.Ten K :=
  LinearMap.mk₂ ℝ (fun c M => ∑ i, ∑ j, M i j • injectVec K (c i j))
    (by simp [Finset.sum_add_distrib])
    (by
      intro a c M
      simp only [Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm _ a])
    (by simp [add_smul, Finset.sum_add_distrib])
    (by simp [Finset.smul_sum, smul_assoc])

theorem pairJets_apply (c : C2) (M : Matrix JetIx JetIx K) :
    pairJets c M = ∑ i, ∑ j, M i j • injectVec K (c i j) := by
  rw [pairJets, LinearMap.mk₂_apply]

attribute [irreducible] pairJets

theorem pairJets_vecMulVec (c : C2) (u v : Jets K) :
    pairJets c (Matrix.vecMulVec u v) = act₂ c u v := by
  simp only [pairJets_apply, Matrix.vecMulVec_apply, mul_smul, act₂_eq_sum]

theorem pairJets_mul (c : C2) {ι : Type*} [Fintype ι]
    (U : Matrix JetIx ι K) (V : Matrix ι JetIx K) :
    pairJets c (U * V) = ∑ i, act₂ c (fun j => U j i) (V i) := by
  simp only [← pairJets_vecMulVec, ← map_sum]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

end

theorem pairJets_re (c : C2) (M : Matrix JetIx JetIx ℂ) (i : EAlg.SymIx) :
    pairJets c (M.map Complex.re) i = (pairJets c M i).re := by
  simp only [pairJets_apply, Finset.sum_apply, Pi.smul_apply, Matrix.map_apply,
    Complex.re_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  change (M k j).re * c k j i = (M k j * ↑(c k j i)).re
  simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
