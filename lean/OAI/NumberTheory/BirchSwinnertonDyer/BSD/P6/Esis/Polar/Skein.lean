module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Sail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Mast pair contraction

The wedge calculation reducing the single-row pair to a horizontal
form times vertical volume.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open Plate

/-- Vertical volume in grouped coordinates. -/
def quilt (t : ℕ) : Hull t :=
  mast t (1,0) * mast t (0,1)

def area (u w : Col) := u.1 * w.2 - u.2 * w.1

variable {t : ℕ}

lemma rib_cross (i : Fin t) (u w : Col) :
    Blade.of (rib u i) * Blade.of (rib w i) =
      area u w • (Blade.of (rib (1,0) i) * Blade.of (rib (0,1) i)) := by
  have e (a : Col) :
      rib a i = a.1 • rib (1,0) i + a.2 • rib (0,1) i := by
    apply LinearMap.ext
    intro x
    simp
  rw [e u, e w]
  simp only [area, map_add, map_smul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, Blade.of_sq, smul_zero]
  rw [Blade.of_swap (rib (0,1) i)]
  module

private def rig {n} (p : Fin n → Fin t) (u : Col) : Hull t :=
  Blade.wedge n (fun i => rib u (p i))

private lemma rig_deg {n} (p : Fin n → Fin t) (u : Col) :
    Blade.Deg n (rig p u) :=
  Blade.deg_wedge _

private lemma rig_step {n} (p : Fin (n+1) → Fin t) (u : Col) :
    rig p u = Blade.of (rib u (p 0)) * rig (p ∘ Fin.succ) u :=
  Blade.wedge_succ _


private lemma rig_mul_step {n} (p : Fin (n+1) → Fin t) (u w : Col) :
    rig p u * rig p w =
      ((-1 : ℂ)^n) • ((Blade.of (rib u (p 0)) * Blade.of (rib w (p 0))) *
        (rig (p ∘ Fin.succ) u * rig (p ∘ Fin.succ) w)) := by
  rw [rig_step, rig_step p, mul_assoc, ← mul_assoc (rig ..), Blade.mul_of (rig ..),
      Blade.odd_of_deg (rig_deg _ _)]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, zpow_natCast]

private lemma rig_cross {n} (p : Fin n → Fin t) (u w : Col) :
    rig p u * rig p w = area u w ^ n • (rig p (1,0) * rig p (0,1)) := by
  induction n with
  | zero => simp [rig]
  | succ n ih =>
    rw [rig_mul_step, rig_mul_step p, rib_cross, ih]
    simp only [smul_mul_assoc, mul_smul_comm, pow_succ]
    module

lemma mast_cross (u w : Col) :
    mast t u * mast t w = area u w ^ t • quilt t :=
  rig_cross id u w


lemma sail_cross {a w : Col} (h : area a w = 0) (b : Col) :
    sail t a b * mast t w = (area b w ^ t / (t+1)) • quilt t := by
  have e (r : ℝ) : area (jib a b r) w = r * area b w := by
    simp [jib, area]
    unfold area at h
    linear_combination (1-r)*h
  calc
    _ = ∫ r in (0:ℝ)..1, mast t (jib a b r) * mast t w :=
      sail_map (LinearMap.mulRight ℝ (mast t w)) a b
    _ = ∫ r in (0:ℝ)..1, r^t • (area b w ^ t • quilt t) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [mast_cross, e, mul_pow, mul_smul, ← Complex.ofReal_pow, Complex.coe_smul]
    _ = _ := by
      rw [intervalIntegral.integral_smul_const, integral_pow, ← Complex.coe_smul,
          smul_smul]
      simp
      congr 1
      ring


open Complex (I)

/-- Single-row contraction scalar. -/
def tie (t : ℕ) (z a : ℂ) :=
  (2*I*z.im)^(t+1) / (2*I*(t+1)) / a / conj a ^ (t+1)

lemma area_bow (v z w) : area (bow v z) (w,1) = (z-w) / chord v z := by
  simp [area, bow]; ring

lemma buoy_cross (v z) :
    buoy t v z * dzw t z =
      tie t z (chord v z) • (Blade.of (dz t) * quilt t) := by
  rw [dzw, ← mul_assoc, Blade.mul_of, Blade.odd_of_deg (buoy_deg ..),
    mul_assoc, buoy, sail_symm, smul_mul_assoc, smul_mul_assoc,
    sail_cross (by rw [area_bow]; simp), area_bow, mul_smul_comm,
    mul_smul_comm, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have e : z - conj z = 2 * I * z.im := by rw [Complex.sub_conj]; push_cast; ring
  rw [zpow_natCast, wake, chord_conj, ← neg_sub z, e, tie]
  rw [mul_comm ((-1 : ℂ)^t), mul_assoc _ ((-1 : ℂ)^t), ← mul_div_assoc ((-1 : ℂ)^t),
      ← mul_pow, neg_one_mul, neg_div, neg_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ## Evaluating with the vertical volume -/

lemma quilt_deg (t : ℕ) : Blade.Deg ((t:ℤ)+t) (quilt t) :=
  (mast_deg _).mul (mast_deg _)

lemma quilt_bar (t : ℕ) : Blade.bar (quilt t) = quilt t := by
  simp [quilt, mast_star, show star ((1,0) : Col) = (1,0) by ext <;> simp,
    show star ((0,1) : Col) = (0,1) by ext <;> simp]

lemma quilt_swap (t : ℕ) (u : Cov (Plane t)) :
    quilt t * Blade.of u = Blade.of u * quilt t := by
  rw [Blade.mul_of, Blade.odd_of_deg (quilt_deg _), ← Int.natCast_add, zpow_natCast, pow_add,
      ← mul_pow]
  simp

def folio (t : ℕ) : List (Plane t) :=
  (1,0) :: (I,0) ::
    (List.ofFn (fun i => (0,Pi.single i 1,0)) ++
     List.ofFn (fun i => (0,0,Pi.single i 1)))

private abbrev Side (t : ℕ) := Fin t → ℝ

private def warp (t : ℕ) : Blade (Side t) :=
  Blade.wedge t (fun i => Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i))

private def baseList (t : ℕ) : List (Side t) := List.ofFn (fun i => Pi.single i 1)

private lemma warp_eval (t) : Blade.eval (baseList t) (warp t) = 1 := by
  rw [warp, baseList, Blade.eval_wedge]
  conv_rhs => rw [← Matrix.det_one (n := Fin t)]
  congr 1
  ext i j
  simp [Pi.single_apply, Matrix.one_apply]
  split_ifs <;> simp

private def mesh (t : ℕ) : Blade (Fiber t) :=
  Blade.pull (LinearMap.fst ℝ _ _) (warp t) * Blade.pull (LinearMap.snd ℝ _ _) (warp t)

private lemma mesh_eq (t) :
    Blade.pull (LinearMap.snd ℝ ℂ _) (mesh t) = quilt t := by
  simp only [mesh, warp, quilt, mast, Blade.wedge_apply, map_mul, map_list_prod,
    List.map_ofFn, Function.comp_def, Blade.pull_of]
  congr 3 <;> funext i <;> congr 1 <;> apply LinearMap.ext <;> intro <;> simp

lemma eval_quilt (t) (h : Blade ℂ) :
    Blade.eval (folio t) (Blade.pull (dz t) h * quilt t) = Blade.eval [1,I] h := by
  have h' := Blade.eval_prod [1,I] ((baseList t).map (·,0) ++ (baseList t).map (0,·)) h (mesh t)
  rw [mesh_eq, mesh, Blade.eval_prod, warp_eval, mul_one, mul_one] at h'
  simpa only [folio, dz, baseList, List.map_append, List.map_ofFn, Function.comp_def, List.map_cons,
              List.map_nil, List.cons_append, List.nil_append] using h'

lemma eval_quilt_sandwich (t) (h : Blade ℂ) (u : Cov ℂ) :
    Blade.eval (folio t) (Blade.pull (dz t) h * quilt t * Blade.pull (dz t) (Blade.of u)) =
      Blade.eval [1,I] (h * Blade.of u) := by
  rw [mul_assoc, Blade.pull_of, quilt_swap, ← mul_assoc, ← Blade.pull_of,
      ← map_mul, eval_quilt]

lemma dzw_degree (t) (z) : Blade.Deg ↑(t+1 : ℕ) (dzw t z) := by
  rw [dzw_wedge]
  exact Blade.deg_wedge _

lemma commute_adj {E : Type} [AddCommGroup E] [Module ℝ E]
    {a b : Blade E} (ha : Blade.Deg ↑(t+1 : ℕ) a) (hb : Blade.Deg t b) :
    a * b = b * a := by
  have e : Even ((t+1)*t) := by
    rcases Nat.even_or_odd t with h|h
    · exact h.mul_left _
    · exact h.add_one.mul_right _
  rw [Blade.mul_comm_of_deg ha hb, ← Int.natCast_mul, zpow_natCast, e.neg_one_pow, one_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
