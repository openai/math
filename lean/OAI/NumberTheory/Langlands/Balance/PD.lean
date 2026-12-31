module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
## The space of positive definite Hermitian matrices

For matrix balancing, a step towards Chevalley's theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

abbrev Mat (n : Type) := Matrix n n ℂ
abbrev GLm (n : Type) [Fintype n] [DecidableEq n] := (Mat n)ˣ

def PD (n : Type) := {M : Mat n // M.PosDef}

namespace PD

variable {n : Type}

def m (A : PD n) : Mat n := A.val

theorem pd (A : PD n) : A.m.PosDef := A.property

theorem herm (A : PD n) : A.mᴴ = A.m := A.pd.isHermitian

@[ext] theorem ext {A B : PD n} (h : A.m = B.m) : A = B := Subtype.ext h

instance : TopologicalSpace (PD n) := inferInstanceAs (TopologicalSpace (Subtype _))

@[fun_prop] theorem continuous_m : Continuous (m (n := n)) := continuous_subtype_val

theorem continuous {X : Type*} [TopologicalSpace X] {f : X → PD n}
    (h : Continuous fun x => (f x).m) : Continuous f := continuous_induced_rng.mpr h

instance : PartialOrder (PD n) := .lift m (fun _ _ => ext)

variable [Fintype n] [DecidableEq n]

variable (A : PD n)

theorem pos : IsStrictlyPositive A.m := isStrictlyPositive_iff_posDef.mpr A.pd

omit [Fintype n] [DecidableEq n] in
theorem nonneg : 0 ≤ A.m := nonneg_iff_posSemidef.mpr A.pd.posSemidef

instance : One (PD n) := ⟨⟨1, .one⟩⟩

omit [Fintype n] in
theorem m_one : (1 : PD n).m = 1 := rfl

instance : Inv (PD n) := ⟨fun A ↦ ⟨A.m⁻¹, A.pd.inv⟩⟩

theorem m_inv : A⁻¹.m = A.m⁻¹ := rfl

def u : GLm n := A.pd.isUnit.unit

theorem val_u : A.u.val = A.m := rfl

theorem injective_u : Function.Injective (u (n := n)) :=
  fun _ _ e => ext (congrArg Units.val e)

theorem u_one : (1 : PD n).u = 1 := Units.ext rfl

theorem u_inv : A⁻¹.u = A.u⁻¹ := Units.ext (coe_units_inv A.u).symm

theorem star_u : star A.u = A.u := Units.ext A.herm

@[fun_prop] theorem continuous_inv : Continuous (Inv.inv (α := PD n)) := by
  apply continuous
  rw [continuous_iff_continuousAt]
  refine fun A => (continuousAt_matrix_inv A.m ?_).comp continuous_m.continuousAt
  simpa only [show (@Ring.inverse ℂ _) = Inv.inv from funext Ring.inverse_eq_inv] using
    continuousAt_inv₀ A.pd.det_pos.ne'

def pull (g : GLm n) : PD n := ⟨g.valᴴ * A.m * g.val,
  (Matrix.IsUnit.posDef_star_left_conjugate_iff g.isUnit).2 A.pd⟩

theorem m_pull (g) : (A.pull g).m = g.valᴴ * A.m * g.val := rfl

theorem u_pull (g) : (A.pull g).u = star g * A.u * g := Units.ext rfl

theorem pull_one : A.pull 1 = A := by
  apply injective_u; rw [u_pull, star_one, one_mul, mul_one]

theorem pull_mul (g h) : A.pull (g * h) = (A.pull g).pull h := by
  apply injective_u; simp only [u_pull, star_mul, _root_.mul_assoc]

theorem pull_mono (g) {A B : PD n} (h : A ≤ B) : A.pull g ≤ B.pull g := by
  change (_ : Mat n) ≤ _
  rw [m_pull, m_pull, Matrix.le_iff, ← sub_mul, ← mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same _

@[fun_prop] theorem continuous_pull (g : GLm n) : Continuous fun A => pull A g := by
  apply continuous
  simp only [m_pull]
  fun_prop

def scale {t : ℝ} (ht : 0 < t) : PD n := ⟨t • A.m, A.pd.smul ht⟩

omit [Fintype n] [DecidableEq n] in
theorem m_scale {t} (ht : 0 < t) : (A.scale ht).m = t • A.m := rfl

theorem pull_scale {t} (ht : 0 < t) (g) :
    (A.scale ht).pull g = (A.pull g).scale ht := by
  apply ext; simp only [m_pull, m_scale, mul_smul_comm, smul_mul_assoc]

def sqrt : PD n :=
  ⟨CFC.sqrt A.m, isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt _ A.pos)⟩

theorem sqrt_sq : A.sqrt.u * A.sqrt.u = A.u :=
  Units.ext (CFC.sqrt_mul_sqrt_self _ A.nonneg)

theorem sqrt_unique {B : PD n} (e : B.u * B.u = A.u) : A.sqrt = B :=
  ext (CFC.sqrt_unique (congrArg Units.val e) B.nonneg)

@[fun_prop] theorem continuous_sqrt : Continuous (sqrt (n := n)) :=
  continuous (CFC.continuousOn_sqrt.comp_continuous continuous_m (fun A => A.nonneg))

theorem pull_sqrt : pull 1 A.sqrt.u = A := by
  apply injective_u; rw [u_pull, u_one, star_u, mul_one, sqrt_sq]

theorem normalize : A.pull A.sqrt.u⁻¹ = 1 := by
  calc
    _ = (pull 1 A.sqrt.u).pull A.sqrt.u⁻¹ := by rw [pull_sqrt]
    _ = _ := by rw [← pull_mul, mul_inv_cancel, pull_one]

/-- Geometric mean. -/
def gm (B : PD n) : PD n := (B.pull A.sqrt.u⁻¹).sqrt.pull A.sqrt.u

variable {A}

private def Rel (A B M : PD n) : Prop := M.u * A.u⁻¹ * M.u = B.u

private theorem Rel.pull {B M : PD n} (h : Rel A B M) (g) :
    Rel (A.pull g) (B.pull g) (M.pull g) := by
  unfold Rel at *
  rw [u_pull, u_pull, u_pull, ← h]
  simp only [_root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

private theorem rel_one {B M : PD n} : Rel 1 B M ↔ B.sqrt = M := by
  unfold Rel
  rw [u_one, inv_one, mul_one]
  exact ⟨sqrt_unique B, fun h => h ▸ sqrt_sq B⟩

theorem gm_unique {B M : PD n} (h : M.u * A.u⁻¹ * M.u = B.u) : A.gm B = M := by
  have k := Rel.pull (show Rel A B M from h) A.sqrt.u⁻¹
  rw [normalize, rel_one] at k
  rw [gm, k, ← pull_mul, inv_mul_cancel, pull_one]

variable (A) (B : PD n)

theorem gm_eq : (A.gm B).u * A.u⁻¹ * (A.gm B).u = B.u := by
  let C := B.pull A.sqrt.u⁻¹
  have h := Rel.pull (show Rel 1 C C.sqrt from rel_one.mpr rfl) A.sqrt.u
  have hC : C.pull A.sqrt.u = B := by
    unfold C; rw [← pull_mul, inv_mul_cancel, pull_one]
  rw [pull_sqrt, hC] at h
  exact h

theorem gm_comm : A.gm B = B.gm A := by
  apply Eq.symm; apply gm_unique; rw [← gm_eq A B]
  simp only [_root_.mul_inv_rev, inv_inv, _root_.mul_assoc, inv_mul_cancel,
    mul_one, mul_inv_cancel_left]

theorem pull_gm (g) : (A.gm B).pull g = (A.pull g).gm (B.pull g) :=
  (gm_unique (Rel.pull (gm_eq A B) g)).symm

theorem gm_m : (A.gm B).m * A⁻¹.m * (A.gm B).m = B.m := by
  have h := gm_eq A B
  rw [← u_inv] at h
  exact congrArg Units.val h

theorem gm_scale {t} (ht : 0 < t) :
    (A.scale ht).gm (B.scale ht) = (A.gm B).scale ht := by
  let M := A.gm B
  let g := A.u⁻¹ * M.u
  have hu : A.u * g = M.u := mul_inv_cancel_left ..
  have hv : M.u * g = B.u := by unfold g; rw [← _root_.mul_assoc]; exact gm_eq ..
  have scale {X Y : PD n} (e : X.u * g = Y.u) :
      (X.scale ht).u * g = (Y.scale ht).u := by
    have : X.m * g.val = Y.m := congrArg Units.val e
    apply Units.ext
    rw [Units.val_mul, val_u, val_u, m_scale, m_scale, smul_mul_assoc, this]
  apply gm_unique
  rw [_root_.mul_assoc]
  calc
    _ = (M.scale ht).u * g :=
      congrArg _ ((inv_mul_eq_iff_eq_mul).2 (scale hu).symm)
    _ = _ := scale hv

@[fun_prop] theorem continuous_gm {X : Type*} [TopologicalSpace X] {f g : X → PD n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (f x).gm (g x) := by
  let l x := (g x).pull (f x).sqrt.u⁻¹
  have hl : Continuous l := by
    apply continuous; unfold l
    simp only [m_pull, ← u_inv, val_u]
    fun_prop
  apply continuous
  change Continuous (fun x => ((l x).sqrt.pull _).m)
  simp only [m_pull, val_u]
  fun_prop

end PD
end OAI.NumberTheory.Langlands.Balance
