module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryFiltration
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryDifferential

/-!
# Binary symmetric powers on coefficients

As throughout using divided powers convention. Steps on Rods as in MarkedSystems.PanelOps.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Modularity.Pat

variable {H : Hall} {m : ℕ}

namespace BinarySym

lemma continuous_mat {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (DP.mat (R := R) m) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [mat_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ =>
    continuous_id.matrix_elem _ _

lemma continuous_gl {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (gl (R := R) m) :=
  Units.continuous_iff.mpr ⟨continuous_mat.comp Units.continuous_val,
    continuous_mat.comp (Units.continuous_val.comp continuous_inv)⟩

def arithmeticSystem (m : ℕ) (V : ArithmeticSystem 2 H (Fin 2)) : ArithmeticSystem 2 H (Fin (m+1)) where
  tr s t r := gl m (V.tr s t r)
  shift s t e := gl m (V.shift s t e)
  continuous_tr s t := continuous_gl.comp (V.continuous_tr s t)
  tr_trans _ _ _ _ _ := by rw [V.tr_trans, map_mul]
  tr_sail _ _ _ := by rw [V.tr_sail, map_one]
  tr_dock _ _ _ := by rw [V.tr_dock, gl_map]

end BinarySym

open BinarySym

namespace Growth

variable {X : Type*} {g : Growth X}

lemma Mat.sym {A : X → DP.Mat ℂ} (h : g.Mat A) : g.Mat (DP.mat m ∘ A) := by
  intro i j
  simp_rw [Function.comp_apply, mat_apply]
  exact sum fun _ _ => prod fun _ _ => h _ _

lemma Pair.sym {A : X → GL (Fin 2) ℂ} (h : g.Pair A) : g.Pair (gl m ∘ A) :=
  ⟨h.1.sym, h.2.sym⟩

end Growth

namespace Coeff

variable (V : Coeff H (Fin 2)) (m : ℕ)

def sym : Coeff H (Fin (m+1)) where
  toArithmeticSystem := arithmeticSystem m V.toArithmeticSystem
  w := m * V.w
  grade := BinarySym.grade m V.grade
  P s := gl m (V.P s)
  B := pairing m V.B
  J := form m V.J
  c := V.c ^ m
  omega := tangent m V.omega

lemma sym_toArithmeticSystem : (V.sym m).toArithmeticSystem = arithmeticSystem m V.toArithmeticSystem := rfl
lemma sym_tr (s t r) : (V.sym m).tr s t r = gl m (V.tr s t r) := rfl
lemma sym_shift (s t e) : (V.sym m).shift s t e = gl m (V.shift s t e) := rfl
lemma sym_w : (V.sym m).w = m * V.w := rfl
lemma sym_grade : (V.sym m).grade = BinarySym.grade m V.grade := rfl
lemma sym_P (s) : (V.sym m).P s = gl m (V.P s) := rfl
lemma sym_B : (V.sym m).B = pairing m V.B := rfl
lemma sym_B_L : (V.sym m).B.L = m * V.B.L := rfl
lemma sym_B_Q : (V.sym m).B.Q = mass m * DP.mat m V.B.Q := rfl
lemma sym_J : (V.sym m).J = form m V.J := rfl
lemma sym_c : (V.sym m).c = V.c ^ m := rfl
lemma sym_omega : (V.sym m).omega = tangent m V.omega := rfl

variable {V}

lemma Good.sym (h : V.Good) : (V.sym m).Good where
  P_eq s t e := by
    rw [sym_P, sym_P, sym_shift, h.P_eq s t e, map_mul, gl_map]
  anti s := antipodal (h.anti s)
  sign := by
    rw [sym_B_Q, sym_w, mass_mat_transpose, h.sign, mat_smul, Matrix.mul_smul]
    rw [mul_comm (m:ℤ) V.w, _root_.zpow_mul, _root_.zpow_natCast]
  pol s := by
    rw [sym_P, sym_B_Q, sym_J, sym_c, gl_val, form_val, mat_pol, h.pol,
      mat_smul, Matrix.mul_smul, mass_mat_map, Units.val_pow_eq_pow_val]
  integral s t r := by
    obtain ⟨X,e⟩ := h.integral s t r
    exact ⟨gl m X, by rw [sym_tr, ← gl_map, e]⟩
  bettiIntegral s t eq := by
    obtain ⟨X,e⟩ := h.bettiIntegral s t eq
    exact ⟨gl m X, by rw [sym_shift, ← gl_map, e]⟩
  fits g i j := by
    rw [sym_omega, ← tangent_map]
    exact hasDerivAt_mat (A := fun z => (V.P (g.pt z)).val) (h.fits g) i j
  griff i j w := by
    have t : ShiftGE V.grade V.grade (-1) V.omega := fun _ _ a => h.griff _ _ (by omega)
    rw [sym_grade] at w
    rw [sym_omega]
    exact tangent_shift t (by omega)
  moderate := by
    intro X _ _ _ x c s g hg
    exact (h.moderate x c s g hg).sym

end Coeff

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
