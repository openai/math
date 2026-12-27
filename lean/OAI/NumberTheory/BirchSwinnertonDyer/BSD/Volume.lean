module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.U.UAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Rim.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Record
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Volume forms on a principal open
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Plate

namespace BSD.P6.PoGeo.U
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (g : Poly (Fin d) R)

/-- Expression dX₁…dX_d. -/
def omega : (U g).space.DExpr d :=
  [(1, x g)]

lemma alt_omega_basis {a : R →+* S} (p : (U g).space.pt a) :
    (omega g).alt p (basis g p) = 1 := by
  rw [omega, Sch.DExpr.alt_cons]
  simp only [Sch.DExpr.alt_nil, AlternatingMap.zero_apply, map_one, add_zero, one_mul]
  convert! Matrix.det_one (n := Fin d) (R := S)
  ext i j
  simp [Matrix.one_apply, deval_basis]

lemma alt_omega_ne_zero [Nontrivial S] {a : R →+* S} (p : (U g).space.pt a) :
    (omega g).alt p ≠ 0 := by
  intro h
  simpa [h] using alt_omega_basis g p

variable (g : Poly (Fin (d+1)) R)

/-- Derivatives give exact forms. -/
lemma exists_primitive_diff (i : Fin (d+1)) (f : Reg g) :
    ∃ e : (U g).space.DExpr d, ∀ r : R →+* ℂ, ∀ p : (U g).space.pt r,
      e.d.alt p = ((omega g).scale (diff g i f)).alt p := by
  let τ := Equiv.swap (0 : Fin (d+1)) i
  have et : τ 0 = i := Equiv.swap_apply_left ..
  let c := ((Equiv.Perm.sign τ)⁻¹ : ℤˣ)
  refine ⟨[(c.val • f, fun j => x g (τ j.succ))], fun r p => ?_⟩
  ext v
  simp only [Sch.DExpr.d_cons, Sch.DExpr.d_nil, Sch.DExpr.alt_cons, Sch.DExpr.alt_nil,
    AlternatingMap.zero_apply, map_one, add_zero, one_mul, Sch.DExpr.alt_scale, omega,
    AlternatingMap.smul_apply, smul_eq_mul]
  let A := Matrix.of fun j k => (U g).space.deval p (x g k) (v j)
  let u := fun j => (U g).space.eval p (diff g j (c.val • f))
  let B := A.updateCol i (fun j => ∑ k, u k • A j k)
  calc
    _ = (B.submatrix id τ).det := by
      congr 1
      ext j k
      simp only [B, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
        Matrix.updateCol_apply, ← et, Equiv.apply_eq_iff_eq]
      cases k using Fin.cases with
      | zero =>
          rw [Fin.cons_zero, _root_.ite_eq_left rfl, deval_formula]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      | succ k => rw [Fin.cons_succ, _root_.ite_eq_right k.succ_ne_zero]; rfl
    _ = _ := by
      have ei : u i = c.val * (U g).space.eval p (diff g i f) := by
        simp only [u, map_zsmul]
        rw [zsmul_eq_mul]
      rw [Matrix.det_permute', Matrix.det_updateCol_sum A i u, smul_eq_mul, ei,
        ← mul_assoc, ← mul_assoc, ← Int.cast_mul, Units.mul_inv, Int.cast_one, one_mul]

end BSD.P6.PoGeo.U

namespace BSD.P6.PoGeo
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {d : ℕ} (X : QP R) (r : R →+* ℂ)

namespace Rim

lemma vol_strokes (f : Fin d → X.space.Func) :
    vol (X.scene r).toStage (fun y i => X.space.eval y (f i)) = X.strokes r f := by
  funext y
  have h : X.strokes r f y =
      Blade.mono (fun i => (X.scene r).dv (X.inkFn r (f i)) y) Finset.univ :=
    (X.scene r).pword_mono fun i _ => (X.smoothAt_inkFn r (f i) y).df_apply
  rw [h, Blade.mono, QP.pword_fin, ← Blade.wedge_apply]
  rfl

lemma vol_ink (f : Fin d → X.space.Func) :
    vol (X.scene r).toStage (fun y i => X.space.eval y (f i)) = X.ink r [(1,f)] := by
  rw [vol_strokes, QP.ink_cons, QP.ink_nil, add_zero, QP.mark_one]

def haloExpr (f : Fin (d+1) → X.space.Func) : X.space.DExpr d :=
  List.ofFn fun i => ((-1)^i.val * f i, fun j => f (i.succAbove j))

lemma halo_ink (f : Fin (d+1) → X.space.Func) :
    halo (X.scene r).toStage (fun y i => X.space.eval y (f i)) =
      X.ink r (haloExpr X f) := by
  funext y
  rw [halo, rim, QP.ink, haloExpr, List.map_ofFn, List.sum_ofFn, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, QP.inkMark, Stage.fn_mul, Pi.smul_apply', ← vol_strokes]
  simp only [QP.inkFn, map_mul, map_pow, map_neg, map_one]
  rfl

end Rim

namespace U

variable (g : Poly (Fin d) R) (r : R →+* ℂ)

/-- The elementary volume, multiplied by a regular function. -/
def form (g : Poly (Fin d) R) (r : R →+* ℂ) (f : Reg g) :
    ((U g).scene r).Form :=
  fun y => (U g).space.eval y f • Rim.vol ((U g).scene r).toStage Subtype.val y

lemma vol_omega :
    Rim.vol ((U g).scene r).toStage Subtype.val = (U g).ink r (omega g) := by
  unfold omega
  rw [← Rim.vol_ink]
  simp

lemma form_eq (f : Reg g) : form g r f = (U g).ink r ((omega g).scale f) := by
  rw [QP.ink_scale, Stage.fn_mul, ← vol_omega]
  rfl

lemma good_form (f : Reg g) (y) : ((U g).scene r).Good (form g r f) y := by
  rw [form_eq]
  exact QP.good_ink ..

lemma deg_form (f : Reg g) : ((U g).scene r).Deg d (form g r f) := by
  rw [form_eq]
  exact QP.deg_ink ..

lemma d_form (f : Reg g) : ((U g).scene r).d (form g r f) = 0 := by
  rw [form_eq]
  exact QP.d_ink_zero _ _ (Sch.DExpr.closed_top _)

lemma holds_form (f : Reg g) : ((U g).scene r).Holds (form g r f) :=
  ⟨good_form g r f, d_form g r f⟩

lemma form_add (a b : Reg g) :
    form g r (a + b) = form g r a + form g r b := by
  funext y
  simp [form, add_smul]

lemma form_smul (c : R) (a : Reg g) :
    form g r (c • a) = r c • form g r a := by
  funext y
  simp [form, Algebra.smul_def, mul_assoc]

variable (g : Poly (Fin (d+1)) R) (r : R →+* ℂ)

lemma form_diff (i : Fin (d+1)) (a : Reg g) :
    ∃ v, (∀ y, ((U g).scene r).Good v y) ∧
      ((U g).scene r).d v = form g r (diff g i a) := by
  obtain ⟨e,he⟩ := exists_primitive_diff g i a
  refine ⟨_, (U g).good_ink r e, ?_⟩
  rw [form_eq, QP.d_ink, QP.ink_eq_iff]
  exact he r

end U
end BSD.P6.PoGeo

namespace BSD.Plate.QP
open AlgebraicGeometry
open scoped BSD.Common.Analytic

variable {K : Type} [Field K]
variable (X : QP K) (r : K →+* ℂ) {d : ℕ}

lemma alt_ne_zero_of_ink {e : X.space.DExpr d} (y : X.space.pt r) (h : X.ink r e y ≠ 0) :
    e.alt y ≠ 0 := by
  intro hv
  apply h
  rw [← (X.scene r).deg_iff.mp (X.deg_ink r e), Stage.part_apply]
  conv => rhs; rw [← map_zero (Blade.part d)]
  rw [Blade.part_eq_iff]
  intro v
  rw [alt_ink, hv, Blade.alt_apply, map_zero]
  rfl

/-- All algebraic top-form expressions are regular multiples of a volume expression. -/
lemma ink_top_span [X.space.Aff] [SmoothOfRelativeDimension d X.space.scheme.hom]
    (v : X.space.DExpr d) (hne : ∀ y : X.space.pt r, v.alt y ≠ 0)
    (e : X.space.DExpr d) :
    ∃ f : X.space.Func, X.ink r (v.scale f) = X.ink r e := by
  obtain ⟨f,hf⟩ := Sch.DExpr.ratio r v hne e
  exact ⟨f, (ink_eq_iff ..).mpr hf⟩

lemma volume_multiple [X.space.Aff] [SmoothOfRelativeDimension d X.space.scheme.hom]
    (V : (X.scene r).Form) (rep : ∃ v : X.space.DExpr d, V = X.ink r v)
    (hnz : ∀ y, V y ≠ 0)
    (e : X.space.DExpr d) :
    ∃ f : X.space.Func, (fun y => X.space.eval y f • V y) = X.ink r e := by
  obtain ⟨v,rfl⟩ := rep
  obtain ⟨f,hf⟩ := X.ink_top_span r v (fun y => X.alt_ne_zero_of_ink r y (hnz y)) e
  refine ⟨f, ?_⟩
  rw [← hf, ink_scale, Stage.fn_mul]
  rfl

lemma holds_volume [SmoothOfRelativeDimension d X.space.scheme.hom]
    (V : (X.scene r).Form) (rep : ∃ v : X.space.DExpr d, V = X.ink r v)
    (f : X.space.Func) :
    (X.scene r).Holds (fun y => X.space.eval y f • V y) := by
  obtain ⟨v,rfl⟩ := rep
  have h : X.ink r (v.scale f) = (fun y => X.space.eval y f • X.ink r v y) := by
    rw [ink_scale, Stage.fn_mul]
    rfl
  rw [← h]
  exact ⟨X.good_ink r _, X.d_ink_zero r (Sch.DExpr.closed_top _)⟩

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
