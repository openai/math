module

public import OAI.NumberTheory.Langlands.WD.FssOps
public import OAI.NumberTheory.Langlands.WD.String
public import OAI.NumberTheory.Langlands.WD.ClassUnram
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Frobenius semisimplification: filtration, strings, classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W) (S : D.r.Subrep) (hS : D.Stable S)

/-- A subrepresentation remains stable under Frobenius semisimplification. -/
@[instance_reducible]
def fssSub : D.fss.r.Subrep := D.pointwiseSs_fss.lift S

@[simp] theorem stable_fssSub : D.fss.Stable (D.fssSub S) ↔ D.Stable S := Iff.rfl

theorem fss_sub : (D.sub S hS).fss = D.fss.sub (D.fssSub S) hS :=
  fss_eq ((D.pointwiseSs_fss.sub S).eq_fss (D.openKer.sub S)).symm HEq.rfl

theorem fss_quot : (D.quot S hS).fss = D.fss.quot (D.fssSub S) hS :=
  fss_eq ((D.pointwiseSs_fss.quot S).eq_fss (D.openKer.quot S)).symm HEq.rfl

theorem pointwiseSs_ker : FRep.PointwiseSs D.ker.ρ D.fss.ker.ρ :=
  D.pointwiseSs_fss.sub D.kerSub

theorem pointwiseSs_coinv : FRep.PointwiseSs D.coinv.ρ D.fss.coinv.ρ :=
  D.pointwiseSs_fss.quot D.rangeSub

theorem pointwiseSs_gr (j : ℤ) : FRep.PointwiseSs (D.gr j).ρ (D.fss.gr j).ρ :=
  D.pointwiseSs_fss.subquot (D.filSub j) (D.filSub (j-1))

theorem ker_fss : D.fss.ker = D.ker.fss D.openKer_ker :=
  D.pointwiseSs_ker.eq_fss _

theorem coinv_fss : D.fss.coinv = D.coinv.fss D.openKer_coinv :=
  D.pointwiseSs_coinv.eq_fss _

theorem gr_fss (j : ℤ) : D.fss.gr j = (D.gr j).fss (D.openKer_gr j) :=
  (D.pointwiseSs_gr j).eq_fss _

private theorem eq_fss_subquot {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {σ τ : Representation k W V} (h : FRep.PointwiseSs σ τ)
    (S T : (FRep.of σ).Subrep) (ho : ((FRep.of σ).subquot S T).OpenKer) :
    (FRep.of τ).subquot (h.lift S) (h.lift T) =
      ((FRep.of σ).subquot S T).fss ho :=
  (h.subquot S T).eq_fss ho

theorem coinvFil_fss (n : ℕ) :
    D.fss.coinvFil n = D.pointwiseSs_coinv.lift (D.coinvFil n) :=
  Subrepresentation.ext (Eq.refl
    ((LinearMap.ker (D.N ^ n)).map (LinearMap.range D.N).mkQ))

theorem top_fss (m : ℕ) : D.fss.top m = (D.top m).fss (D.openKer_top m) := by
  unfold top
  rw [coinvFil_fss, coinvFil_fss]
  exact eq_fss_subquot D.pointwiseSs_coinv (D.coinvFil (m+1)) (D.coinvFil m) (D.openKer_top m)

namespace Fss

variable {D} (h : D.Fss)

include h

theorem sub : (D.sub S hS).Fss :=
  fss_iff_semisimple _ |>.mpr (h.semisimple.sub S)

theorem quot : (D.quot S hS).Fss :=
  fss_iff_semisimple _ |>.mpr (h.semisimple.quot S)

theorem ker : D.ker.Semisimple := h.semisimple.sub D.kerSub

theorem coinv : D.coinv.Semisimple := h.semisimple.quot D.rangeSub

theorem gr (j : ℤ) : (D.gr j).Semisimple := (h.semisimple.sub _).quot _

theorem top (m : ℕ) : (D.top m).Semisimple := (h.coinv.sub _).quot _

end Fss

section

variable {X : FRep k W} (hx : X.OpenKer)

theorem _root_.OAI.NumberTheory.Langlands.FRep.fss_unram (a : kˣ) :
    (X.unram a).fss (hx.unram a) = (X.fss hx).unram a :=
  FRep.fss_twist hx _ (isOpen_ker_unramChar _ _)

theorem _root_.OAI.NumberTheory.Langlands.FRep.fss_tateWeil (i : ℤ) :
    (X.tateWeil i).fss (hx.tateWeil i) = (X.fss hx).tateWeil i :=
  FRep.fss_unram hx _

theorem fss_string (m : ℕ) :
    (string X hx m).fss = string (X.fss hx) hx.fss m := by
  refine fss_eq ?_ HEq.rfl
  rw [r_string (X.fss _)]
  exact (FRep.fss_pi (fun i : Fin (m+1) => hx.tateWeil i.val)).trans
    (congrArg FRep.pi (funext fun i => FRep.fss_tateWeil hx i.val))

@[simp] theorem fss_string_iff (m : ℕ) :
    (string X hx m).Fss ↔ X.Semisimple := by
  simp [fss_iff_semisimple, FRep.tateWeil, FRep.unram]

theorem U_string (m : ℕ) (x : Fin (m+1) → X) (i : Fin (m+1)) :
    (string X hx m).U x i = (ofZero X hx).U (x i) := by
  let Z (i : Fin (m+1)) := (ofZero X hx).tate i.val
  have h : (string X hx m).U x = (pi Z).U x := by
    rw [U_formula, U_formula]
    rfl
  rw [h, U_pi]
  exact U_tate _ _ _

end

private theorem string_eq_aux {X Y : FRep k W} (hx : X.OpenKer) (hy : Y.OpenKer) (h : X = Y)
    (m : ℕ) : string X hx m = string Y hy m := by cases h; rfl

theorem fss_model (b : ℕ) : (D.model b).fss = D.fss.model b := by
  rw [model, model, fss_pi]
  apply congrArg pi
  funext i
  rw [fss_string]
  exact string_eq_aux _ _ (top_fss _ _).symm _

theorem Split.fss {D : WD k W} (h : D.Split) : D.fss.Split := by
  unfold Split at *
  rw [dim_fss, ← fss_model]
  exact h.fss

@[simp] theorem cl_fss : D.fss.cl = D.cl.fss :=
  D.out_cl.symm.fss.cl

@[simp] theorem Fss_cl : D.cl.Fss ↔ D.Fss := D.out_cl.fss_iff

namespace Class

variable (x y : Class k W)

@[simp] theorem fss_zero : (0 : Class k W).fss = 0 := by rw [← cl_zero, ← cl_fss, WD.fss_zero]
@[simp] theorem fss_one : (1 : Class k W).fss = 1 := by rw [← cl_one, ← cl_fss, WD.fss_one]

@[simp] theorem fss_add : (x + y).fss = x.fss + y.fss := by
  cases x; cases y; rw [← cl_prod, ← cl_fss, fss_prod]; simp

@[simp] theorem fss_mul : (x * y).fss = x.fss * y.fss := by
  cases x; cases y; rw [← cl_tensor, ← cl_fss, fss_tensor]; simp

/-- Semiring homomorphism on classes. -/
def fssHom : Class k W →+* Class k W where
  toFun := fss
  map_zero' := fss_zero
  map_one' := fss_one
  map_add' := fss_add
  map_mul' := fss_mul

@[simp] theorem fssHom_apply : fssHom x = x.fss := rfl

@[simp] theorem fss_fss : x.fss.fss = x.fss := by cases x; rw [← cl_fss, ← cl_fss, fss_idem]

theorem fss_eq_self : x.fss = x ↔ x.Fss := by
  cases x
  rw [← cl_fss, cl_eq_iff, fss_iso_self, Fss_cl]

@[simp] theorem Fss_add : (x + y).Fss ↔ x.Fss ∧ y.Fss := by
  cases x; cases y
  rw [← cl_prod, Fss_cl, Fss_cl, Fss_cl, fss_prod_iff]

@[simp] theorem fss_sum {ι : Type*} (s : Finset ι) (u : ι → Class k W) :
    (∑ i ∈ s, u i).fss = ∑ i ∈ s, (u i).fss :=
  map_sum fssHom _ _

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (f : W' →* W) (hf : Compatible f) (a : kˣ) (n : ℤ)

theorem fss_dual : (x.dual).fss = x.fss.dual := by
  cases x; rw [← cl_dual, ← cl_fss, WD.fss_dual, cl_dual, cl_fss]

@[simp] theorem Fss_dual : (x.dual).Fss ↔ x.Fss := by
  cases x; rw [← cl_dual, Fss_cl, Fss_cl, fss_dual_iff]

theorem fss_comp : (x.comp f hf).fss = x.fss.comp f hf := by
  cases x; rw [← cl_comp, ← cl_fss, WD.fss_comp, cl_comp, cl_fss]

@[simp] theorem Fss_comp : (x.comp f hf).Fss ↔ x.Fss := by
  cases x; rw [← cl_comp, Fss_cl, Fss_cl, fss_comp_iff]

theorem fss_unram : (x.unram a).fss = x.fss.unram a := by
  cases x; rw [← cl_unram, ← cl_fss, WD.fss_unram, cl_unram, cl_fss]

@[simp] theorem Fss_unram : (x.unram a).Fss ↔ x.Fss := by
  cases x; rw [← cl_unram, Fss_cl, Fss_cl, fss_unram_iff]

theorem fss_tate : (x.tate n).fss = x.fss.tate n := by
  cases x; rw [← cl_tate, ← cl_fss, WD.fss_tate, cl_tate, cl_fss]

@[simp] theorem Fss_tate : (x.tate n).Fss ↔ x.Fss := by
  cases x; rw [← cl_tate, Fss_cl, Fss_cl, fss_tate_iff]

end Class

end OAI.NumberTheory.Langlands.WD
