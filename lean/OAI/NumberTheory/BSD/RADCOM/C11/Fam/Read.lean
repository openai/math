module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Maps
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Coeff

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spot

open AG CategoryTheory

variable {k : Type} [Field k] {X Y : Space k}
variable (P : Spot X)

section Matrix

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn} {f : Matrix κ ι X.Fn}

theorem readMat_eq_of {x : Matrix κ ι P.A} (unit : IsUnit e')
    (h : e' * x.map (Spec.coord k P.A) = f.map P.y.comap * e) :
    P.readMat e e' f = x := by
  rw [readMat, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Mat.inv_mul unit, Matrix.one_mul,
    Spec.map_coord_coeff]

theorem readMat_zero : P.readMat e e' 0 = 0 := by
  rw [readMat, Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]
  rw [← Matrix.map_zero _ (map_zero (Spec.coord k P.A)), Spec.map_coord_coeff]

variable [DecidableEq ι]
variable {U : Bundle X ι} {V : Bundle X κ}

theorem frame_one : P.Frame (.free X ι) 1 := Bundle.Frame.one

theorem readMat_one (he : P.Frame U e) : P.readMat e e 1 = 1 := by
  apply P.readMat_eq_of he.unit
  simp

theorem coord_readMat (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V) :
    (P.readMat e e' f).map (Spec.coord k P.A) = e'⁻¹ * f.map P.y.comap * e :=
  Spec.map_coeff_coord _ ((he.mem_iff he' _).mp (Bundle.comap_mem P.y hf))

theorem readMat_spec (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V) :
    e' * (P.readMat e e' f).map (Spec.coord k P.A) = f.map P.y.comap * e := by
  rw [P.coord_readMat he he' hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he'.mul_inv,
    Matrix.one_mul]

theorem readMat_add (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V)
    {g : Matrix κ ι X.Fn} (hg : g ∈ U.hom V) :
    P.readMat e e' (f+g) = P.readMat e e' f + P.readMat e e' g := by
  apply P.readMat_eq_of he'.unit
  rw [Matrix.map_add _ (map_add _), Matrix.mul_add, P.readMat_spec he he' hf,
    P.readMat_spec he he' hg, Matrix.map_add _ (map_add _), Matrix.add_mul]

theorem readMat_smul (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V) (c : k) :
    P.readMat e e' (c • f) = c • P.readMat e e' f := by
  apply P.readMat_eq_of he'.unit
  rw [Matrix.map_smul _ c (map_smul _ _), Matrix.mul_smul, P.readMat_spec he he' hf,
    Matrix.map_smul _ c (map_smul _ _), Matrix.smul_mul]

theorem readMat_scalar (d : Matrix κ ι k) :
    P.readMat 1 1 (d.map (algebraMap k X.Fn)) = d.map (algebraMap k P.A) := by
  apply P.readMat_eq_of isUnit_one
  rw [Matrix.one_mul, Matrix.mul_one]
  ext i j : 1
  simp

theorem readMat_mul [Fintype τ] [DecidableEq τ] {W : Bundle X τ}
    {e'' : Matrix τ τ P.aff.Fn} {g : Matrix τ κ X.Fn}
    (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame W e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom W) :
    P.readMat e e'' (g * f) = P.readMat e' e'' g * P.readMat e e' f := by
  apply P.readMat_eq_of he''.unit
  rw [Matrix.map_mul, ← Matrix.mul_assoc, P.readMat_spec he' he'' hg, Matrix.mul_assoc,
    P.readMat_spec he he' hf, Matrix.map_mul, Matrix.mul_assoc]

end Matrix

section Line

variable {L M N : Line X} {s t u : P.aff.Fn} {f g : X.Fn}

theorem readVal_eq_of {a : P.A} (unit : IsUnit t)
    (h : t * Spec.coord k P.A a = P.y.comap f * s) :
    P.readVal s t f = a := by
  rw [readVal, mul_assoc, ← h, ← mul_assoc, Ring.inverse_mul_cancel _ unit, one_mul,
    Spec.coeff_coord]

theorem lframe_one : P.LFrame 0 1 := Line.Frame.one

theorem readVal_zero : P.readVal s t 0 = 0 := by
  rw [readVal, map_zero, mul_zero, zero_mul, ← map_zero (Spec.coord k P.A), Spec.coeff_coord]

theorem readVal_one (hs : P.LFrame L s) : P.readVal s s 1 = 1 :=
  P.readVal_eq_of hs.unit (by rw [map_one, map_one, mul_one, one_mul])

theorem coord_readVal (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    Spec.coord k P.A (P.readVal s t f) = Ring.inverse t * P.y.comap f * s := by
  apply Spec.coord_coeff
  have h := Line.mul_mem (Line.mul_mem ht.inv.mem ((M-L).comap_mem P.y hf)) hs.mem
  rwa [Line.pull_sub, show -M.pull P.y + (M.pull P.y - L.pull P.y) + L.pull P.y = 0 by abel,
    Line.mem_zero] at h

theorem readVal_spec (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    t * Spec.coord k P.A (P.readVal s t f) = P.y.comap f * s := by
  rw [P.coord_readVal hs ht hf, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ ht.unit,
    one_mul]

theorem readVal_add (hs : P.LFrame L s) (ht : P.LFrame M t)
    (hf : f ∈ (M-L).sects) (hg : g ∈ (M-L).sects) :
    P.readVal s t (f+g) = P.readVal s t f + P.readVal s t g := by
  apply P.readVal_eq_of ht.unit
  rw [map_add, mul_add, P.readVal_spec hs ht hf, P.readVal_spec hs ht hg, map_add, add_mul]

theorem readVal_mul (hs : P.LFrame L s) (ht : P.LFrame M t) (hu : P.LFrame N u)
    (hf : f ∈ (M-L).sects) (hg : g ∈ (N-M).sects) :
    P.readVal s u (g * f) = P.readVal t u g * P.readVal s t f := by
  apply P.readVal_eq_of hu.unit
  rw [map_mul, ← mul_assoc, P.readVal_spec ht hu hg, mul_assoc, P.readVal_spec hs ht hf, map_mul,
    mul_assoc]

theorem unit_readVal_iff (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    IsUnit (P.readVal s t f) ↔ IsUnit (P.y.comap f) := by
  rw [← Spec.isUnit_coord_iff k, P.coord_readVal hs ht hf]
  simp [ht.inv.unit, hs.unit]

theorem readVal_change_unit (hs : P.LFrame L s) (ht : P.LFrame L t) :
    IsUnit (P.readVal s t 1) := by
  rw [P.unit_readVal_iff hs ht (by rw [sub_self]; exact Line.one_mem), map_one]
  exact isUnit_one

theorem readVal_prod {L' M' : Line X} {s' t' : P.aff.Fn}
    (hs : P.LFrame L s) (ht : P.LFrame M t) (hs' : P.LFrame L' s') (ht' : P.LFrame M' t')
    (hf : f ∈ (M-L).sects) (hg : g ∈ (M'-L').sects) :
    P.readVal (s * s') (t * t') (f * g) = P.readVal s t f * P.readVal s' t' g := by
  apply P.readVal_eq_of (ht.unit.mul ht'.unit)
  rw [map_mul, mul_mul_mul_comm, P.readVal_spec hs ht hf, P.readVal_spec hs' ht' hg,
    mul_mul_mul_comm, map_mul]

theorem readMat_single (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    P.readMat (Matrix.of (m := Unit) fun _ _ => s)
      (Matrix.of (m := Unit) fun _ _ => t) (Matrix.of fun _ _ => f) =
      Matrix.of fun _ _ => P.readVal s t f := by
  apply P.readMat_eq_of (ht.bundle.unit)
  ext i j : 1
  simpa [Matrix.mul_apply] using P.readVal_spec hs ht hf

end Line

namespace Map
variable {P} {Q : Spot Y} {π : Y ⟶ X} (m : P.Map Q π)

theorem comap_coord (a : P.A) :
    m.comap (Spec.coord k P.A a) = Spec.coord k Q.A (m.φ a) := rfl

theorem comap_y (f : X.Fn) : m.comap (P.y.comap f) = Q.y.comap (π.comap f) := by
  change (Spec.map m.φ ≫ P.y).comap f = _
  rw [m.compat]
  rfl

theorem readVal {L M : Line X} {s t : P.aff.Fn} {f : X.Fn}
    (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    Q.readVal (m.comap s) (m.comap t) (π.comap f) = m.φ (P.readVal s t f) := by
  apply Q.readVal_eq_of (ht.unit.map _)
  rw [← m.comap_coord, ← map_mul, P.readVal_spec hs ht hf, map_mul, m.comap_y]

theorem readMat {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {U : Bundle X ι} {V : Bundle X κ} {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn}
    {f : Matrix κ ι X.Fn} (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V) :
    Q.readMat (e.map m.comap) (e'.map m.comap) (f.map π.comap) = (P.readMat e e' f).map m.φ := by
  apply Q.readMat_eq_of (m.frame he').unit
  change _ * (((P.readMat e e' f).map (Spec.coord k P.A)).map m.comap) = _
  rw [← Matrix.map_mul, P.readMat_spec he he' hf, Matrix.map_mul,
    show (f.map P.y.comap).map m.comap = (f.map π.comap).map Q.y.comap from
      Matrix.ext (fun _ _ => m.comap_y _)]

end Map

section Twist

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {U : Bundle X ι} {V : Bundle X κ} {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn}

theorem readMat_twist {f : Matrix κ ι X.Fn}
    (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V)
    {L : Line X} {t : P.aff.Fn} (ht : P.LFrame L t) :
    P.readMat (t • e) (t • e') f = P.readMat e e' f := by
  apply P.readMat_eq_of (he'.twist ht).unit
  rw [Matrix.smul_mul, P.readMat_spec he he' hf, Matrix.mul_smul]

end Twist

end OAI.NumberTheory.BSD.RADCOM.C11.Spot

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG AG.Space

variable {k : Type} [Field k] {X : Space k} {Ω : Type} (x : Ω → X (LR.of k k))
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Ring evaluation at original points. -/
@[expose] def piEval (k : Type) [Field k] {Ω : Type} (ω : Ω) :
    (Spec k (Ω → k)).Fn →ₐ[k] k :=
  Fn.eval (X := Spec k (Ω → k)) (R := LR.of k k) (Grid.proj (fun _ => LR.of k k) ω)

theorem piFrame_eval (V : Bundle X ι) (ω : Ω) :
    (piFrame x V).map (piEval k ω) = 1 :=
  Bundle.piFrame_proj (fun _ => LR.of k k) _ ω

theorem piLFrame_eval (L : Line X) (ω : Ω) : piEval k ω (piLFrame x L) = 1 :=
  Matrix.ext_iff.mpr (piFrame_eval x L.bundle ω) () ()

theorem piEval_y (f : X.Fn) (ω : Ω) : piEval k ω ((piSpot x).y.comap f) = f (x ω) :=
  congrArg (fun y => f y) (X.map_proj (fun _ => LR.of k k) ω x)

theorem pi_readMat {U : Bundle X ι} {V : Bundle X κ} {f : Matrix κ ι X.Fn}
    (hf : f ∈ U.hom V) (i : κ) (j : ι) (ω : Ω) :
    (piSpot x).readMat (piFrame x U) (piFrame x V) f i j ω = f i j (x ω) := by
  have h := congrArg (fun z => z.map (piEval k ω))
    ((piSpot x).readMat_spec (piFrame_spec x U) (piFrame_spec x V) hf)
  erw [Matrix.map_mul, Matrix.map_mul, piFrame_eval, piFrame_eval, Matrix.one_mul, Matrix.mul_one]
    at h
  exact (Matrix.ext_iff.mpr h i j).trans (piEval_y x (f i j) ω)

theorem pi_readVal {L M : Line X} {f : X.Fn} (hf : f ∈ (M-L).sects) (ω : Ω) :
    (piSpot x).readVal (piLFrame x L) (piLFrame x M) f ω = f (x ω) := by
  have h := congrArg (piEval k ω)
    ((piSpot x).readVal_spec (piLFrame_spec x L) (piLFrame_spec x M) hf)
  erw [map_mul, map_mul, piLFrame_eval, piLFrame_eval, one_mul, mul_one, piEval_y] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.C11
