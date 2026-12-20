module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Read
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG Sheet

variable {k : Type} [Field k] {X : Space k} {C : Sheet} [C.Linear k] {W : C.Ob}

namespace Op

variable (P : Op W X)

section Line

variable {L M N : Line X} {s t u : P.aff.Fn} {f g : X.Fn}

theorem val_zero : P.val s t 0 = 0 := by
  rw [val, Spot.readVal_zero, map_zero]

theorem val_one (hs : P.LFrame L s) : P.val s s 1 = 1 := by
  rw [val, P.readVal_one hs, map_one]

theorem val_add (hs : P.LFrame L s) (ht : P.LFrame M t)
    (hf : f ∈ (M-L).sects) (hg : g ∈ (M-L).sects) :
    P.val s t (f+g) = P.val s t f + P.val s t g := by
  rw [val, P.readVal_add hs ht hf hg, map_add]; rfl

theorem val_mul (hs : P.LFrame L s) (ht : P.LFrame M t) (hu : P.LFrame N u)
    (hf : f ∈ (M-L).sects) (hg : g ∈ (N-M).sects) :
    P.val s u (g * f) = P.val t u g * P.val s t f := by
  rw [val, P.readVal_mul hs ht hu hf hg, map_mul]; rfl

theorem val_unit (hs : P.LFrame L s) (ht : P.LFrame M t)
    (hf : f ∈ (M-L).sects) (u : IsUnit (P.y.comap f)) :
    IsUnit (P.val s t f) :=
  ((P.unit_readVal_iff hs ht hf).mpr u).map P.act

theorem val_change_unit (hs : P.LFrame L s) (ht : P.LFrame L t) :
    IsUnit (P.val s t 1) :=
  (P.readVal_change_unit hs ht).map P.act

theorem commute_val (s t s' t' : P.aff.Fn) (f g : X.Fn) :
    Commute (P.val s t f) (P.val s' t' g) :=
  (Commute.all ..).map P.act

theorem commute_act (a b : P.A) : Commute (P.act a) (P.act b) :=
  (Commute.all ..).map P.act

theorem mat_single (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    P.mat (Matrix.of (m := Unit) fun _ _ => s)
      (Matrix.of (m := Unit) fun _ _ => t) (Matrix.of fun _ _ => f) =
      Matrix.of fun _ _ => P.val s t f := by
  rw [mat, P.readMat_single hs ht hf]
  rfl

theorem arr_single (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    P.arr (.single W) (.single W) (Matrix.of fun _ _ => s)
      (Matrix.of fun _ _ => t) (Matrix.of fun _ _ => f) =
      (P.val s t f).arr := by
  rw [arr, P.mat_single hs ht hf]
  symm
  apply (Stack.eq_opMat_iff _ _ (fun _ => rfl) (fun _ => rfl) _ (P.val s t f).on).mpr
  intro i j
  simp

end Line

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
variable {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn} {e'' : Matrix τ τ P.aff.Fn}
variable {f : Matrix κ ι X.Fn} {g : Matrix τ κ X.Fn}

theorem mat_zero : P.mat e e' 0 = 0 := by
  rw [mat, Spot.readMat_zero, Matrix.map_zero _ (map_zero _)]

variable [DecidableEq ι]
variable {U : Bundle X ι} {V : Bundle X κ} {Z : Bundle X τ}

theorem mat_one (he : P.Frame U e) : P.mat e e 1 = 1 := by
  rw [mat, P.readMat_one he]
  simp

theorem mat_add (he : P.Frame U e) (he' : P.Frame V e')
    {g : Matrix κ ι X.Fn} (hf : f ∈ U.hom V) (hg : g ∈ U.hom V) :
    P.mat e e' (f+g) = P.mat e e' f + P.mat e e' g := by
  rw [mat, P.readMat_add he he' hf hg, Matrix.map_add _ (map_add _)]
  rfl

theorem mat_smul (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V) (c : k) :
    P.mat e e' (c • f) = c • P.mat e e' f := by
  rw [mat, P.readMat_smul he he' hf, Matrix.map_smul _ c (map_smul _ _)]
  rfl

theorem mat_scalar (d : Matrix κ ι k) :
    P.mat 1 1 (d.map (algebraMap k X.Fn)) = d.map (algebraMap k W.End) := by
  rw [mat, Spot.readMat_scalar]
  ext i j : 1
  simp

theorem mat_mul (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame Z e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) :
    P.mat e e'' (g * f) = P.mat e' e'' g * P.mat e e' f := by
  rw [mat, P.readMat_mul he he' he'' hf hg, Matrix.map_mul]
  rfl

variable {s : C.Stack ι} {t : C.Stack κ} {r : C.Stack τ}

omit [DecidableEq ι] in
theorem arr_on : P.arr s t e e' f :ₒ s.total ⟶ t.total := ⟨rfl,rfl⟩

omit [DecidableEq ι] in
theorem pr_arr_inc (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W) (j : κ) (i : ι) :
    t.pr j ⊚ P.arr s t e e' f ⊚ s.inc i = (P.mat e e' f j i).arr :=
  s.pr_opMat_inc t hs ht _ j i

omit [DecidableEq ι] in
theorem arr_zero :
    P.arr s t e e' 0 = s.total.zero t.total := by
  rw [arr, mat_zero, Stack.opMat_zero]

theorem arr_one (hs : ∀ i, s.part i = W) (he : P.Frame U e) :
    P.arr s s e e 1 = s.total.id := by
  rw [arr, P.mat_one he, s.opMat_one hs]

theorem arr_add (he : P.Frame U e) (he' : P.Frame V e')
    {g : Matrix κ ι X.Fn} (hf : f ∈ U.hom V) (hg : g ∈ U.hom V) :
    P.arr s t e e' (f+g) = P.arr s t e e' f + P.arr s t e e' g := by
  rw [arr, P.mat_add he he' hf hg, Stack.opMat_add]
  rfl

theorem arr_mul (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W) (hr : ∀ l, r.part l = W)
    (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame Z e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) :
    P.arr s r e e'' (g * f) = P.arr t r e' e'' g ⊚ P.arr s t e e' f := by
  rw [arr, P.mat_mul he he' he'' hf hg, s.opMat_mul t r hs ht hr]
  rfl

theorem mat_twist (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V)
    {L : Line X} {t : P.aff.Fn} (ht : P.LFrame L t) :
    P.mat (t • e) (t • e') f = P.mat e e' f := by
  rw [mat, P.readMat_twist he he' hf ht]
  rfl

theorem arr_twist (he : P.Frame U e) (he' : P.Frame V e') (hf : f ∈ U.hom V)
    {L : Line X} {u : P.aff.Fn} (hu : P.LFrame L u) :
    P.arr s t (u • e) (u • e') f = P.arr s t e e' f := by
  rw [arr, P.mat_twist he he' hf hu]
  rfl

end Op

section Pi

variable {Ω : Type} (x : Ω → X (LR.of k k)) (act : (Ω → k) →ₐ[k] W.End)

theorem pi_val {L M : Line X} {f : X.Fn} (hf : f ∈ (M-L).sects) :
    (piOp x act).val (piLFrame x L) (piLFrame x M) f = act (fun ω => f (x ω)) :=
  congrArg act (funext (pi_readVal x hf))

theorem pi_mat {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {U : Bundle X ι} {V : Bundle X κ} {f : Matrix κ ι X.Fn} (hf : f ∈ U.hom V) (i : κ) (j : ι) :
    (piOp x act).mat (piFrame x U) (piFrame x V) f i j = act (fun ω => f i j (x ω)) :=
  congrArg act (funext (pi_readMat x hf i j))

end Pi
end OAI.NumberTheory.BSD.RADCOM.C11
