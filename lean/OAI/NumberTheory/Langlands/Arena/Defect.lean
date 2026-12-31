module

public import OAI.NumberTheory.Langlands.Arena.Relations
public import OAI.NumberTheory.Langlands.Arena.Exterior.GridMap

/-!
# Presentation lifts along the exterior transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open Exterior

variable {A B : Arena}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Local presentation data: relations lifting the defect of the section for left
multiplication by each form. -/
structure Defect (p : A.Hom B) (f : V →L[ℂ] A) where
  s : B →L[ℂ] A
  split (x) : p (s x) = x
  unit : s 1 = 1
  D : V →L[ℂ] B →L[ℂ] A.Q
  test (v x) : p.test (D v x) = 0
  defect (v x) : A.mu (D v x) = f v * s x - s (p (f v) * x)

namespace Defect

variable {p : A.Hom B} {f : V →L[ℂ] A}
  (d : Defect p f)

/-- Intertwining of presentation data. -/
structure Comm (u : V →L[ℂ] V) (a : A.Hom A) (b : B.Hom B) : Prop where
  on_f (v) : a (f v) = f (u v)
  on_p (x) : p (a x) = b (p x)
  on_s (x) : d.s (b x) = a (d.s x)
  on_D (v x) : d.D (u v) (b x) = a.mapQ (d.D v x)

variable [CompleteSpace V]

lemma defect_put (x y) :
    A.mu (d.D ((cell V).mid x) y) = put f x * d.s y - d.s (p (put f x) * y) := by
  simp [put_apply,d.defect,add_mul]

/-- Telescoping lift for multiplied grids. -/
def solve : (n : ℕ) → grid V n →L[ℂ] A.Q
  | 0 => 0
  | n+1 => Arena.lift (A.actL.bilinearComp (put f) (solve n) +
      d.D.bilinearComp (cell V).mid (p.L.comp (transfer f n)))

lemma solve_zero (x) : d.solve 0 x = 0 := rfl

lemma solve_box (n x y) :
    d.solve (n+1) (box x y) =
      A.actL (put f x) (d.solve n y) + d.D ((cell V).mid x) (p (transfer f n y)) := by
  rw [solve,lift_box]; rfl

lemma test_solve (n x) : p.test (d.solve n x) = 0 := by
  induction n with
  | zero => rw [solve_zero,map_zero]
  | succ n ih =>
    induction x using tensor_induction (slot V) (grid V n) with
    | closed => exact isClosed_eq (p.test.continuous.comp (d.solve _).continuous) continuous_const
    | box => rw [solve_box,map_add,p.test_actL (ih _),d.test,zero_add]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]

lemma mu_solve (n x) :
    A.mu (d.solve n x) = transfer f n x - d.s (p (transfer f n x)) := by
  induction n with
  | zero =>
    have e : scalarEquiv x • (1 : grid V 0) = x := scalar_smul _
    rw [solve_zero,map_zero, ← e,map_smul,transfer_one,map_smul,map_one,map_smul,d.unit,sub_self]
  | succ n ih =>
    induction x using tensor_induction (slot V) (grid V n) with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | box => rw [solve_box,transfer_box,map_add,mu_actL,ih,d.defect_put,map_mul p,mul_sub,
        sub_add_sub_cancel]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add,add_sub_add_comm]

variable {d}

lemma Comm.solve_natural {u a b} (h : d.Comm u a b) (n x) :
    d.solve n (gridMap u n x) = a.mapQ (d.solve n x) := by
  induction n with
  | zero => rw [solve_zero,solve_zero,map_zero]
  | succ n ih =>
    induction x using tensor_induction (slot V) (grid V n) with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | box =>
      rw [gridMap_box,solve_box,solve_box,ih,
        ← put_natural _ _ _ _ h.on_f,mid_slotMap,← transfer_natural _ _ _ _ h.on_f,
        h.on_p,h.on_D,map_add,SHom.mapQ_actL]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

variable {n : ℕ} {π : (exterior V n).Hom B}

/-- Transfer a presentation from forms to the whole exterior algebra.
This splits relations boundedly through the completed label space, not just a dense
subspace. The degree correction in the transfer section handles alternating signs
and multiplicities. -/
def presentation (d : Defect π (form V n)) : Presentation π where
  sectionL := d.s
  solve := (d.solve n).comp (sectionL V n)
  split := d.split
  test _ := d.test_solve _ _
  defect x := by rw [ContinuousLinearMap.comp_apply,mu_solve,transfer_self]

lemma Comm.presentation {d : Defect π (form V n)} {u a b}
    (h : d.Comm u a b) : d.presentation.Comm a b where
  on_p := h.on_p
  on_section := h.on_s
  on_solve x := by
    change d.solve n (sectionL V n (a x)) = a.mapQ (d.solve n (sectionL V n x))
    rw [← h.solve_natural,gridMap_sectionL]
    have : a = Exterior.map le_rfl u := Exterior.ext fun v => by rw [map_form,h.on_f]
    rw [this]

end Defect
end OAI.NumberTheory.Langlands.Arena
