module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Zip

/-!
# Tensor products of Weaves
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*}

variable [C.Tensor]

@[simp] theorem one_obj (s) : (1 : C.Weave ι).obj s = 1 := rfl
@[simp] theorem one_unit : (1 : C.Weave ι).unit = 1 := rfl
@[simp] theorem one_mul_map (s t) : (1 : C.Weave ι).mul s t = 1 := rfl

@[wt] theorem good_one : (1 : C.Weave ι).Good where
  unit_on := one_on
  mul_on _ _ := by simp
  unit_iso := iso_one
  mul_iso _ := iso_one
  comm _ := by simp [id_one]
  unit_mul _ := by simp [id_one]
  assoc _ _ _ := by simp [id_one]

@[simp, wt] theorem mul_obj (S T : C.Weave ι) (s) :
    (S*T).obj s = S.obj s * T.obj s := rfl
@[simp] theorem mul_unit (S T : C.Weave ι) :
    (S*T).unit = S.unit * T.unit := rfl

theorem mul_mul_map (S T : C.Weave ι) (s t) :
    (S*T).mul s t = S.mul s t * T.mul s t ⊚
      interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t) := rfl

@[simp] theorem one_group (p : κ → Finset ι) :
    (1 : C.Weave ι).group p = 1 := rfl

theorem mul_group (S T : C.Weave ι) (p : κ → Finset ι) :
    (S*T).group p = S.group p * T.group p := rfl

namespace Good

variable {S T U : C.Weave ι}

theorem one_left (hs : S.Good) : 1 * S = S := by
  refine Weave.ext (funext fun _ => one_mul _) (one_mul _) ?_
  funext s t
  rwₒ [mul_mul_map, one_mul_map, one_obj, one_obj, interchange_one_right,
    one_mul, one_mul, comp_id]

theorem one_right (hs : S.Good) : S * 1 = S := by
  refine Weave.ext (funext fun _ => mul_one _) (mul_one _) ?_
  funext s t
  rwₒ [mul_mul_map, one_mul_map, one_obj, one_obj, interchange_one_left,
    mul_one, mul_one, comp_id]

theorem mul_assoc_good (hs : S.Good) (ht : T.Good) (hu : U.Good) :
    S * T * U = S * (T * U) := by
  refine Weave.ext (funext fun _ => mul_assoc ..) (mul_assoc ..) ?_
  funext s t
  simp only [mul_mul_map, mul_obj]
  nth_rw 1 [← comp_id (hu.src_mul s t)]
  nth_rw 2 [← comp_id (hs.src_mul s t)]
  rwₒ [comp_mul_comp, comp_mul_comp, comp_assoc, comp_assoc, interchange_three_cols, mul_assoc]

omit [C.Tensor] in
private theorem ident (X : C.Ob) : X.id :ₒ X ⟶ X := by wt

@[wt] theorem mul (hs : S.Good) (ht : T.Good) : (S*T).Good where
  unit_on := by rw [Weave.mul_unit]; wt
  mul_on _ _ := by rw [mul_mul_map]; wt
  unit_iso := by rw [Weave.mul_unit]; wt
  mul_iso _ := by rw [mul_mul_map]; wt
  comm d := by
    rwₒ [mul_mul_map, mul_mul_map, mul_obj, mul_obj, comp_assoc, interchange_swap_rows,
      ← comp_assoc, ← comp_mul_comp, hs.comm d, ht.comm d]
  unit_mul _ := by
    rwₒ [mul_mul_map, Weave.mul_unit, mul_obj, id_mul, comp_assoc,
      interchange_nat_on hs.unit_on ht.unit_on (ident _) (ident _),
      interchange_one_left, one_mul, comp_id, ← comp_mul_comp, hs.unit_mul, ht.unit_mul]
  assoc {inst s t u} d e h := by
    simp only [mul_mul_map, mul_obj]
    rwₒ [comp_mul_id, id_mul_comp, ← comp_assoc, comp_assoc (_ * _ : C.Arr)]

    nth_rw 1 [id_mul]
    rwₒ [interchange_nat_on (hs.mul_on s t) (ht.mul_on s t) (ident _) (ident _),
      ← comp_assoc, ← comp_mul_comp, comp_assoc,
      hs.assoc d e h, ht.assoc d e h, interchange_three_rows]
    symm
    rw [← comp_assoc, comp_assoc (_ * _ : C.Arr)]
    nth_rw 1 [id_mul]
    rwₒ [interchange_nat_on (ident _) (ident _) (hs.mul_on t u) (ht.mul_on t u),
      ← comp_assoc, ← comp_mul_comp, comp_assoc]

theorem hom_swap (hs : S.Good) (ht : T.Good) :
    (S*T).Hom (T*S) (fun s => (S.obj s).swap (T.obj s)) where
  typed _ := by wt
  unit := by
    rwₒ [Weave.mul_unit, Weave.mul_unit, swap_nat_on hs.unit_on ht.unit_on,
      swap_one_left, comp_id]
  mul _ := by
    rwₒ [mul_mul_map, mul_mul_map, ← comp_assoc, swap_nat_on (hs.mul_on _ _) (ht.mul_on _ _),
      comp_assoc, interchange_swap_cols, ← comp_assoc]

end Good

variable {S T U V : C.Weave ι}

theorem Hom.tensor (hs : S.Good) (ht : T.Good) (hu : U.Good) (hv : V.Good)
    {F G : Finset ι → C.Arr} (hf : S.Hom U F) (hg : T.Hom V G) :
    (S*T).Hom (U*V) (fun s => F s * G s) where
  typed s := (hf.typed s).mul (hg.typed s)
  unit := by
    have := hf.typed
    have := hg.typed
    rwₒ [mul_unit, mul_unit, ← comp_mul_comp, hf.unit, hg.unit]
  mul d := by
    have := hf.typed
    have := hg.typed
    rwₒ [mul_mul_map, mul_mul_map, ← comp_assoc, ← comp_mul_comp, hf.mul d, hg.mul d,
      comp_mul_comp, comp_assoc, ← interchange_nat_on (hf.typed _) (hg.typed _)
        (hf.typed _) (hg.typed _), ← comp_assoc]

theorem zip_mul (hs : S.Good) (ht : T.Good) (hu : U.Good) (hv : V.Good)
    {f g : ι → C.Arr} {s}
    (hf : ∀ i ∈ s, f i :ₒ S.obj {i} ⟶ U.obj {i})
    (hg : ∀ i ∈ s, g i :ₒ T.obj {i} ⟶ V.obj {i}) :
    (S*T).zip (U*V) (fun i => f i * g i) s = S.zip U f s * T.zip V g s := by
  symm
  apply (Hom.tensor hs ht hu hv (hs.hom_zip hu f) (ht.hom_zip hv g)).eq_zip
    (hs.mul ht) (hu.mul hv)
  intro i hi
  rw [hs.zip_singleton hu f (hf i hi), ht.zip_singleton hv g (hg i hi)]

theorem zip_swap (hs : S.Good) (ht : T.Good) (s) :
    (S*T).zip (T*S) (fun i => (S.obj {i}).swap (T.obj {i})) s =
      (S.obj s).swap (T.obj s) :=
  ((hs.hom_swap ht).eq_zip (hs.mul ht) (ht.mul hs) (fun _ _ => rfl)).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
