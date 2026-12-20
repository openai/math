module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Route
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Rect

/-!
# The canonical Weave is good

Also identifies its zip and rect with the ordinary tensor products.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Cut Finset

variable {C : Sheet} [C.Tensor] {ι : Type*}
variable {s t : Finset ι}

theorem nodup_of_mul (h : Disjoint s t) : (s.toList ++ t.toList).Nodup :=
  List.nodup_append'.mpr ⟨nodup_toList _, nodup_toList _, fun _ hx hy =>
    disjoint_left.mp h (mem_toList.mp hx) (mem_toList.mp hy)⟩

theorem perm_of_mul [DecidableEq ι] (h : Disjoint s t) :
    (s.toList ++ t.toList).Perm (s ∪ t).toList :=
  (List.perm_ext_iff_of_nodup (nodup_of_mul h) (nodup_toList _)).mpr (by simp)

variable (X Y : ι → C.Ob)

theorem route_of_mul [DecidableEq ι] (h : Disjoint s t) :
    Route X (s.toList ++ t.toList) (s ∪ t).toList ((of X).mul s t) := by
  rw [of_mul]
  exact route_weave _ (perm_of_mul h) (nodup_of_mul h)

@[wt] theorem of_good : (of X).Good where
  unit_on := by wt
  mul_on _ _ := by rw [of_mul]; wt
  unit_iso := by rw [of_unit]; wt
  mul_iso h := by
    classical
    exact (route_of_mul X h).iso
  comm {s t} h := by
    classical
    have r := (route_of_mul X h.symm).comp (.swap _ _)
    rw [union_comm] at r
    exact r.unique (route_of_mul X h) (nodup_of_mul h)
  unit_mul s := by
    classical
    rwₒ [of_unit, one_mul, of_mul, empty_union, toList_empty, List.nil_append,
      weave_self _ (nodup_toList _), comp_id]
    rfl
  assoc {_} {s t u} hst hsu htu := by
    have r := (route_of_mul X (disjoint_union_left.mpr ⟨hsu,htu⟩)).comp
      ((route_of_mul X hst).mul (.id _))
    have q := (route_of_mul X (disjoint_union_right.mpr ⟨hst,hsu⟩)).comp
      ((Route.id _).mul (route_of_mul X htu))
    rw [List.append_assoc, union_assoc] at r
    exact r.unique q (r.perm.symm.nodup (nodup_toList _))

theorem of_unzipTen :
    (of fun i => X i * Y i).Hom (of X * of Y) (fun s => unzipTen s X Y) where
  typed _ := unzipTen_on ..
  unit := by
    change unzipTen ∅ X Y ⊚ 1 = 1*1
    simp
  mul {_} {s t} h := by
    change _ = ((of X).mul s t * (of Y).mul s t ⊚
      interchange (s.ten X) (s.ten Y) (t.ten X) (t.ten Y)) ⊚
      unzipTen s X Y * unzipTen t X Y
    simpa [of_mul, unzipWord_append, comp_assoc] using
      unzipWord_weave X Y (perm_of_mul h) (nodup_of_mul h)

variable {X Y} {f : ι → C.Arr}

theorem of_hom_ten (hf : ∀ i, f i :ₒ X i ⟶ Y i) :
    (of X).Hom (of Y) (fun s => s.ten f) where
  typed _ := ten_on (fun i _ => hf i)
  unit := by simp
  mul h := by
    simpa [of_mul] using
      (weave_nat_on (perm_of_mul h) (nodup_of_mul h) (fun i _ => hf i)).symm

theorem of_zip (hf : ∀ i ∈ s, f i :ₒ X i ⟶ Y i) :
    (of X).zip (of Y) f s = s.ten f := by
  classical
  let g i := if i ∈ s then f i else (X i).zero (Y i)
  have h : ∀ i, g i :ₒ X i ⟶ Y i := by
    intro i
    unfold g
    split
    · exact hf i ‹_›
    · wt
  have e : ∀ i ∈ s, g i = f i := fun i hi => ite_eq_left hi
  rw [← ten_congr' e]
  exact ((of_hom_ten h).eq_zip (of_good _) (of_good _) (fun i hi => by simp [e i hi])).symm

variable [C.Rectangle] {U : ι → C.Cut}

theorem of_isRect_ten (hu : ∀ i, U i ≤ (X i).full) :
    (of X).IsRect (fun s => s.ten U) where
  le _ := ten_le_full (fun i _ => hu i)
  empty := by simp [full_one]
  mul h := by
    simpa [of_mul] using (map_weave (perm_of_mul h) (nodup_of_mul h) (fun i _ => hu i)).symm

theorem of_rect (hu : ∀ i ∈ s, U i ≤ (X i).full) :
    (of X).rect U s = s.ten U := by
  let V i := U i ⊓ (X i).full
  have h : ∀ i, V i ≤ (X i).full := fun _ => inf_le_right
  have e : ∀ i ∈ s, V i = U i := fun i hi => inf_of_le_left (hu i hi)
  rw [← ten_congr' e]
  exact ((of_isRect_ten h).eq_rect (of_good _) (fun i hi => by simp [e i hi])).symm

end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
