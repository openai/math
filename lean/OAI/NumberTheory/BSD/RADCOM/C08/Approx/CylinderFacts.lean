module
public import Mathlib.Algebra.Ring.Subring.Basic
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Cylinder

/-!
# Locality, tensor products and renaming
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

namespace Word
variable {v w : Word C}

/-- Available on this word. -/
def has (v : Word C) := v.cyl.range

lemma has_cyl (v : Word C) (x) : v.cyl x ∈ v.has := ⟨_,rfl⟩

lemma has_mono (h : v ≤ w) : v.has ≤ w.has := by
  rintro _ ⟨x,rfl⟩
  rw [← cyl_embed h]
  apply has_cyl

lemma cyl_first (d : Disjoint v.set w.set) (x) :
    (v.join w d).cyl ((Slot.right _ _).op x) = v.cyl x := by
  rw [← embed_first d]; exact cyl_embed ..

lemma cyl_second (d : Disjoint v.set w.set) (x) :
    (v.join w d).cyl ((Slot.left _ _).op x) = w.cyl x := by
  rw [← embed_second d]; exact cyl_embed ..

lemma cyl_path {a} (r : path v w a) (x) :
    w.cyl ((Slot.ofIso a (path_on r) r.iso).op x) = v.cyl x := by
  rw [← embed_path (le_iff.mpr r.perm.subset) r]; exact cyl_embed ..

lemma cyl_eq (x : v.ob.End) (y : w.ob.End) (l : v.ls = w.ls) (a : x.arr = y.arr) :
    v.cyl x = w.cyl y := by
  have e : v = w := by
    cases v; cases w; cases l
    rename_i _ _ _ e _ _ e'
    cases e; cases e'; rfl
  subst w
  rw [Hom.ext a]

lemma cyl_mul (d : Disjoint v.set w.set) (x : v.ob.End) (y : w.ob.End) :
    v.cyl x * w.cyl y = (v.join w d).cyl ⟨x.arr * y.arr, x.on.mul y.on⟩ := by
  rw [← cyl_first d x, ← cyl_second d y, ← map_mul]
  congr 1
  apply Hom.ext
  rwₒ [Hom.arr_mul, Slot.arr_right_op, Slot.arr_left_op, ← comp_mul_comp, comp_id, id_comp]

lemma commute_cyl (d : Disjoint v.set w.set) (x y) : Commute (v.cyl x) (w.cyl y) := by
  rw [← cyl_first d x, ← cyl_second d y]
  exact (Slot.commute_op ..).map _

lemma independent_cyl [C.ProductLength] (d : Disjoint v.set w.set) (x y) :
    (v.cyl x * w.cyl y).density = (v.cyl x).density * (w.cyl y).density := by
  rw [cyl_mul d, Cyl.density_cyl, Cyl.density_cyl, Cyl.density_cyl]
  change len (x.arr * y.arr) / (v.ob*w.ob).rk = _
  rw [Arr.len_mul, rk_mul, div_mul_div_comm]

end Word

namespace Cyl
variable {s t : Set ℕ} {x y : Cyl C}

lemma shift_refl (x : Cyl C) : shift (Equiv.refl _) x = x := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  rw [shift_cyl]; exact Word.cyl_eq _ _ (List.map_id v.ls) rfl

lemma shift_trans (σ τ : Equiv.Perm ℕ) (x : Cyl C) :
    shift (σ.trans τ) x = shift τ (shift σ x) := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  rw [shift_cyl, shift_cyl, shift_cyl]; exact Word.cyl_eq _ _ (by simp [Word.move]; intros; rfl) rfl

def shifting (σ : Equiv.Perm ℕ) : Cyl C ≃+* Cyl C where
  __ := shift σ
  invFun := shift σ.symm
  left_inv x := by
    change shift _ (shift _ _) = _
    rw [← shift_trans, Equiv.self_trans_symm, shift_refl]
  right_inv x := by
    change shift _ (shift _ _) = _
    rw [← shift_trans, Equiv.symm_trans_self, shift_refl]

lemma density_shift [C.ProductLength] (σ) (x : Cyl C) :
    (shift σ x).density = x.density := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  rw [shift_cyl, density_cyl, density_cyl]; rfl

def Local (s : Set ℕ) (x : Cyl C) : Prop :=
  ∃ w : Word C, w.colors ⊆ s ∧ x ∈ w.has

lemma local_cyl {w : Word C} (h : w.colors ⊆ s) (x) : Local s (w.cyl x) :=
  ⟨w,h,w.has_cyl x⟩

lemma local_univ (x : Cyl C) : Local Set.univ x := by
  obtain ⟨v,f,rfl⟩ := x.exists₁
  exact local_cyl (Set.subset_univ _) f

lemma local_nil (h : x ∈ Word.nil.has) : Local s x :=
  ⟨_, by simp [Word.colors, Word.set, Word.nil], h⟩

namespace Local

lemma mono (hx : Local s x) (h : s ⊆ t) : Local t x := by
  obtain ⟨v,hs,hx⟩ := hx
  exact ⟨v, hs.trans h, hx⟩

lemma shrink (hx : Local s x) : ∃ t ⊆ s, t.Finite ∧ Local t x := by
  obtain ⟨v,h,hx⟩ := hx
  exact ⟨_, h, v.fin.image _, v, Set.Subset.rfl, hx⟩

lemma pair (hx : Local s x) (hy : Local s y) :
    ∃ w : Word C, w.colors ⊆ s ∧ x ∈ w.has ∧ y ∈ w.has := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  obtain ⟨w,e⟩ := Word.of_set (u.fin.union v.fin)
  refine ⟨w, ?_, Word.has_mono ?_ hx, Word.has_mono ?_ hy⟩
  · rw [Word.colors, e, Set.image_union]; exact Set.union_subset hu hv
  · rw [Word.le_iff, e]; exact Set.subset_union_left
  · rw [Word.le_iff, e]; exact Set.subset_union_right

lemma sub (hx : Local s x) (hy : Local s y) : Local s (x - y) := by
  obtain ⟨v,h,p,q⟩ := pair hx hy
  exact ⟨v,h,v.has.sub_mem p q⟩

lemma mul (hx : Local s x) (hy : Local s y) : Local s (x * y) := by
  obtain ⟨v,h,p,q⟩ := pair hx hy
  exact ⟨v,h,v.has.mul_mem p q⟩

lemma commute (hx : Local s x) (hy : Local t y) (d : Disjoint s t) : Commute x y := by
  obtain ⟨u,hu,a,rfl⟩ := hx
  obtain ⟨v,hv,b,rfl⟩ := hy
  exact Word.commute_cyl (Word.disjoint_colors (d.mono hu hv)) a b

lemma independent [C.ProductLength] (hx : Local s x) (hy : Local t y) (d : Disjoint s t) :
    (x * y).density = x.density * y.density := by
  obtain ⟨u,hu,a,rfl⟩ := hx
  obtain ⟨v,hv,b,rfl⟩ := hy
  exact Word.independent_cyl (Word.disjoint_colors (d.mono hu hv)) a b

lemma move (σ : Equiv.Perm ℕ) (hx : Local s x) : Local (σ '' s) (shift σ x) := by
  obtain ⟨v,h,a,rfl⟩ := hx
  rw [shift_cyl]
  exact local_cyl (by rw [Word.colors_move]; exact Set.image_mono h) _

lemma shift_eq {σ τ : Equiv.Perm ℕ} (hx : Local s x) (e : Set.EqOn σ τ s) :
    shift σ x = shift τ x := by
  obtain ⟨v,h,a,rfl⟩ := hx
  rw [shift_cyl, shift_cyl]
  refine Word.cyl_eq _ _ (List.map_congr_left ?_) rfl
  exact fun i hi => Letter.ext (e (h ⟨_,hi,rfl⟩)) rfl rfl

end Local
end Cyl
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
