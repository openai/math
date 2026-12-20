module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic

/-!
# Column and row with explicit endpoints

Also actions, columns and rows as natural transformations into a width shift.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} (F : Pen T C)
variable (u v : HMat ℕ) (s t : T.A)

/-- Column from u to v. -/
def colMap : C.Arr :=
  (F.map u v s).pair (F.map u v t)

/-- Signed row from u to v. -/
def rowMap : C.Arr :=
  (-F.map u v t).copair (F.map u v s)

@[simp, wt] lemma src_colMap : (F.colMap u v s t).src = F.obj u := by unfold colMap; wt

@[simp, wt] lemma tgt_colMap :
    (F.colMap u v s t).tgt = F.obj v ⊞ F.obj v := by unfold colMap; wt

@[simp, wt] lemma src_rowMap :
    (F.rowMap u v s t).src = F.obj u ⊞ F.obj u := by unfold rowMap; wt

@[simp, wt] lemma tgt_rowMap : (F.rowMap u v s t).tgt = F.obj v := by unfold rowMap; wt

lemma colMap_on : F.colMap u v s t :ₒ F.obj u ⟶ (F.obj v ⊞ F.obj v) := by wt
lemma rowMap_on : F.rowMap u v s t :ₒ (F.obj u ⊞ F.obj u) ⟶ F.obj v := by wt


lemma col_eq_colMap (d) : F.col u d s t = F.colMap u (u+d) s t := rfl

lemma row_eq_rowMap (d) : F.row u d s t = F.rowMap (u+d) (u+d+d) s t := rfl

lemma colMap_eq_col : F.colMap u v s t = F.col u (v-u) s t := by
  rw [col_eq_colMap, add_sub_cancel]

lemma rowMap_eq_row : F.rowMap u v s t = F.row (u-(v-u)) (v-u) s t := by
  rw [row_eq_rowMap, sub_add_cancel, add_sub_cancel]

lemma colMap_apply (x) :
    F.colMap u v s t x = (F.obj v).zip (F.obj v) (F.map u v s x) (F.map u v t x) := by
  rw [colMap_eq_col, col_apply, add_sub_cancel]

lemma rowMap_zip (x y) :
    F.rowMap u v s t ((F.obj u).zip (F.obj u) x y) =
      -F.map u v t x + F.map u v s y := by
  rwₒ [rowMap, Arr.copair_zip, Arr.neg_apply]

variable {F u v s t} {G : Pen T C} {a : HMat ℕ → C.Arr} {D : Set (HMat ℕ)}

lemma HomOn.colMap (ha : F.HomOn G a D) (hu : u ∈ D) (hv : v ∈ D)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    G.colMap u v s t ⊚ a u = (a v ⊞ a v) ⊚ F.colMap u v s t := by
  have := ha.on hu; have := ha.on hv
  rwₒ [Pen.colMap, Pen.colMap, Arr.pair_comp, Arr.plus_pair,
    ha.natural hu hv hs, ha.natural hu hv ht]

lemma HomOn.rowMap (ha : F.HomOn G a D) (hu : u ∈ D) (hv : v ∈ D)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u)) :
    G.rowMap u v s t ⊚ (a u ⊞ a u) = a v ⊚ F.rowMap u v s t := by
  have := ha.on hu; have := ha.on hv
  rwₒ [Pen.rowMap, Pen.rowMap, Arr.copair_plus, Arr.comp_copair,
    Arr.neg_comp, Arr.comp_neg, ha.natural hu hv hs, ha.natural hu hv ht]

namespace Act

variable (hf : F.Act) {d : HMat ℕ}
include hf

lemma homOn_map (hD : D ⊆ F.dom ∩ (F.shift d).dom) (hs : s ∈ T.H d) :
    F.HomOn (F.shift d) (fun u => F.map u (u+d) s) D where
  on _ := F.map_on ..
  natural {u v _} hu hv hr :=
    hf.map_square (hD hu).1 (hD hu).2.2 (hD hv).1 (hD hv).2.2
      (by simpa using hs) hr (by abel)

lemma hom_map (hs : s ∈ T.H d) :
    F.Hom (F.shift d) (fun u => F.map u (u+d) s) :=
  hf.homOn_map (Set.Subset.refl _) hs

lemma homOn_col (hD : D ⊆ F.dom ∩ (F.shift d).dom) (hs : s ∈ T.H d) (ht : t ∈ T.H d) :
    F.HomOn ((F.shift d).plus (F.shift d)) (fun u => F.col u d s t) D :=
  (hf.homOn_map hD hs).pair (hf.homOn_map hD ht)

lemma hom_col (hs : s ∈ T.H d) (ht : t ∈ T.H d) :
    F.Hom ((F.shift d).plus (F.shift d)) (fun u => F.col u d s t) :=
  hf.homOn_col (fun _ hu => ⟨hu.1, hu.2.1⟩) hs ht

lemma homOn_row (hD : D ⊆ F.dom ∩ (F.shift d).dom) (hs : s ∈ T.H d) (ht : t ∈ T.H d) :
    (F.plus F).HomOn (F.shift d) (fun u => F.rowMap u (u+d) s t) D := by
  have h := hf.homOn_map hD ht
  have h' : F.HomOn (F.shift d) (fun u => -F.map u (u+d) t) D := {
    on hu := (h.on hu).neg
    natural hu hv hr := by rw [Arr.comp_neg, Arr.neg_comp, h.natural hu hv hr] }
  exact h'.copair (hf.homOn_map hD hs)

lemma hom_row (hs : s ∈ T.H d) (ht : t ∈ T.H d) :
    (F.plus F).Hom (F.shift d) (fun u => F.rowMap u (u+d) s t) :=
  hf.homOn_row (fun _ hu => ⟨hu.1.1, hu.2⟩) hs ht

end Act

end OAI.NumberTheory.BSD.RADCOM.Pen
