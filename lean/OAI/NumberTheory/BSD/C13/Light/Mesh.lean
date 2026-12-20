module

public import OAI.NumberTheory.BSD.C13.Light.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth

/-!
# Mesh portions

A cut has a nonnegative portion of its length in each grade of a mesh.
For BSD.
-/

public section

namespace OAI.NumberTheory.BSD.C13.Mesh

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR

variable {E : Geo} {J : Scope} {A : AC} {F : BLex (widthChart E J) A}
variable (M : Mesh F) (i : Fin M.n)

lemma flag_le : M.flag i.castSucc ≤ M.flag i.succ :=
  M.mono Fin.castSucc_lt_succ.le

lemma flag_eval_le (W : Width) : (M.flag i.castSucc).eval W ≤ (M.flag i.succ).eval W :=
  M.flag_le i _

lemma degree_def (W : Width) :
    M.degree i W = (M.flag i.succ).degree W - (M.flag i.castSucc).degree W := rfl

lemma len_def (W : Width) :
    M.len i W = (M.flag i.succ).len W - (M.flag i.castSucc).len W := rfl

lemma sum_flag_sub (d : F.RCut → ℝ) :
    ∑ j : Fin M.n, (d (M.flag j.succ) - d (M.flag j.castSucc)) = d ⊤ - d ⊥ := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← M.last, ← M.first,
    add_comm, ← Fin.sum_univ_succ (fun j => d (M.flag j)), add_comm (d _),
    ← Fin.sum_univ_castSucc (fun j => d (M.flag j))]

section Local
variable (W : Width)

lemma portionAt_def (X : (F.gen.eval W).Cut) :
    M.portionAt i W X =
      HeckeWeil.AR.len (X ⊓ (M.flag i.succ).eval W) -
      HeckeWeil.AR.len (X ⊓ (M.flag i.castSucc).eval W) := rfl

lemma portionAt_eq (X : (F.gen.eval W).Cut) :
    M.portionAt i W X = gap (X ⊓ (M.flag i.succ).eval W) ((M.flag i.castSucc).eval W) := by
  rw [portionAt_def, gap_eq, inf_assoc, inf_eq_right.mpr (M.flag_eval_le i W)]

lemma portionAt_nonneg (X : (F.gen.eval W).Cut) : 0 ≤ M.portionAt i W X := by
  rw [portionAt_eq]
  exact gap_nonneg ..

lemma portionAt_mono {X Y : (F.gen.eval W).Cut} (h : X ≤ Y) :
    M.portionAt i W X ≤ M.portionAt i W Y := by
  rw [portionAt_eq, portionAt_eq]
  exact gap_mono_left (inf_le_inf_right _ h) _

@[simp] lemma portionAt_top : M.portionAt i W ⊤ = M.len i W := by
  rw [portionAt_def, top_inf_eq, top_inf_eq]
  rfl

@[simp] lemma portionAt_bot : M.portionAt i W ⊥ = 0 := by simp [portionAt_def]

lemma portionAt_le_len (X : (F.gen.eval W).Cut) : M.portionAt i W X ≤ M.len i W :=
  (M.portionAt_mono i W le_top).trans (M.portionAt_top i W).le

lemma len_nonneg : 0 ≤ M.len i W :=
  (M.portionAt_nonneg i W ⊤).trans (M.portionAt_top i W).le

lemma sum_portionAt (X : (F.gen.eval W).Cut) :
    ∑ j, M.portionAt j W X = HeckeWeil.AR.len X := by
  simpa [portionAt_def] using M.sum_flag_sub (fun Y => HeckeWeil.AR.len (X ⊓ Y.eval W))

end Local

lemma portion_def (X : F.gen.Cut) (W : Width) :
    M.portion i X W = M.portionAt i W (X.eval W) := rfl

lemma portion_eq (X : F.gen.Cut) (W : Width) :
    M.portion i X W =
      HeckeWeil.AR.len ((X ⊓ (M.flag i.succ).toCut).eval W) -
      HeckeWeil.AR.len ((X ⊓ (M.flag i.castSucc).toCut).eval W) := rfl

lemma portion_rcut (X : F.RCut) (W : Width) :
    M.portion i X.toCut W =
      (X ⊓ M.flag i.succ).len W - (X ⊓ M.flag i.castSucc).len W := rfl

lemma portion_nonneg (X : F.gen.Cut) (W : Width) : 0 ≤ M.portion i X W :=
  M.portionAt_nonneg ..

lemma portion_mono {X Y : F.gen.Cut} (h : X ≤ Y) (W : Width) :
    M.portion i X W ≤ M.portion i Y W := M.portionAt_mono _ _ (h _)

@[simp] lemma portion_top (W : Width) : M.portion i ⊤ W = M.len i W :=
  M.portionAt_top ..

@[simp] lemma portion_bot (W : Width) : M.portion i ⊥ W = 0 :=
  M.portionAt_bot ..

lemma sum_portion (X : F.gen.Cut) (W : Width) :
    ∑ j, M.portion j X W = HeckeWeil.AR.len (X.eval W) := M.sum_portionAt ..

end OAI.NumberTheory.BSD.C13.Mesh
