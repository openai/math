module

public import OAI.NumberTheory.BSD.C07.Payload.Settings
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Key
public import OAI.NumberTheory.BSD.C06.Lex.WidthAffine
public import OAI.NumberTheory.BSD.C06.Lex.Grid
import OAI.NumberTheory.BSD.C06.Rename.Basic

/-!
# Inserting a pair of axes

Includes the compatibility of single-axis keys with renaming.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD
open C07

variable {E : RankCircuits.EC.Geo} {c : Color} {i j : Axis} {A : Width}

theorem Axis.Fits.pullM_key (hi : i.Fits c) (hj : j.Fits c)
    (h : RatBlock A) (he : ∀ k, A i k = if j = k then 1 else 0)
    (a : (geoMarkAlg E c).Lbl Unit) :
    pullM A (key i a) = key j a := by
  refine Eq.trans ?_ (hi.unary.placeM_read a hj.unary)
  apply (hi.unary.read_in a).pullM_congr h (hi.unary.ratBlock_placeW hj.unary)
  intro x hx k
  rw [i.unary_scope, Finset.mem_singleton] at hx
  rw [hx, he]
  exact (i.unary.row_placeW j.unary () k).symm

variable {J : Scope} {f : Axis → Axis}

theorem Axis.Fits.renames (hi : i.Fits c) (hf : Renames J f) (hm : i ∈ J) :
    (f i).Fits c :=
  ⟨(hf.color i hm).trans hi.color, (hf.div i hm).trans hi.div⟩

theorem Renames.pullM_key (hf : Renames J f) (hi : i.Fits c) (hm : i ∈ J)
    (a : (geoMarkAlg E c).Lbl Unit) :
    pullM (graphW J f) (key i a) = key (f i) a :=
  hi.pullM_key (hi.renames hf hm) hf.goodSubst.toRatBlock
    (fun k => by simp [FMat.graph_apply, hm]) a

theorem pullW_graph_w (hm : i ∈ J) (f : Axis → Axis) (r : ℚ) :
    pullW (graphW J f) (i.w r) = (f i).w r := by
  rw [Axis.w, pullW_smul, pullW_graph_sq hm]
  rfl

namespace C07

/-- Insertion settings for a standard portrait into a larger scope,
including placement and base offset. -/
structure Lens (J : Scope) where
  y : Axis
  z : Axis
  y_mem : y ∈ J
  z_mem : z ∈ J
  y_fits : y.Fits .E
  z_fits : z.Fits .E
  ne : y ≠ z
  base : Width
  valid : GoodWidthIn J base

namespace Lens

variable (L : Lens J)
local notation "v" => vAxis Color.E
local notation "h" => hAxis Color.E

def axis (L : Lens J) (x : Axis) : Axis :=
  if x = v then L.y else L.z

@[simp] theorem axis_v : L.axis v = L.y := ite_eq_left rfl
@[simp] theorem axis_h : L.axis h = L.z := ite_eq_right vAxis_ne_hAxis.symm

theorem axis_mem (x) : L.axis x ∈ J := by
  unfold axis
  split
  · exact L.y_mem
  · exact L.z_mem

theorem axis_fits (x) : (L.axis x).Fits .E := by
  unfold axis
  split
  · exact L.y_fits
  · exact L.z_fits

theorem renames : Renames Portrait.J L.axis where
  color x hx := (L.axis_fits x).color.trans (Portrait.uniform.1 hx).symm
  div x hx := (L.axis_fits x).div.trans (Portrait.uniform.2 hx).symm
  inj := by simp [Portrait.J, L.ne, Ne.symm L.ne, Set.InjOn]

def insert : WidthAffine Portrait.J J :=
  .affine L.renames.roundSubst ⟨.graph, .graph (fun _ _ => L.axis_mem _)⟩ L.valid

theorem A_eq : L.insert.A = graphW Portrait.J L.axis := rfl

theorem insert_zero : L.insert.wt 0 = L.base := L.insert.wt_zero

theorem insert_wt (d r : ℚ) :
    L.insert.wt (Portrait.wt d r) = (L.y.w d + L.z.w r) + L.base := by
  rw [L.insert.wt_eq (Portrait.wt_good ..), A_eq, Portrait.wt, pullW_add,
    pullW_graph_w Portrait.v_mem, pullW_graph_w Portrait.h_mem, axis_v, axis_h]
  rfl

theorem pull_diag {D : Width} (hd : DiagonalWidthIn Portrait.J D) :
    DiagonalWidthIn J (pullW L.insert.A D) :=
  (L.renames.eqImage.pull_diagonal hd).mono (Finset.image_subset_iff.mpr
    (fun _ _ => L.axis_mem _))

theorem pull_row_v : L.insert.A.vecMul (v).row = L.y.row := by
  rw [A_eq, Axis.row_vecMul_graph _ Portrait.v_mem, axis_v]

theorem pull_row_h : L.insert.A.vecMul (h).row = L.z.row := by
  rw [A_eq, Axis.row_vecMul_graph _ Portrait.h_mem, axis_h]

theorem pull_key_v (a : (geoMarkAlg E .E).Lbl Unit) :
    pullM L.insert.A (key v a) = key L.y a := by
  rw [A_eq, L.renames.pullM_key fits_vAxis Portrait.v_mem, axis_v]

theorem pull_key_h (a : (geoMarkAlg E .E).Lbl Unit) :
    pullM L.insert.A (key h a) = key L.z a := by
  rw [A_eq, L.renames.pullM_key fits_hAxis Portrait.h_mem, axis_h]

end Lens
end C07
end OAI.NumberTheory.BSD
