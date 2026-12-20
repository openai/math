module

public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C07.Profile.Masks
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Arrow.Tensor

/-!
# Mask idempotents on boards

Generic-fiber projector on slot tensor. It stabilizes rectangle/cone cuts,
since it preserves vertical packets and commutes with slot restrictions.
These projectors give a concrete description on the split positive grid
of the operators used in calibration formulas.

Also some idempotent identities in the dual language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open Function (Surjective)

/-! ## Idempotents on stable cuts and dual cuts -/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {C : Stage} {X Y : C.Obj}

theorem stable_ofDual_iff {e : X ⟶ₒ X} {U : X.DCut} :
    e.Stable (ofDual U) ↔ e.dmap U ≤ U :=
  gc e _ _

theorem Stable.comap_eq_sup {e : X ⟶ₒ X} {U : X.Cut} (h : e.Stable U)
    (hs : e * e = e) : e.comap U = U ⊔ e.ker :=
  le_antisymm
    (((show e.IsProj e.range from ⟨hs, rfl⟩).comap_eq U).trans_le
      (sup_le_sup_right inf_le_right _))
    (sup_le ((gc _ _ _).mp h) (ker_le_comap _ _))

theorem Stable.dmap_eq_inf {e : X ⟶ₒ X} {U : X.DCut} (h : e.Stable (ofDual U))
    (hs : e * e = e) : e.dmap U = U ⊓ e.drange :=
  h.comap_eq_sup hs

theorem len_drange_eq_rk (f : X ⟶ₒ Y) : len f.drange = f.rk :=
  (DCut.len_def _).trans (sub_eq_of_eq_add f.rk_add_len_ker.symm)

/-- Rank of the downstream projector computed on the upstream dual cut. -/
theorem len_drange_inf_proj {e : X ⟶ₒ X} (hs : e * e = e)
    {f : X ⟶ₒ Y} (hf : Surjective f) {d : Y ⟶ₒ Y} (hc : f ∘ₒ e = d ∘ₒ f) :
    len (f.drange ⊓ e.drange) = d.rk := by
  have hd : d.Stable (ofDual (⊤ : Y.DCut)) := .bot
  rw [← dmap_top f, ← (show e.Stable (ofDual (f.dmap ⊤)) from
    hd.comap hc.symm).dmap_eq_inf hs, ← comp_dmap, hc,
    comp_dmap, len_dmap_of_injective (injective_dapply.mpr hf), dmap_top, len_drange_eq_rk]

theorem Stable.dtens [C.Tensor] {e : X ⟶ₒ X} {d : Y ⟶ₒ Y}
    {U : X.DCut} {V : Y.DCut}
    (h : e.Stable (ofDual U)) (k : d.Stable (ofDual V)) :
    (e ⊗ₕ d).Stable (ofDual (U ⊗ᵈ V)) :=
  stable_ofDual_iff.mpr ((dmap_tens_le ..).trans
    (DCut.tens_mono (stable_ofDual_iff.mp h) (stable_ofDual_iff.mp k)))

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.BSD.C07

open RankCircuits.EC (Geo)
open MeasureTheory

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
variable {κ η : Type} [Finite κ] [Finite η]

namespace Board

variable (T : Board S E κ η) (M : Masks (T.X.R T.a) G)

/-- Projector on generic fiber for a phase event, tensored with identity
on horizontal. -/
def maskProj (s : Set (Z G)) : T.obj.fiber ⟶ₒ T.obj.fiber :=
  (M.label T.B T.w).proj s ⊗ₕ T.horiz.fiber.id

/-- Compatibility of vertical masks for action on board packets. -/
structure Masked : Prop where
  base : M.Base (S.goodEnv E)
  packet (u g d) :
    (M.label T.B T.w).Preserves (ofDual (T.X.Y T.a T.B T.w u g d))

variable {s t : Set (Z G)}

theorem maskProj_empty : T.maskProj M ∅ = 0 := by
  rw [maskProj, Label.proj_empty, Hom.zero_tens]

theorem maskProj_univ : T.maskProj M Set.univ = T.obj.fiber.id := by
  rw [maskProj, Label.proj_univ]
  exact id_tens_id ..

theorem maskProj_union (hd : Disjoint s t) (ht : MeasurableSet t) :
    T.maskProj M (s ∪ t) = T.maskProj M s + T.maskProj M t := by
  unfold maskProj
  rw [Label.proj_union _ hd ht, Hom.add_tens]

theorem maskProj_compl (hs : MeasurableSet s) :
    T.maskProj M sᶜ = T.obj.fiber.id - T.maskProj M s := by
  apply eq_sub_of_add_eq
  rw [← maskProj_union _ _ disjoint_compl_left hs, Set.compl_union_self, maskProj_univ]

theorem maskProj_comp (s t : Set (Z G)) :
    T.maskProj M s ∘ₒ T.maskProj M t =
      ((M.label T.B T.w).proj s * (M.label T.B T.w).proj t) ⊗ₕ T.horiz.fiber.id := by
  unfold maskProj
  rw [← Hom.tens_comp, Hom.comp_id]
  rfl

theorem maskProj_inter (ht : MeasurableSet t) :
    T.maskProj M (s ∩ t) = T.maskProj M s ∘ₒ T.maskProj M t := by
  rw [maskProj_comp, maskProj, Label.proj_inter _ ht]

theorem maskProj_sq (s : Set (Z G)) :
    T.maskProj M s ∘ₒ T.maskProj M s = T.maskProj M s := by
  rw [maskProj_comp, maskProj]
  unfold Label.proj
  rw [Cell.proj_sq]

theorem maskProj_comm (s t : Set (Z G)) :
    T.maskProj M s ∘ₒ T.maskProj M t = T.maskProj M t ∘ₒ T.maskProj M s := by
  rw [maskProj_comp, maskProj_comp]
  unfold Label.proj
  rw [((M.label T.B T.w).cell_comm s t).commute.eq]

theorem maskProj_map {H : PhaseGroup} (f : G → H) (hf : Measurable f)
    {s : Set (Z H)} (hs : MeasurableSet s) :
    T.maskProj (M.map f hf) s = T.maskProj M (Z.remap f ⁻¹' s) :=
  congrArg (fun c => Cell.proj c ⊗ₕ T.horiz.fiber.id)
    ((M.label T.B T.w).cell_map (Z.measurable_remap hf) hs)

/-- Generic rank before length formula; only mask mass. -/
theorem maskProj_rk_of_base (h : M.Base (S.goodEnv E))
    (hs : MeasurableSet s) :
    (T.maskProj M s).rk =
      (T.X.R T.a).rho * T.horiz.rank * (M.law.project (T.B.profile G)).real s := by
  rw [maskProj, Hom.rk_tens_id, Label.proj, Cell.rk_proj, mul_right_comm _ T.horiz.rank,
    ← h.len_part _ T.w _ hs]
  rfl

theorem maskProj_stable_h (s : Set (Z G)) (j g k) :
    (T.maskProj M s).Stable (ofDual (T.h j g k)) :=
  .dtens .bot (Hom.id_map _).le

theorem maskProj_naturality (T' : Board S E κ η) (M' : Masks (T'.X.R T'.a) G)
    {f : T.vert.fiber ⟶ₒ T'.vert.fiber}
    (hf : (M.label T.B T.w).Intertwines f (M'.label T'.B T'.w))
    (g : T.horiz.fiber ⟶ₒ T'.horiz.fiber) (s : Set (Z G)) :
    (f ⊗ₕ g) ∘ₒ T.maskProj M s = T'.maskProj M' s ∘ₒ (f ⊗ₕ g) := by
  unfold maskProj
  rw [← Hom.tens_comp, ← Hom.tens_comp, Hom.comp_id, Hom.id_comp, hf.square]

namespace Masked

variable {T M} (hm : T.Masked M)
include hm

theorem res_maskProj {b : Box} (hb : b ≤ T.B) (s : Set (Z G)) :
    (T.res hb).fiber ∘ₒ T.maskProj M s = (T.sub b).maskProj M s ∘ₒ (T.res hb).fiber :=
  T.maskProj_naturality M (T.sub b) M (hm.base.res hb T.w) T.horiz.fiber.id s

variable (s : Set (Z G))

theorem stable_slot (b : Box) : (T.maskProj M s).Stable (ofDual (T.slot b)) := by
  refine Hom.Stable.dtens ?_ .bot
  by_cases hb : b ≤ T.B
  · rw [BDiag.slotCut_eq _ hb]
    exact Cell.preserves_iff_stable.mp ((hm.base.res hb T.w).preserves_ker s)
  · rw [BDiag.slotCut, dite_eq_right hb]
    exact .top

theorem stable_v (u g d) : (T.maskProj M s).Stable (ofDual (T.v u g d)) :=
  .dtens (Cell.preserves_iff_stable.mp (hm.packet u g d s)) .bot

theorem stable_rect (u j τ g d k) :
    (T.maskProj M s).Stable (ofDual (T.rect u j τ g d k)) :=
  (hm.stable_v s u g d).sup (T.maskProj_stable_h M s j (g + τ) k)

theorem stable_diag (u j τ l e) :
    (T.maskProj M s).Stable (ofDual (T.diag u j τ l e)) := by
  simp only [diag_def, diagCut, ofDual_iSup]
  exact .iInf fun _ => .iInf fun _ => (hm.stable_slot ..).sup (hm.stable_rect ..)

variable {ι : Type}

theorem stable_diags (u : ι → Col κ) (j τ l e) :
    (T.maskProj M s).Stable (ofDual (T.diags u j τ l e)) := by
  rw [diags_def, ofDual_iInf]
  exact .iSup fun _ => hm.stable_diag ..

theorem stable_cone [Fintype ι] (u : ι → Col κ) (j τ l e) :
    (T.maskProj M s).Stable (ofDual (T.cone u j τ l e)) := by
  rw [cone_def, coneCut, ofDual_iSup]
  refine .iInf fun i => ?_
  rw [ofDual_inf, ofDual_iInf]
  exact .sup (hm.stable_slot ..) (.iSup fun _ => hm.stable_rect ..)

end Masked
end Board
end OAI.NumberTheory.BSD.C07
