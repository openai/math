module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Bpjt
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Wt
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Projecting to finite zones

On a local object, the sector projector preserves every cut. A finite
cover by zones therefore lets every cut be expressed as a join of its
projected parts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable [BackAPI]
variable (W : Coh) [W.Zonal] {r : RP}
  {A B : W.C.Back.Ob} {f : W.C.Back.Arr}

attribute [local wt] src_bpjt tgt_bpjt

theorem bpjt_natural (S : Zone r) (a : (W.place r).Local A.front)
    (b : (W.place r).Local B.front) (hf : f :ₒ A ⟶ B) :
    W.bpjt S B ⊚ f = f ⊚ W.bpjt S A := by
  apply Arr.front_injective
  rwₒ [Arr.front_comp, Arr.front_comp, front_bpjt, front_bpjt, W.project_natural S b a]

theorem bpjt_left (S : Zone r) (a : (W.place r).Local A.front) (B : W.C.Back.Ob) :
    W.bpjt S (A * B) = W.bpjt S A * B.id := by
  apply Arr.front_injective
  rw [Arr.front_mul, Ob.front_id, front_bpjt, front_bpjt, Ob.front_mul,
    W.project_left S a]

theorem bpjt_right (S : Zone r) (b : (W.place r).Local B.front) (A : W.C.Back.Ob) :
    W.bpjt S (A * B) = A.id * W.bpjt S B := by
  apply Arr.front_injective
  rw [Arr.front_mul, Ob.front_id, front_bpjt, front_bpjt, Ob.front_mul,
    W.project_right S b]

theorem bpjt_top (a : (W.place r).Local A.front) :
    W.bpjt (⊤ : Zone r) A = A.id := by
  apply Arr.front_injective
  rw [front_bpjt, Ob.front_id, W.project_top a]

theorem bpjt_bot (a : (W.place r).Local A.front) :
    W.bpjt (⊥ : Zone r) A = A.zero A := by
  apply Arr.front_injective
  rw [front_bpjt, Ob.front_zero_arr, W.project_bot a]

theorem bpjt_inf (a : (W.place r).Local A.front) (S T : Zone r) :
    W.bpjt (S ⊓ T) A = W.bpjt S A ⊚ W.bpjt T A := by
  apply Arr.front_injective
  rwₒ [Arr.front_comp, front_bpjt, front_bpjt, front_bpjt, inf_comm, W.project_inf a]

theorem proj_bpjt (a : (W.place r).Local A.front) (S : Zone r) :
    (W.bpjt S A).Proj A :=
  ⟨W.bpjt_on .., by rw [← W.bpjt_inf a, inf_idem]⟩

theorem bpjt_sup (a : (W.place r).Local A.front) {S T : Zone r} (h : Disjoint S T) :
    W.bpjt (S ⊔ T) A = W.bpjt S A + W.bpjt T A := by
  apply Arr.front_injective
  rw [Arr.front_add, front_bpjt, front_bpjt, front_bpjt, W.project_sup a h]

theorem bpjt_map_le (a : (W.place r).Local A.front) (S : Zone r) (U : W.C.Back.Cut) :
    (W.bpjt S A).map U ≤ U := by
  have b : (W.place r).Local (A.sub U).front := by
    rw [Ob.front_sub]
    exact a.quot _
  rwₒ [← Arr.map_inf_src, src_bpjt, ← Ob.im_incl_inf, ← Arr.im_comp,
    W.bpjt_natural S b a, Arr.im_comp]
  exact ((A.incl U).map_le_im _).trans (by rw [Ob.im_incl_inf]; exact inf_le_left)

theorem bpjt_map (a : (W.place r).Local A.front) (S : Zone r) (U : W.C.Back.Cut) :
    (W.bpjt S A).map U = U ⊓ (W.bpjt S A).im :=
  (W.proj_bpjt a S).map_eq_inf (W.bpjt_map_le a S U)

theorem bpjt_map_mono (a : (W.place r).Local A.front)
    {S T : Zone r} (h : S ≤ T) (U : W.C.Back.Cut) :
    (W.bpjt S A).map U ≤ (W.bpjt T A).map U := by
  rw [← inf_of_le_right h, W.bpjt_inf a, Arr.map_comp]
  exact Arr.map_mono _ (W.bpjt_map_le a S U)

theorem bpjt_sup_map (a : (W.place r).Local A.front) (S T : Zone r)
    (U : W.C.Back.Cut) :
    (W.bpjt (S ⊔ T) A).map U = (W.bpjt S A).map U ⊔ (W.bpjt T A).map U := by
  apply le_antisymm
  · rw [← sup_sdiff_self, W.bpjt_sup a disjoint_sdiff_self_right]
    exact (Arr.map_add_le ..).trans
      (sup_le_sup le_rfl (W.bpjt_map_mono a sdiff_le U))
  · exact sup_le (W.bpjt_map_mono a le_sup_left U) (W.bpjt_map_mono a le_sup_right U)

theorem bpjt_finsetSup_map (a : (W.place r).Local A.front)
    {ι : Type*} (s : Finset ι) (S : ι → Zone r) (U : W.C.Back.Cut) :
    (W.bpjt (s.sup S) A).map U = s.sup (fun i => (W.bpjt (S i) A).map U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.bpjt_bot a]
  | @insert i s _ ih =>
    rw [Finset.sup_insert, W.bpjt_sup_map a, ih, Finset.sup_insert]

/-- A finite cover by zones splits every cut. -/
theorem bpjt_cover (a : (W.place r).Local A.front)
    {s : Finset (Zone r)} (hs : s.sup id = ⊤)
    {U : W.C.Back.Cut} (hu : U ≤ A.full) :
    s.sup (fun S => (W.bpjt S A).map U) = U := by
  simpa only [id_eq, hs, W.bpjt_top a, Ob.map_id, inf_of_le_left hu] using
    (W.bpjt_finsetSup_map a s id U).symm

theorem rest_bpjt (a : (W.place r).Local A.front) (S : Zone r) :
    (W.bpjt S A).rest = W.bpjt Sᶜ A := by
  have e := W.bpjt_sup a (disjoint_compl_right (a := S))
  rw [sup_compl_eq_top, W.bpjt_top a] at e
  rw [Arr.rest, src_bpjt, e]
  refine Arr.ext (by wt) (by wt) fun x => ?_
  rwₒ [Arr.sub_apply, Arr.add_apply, add_sub_cancel_left]

theorem im_bpjt (a : (W.place r).Local A.front) (S : Zone r) :
    (W.bpjt S A).im = (W.bpjt Sᶜ A).ker := by
  rw [← W.rest_bpjt a, (W.proj_bpjt a S).ker_rest]

variable {U V : W.C.Back.Cut}

theorem bpjt_rmul_left (a : (W.place r).Local A.front) (S : Zone r)
    (hu : U ≤ A.full) (hv : V ≤ B.full) :
    (W.bpjt S (A * B)).map (U ⊛ V) = (W.bpjt S A).map U ⊛ V := by
  have ab : (W.place r).Local (A * B).front := by
    rw [Ob.front_mul]; exact a.mul_right _
  rwₒ [W.bpjt_map ab, W.bpjt_map a, W.im_bpjt ab, W.im_bpjt a,
    W.bpjt_left _ a, Arr.ker_rmul_full,
    Cut.rmul_inf_rmul hu hv, inf_of_le_left hv]

theorem bpjt_rmul_right (b : (W.place r).Local B.front) (S : Zone r)
    (hu : U ≤ A.full) (hv : V ≤ B.full) :
    (W.bpjt S (A * B)).map (U ⊛ V) = U ⊛ (W.bpjt S B).map V := by
  have ab : (W.place r).Local (A * B).front := by
    rw [Ob.front_mul]; exact b.mul_left _
  rwₒ [W.bpjt_map ab, W.bpjt_map b, W.im_bpjt ab, W.im_bpjt b,
    W.bpjt_right _ b, Arr.ker_full_rmul,
    Cut.rmul_inf_rmul hu hv, inf_of_le_left hu]

theorem bpjt_rmul (a : (W.place r).Local A.front) (b : (W.place r).Local B.front)
    (S : Zone r) (hu : U ≤ A.full) (hv : V ≤ B.full) :
    (W.bpjt S A).map U ⊛ V = U ⊛ (W.bpjt S B).map V :=
  (W.bpjt_rmul_left a S hu hv).symm.trans (W.bpjt_rmul_right b S hu hv)

theorem bpjt_map_map (a : (W.place r).Local A.front) (b : (W.place r).Local B.front)
    (S : Zone r) (hf : f :ₒ A ⟶ B) (U : W.C.Back.Cut) :
    (W.bpjt S B).map (f.map U) = f.map ((W.bpjt S A).map U) := by
  rw [← Arr.map_comp, W.bpjt_natural S a b hf, Arr.map_comp]

theorem bpjt_map_im (a : (W.place r).Local A.front) (b : (W.place r).Local B.front)
    (S : Zone r) (hf : f :ₒ A ⟶ B) :
    (W.bpjt S B).map f.im = f.map (W.bpjt S A).im := by
  rw [← Arr.im_comp, W.bpjt_natural S a b hf, Arr.im_comp]

end OAI.NumberTheory.BSD.RADCOM.Coh
