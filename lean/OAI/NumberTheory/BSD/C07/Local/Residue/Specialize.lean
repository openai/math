module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
import OAI.NumberTheory.BSD.C07.Local.Residue.API
import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Specialization in residue

Once we have a residue category computing lengths as desired,
define specialization by transporting that of the duration-1
reduction.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place.Germ

open ShaFiniteness Stage Obj Function Filter HeckeWeil.AR
open scoped Topology

variable {A : AC} [A.Tensor] {D : Stage} (v : A.Place)
variable (ω : v.Eval) (F : AddFun A.C D)

private theorem root_eq {C : Stage} [C.Tensor] [D.Tensor]
    (F : AddFun C D) [F.Monoidal] (X Y : C.Obj) :
    (F.root (X ⊗ₒ Y)).iso.trans (F.tensIso X Y) =
      ((F.root X).tens (F.root Y)).iso := by
  change _ = (F.tensIso X Y).trans ((Iso.refl _).tens (.refl _))
  rw [Iso.refl_tens_refl]
  rfl

public theorem specialize [D.Full] [D.Bounded] [D.Tensor] [D.TensorVol] [D.TensorFlat]
    [F.RExact] [F.Monoidal]
    (h : ∀ X, Tendsto (fun n => ω.slice.wt ((v.red (tick n)).obj X) / tick n)
      atTop (𝓝 (F.obj X).vol)) :
    Nonempty (v.Residue ω) := by
  have proj_iso {t : ℝ} (ht : 0 < t) (X : A.C.Obj) :
      Bijective (F.map (v.proj t X)) := by
    have e : (F.obj X).vol = (F.obj ((v.red t).obj X)).vol := by
      apply tendsto_nhds_unique (h X)
      apply (h ((v.red t).obj X)).congr'
      filter_upwards [tendsto_tick.eventually (ge_mem_nhds ht)] with n hn
      rw [ω.wt_iso (v.shorterIso hn X)]
    have hs := F.map_surjective (v.proj_surjective t X)
    exact ⟨Hom.rk_eq_src.mp ((Hom.rk_eq_tgt.mpr hs).trans e.symm),hs⟩
  let L {t : ℝ} (ht : 0 < t) (B : A.Bundle) :
      F.Link (v.R t B) (F.obj B.obj) :=
    ⟨Iso.symm ⟨_, proj_iso ht B.obj⟩⟩
  have pr {t : ℝ} (ht : 0 < t) (B : A.Bundle) :
      (F.root B.obj).relHom (L ht B) (v.proj t B.obj) (F.obj B.obj).id :=
    (AddFun.Link.relHom_iff ..).mpr (Iso.symm_hom_comp ⟨_, proj_iso ht B.obj⟩)
  have proj_cut (B : A.Bundle) (X : B.obj.Cut) :
      (L zero_lt_one B).cut ((v.proj 1 B.obj).map X) = F.cut X :=
    (((pr zero_lt_one B).map (F.root_rel_cut X)).eq).trans (Hom.id_map _)
  have same {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
      (B : A.Bundle) (X : B.Cut) :
      (L hs B).cut (v.spec s B X) = (L ht B).cut (v.spec t B X) := by
    have r : (L ht B).relHom (L hs B) (v.shorter hst B.obj) (F.obj B.obj).id :=
      (pr ht B).cancel_right surjective_id (pr hs B)
    rw [← v.shorter_spec hst]
    exact (r.map ((L ht B).rel_cut _)).eq.trans (Hom.id_map _)
  let S (B : A.Bundle) (X : B.Cut) := (L zero_lt_one B).cut (v.spec 1 B X)
  have rel {t : ℝ} (ht : 0 < t) (B : A.Bundle) (X : B.Cut) :
      (L ht B).relCut (v.spec t B X) (S B X) := by
    rcases le_total t 1 with hle|hle
    · exact same ht zero_lt_one hle B X
    · exact (same zero_lt_one ht hle B X).symm
  have vol (B : A.Bundle) : (F.obj B.obj).vol = B.rank := by
    apply tendsto_nhds_unique (h B.obj)
    apply tendsto_const_nhds.congr
    intro n
    change B.rank = ω.slice.wt (v.R (tick n) B) / tick n
    rw [ω.wt_R, max_eq_left (tick_pos n).le, mul_div_cancel_left₀ _ (tick_pos n).ne']
  have lenS (B : A.Bundle) (X : B.Cut) : len (S B X) = len X := by
    have e : (F.obj (v.spec 1 B X).quot).vol = B.rank - len X := by
      apply tendsto_nhds_unique (h _)
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_tick.eventually (ge_mem_nhds zero_lt_one)] with n hn
      rw [ω.wt_red_quot hn, v.shorter_spec, v.eval_wt_spec_quot,
        max_eq_left (tick_pos n).le, mul_div_cancel_left₀ _ (tick_pos n).ne']
    rw [((L zero_lt_one B).quot (rel zero_lt_one B X)).iso.vol_eq,
      Cut.vol_quot, vol] at e
    exact sub_right_inj.mp e
  have respect {B C : A.Bundle} (f : B ⟶ᵦ C) {X : B.Cut} {Y : C.Cut}
      (hf : f.fiber.map X ≤ Y) : (F.map f.obj).map (S B X) ≤ S C Y := by
    have rf : (L zero_lt_one B).relHom (L zero_lt_one C) ((v.red 1).map f.obj)
        (F.map f.obj) := by
      apply (pr zero_lt_one B).cancel_right surjective_id
      rw [v.red_map_comp_proj]
      exact (pr zero_lt_one C).comp (F.root_rel_map f.obj)
    exact rf.map_le (rel zero_lt_one B X) (rel zero_lt_one C Y) (v.map_spec_le 1 f hf)
  have cyl (B C : A.Bundle) (X : B.Cut) :
      (F.tensIso B.obj C.obj).hom.map (S (B ⊗ᵦ C) (C.fiber.tensRight.cut X)) =
        (F.obj C.obj).tensRight.cut (S B X) := by
    let U := (v.proj 1 B.obj).comap (v.spec 1 B X)
    have u : F.cut U = S B X := by
      rw [← proj_cut B, show (v.proj 1 B.obj).map U = _ from
        Hom.map_comap_of_surjective (v.proj_surjective 1 B.obj) _]
    have c : S (B ⊗ᵦ C) (C.fiber.tensRight.cut X) = F.cut (C.obj.tensRight.cut U) := by
      unfold S
      rw [v.spec_cyl]
      exact proj_cut (B ⊗ᵦ C) _
    rw [c, tensRight_cut, tensRight_cut, F.map_tensIso_tens, F.cut_top, u]
  let pt : A.Point :=
    { D := D
      F := F
      obj := fun B => F.obj B.obj
      link := fun B => F.root B.obj
      map := fun f => F.map f.obj
      rel_map := fun f => F.root_rel_map f.obj
      tensIso := fun B C => F.tensIso B.obj C.obj
      tensIso_link := fun B C => root_eq F B.obj C.obj
      spec := S
      vol_obj := vol
      len_spec := lenS
      respect := respect
      vol_obj_tens := fun _ _ => TensorVol.vol_tens _ _
      vol_quot_tens := fun _ _ _ => TensorVol.vol_tens _ _
      vol_sub_tens := fun _ _ _ => TensorVol.vol_tens _ _
      map_spec_cyl := cyl }
  exact ⟨{
    P := pt
    tensorFlat := inferInstanceAs D.TensorFlat
    tensorVol := inferInstanceAs D.TensorVol
    link := L
    rel_proj := pr
    rel_spec := rel
    tendsto_vol := h
  }⟩

end OAI.NumberTheory.BSD.AC.Place.Germ
