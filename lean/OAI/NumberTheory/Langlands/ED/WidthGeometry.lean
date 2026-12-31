module

public import OAI.NumberTheory.Langlands.ED.TowerGeometry
public import OAI.NumberTheory.Langlands.ED.Width.WidthPSD
public import OAI.NumberTheory.Langlands.ED.Line
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.ED.TE.TowerMaps

/-! # Positive lines on TE -/

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG Space QC LineData

private lemma gen_tensor {X : Space K0} (M N : Line X)
    (hm : M.sheaf.Generated) (hn : N.sheaf.Generated) :
    (M.mul N).sheaf.Generated := by
  refine ((M.mul N).generated_iff).mpr fun p => ?_
  obtain ⟨s, hs⟩ := M.generated_iff.mp hm p
  obtain ⟨t, ht⟩ := N.generated_iff.mp hn p
  exact ⟨s.tensor t, (s.nonvanishing_tensor t N.isLine.isBundle) ▸ ⟨hs, ht⟩⟩

variable [Curve] [OriginData] [CurveLaw]

private lemma gen_theta : (theta.mul theta).sheaf.Generated := by
  rw [Line.generated_iff]
  intro p
  induction p using Pt.inductionField with
  | point _ x =>
    by_contra! h
    have v (s : (theta.mul theta).sheaf.Sec) : s.eval x = 0 :=
      not_not.mp ((s.point_mem_nonvanishing_bot (theta.mul theta).isLine.isBundle x).not.mp (h s))
    obtain ⟨e⟩ := Line.Frame.nonempty (theta.mul theta) x
    obtain ⟨a, b, w⟩ := CurveLaw.basefree _ _ e
    rw [show thetaS.app x 1 = 0 from v (Sec.ofHom thetaS),
      show thetaT.app x 1 = 0 from v (Sec.ofHom thetaT)] at w
    simp at w

variable [LineData] {d : Type} [Fintype d] {W : Width d}

private lemma gen_sq (x : d → GaussRat) :
    (L (Width.sq x + Width.sq x)).sheaf.Generated :=
  (gen_theta.pull (TE.eval x)).of_iso
    (tensorIso (evalIso x) (evalIso x) ≪≫ mulIso _ _)

public lemma generated (h : W.Nonneg) : (L W).sheaf.Generated := by
  let S : AddSubmonoid (Width d) := {
    carrier := {w | (L (w+w)).sheaf.Generated}
    zero_mem' := by
      change (L _).sheaf.Generated
      simpa using gen_sq (0 : d → GaussRat)
    add_mem' := by
      intro a b ha hb
      change (L _).sheaf.Generated
      rw [add_add_add_comm]
      exact (gen_tensor _ _ ha hb).of_iso (mulIso _ _) }
  have g := (h.smul (q := 2⁻¹) (by norm_num)).mem_of_sq_mem S gen_sq
  change (L (_+_)).sheaf.Generated at g
  rw [← add_smul, show (2⁻¹+2⁻¹ : ℚ) = 1 by norm_num, one_smul] at g
  exact g

open Filter

public lemma ample_line [AmpleAPI] (h : W.Positive) : Ample (L W) := by
  classical
  let c : Width d →+ Pic (TE d) := {
    toFun w := (L w).cls
    map_zero' := Line.cls_eq (unitIso d).symm
    map_add' a b := Line.cls_eq (mulIso a b).symm }
  obtain ⟨M, ha, hm⟩ := EP.exists_ample d
  have he : (M.pull (TE.level 1)).cls = c 1 := by
    rw [← Pic.pull_cls, hm, map_sum, ← Width.sum_sq_single_one, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Pic.pull_cls, ← Pic.pull_comp, TE.level_proj, Nat.cast_one, inv_one]
    exact Line.cls_eq (evalIso (Pi.single i 1))
  obtain ⟨n, hw, hn⟩ := ((h.eventually_nsmul_sub 1).and (eventually_gt_atTop 0)).exists
  apply Ample.of_pow _ (Int.natCast_pos.mpr hn)
  have hc : ((M.pull (TE.level 1)).mul (L (n • W - 1))).cls = ((L W).pow n).cls := by
    rw [Line.cls_mul, Line.cls_pow, he, natCast_zsmul]
    change _ + c _ = n • c W
    rw [← map_add, add_sub_cancel, map_nsmul]
  exact ((ha.pull_affine (g := TE.level 1) (TE.integral d 1).affine).mul_generated
    (generated hw.nonneg)).of_iso ((Line.cls_eq_iff ..).mp hc).some

end OAI.NumberTheory.Langlands.ED
