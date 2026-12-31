module

public import OAI.NumberTheory.Langlands.AG.QC.Powers.GlobalClear
public import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.TensorHom

/-! # Extension and effacement at a positive chart -/

namespace OAI.NumberTheory.Langlands.AG.QC.Powers

open Langlands

open _root_.CategoryTheory Filter Space
open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] {L : Line X}
  {s : L.sheaf.Sec} {P : ℕ → QC X} {t : ∀ n, (P n).Sec} (ht : Powers s t)
  {A : CommAlgCat.{0} k} {j : Spec A ⟶ X}
  (hj : OpenImm j) (hr : Set.range (ptMap j) = s.nonvanishing)
  {M N : QC X}

include ht hj hr

public lemma clear_eq {u v : M.Sec} (e : u.eval (j.app (𝟙 A)) = v.eval (j.app (𝟙 A))) :
    ∀ᶠ n in atTop, u.tensor (t n) = v.tensor (t n) :=
  (ht.kill hj hr (u-v) (spec_sec_ext (sub_eq_zero.mpr e))).mono fun n hn =>
    sub_eq_zero.mp ((map_sub (Sec.mapL ((t n).right M)) u v).symm.trans hn)

omit ht hj hr in
private lemma compact : CompactOverlaps X := by
  intro a b
  rw [← a.range_ptMap, ← b.range_ptMap, ← Set.image_preimage_eq_inter_range,
    ← (pb.isPullback ..).range_ptMap]
  exact (isCompact_range (continuous_ptMap _)).image (continuous_ptMap _)

public lemma extend_at (m : M.obj (j.app (𝟙 A))) :
    ∀ᶠ n in atTop, ∃ u : (M.tensor (P n)).Sec,
      u.eval (j.app (𝟙 A)) = m ⊗ₜ (t n).eval (j.app (𝟙 A)) := by
  let z : ((pull j).obj M).Sec := specSec m
  have hz : z.eval (𝟙 A) = m := specMap_id _
  refine (ht.extend hj hr compact z).mono ?_
  rintro n ⟨u, e⟩
  refine ⟨u, (congrArg (fun w => w.eval (𝟙 A)) e).trans ?_⟩
  exact congrArg (fun r => r ⊗ₜ _) hz

/-- Lift a global section after multiplying, if possible at the chart. -/
public lemma lift (f : M ⟶ N) (v : N.Sec)
    (m : M.obj (j.app (𝟙 A))) (hm : f.app _ m = v.eval _) :
    ∃ n > 0, ∃ u : (M.tensor (P n)).Sec,
      u.map (tensorHom f (𝟙 _)) = v.tensor (t n) := by
  obtain ⟨n, u, hu⟩ := (ht.extend_at hj hr m).exists
  let w := u.map (tensorHom f (𝟙 _))
  have e : w.eval (j.app (𝟙 A)) = (v.tensor (t n)).eval _ := by
    simp [w, hu, hm]

  obtain ⟨i, E, hi⟩ := ((ht.clear_eq hj hr e).and (eventually_gt_atTop 0)).exists
  obtain ⟨g, hg⟩ := ht.add n i
  let post (T : QC X) := (tensorAssoc T (P n) (P i)).hom ≫ tensorHom (𝟙 _) g
  have nat : post M ≫ tensorHom f (𝟙 _) =
      tensorHom (tensorHom f (𝟙 _)) (𝟙 _) ≫ post N := by
    unfold post
    rw [← Category.assoc (tensorHom ..), tensorAssoc_natural,
      Category.assoc, Category.assoc]
    simp [← tensorHom_comp]
  refine ⟨n+i, by omega, (u.tensor (t i)).map (post M), ?_⟩
  rw [← Sec.map_comp, nat, Sec.map_comp, Sec.map_tensorHom, Sec.map_id]
  change (w.tensor _).map _ = _
  rw [E, ← hg]
  rfl

section
omit ht hj hr [QcSepScheme X]

variable (E F : Bund X) {T : QC X}

private noncomputable def pair (M T : QC X) :
    (homObj E M).tensor T ⟶ homObj E (M.tensor T) :=
  curry E
    ((tensorAssoc _ _ _).hom ≫ tensorHom (𝟙 _) (tensorComm _ _).hom ≫
      (tensorAssoc _ _ _).inv ≫ tensorHom (homObjEval E M) (𝟙 T))

private lemma pair_nat (i : E.obj ⟶ F.obj) :
    pair F M T ≫ homObjMap F E i (𝟙 _) =
    tensorHom (homObjMap F E i (𝟙 M)) (𝟙 _) ≫ pair E M T :=
  tensor_hom_ext fun _ _ _ _ => happ_ext fun _ => rfl

end

public lemma factor (E F : Bund X) (i : E.obj ⟶ F.obj) (g : E.obj ⟶ M)
    (r : F.obj.obj (j.app (𝟙 A)) →ₗ[A] M.obj (j.app (𝟙 A)))
    (h : ∀ m, r (i.app _ m) = g.app _ m) :
    ∃ n > 0, ∃ a, i ≫ a = g ≫ (t n).right M := by
  let v := Sec.ofHom (curry E ((tensorLid E.obj).hom ≫ g))
  have hv {B} (x : X B) (e) : happ (v.eval x) e = g.app x e := by
    change g.app x ((1 : B) • e) = _
    rw [one_smul]
  obtain ⟨n, hn, u, hu⟩ := ht.lift hj hr (homObjMap F E i (𝟙 _)) v r
    (happ_ext fun e => (h e).trans (hv _ _).symm)
  let w := u.map (pair F _ _)
  have e : w.map (homObjMap F E i (𝟙 _)) = (v.tensor (t n)).map (pair E _ _) := by
    unfold w
    rw [← Sec.map_comp, pair_nat, Sec.map_comp, hu]
  refine ⟨n, hn, w.left _ ≫ homObjEval F _, hom_ext fun B x m => ?_⟩
  exact (congrArg (fun z => happ (Sec.eval z x) m) e).trans
    (congrArg (fun z => z ⊗ₜ[B] (t n).eval x) (hv x m))

end OAI.NumberTheory.Langlands.AG.QC.Powers
