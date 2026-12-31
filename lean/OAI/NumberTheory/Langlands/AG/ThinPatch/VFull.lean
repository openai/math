module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.VDesc
public import OAI.NumberTheory.Langlands.AG.FpqcTools
public import OAI.NumberTheory.Langlands.AG.FpqcDesc
public import OAI.NumberTheory.Langlands.AG.QC.PullComm
public import OAI.NumberTheory.Langlands.AG.Locally

/-!
# Vertical lines are unchanged on a thin perfect patch
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace ThinPatch

open QC
variable {t : Param X} {f : U ⟶ X} (D E : VLine t)

lemma rel_unit (h : ∀ ⦃A⦄ (x : X A), IsUnit (t.val x)) : D.Rel E := by
  let a {A} (x : X A) := D.frame x (h x)
  let b {A} (x : X A) := E.frame x (h x)
  let e {A} (x : X A) := (a x).coeffL.trans (b x).coeffL.symm
  have eq {A} (x : X A) : e x (a x).vec = (b x).vec := by
    apply (b x).coeffL.injective
    rw [show e x = _ from rfl, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    simp
  refine ⟨discIso (isoOfEquiv e ?_),fun _ x _ => eq x⟩
  intro A B x y φ d m
  rw [← (a x).coeff_smul_vec m, map_smul, QC.map_smul', map_smul, QC.map_smul',
    eq, D.map φ d (h x) (h y), E.map φ d (h x) (h y)]
  exact congrArg _ (eq y)

lemma move_frame {x y : X A} (e : x = y) (hx hy) :
    (sheaf D).move e (D.frame x hx).vec = (D.frame y hy).vec := by
  subst y; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma rel_desc (h : Both t f) (hf : Thin t f) (r : Reduced (pb f f))
    (hr : (over f D).Rel (over f E)) : D.Rel E := by
  let B (L : VLine t) (i) := (pull (side t f i)).obj (sheaf L)
  have localIso (i) : ∃ g : B D i ≅ B E i, ∀ ⦃A⦄ (x : Patch t f i A) (hx : UnitAt t f x),
      g.hom.app x (D.frame _ hx).vec = (E.frame _ hx).vec := by
    have : (over (side t f i) D).Rel (over (side t f i) E) := by
      cases i
      · exact rel_unit _ _ (fun _ x => unit_left x)
      exact hr
    obtain ⟨g,c⟩ := this
    exact ⟨(EQC.forget _).mapIso g,c⟩
  choose g eq using localIso
  have gen {i j A} (x : Patch t f i A) (y : Patch t f j A)
      (e : (side t f i).app x = (side t f j).app y) (hx : UnitAt t f x) (m) :
      (sheaf E).move e ((g i).hom.app x m) =
        (g j).hom.app y ((sheaf D).move e m) := by
    erw [← (D.frame _ hx).coeff_smul_vec m, QC.Hom.app_smul, move_smul, move_smul,
      QC.Hom.app_smul, eq, move_frame _ _ _ (hx.tr e), move_frame D _ _ (hx.tr e), eq]
    rfl
  let c := (pb.isPullback f f).toCommSq
  have pair :
      (pull (pb.fst f f)).map (g true).hom ≫ (pullComm c (sheaf E)).hom =
      (pullComm c (sheaf D)).hom ≫ (pull (pb.snd f f)).map (g true).hom := by
    refine qc_eq_on_fields r (D.line.val.pull (pb.fst f f ≫ f))
      (E.line.val.pull (pb.snd f f ≫ f)) ?_
    rintro A ha ⟨⟨x,y⟩,e⟩ m
    rw [QC.comp_app,QC.comp_app,pullComm_hom_app,pullComm_hom_app]
    by_cases d : t.val (f.app x) = 0
    · obtain rfl := (show x = y from hf.zero e d)
      rfl
    exact gen (i := true) (j := true) x y e
      (isUnit_iff_exists_inv.mpr (ha.mul_inv_cancel d)) m
  obtain ⟨p,s⟩ := FpqcJoint.exists_qc_hom h (fun i => (g i).hom) (by
    intro i j A x y e m
    by_cases hx : UnitAt t f x
    · exact gen x y e hx m
    have hy : ¬UnitAt t f y := fun d => hx (d.tr e.symm)
    obtain rfl := true_of hx
    obtain rfl := true_of hy
    let z : pb f f A := ⟨⟨x,y⟩,e⟩
    have v := congrArg (fun u => QC.Hom.app u z m) pair
    rw [QC.comp_app,QC.comp_app,pullComm_hom_app,pullComm_hom_app] at v
    exact v)
  have : IsIso p := FpqcJoint.qc_isIso h (fun i => by rw [s]; infer_instance)
  refine ⟨discIso (asIso p),fun A x hx => ?_⟩
  have a := eq false (leftPoint t f x hx) hx
  rw [← s] at a
  exact a

variable (l : ℕ) [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]

structure Setup (t : Param X) (f : U ⟶ X) : Prop where
  both : Both t f
  thin : Thin t f
  aff : Affine f
  flat : Flat f
  perfect {Y Z : Space k} {a : Z ⟶ U} {b : Z ⟶ Y} {q : Y ⟶ X}
    (sq : IsPullback a b f q) : IsPerfect l Y → IsPerfect l Z

namespace Setup

variable {l}

lemma base (h : Setup l t f) {a : Z ⟶ U} {b : Z ⟶ Y} {q : Y ⟶ X}
    (sq : IsPullback a b f q) : Setup l (t.over q) b where
  both := h.both.base sq
  thin := h.thin.base sq
  aff := h.aff.base sq
  flat := h.flat.base sq
  perfect sq' := h.perfect (sq'.paste_horiz sq)

lemma dom (h : Setup l t f) (x : PlotPerfect l X) : PlotPerfect l U := by
  have := h.perfect (IsPullback.of_horiz_isIso
    (show CommSq (𝟙 _) f f (𝟙 _) from ⟨by simp⟩)) x.perfect
  exact x.of_rep h.aff.representable

lemma pair (h : Setup l t f) (u : PlotPerfect l U) : PlotPerfect l (pb f f) :=
  (h.base (pb.isPullback _ _)).dom u

lemma triple (h : Setup l t f) (u : PlotPerfect l U) : PlotPerfect l (Twist.Triple f) :=
  (h.base (pb.isPullback _ _).flip).dom (h.pair u)

lemma lift_line (h : Setup l t f) (u : PlotPerfect l U) (L : VLine (t.over f)) :
    ∃ D : VLine t, (over f D).Rel L := by
  obtain ⟨g⟩ := twist_exists L (h.pair u) h.thin
  exact g.desc h.both u.reduced (h.triple u).reduced

lemma vertical (h : Setup l t f) (u : PlotPerfect l U) :
    Function.Bijective (VDiv.pull (t := t.over f) (u := t) (GD.fromDiscrete _ f)
      (fun _ _ hz => hz)) := by
  constructor
  · intro x y e
    induction x; induction y
    erw [VDiv.pull_div,VDiv.pull_div,VLine.div_eq_iff] at e
    exact (VLine.div_eq_iff ..).mpr (rel_desc _ _ h.both h.thin (h.pair u).reduced e)
  · intro y
    induction y with
    | div L =>
      obtain ⟨D,z⟩ := h.lift_line u L
      exact ⟨D.div,(VDiv.pull_div ..).trans ((VLine.div_eq_iff ..).mpr z)⟩

end Setup
end ThinPatch
end OAI.NumberTheory.Langlands.AG
