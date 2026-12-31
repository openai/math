module

public import OAI.NumberTheory.Langlands.ED.SeedLaws
public import OAI.NumberTheory.Langlands.ED.TowerGeometry
import OAI.NumberTheory.Langlands.ED.Primitive
import OAI.NumberTheory.Langlands.ED.WalkExists
import OAI.NumberTheory.Langlands.AG.QC.KunnethBasic
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.QC.TensorHom

/-! # Torsion seed existence -/

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG Space QC Walk _root_.OAI.NumberTheory.Langlands.ED.Torsion

private lemma trailing {X Y Z B : Space K0} (q : X ⟶ Y) (f : Y ⟶ Z)
    {g : X ⟶ Z} (e : q ≫ f = g) (p : Z ⟶ B) {M : QC B}
    (t : ((pull (f ≫ p)).obj M).Sec) :
    t.res q (show q ≫ f ≫ p = g ≫ p by rw [← Category.assoc, e]) =
      Sec.res (M := (pull p).obj M) q e t := by cases e; rfl

variable [Curve]

private def diag : E ⟶ EP Unit where
  app x _ := x
  naturality _ _ := rfl

variable [OriginData] [CurveLaw] [AffineLimitLaw]

private lemma descend (M : QC E) (p : TE Unit ⟶ E) (hp : TE.proj 1 ≫ EP.proj () = p)
    (s : ((pull p).obj M).Sec) :
    ∃ m : ℕ, 0 < m ∧ ∃ (t : ((pull (eMul m)).obj M).Sec),
      ∃ h, t.res (singleEval (m : GaussRat)⁻¹) h = s := by
  subst p
  let h := TE.isAffineLimit Unit
  obtain ⟨i, a, t, ht⟩ := h.law.lift_sec (i := 1) (M := (pull (EP.proj ())).obj M) s

  let f : EP Unit ⟶ EP Unit := (TE.system Unit).map a
  let q := singleEval (i.val : GaussRat)⁻¹
  have e : diag ≫ f ≫ EP.proj () = eMul i.val :=
    Space.hom_ext fun _ x => by
      change ((i.val/1 : ℕ) : GaussianInt) • x = (i.val : GaussianInt) • x
      rw [Nat.div_one]
  have w : q ≫ eMul i.val = TE.projection Unit 1 ≫ EP.proj () := by
    rw [← e, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ EP.proj ()) (h.comm a)
  let u : ((pull (f ≫ EP.proj ())).obj M).Sec := t
  exact ⟨i.val, i.pos, u.res diag e, w,
    (Sec.res_res diag q u e w).trans ((trailing (q ≫ diag) f (h.comm a) _ u).trans ht)⟩

omit [AffineLimitLaw] in
public lemma tower_kun (d e : Type) [Fintype d] [Fintype e] : H0Kun (TE d) (TE e) :=
  have := TE.qcSep d
  have := TE.qcSep e
  boxTensorSecs_bijective

omit [AffineLimitLaw] in
public lemma curve_qcSep : QcSepScheme E :=
  QcSepScheme.of_base CurveLaw.proper.finiteType.locallyFiniteType.representable
    CurveLaw.proper.finiteType.quasiCompact CurveLaw.proper.separated

public theorem evalConditions : EvalConditions where
  sq := CurveLaw.sq
  zero := CurveLaw.theta_zero _
  ne_zero h := by
    have z : thetaS.app (0 : E (Base K0)) 1 = 0 := by
      change (Sec.ofHom thetaS).eval _ = _
      rw [CurveLaw.sq, Sec.eval_tensor,
        show (Sec.ofHom thetaSec).eval _ = 0 from (CurveLaw.theta_zero _ 0).mpr rfl]
      exact TensorProduct.zero_tmul _ _
    obtain ⟨_, _, e⟩ := CurveLaw.basefree _ _ (thetaFrame.mul thetaFrame)
    rw [z, h] at e
    simp at e
  finite := CurveLaw.finite
  dim := CurveLaw.dim
  constants := CurveLaw.constants
  kun :=
    have := TE.qcSep Unit
    have := curve_qcSep
    boxTensorSecs_bijective
  descend M := descend _ _ (by
    change singleEval ((1:ℕ) : GaussRat)⁻¹ = _
    simp)

omit [AffineLimitLaw] in
private lemma dense_seed (p : Seed) (h : ∀ x, p.pt () x = 0 ↔ Period x)
    (d : Type) [Fintype d] (i : Level) :
    Dense (ratPt '' ((TE.projection d i).app ''
      Set.range (fun x => (vectorWalk p x).pt))) := by
  refine (EP.dense d _ (Primitive.infinite_range _ h)).mono (Set.image_mono fun z hz => ?_)
  choose x hx using hz
  let y (j : d) := x j * i.val
  refine ⟨_, ⟨y, rfl⟩, funext fun j => ?_⟩
  change (vectorWalk p y).pt j (i.val : P)⁻¹ = z j
  erw [vectorWalk, Walk.pt_map]
  rw [Eval.column_app, show y j * _ = x j from mul_inv_cancel_right₀
    (Nat.cast_ne_zero.mpr i.pos.ne') _]
  exact hx j

public lemma seedConditions (p : Seed) (h : ∀ x, p.pt () x = 0 ↔ Period x) :
    SeedConditions p where
  periods := h
  separates {d _ M N} f g w := by
    let e : (M.sheaf ⟶ N.sheaf) ≃ (homObj M.bund N.sheaf).Sec :=
      ((tensorLid M.bund.obj).symm.homCongr (Iso.refl _)).trans
        ((curryEquiv _ M.bund _).trans (Sec.ofHomEquiv _).toEquiv)
    let L : Line (TE d) := ⟨_, HasRank.homObj (E := M.bund) M.isLine N.isLine⟩
    apply e.injective
    apply sub_eq_zero.mp
    apply TE.section_zero d L _ _ (dense_seed p h d)
    rintro _ ⟨x, rfl⟩
    apply sub_eq_zero.mpr
    exact happ_ext (fun _ => w x _)

public theorem exists_seed : ∃ p : Seed, SeedConditions p := by
  obtain ⟨t, ht⟩ := Primitive.periods (fun _ hp => CurveLaw.surj_mul _ hp.ne_zero)
    (fun _ hp => CurveLaw.torsion_mul _ hp.ne_zero hp.not_isUnit)
  obtain ⟨p, e⟩ := exists_walk (TE.constants Unit) (TE.origin Unit) (fun _ => t)
  exact ⟨p, seedConditions p (by rw [e]; exact ht)⟩

end OAI.NumberTheory.Langlands.ED
