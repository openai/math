module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TestCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Finite cyclic tests

Evaluate matrices at finite cyclic coefficients and measure in the
complete length category of finite-entropy objects, normalized
by the positive length of a reference box (`m > 1`).
-/

namespace BSD.P2.Realization

open Box Log P3 SharedCat

variable (R : Realization) (m : ℕ)

lemma test_complete : Length.Complete (R.TestCat m) := by
  exact R.complete_test m

instance : Length.Complete (R.TestCat m) := R.test_complete m

variable (M : ModuleCat ℤ) [Finite M]

lemma elen_coeff : elen (R.coeff.obj M) = ENNReal.ofReal (Real.log (Nat.card M)) :=
  R.entropy_coeff M

lemma elen_label (D : R.Rect) :
    elen ((R.label D).obj M) = ENNReal.ofReal (D.volume * Real.log (Nat.card M)) := by
  rw [← vol_volume]; exact R.entropy_label D M

lemma eval_finite (X : Raw R.A) : elen ((R.eval.obj M).obj X) ≠ ⊤ := by
  change elen (R.evalFrame M X).obj ≠ _
  rw [← erk_id, ← (R.evalFrame M X).total]
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr ?_) (erk_sum_le ..)
  intro i _
  exact ne_top_of_le_ne_top (by rw [elen_coeff]; exact ENNReal.ofReal_ne_top)
    ((erk_comp_le_left _ _).trans (erk_le_elen_target (R.evalFrame M X |>.proj i)))

lemma elen_wire (D : R.Rect) :
    elen ((R.Wire D).obj M) = ENNReal.ofReal (D.volume * Real.log (Nat.card M)) :=
  ((LengthInf.std _).iso' (R.evalRect M D)).trans (R.elen_label _ D)

/-! ## Cyclic tests -/

variable [NeZero m]

/-- Evaluation for test modulus m. -/
@[instance_reducible]
def test : Raw R.A ⥤ R.TestCat m :=
  R.toTest m (R.eval.obj (CoeffMod.cyc m)) (R.eval_finite _)

instance : (R.test m).Additive := by unfold test; infer_instance

lemma test_in : R.test m ⋙ R.testIn m = R.eval.obj (CoeffMod.cyc m) := rfl

lemma test_obj (X : Raw R.A) :
    ((R.test m).obj X).obj = (R.eval.obj (CoeffMod.cyc m)).obj X := rfl

lemma test_map {X Y : Raw R.A} (f : X ⟶ Y) :
    ((R.test m).map f).hom = (R.eval.obj (CoeffMod.cyc m)).map f := rfl

lemma len_test (X : Raw R.A) :
    len ((R.test m).obj X) =
      (elen ((R.eval.obj (CoeffMod.cyc m)).obj X)).toReal / testLog m := rfl

lemma rk_test {X Y : Raw R.A} (f : X ⟶ Y) :
    rk ((R.test m).map f) =
      (erk ((R.eval.obj (CoeffMod.cyc m)).map f)).toReal / testLog m :=
  R.test_rk _

lemma elen_eval (X : Raw R.A) :
    elen ((R.eval.obj (CoeffMod.cyc m)).obj X) =
      ENNReal.ofReal (len ((R.test m).obj X) * testLog m) :=
  R.test_elen ((R.test m).obj X)

lemma erk_eval {X Y : Raw R.A} (f : X ⟶ Y) :
    erk ((R.eval.obj (CoeffMod.cyc m)).map f) =
      ENNReal.ofReal (rk ((R.test m).map f) * testLog m) :=
  R.test_erk ((R.test m).map f)

@[instance_reducible]
def labelTest : R.Rect ⥤ R.TestCat m :=
  R.toTest m (R.labelDiagram (CoeffMod.cyc m)) fun D => by
    rw [labelDiagram_obj, elen_label]; exact ENNReal.ofReal_ne_top

lemma labelTest_in :
    R.labelTest m ⋙ R.testIn m = R.labelDiagram (CoeffMod.cyc m) := rfl

lemma labelTest_obj (D : R.Rect) :
    ((R.labelTest m).obj D).obj = (R.label D).obj (CoeffMod.cyc m) := rfl

lemma labelTest_map {D E : R.Rect} (f : D ⟶ E) :
    ((R.labelTest m).map f).hom =
      (R.labelDiagram (CoeffMod.cyc m)).map f := rfl

/-- Rectangle comparison for each test modulus. -/
def testIso : R.rectW ⋙ R.test m ≅ R.labelTest m :=
  R.testNatIsoOf (R.evalRectIso (CoeffMod.cyc m))

lemma testIso_hom (D : R.Rect) :
    ((R.testIso m).hom.app D).hom = (R.evalRect (CoeffMod.cyc m) D).hom := rfl

lemma testIso_inv (D : R.Rect) :
    ((R.testIso m).inv.app D).hom = (R.evalRect (CoeffMod.cyc m) D).inv := rfl

instance : Binary (R.labelTest m) where
  vanishes D i h :=
    (IsZero.iff_id_eq_zero _).mpr (TestCat.hom_ext
      ((Binary.vanishes (V := R.labelDiagram (CoeffMod.cyc m)) D i h).eq_of_src _ _))
  split h := by
    obtain ⟨p,q,a,b,c,d,e⟩ := Binary.split (V := R.labelDiagram (CoeffMod.cyc m)) h
    exact ⟨⟨p⟩,⟨q⟩,TestCat.hom_ext a,TestCat.hom_ext b,TestCat.hom_ext c,
      TestCat.hom_ext d,TestCat.hom_ext e⟩

lemma labelTest_eval {u : Route ℝ Pole} {D E : R.Rect} (h : u.Valid D E) :
    (h.eval (R.labelTest m)).hom = h.eval (R.labelDiagram (CoeffMod.cyc m)) :=
  h.map_eval (R.labelTest m) (R.testIn m)

@[reassoc]
lemma test_eval {u : Route ℝ Pole} {D E : R.Rect} (h : u.Valid D E) :
    (R.test m).map (h.eval R.rectW) ≫ (R.testIso m).hom.app E =
      (R.testIso m).hom.app D ≫ h.eval (R.labelTest m) := by
  apply TestCat.hom_ext
  rw [TestCat.comp_hom,TestCat.comp_hom,labelTest_eval]
  exact R.evalRect_eval _ h

lemma len_labelTest (h : 1 < m) (D : R.Rect) :
    len ((R.labelTest m).obj D) = D.volume := by
  rw [R.test_len, R.labelTest_obj, elen_label, show Nat.card (CoeffMod.cyc m) = m from Nat.card_zmod m,
    ← testLog_eq h, ENNReal.toReal_ofReal (mul_nonneg (volume_nonneg _) (testLog_pos _).le),
    mul_div_cancel_right₀ _ (testLog_pos _).ne']

lemma len_test_rectW (h : 1 < m) (D : R.Rect) :
    len ((R.test m).obj (R.rectW.obj D)) = D.volume :=
  (len_iso ((R.testIso m).app D)).trans (R.len_labelTest m h D)

lemma len_test_unit (h : 1 < m) : len ((R.test m).obj (Raw.unit _)) = 1 :=
  (len_iso ((R.test m).mapIso R.rep.unit)).trans
    ((R.len_test_rectW m h _).trans (volume_base ..))

lemma eval_cyc_one_zero (X : Raw R.A) :
    IsZero ((R.eval.obj (CoeffMod.cyc 1)).obj X) :=
  (R.eval.flip.obj X).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
    (inferInstanceAs (Subsingleton (ZMod 1))))

lemma test_one_zero (X : Raw R.A) : IsZero ((R.test 1).obj X) :=
  (IsZero.iff_id_eq_zero _).mpr (TestCat.hom_ext
    ((R.eval_cyc_one_zero X).eq_of_src _ _))

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
