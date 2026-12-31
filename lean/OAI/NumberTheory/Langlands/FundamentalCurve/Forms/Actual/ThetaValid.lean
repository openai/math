module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.ThetaBC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.BasisBC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Evaluation
public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.CurvePlus
import OAI.NumberTheory.Langlands.AG.GeoInt.GeometricIntegral
import OAI.NumberTheory.Langlands.AG.AmpleBaseChange
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Validity of the elliptic data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open AG QC ED Module

variable [Curve] [OriginData] [CurveLaw]
  {k : Type} [Field k] [Algebra K0 k] (bc : BasisBC k)

private def indices : Fin 2 ≃ Option (Fin 1) where
  toFun := ![some 0, none]
  invFun o := o.elim 1 (fun _ => 0)
  left_inv i := by fin_cases i <;> rfl
  right_inv o := by
    cases o with
    | none => rfl
    | some i => fin_cases i; rfl

include bc in
private lemma pencil :
    ∃ b : Basis (Option (Fin 1)) k (L2 k).sheaf.Sec,
      ∀ {R : CommAlgCat.{0} k} (x : Ek k R),
        (b none).eval x = thetaS.app x 1 ∧ (b (some 0)).eval x = thetaT.app x 1 := by
  let s : Fin 2 → thetaTwo.sheaf.Sec := ![Sec.ofHom thetaT, Sec.ofHom thetaS]
  have h : LinearIndependent K0 s := CurveLaw.pencil_independent
  have : Module.Finite K0 thetaTwo.sheaf.Sec := CurveLaw.finite 2
  have hc : Fintype.card (Fin 2) = finrank K0 thetaTwo.sheaf.Sec :=
    le_antisymm h.fintype_card_le_finrank (CurveLaw.dim 2 (by decide))
  obtain ⟨b, hb⟩ := bc thetaTwo.sheaf _ (basisOfLinearIndependentOfCardEqFinrank h hc)
  refine ⟨b.reindex indices, fun x => ?_⟩
  erw [Basis.reindex_apply, Basis.reindex_apply, hb, hb,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  exact ⟨rfl, rfl⟩

include bc in
theorem fit : Fit k where
  pair x e := by
    obtain ⟨b, hb⟩ := pencil bc
    refine ⟨b, ⟨e.coeffL⟩, ?_⟩
    funext i
    cases i with
    | none => exact congrArg e.coeff (hb x).1
    | some i =>
      fin_cases i
      exact congrArg e.coeff (hb x).2

include bc in
private lemma generated : (L2 k).sheaf.Generated := by
  obtain ⟨b, hb⟩ := pencil bc
  apply Generates.generated
  rw [Line.generates_iff b]
  intro p
  induction p using Space.Pt.inductionField with
  | point K x =>
    have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
    obtain ⟨e⟩ := Line.Frame.nonempty (L2 k) x
    by_contra! h
    have h' i : e.coeff ((b i).eval x) = 0 :=
      not_not.mp (((b i).point_mem_nonvanishing_frame e ⊥).not.mp (h i))
    have hc : IsCoprime (e.coeff ((b none).eval x)) (e.coeff ((b (some 0)).eval x)) := by
      rw [(hb x).1, (hb x).2]
      exact CurveLaw.basefree _ x ⟨e.coeffL⟩
    obtain ⟨a, c, h1⟩ := hc
    rw [h', h', mul_zero, mul_zero, add_zero] at h1
    exact zero_ne_one (α := K) h1

open Space Set in
private lemma irreducible : IrreducibleSpace E.Pt where
  toNonempty := ⟨ratPt 0⟩
  isPreirreducible_univ U V hu hv hU hV := by
    rw [univ_inter] at hU hV ⊢
    have hf (W : Set E.Pt) (ho : IsOpen W) (hne : W.Nonempty) :
        Set.Finite {x | ratPt x ∉ W} := by
      by_contra hi
      obtain ⟨_, h, x, hx, rfl⟩ := (CurveLaw.dense _ hi).inter_open_nonempty W ho hne
      exact hx h
    have := CurveLaw.infinite_pts
    obtain ⟨x, hx⟩ := ((hf U hu hU).union (hf V hv hV)).exists_notMem
    exact ⟨ratPt x, by simpa using hx⟩

private def timesTwo (k : Type) [Field k] [Algebra K0 k] {X : Space K0} :
    Pic X →+ Pic (X.baseChange (algebraMap K0 k)) :=
  Pic.baseChange (algebraMap K0 k) + Pic.baseChange (algebraMap K0 k)

include bc in
theorem valid [AmpleAPI] : Valid k where
  proper := CurveLaw.proper.baseChange (algebraMap K0 k)
  reduced := GeoInt.reduced k CurveLaw.proper.finiteType.locallyFiniteType CurveLaw.reduced
  irreducible :=
    letI := irreducible
    GeoInt.irreducible k CurveLaw.proper.finiteType.locallyFiniteType CurveLaw.reduced
  ample := (CurveLaw.ample.mul CurveLaw.ample).baseChange (algebraMap K0 k)
  generated := generated bc
  basis := ⟨(pencil bc).choose⟩
  rotate := congrArg (timesTwo k) CurveSquare.rotate
  parallelogram := by
    have h := congrArg (timesTwo k) CurveSquare.square
    simp only [map_add] at h
    exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
