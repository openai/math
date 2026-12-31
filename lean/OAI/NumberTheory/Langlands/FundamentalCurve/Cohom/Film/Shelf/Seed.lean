module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf

/-!
# Sections at finite widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)
    {u v : ℝ} (hu : 0 < u) (b : Bool)

theorem seed_exists (X : H) : ∃ f,
    (const (t.T hu ⊗ₒ X)).Pose ((s.c u (side b)).shot X) f
      (fun n => k.step (edge d b) (.yes hu) ((side b).slot u n) ▷ₐ X) :=
  pose_exists (by
    intro n
    change k.step _ _ _ ▷ₐ X ≫ₐ k.roll d u n (side b) ▷ₐ X = aid _ ≫ₐ _
    have hr : k.roll d u n (side b) = k.step (edge d b) ((side b).slot u n) _ := by
      cases b <;> rfl
    rw [Mor.aid_seq,hr,← wr_seq,k.step_trans _ _ _ _ ((side b).base u n)
      (by simp [span_side])])

def seed (X : H) : Mor (inc H (t.T hu ⊗ₒ X)) ((s.c u (side b)).F (i X)) :=
  (s.seed_exists hu b X).choose

theorem pose_seed (X : H) :
    (const (t.T hu ⊗ₒ X)).Pose ((s.c u (side b)).shot X) (s.seed hu b X)
      (fun n => k.step (edge d b) (.yes hu) ((side b).slot u n) ▷ₐ X) :=
  (s.seed_exists hu b X).choose_spec

theorem seed_natural {X Y : H} (f : Mor X Y) :
    (inc H).map (t.T hu ◁ₐ f) ≫ₐ s.seed hu b Y =
      s.seed hu b X ≫ₐ (s.c u (side b)).F.map (i.map f) :=
  ((const_map _).seq (s.pose_seed hu b Y)).eq
    ((s.pose_seed hu b X).seq ((s.c u (side b)).pose f))
      (fun _ => (wl_seq_wr _ f).trans (wr_seq_wl _ f).symm)

theorem seed_monic (X : H) : (s.seed hu b X).Monic :=
  (s.pose_seed hu b X).monic fun n => (tRight_exact X).map_monic
    (k.step_monic _ (.yes hu) ((side b).slot u n) ((side b).base u n))

theorem seed_cut (X : H) (S : Sb (i X)) :
    (s.seed hu b X).push ((inc H).sub (k.still hu S)) ≤ (s.c u (side b)).F.sub S :=
  ((const_sub _).push (s.pose_seed hu b X)).le ((s.c u (side b)).veil S)
    (.of_forall fun n => k.step_push _ (.yes hu) ((side b).slot u n)
      ((side b).base u n) S)

theorem seed_res (X : H) :
    s.seed hu false X ≫ₐ (s.res u false).app (i X) =
    s.seed hu true X ≫ₐ (s.res u true).app (i X) :=
  ((s.pose_seed hu false X).seq (s.passes_res u false X)).eq
    ((s.pose_seed hu true X).seq (s.passes_res u true X))
    (fun n => (wr_seq ..).symm.trans ((congrArg (· ▷ₐ X)
      (k.step_comm d.p d.q (.yes hu) (left.slot u n) (right.slot u n) (both.slot u n)
        (left.base u n) (right.base u n) (by simp [span];ring))).trans (wr_seq ..)))

theorem seed_rad (p) (h : u ≤ v) (X : H) :
    (inc H).map (t.rad p hu (hu.trans_le h) ▷ₐ X) ≫ₐ s.seed (hu.trans_le h) b X =
      s.seed hu b X ≫ₐ (s.rad p _ h).app (i X) :=
  ((const_map _).seq (s.pose_seed (hu.trans_le h) b X)).eq
    ((s.pose_seed hu b X).seq (s.passes_rad p _ h X))
    (fun n => (wr_seq ..).symm.trans ((congrArg (· ▷ₐ X)
      (k.step_comm p (edge d b) (.yes hu) (.yes (hu.trans_le h))
        ((side b).slot u n) ((side b).slot v n)
        h ((side b).base u n) (by simp [span_side];ring))).trans (wr_seq ..)))

theorem seed_pf (X Y : H) :
    ((incT H).mul (t.T hu ⊗ₒ X) Y).hom ≫ₐ (inc H).map (tAssoc _ _ _).hom ≫ₐ
      s.seed hu b (X ⊗ₒ Y) =
    s.seed hu b X ▷ₐ inc H Y ≫ₐ ((s.proj u (side b)).move (i X) Y).hom ≫ₐ
      (s.c u (side b)).F.map (i.mul X Y).hom :=
  ((inc_mul _ _).seq ((const_map _).seq (s.pose_seed hu b _))).eq
    (((s.pose_seed hu b X).tensor (const Y).id).seq (s.ok u (side b) X Y))
    (fun n => (Mor.aid_seq _).trans (by
      simpa only [tMap_aid] using!
        (tAssoc_nat (k.step (edge d b) (.yes hu) ((side b).slot u n)) (aid X) (aid Y)).symm))

end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
