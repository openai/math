module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Project
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit

/-!
# Chart maps for radix squares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Chart

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} {r : Page} {w : ℝ} (C : k.Chart d r w)

variable {s : Page} {v : ℝ} (D : k.Chart d s v) (p : Nat.Primes)

/-- Chart map acts at each stage by the indicated radix. -/
def Passes (f : AT C.F D.F) : Prop :=
  ∀ X, (C.shot X).Pose (D.shot X) (f.app (i X))
    (fun n => k.step p (r.slot w n) (s.slot v n) ▷ₐ X)

theorem passes_of
    (h : ∀ n, r.span w n ≤ s.span v n)
    (eq : ∀ n, k.step p (r.slot w n) (s.slot v n) ≫ₐ k.roll d v n s =
      k.roll d w n r ≫ₐ k.step p _ _) :
    ∃ f, C.Passes D p f := by
  choose a ha using fun X : H => pose_exists (x := C.shot X) (y := D.shot X)
    (f' := fun n => k.step p _ _ ▷ₐ X) (by
      intro n
      change k.step p _ _ ▷ₐ X ≫ₐ k.roll d v n s ▷ₐ X =
        k.roll d w n r ▷ₐ X ≫ₐ k.step p _ _ ▷ₐ X
      rw [tMap_seq_tMap,tMap_seq_tMap,eq])
  let b : AT (i.toAF.seq C.F) (i.toAF.seq D.F) :=
    ⟨a,fun f => ((C.pose f).seq (ha _)).eq ((ha _).seq (D.pose f))
      (fun n => (wl_seq_wr (k.step p _ _) f).trans (wr_seq_wl _ _).symm)⟩
  obtain ⟨f,hf⟩ := k.dense.exists_at C.exact D.exact b (fun {X} S =>
    Mor.sends_iff_push.mpr (((C.veil S).push (ha X)).le (D.veil S)
      (.of_forall fun n => k.step_push p (r.slot w n) (s.slot v n) (h n) S)))
  exact ⟨f,fun X => by rw [hf]; exact ha X⟩

variable {C D p}

def carry (P : Projection i (incT H) C.F) (A : H) : C.Turn A where
  app Y := P.move Y A
  natural {X Y} f := by
    have h := P.natural f (aid A)
    rw [AF.map_aid,AF.map_aid] at h
    exact h

theorem Passes.pf {P P'} (hP : C.Projects P) (hP' : D.Projects P')
    {f} (h : C.Passes D p f) : P.Compatible P' f := by
  intro Y A
  refine k.test ((f.post (tRight _)).seq (carry P' A).hom)
    ((carry P A).hom.seq (f.pre (tRight _))) (C.exact.seq (tRight_exact _))
    ((k.right_exact _).seq D.exact) ?_ Y
  intro X
  apply (D.F.iso (i.mul X A)).hom_monic.cancel.mp
  dsimp only [carry,tRight,AF.iso_hom, AT.seq_app,AI.hom_app,AT.pre_app,AT.post_app]
  rw [Mor.seq_assoc,Mor.seq_assoc,← f.natural,← Mor.seq_assoc (P.move (i X) A).hom]
  refine (((h X).tensor (const A).id).seq (hP' X A)).eq ((hP X A).seq (h _)) ?_
  intro n
  simpa only [tMap_aid] using! tAssoc_nat
    (k.step p (r.slot w n) (s.slot v n)) (aid X) (aid A)

theorem Passes.compare {r' s' : Page} {u z : ℝ}
    {E : k.Chart d r' u} {G : k.Chart d s' z}
    {q} {f g f' g'}
    (hf : C.Passes D p f) (hg : D.Passes G q g)
    (hf' : C.Passes E q f') (hg' : E.Passes G p g')
    (h : ∀ n, r.span w n ≤ s.span v n)
    (h' : ∀ n, r.span w n ≤ r'.span u n)
    (he : ∀ n, r.span w n + s'.span z n = s.span v n + r'.span u n)
    (Y) :
    f.app Y ≫ₐ g.app Y = f'.app Y ≫ₐ g'.app Y := by
  refine k.test (f.seq g) (f'.seq g') C.exact G.exact ?_ Y
  intro X
  exact ((hf X).seq (hg X)).eq ((hf' X).seq (hg' X))
    (fun n => (wr_seq ..).symm.trans
      ((congrArg (· ▷ₐ X)
        (k.step_comm _ _ _ _ (r'.slot u n) _ (h n) (h' n) (he n))).trans (wr_seq ..)))

end Chart
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
