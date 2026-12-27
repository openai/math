module
public import OAI.NumberTheory.BirchSwinnertonDyer.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KappaKnot


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open P2 SharedCat _root_.CategoryTheory CategoryTheory Log Common.Hodge

public section
noncomputable section

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
  (M : Refinement R z p p)

noncomputable def kappaRaw {R : Realization} [R.World] (_M : Refinement R z p p) (n : ℕ) :
    AInf p →+* End (R.Wmod (p.val ^ n)) := by
  exact _M.knot n

theorem kappaRaw_mem (n : ℕ) (a) :
    M.kappaRaw n a ∈ M.palettePlus n ∅ := by
  exact M.knot_mem n a

theorem kappaRaw_red {m n : ℕ} (h : m ≤ n) (a) :
    R.red (pow_dvd_pow _ h) (M.kappaRaw n a) = M.kappaRaw m a := by
  exact M.knot_red h a

theorem kappaRaw_clear (n : ℕ) (s) (a) :
    Clear (M.kappaRaw n a) (M.palettePlus n s) where
  mem := (M.palettePlus n).mono (Set.empty_subset _) (M.kappaRaw_mem n a)
  commute hy := (M.palettePlus n).commute (by simp) _ hy _ (M.kappaRaw_mem n a)

variable {I J K : Type}

/-- Central action on the matrix category. Use with
`CatCenter.sh`, `CatCenter.tower` and `CatCenter.Resp.towerRel`. -/
@[expose] def kappa (n : ℕ) (B : AxBlock (Axis z) I) :
    AInf p →+* CatCenter (Obj (RawOver (M.palettePlus n B.s))) :=
  CatCenter.obs.comp (Clear.centers _ (M.kappaRaw_clear n B.s))

variable {B : AxBlock (Axis z) I} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

theorem kappa_red {m n} (h : m ≤ n) (B : AxBlock (Axis z) I) (a) :
    CatCenter.Resp (Obj.change (M.redOver h B.s))
      (M.kappa n B a) (M.kappa m B a) :=
  (Clear.resp_baseChange _ (fun _ => M.red_mem h) (M.kappaRaw_clear n B.s a)
    (M.kappaRaw_clear m B.s a) (M.kappaRaw_red h a)).change

theorem kappa_enlarge (n) (h : B.s ⊆ C.s) (a) :
    CatCenter.Resp (Obj.change (RawOver.enlarge ((M.palettePlus n).mono h)))
      (M.kappa n B a) (M.kappa n C a) :=
  (Clear.resp_enlarge ((M.palettePlus n).mono h) (M.kappaRaw_clear n B.s a)
    (M.kappaRaw_clear n C.s a)).change

variable (n : ℕ)
  (μ : Kronecker (RawOver.ctrl (M.palettePlus n B.s)) (RawOver.ctrl (M.palettePlus n C.s))
    (RawOver.ctrl (M.palettePlus n D.s)))

theorem kappa_right (Y) (a) :
    CatCenter.Resp (μ.biAdd.day.right Y) (M.kappa n B a) (M.kappa n D a) :=
  CatCenter.resp_day_right _
    (Clear.resp_right μ (M.kappaRaw_clear n B.s a) (M.kappaRaw_clear n D.s a)) Y

theorem kappa_left (h : B.s ⊆ D.s) (X) (a) :
    CatCenter.Resp (μ.biAdd.day.left X) (M.kappa n C a) (M.kappa n D a) :=
  CatCenter.resp_day_left _
    (Clear.resp_left μ ((M.palettePlus n).mono h) (M.kappaRaw_clear n C.s a)
      (M.kappaRaw_clear n D.s a)) X

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
