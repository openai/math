module

public import OAI.NumberTheory.Langlands.Calibration.Gap
public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.Probe.MeshPlans

/-!
# Panel lit via integer forecasts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

open Price DG Langlands.Probe Law _root_.CategoryTheory Filter Topology
open scoped Real

private lemma clamp {a b p : ℝ} (w : b-a ≤ 1) (l : p < b) (h : a < p+1) (g : a ≤ b) :
    ∃ q, q ≤ a ∧ b ≤ q+1 ∧ |p-q| ≤ b-a := by
  rcases le_total a p with u | u
  · exact ⟨a,le_rfl,by linarith, abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rcases le_total b (p+1) with v | v
  · exact ⟨p,u,v,by simpa⟩
  exact ⟨b-1,by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

public lemma reading_match {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
    {ε : ℝ} (t : MeshMatch P Q F ε) (ep : 0 < ε) (s : ε ≤ 1/4) (p : ℝ) (X : C) :
    Q.r p (F.obj X) ≤ P.r p X + π * (9*ε) * P.mass X := by
  revert X
  refine P.induction ep ?_ ?_
  · intro a b X g w i
    have n := P.mass_nonneg X
    have pos : 0 ≤ P.r p X + π * (9*ε) * P.mass X :=
      add_nonneg (P.r_nonneg ..) (by positivity)
    rcases le_or_gt (b+ε) p with l | l
    · rwa [Q.r_low (Q.low_mono (t.sends.low i.2) l)]
    have hi := t.sends.ge (P.high_ge i.1)
    rcases le_or_gt (p+1) (a-ε) with h | h
    · rwa [Q.r_ge (fun _ k => hi (k.trans_le h))]
    obtain ⟨q,q1,q2,d⟩ := clamp (by linarith) l h (by linarith)
    have r : Q.r q (F.obj X) = P.r q X := by
      rw [Q.r_of_icc ⟨fun _ k => hi (k.trans_le q1), Q.low_mono (t.sends.low i.2) q2⟩,
        P.r_of_icc ⟨P.high_ge (P.high_mono i.1 (by linarith)), P.low_mono i.2 (by linarith)⟩,
        t.charge]
    have m : π * |p-q| ≤ π * (3*ε) := by gcongr; linarith
    linarith [
      (abs_le.mp (P.abs_r_sub_le p q X)).1,
      (abs_le.mp (Q.abs_r_sub_le p q (F.obj X))).2,
      mul_le_mul_of_nonneg_right m n,
      mul_le_mul m (t.cost X) (Q.mass_nonneg _) (by positivity)]
  · intro _ _ _ _ k a b
    rw [P.mass_split k, P.r_split p k]
    linarith [Q.r_triangle p (k.ext.map t.exact)]

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

private lemma via_mesh [Calc] {C : TriCat.{0}} {P : Price C} {S : ActionA C.ac A}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∃ (D : TriCat.{0}) (Q : Price D) (T : ActionA D.ac A)
        (F : C ⥤ D) (t : MeshMatch P Q F ε), Lit T Q ∧ S.Slide T t.exact.af) :
    Lit S P := by
  intro p
  obtain ⟨e,_,he,lim⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1/4 by norm_num)
  choose D Q T F t l m using fun n => h (e n) (he n).1 (he n).2.le
  apply Probe.limit (F := atTop) (fun n => (l n p).pull (t n).exact (m n))
    (floor_supported _ _).bounded
  intro X
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (t n).sends.r_le ((he n).2.le.trans (by norm_num)) (t n).exact (t n).charge p X)
    (fun n => reading_match (t n) (he n).1 (he n).2.le p X)
  simpa using (((lim.const_mul 9).const_mul π).mul_const (P.mass X)).const_add (P.r p X)


public theorem panelLitAPI [HingeAPI] [ForecastAPI] [RelationAPI] [Brody] [LocalAPI A]
    [AllLengths A] [Calc] [EnvelopeAPI] [Lifting.DeformationAPI]
    (join : JoinPrinciple A) : PanelLitAPI A where
  panels {_ _ d D _} S {P _} v int pc l r {z} hz := by
    apply via_mesh
    intro ε ep s
    obtain ⟨H,a,b⟩ := slippage_small d ep
    obtain ⟨u,_,high,_⟩ := Zoom.exists_at hz 0 (one_pos.trans_le a)
    have zu := u.param_mem hz
    have f := meshForecast d ⟨P,pc⟩
    refine ⟨_,_, (S.post (shape ℤ d)).action, (u.mesh d D).h,
      (f.from_view v u hz).matching (slippage_nonneg d zu) (by rw [min_eq_left s]; exact b _ high),
      forecast_lit f l int join r (HingeAPI.hinged P d) zu,
      slide_tight (S.tight_pull _ (u.ints.map d))⟩

end OAI.NumberTheory.Langlands.Calibration
