module

public import OAI.NumberTheory.Langlands.LMS.AtlasPack
public import OAI.NumberTheory.Langlands.BTSmoothing
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.UnscaledBTWindows
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.IsSolarOps

/-!
# Reading ray flags in arithmetic coordinates

Sending all multiples of a flag to all points on a local ray
transports each inclusive superlevel cut upon specialization to the rayFlag.
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

private theorem Prism.read_mark
    {X : Type} [Lattice X] [Ranked X] [BT X] [RankCC X]
    {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (sm : SmoothingAPI.{0}) {o : X} {p : Y} (P : Prism L p)
    (f : X ≃o Y) (hf : f o = p)
    (hshift : ∀ x t, f (shift x t) = shift (f x) t)
    {m : ℝ} (hm : 0 ≤ m) (hrk : ∀ x, rk (f x) = m * rk x)
    {r : ℝ → X} (hr : IsBTRay o r)
    (F : Score L)
    (law : F.law = ENNReal.ofReal m • displacement o (r 1))
    (sends : ∀ {s}, 0 < s → P.Sends (F.scale s) (f (r s)))
    (w : PosReal) (t : ℝ) :
    f ((rayFlag o w r).ge t).val.val = (P.rect w (F.ge t)).val.val := by
  let a := (rayFlag o w r).ge t
  let b := P.rect w (F.ge t)
  have h : rk b = m * rk a := by
    dsimp only [a, b]
    rw [P.rk_rect, ← F.law_real_Ici, law, ← sm.law_rayFlag w hr,
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hm, Score.law_real_Ici]
  have key : rk b.val.val = rk (f a.val.val) := by
    rw [hrk]
    have base := hrk o
    rw [hf] at base
    linear_combination w.val * h - BTWin.len_eq b + m * BTWin.len_eq a + base
  refine (eq_of_le_of_rk_ge ?_ key.ge).symm
  obtain ⟨x, hx⟩ := f.surjective b.val.val
  let u : BTWin o w :=
    ⟨⟨x, f.le_iff_le.mp (by rw [hf, hx]; exact b.val.lower),
      f.le_iff_le.mp (by rw [hx, hshift, hf]; exact b.val.upper)⟩⟩
  rw [← hx, f.le_iff_le]
  change u ≤ (rayFlag o w r).ge t
  rw [sm.ge_rayFlag w hr]
  refine le_iInf₂ fun s hs => BTWin.le_def.mpr (f.le_iff_le.mp ?_)
  have lo := ((sends hs).addConst (w.val - t * s)).strip_le 0 w.val
  rw [P.strip_zero, Score.ge_addConst, Prism.ge_scale_pos F hs,
    sub_sub_cancel, mul_div_cancel_right₀ t hs.ne', shift_zero] at lo
  change f x ≤ _
  rw [hx, BTWin.val_val_clip, map_sup, map_inf, hshift, hshift, hf]
  rw [sup_comm, ← sup_inf_assoc_of_le _ (le_trans b.val.lower b.val.upper), sup_comm]
  exact le_inf lo b.val.upper

namespace LMS.Stage.AtlasBridge

open Geometry.Langlands

open Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
  {v : Rows.View C D}
  {I : Type} {n : I → ℝ} {U : Stage C n} {T : Atlas n D}
  [RecognitionAPI.{0}] [AtlasTheorem] [AtlasPrismTheorem]
  (b : U.AtlasBridge v T)
  {X : D} {A : Row C} (j : v.Frame X A)
  {g : T.gen.Indicators} {w : ∀ i, (T.loc i).Windows}
  {i : I} (Q : (T.present g w).Room (T.station g w) i X)

theorem asRoom_rayFlag (sm : SmoothingAPI.{0})
    [RankCC (U.L i A)] {r : ℝ → U.L i A} (hr : IsBTRay 0 r)
    (x : U.G A) (h : ∀ s, 0 < s → U.R i (dilate s x) = r s)
    (d : PosReal) (t : ℝ) :
    b.asRoom j Q ((rayFlag 0 d r).ge t).val.val =
      (Q.prism.rect d ((b.asScore g j x).ge t)).val.val := by
  refine Q.prism.read_mark sm _ (b.asRoom_zero j Q)
    (b.asRoom_shift j Q) A.dim_pos.le (b.rk_asRoom j Q) hr _ ?_ ?_ d t
  · have hs : IsSolar 0 0 ((U.R i).toFun (A := A)) :=
      ⟨fun z => by rw [← dist_eq_d₂, ← dist_eq_d₂, (U.R i).dist_zero],
       (U.R i).map_shift, (U.R i).monotone A⟩
    rw [b.law_asScore, ← h 1 zero_lt_one, one_dilate, hs.displacement_base]
  · intro s hs
    change Q.prism.Sends ((b.asScore g j x).scale s) _
    rw [← h s hs, ← b.asScore_dilate, asScore_apply, asRoom_apply, b.pack_sun]
    apply T.sends_pack

end LMS.Stage.AtlasBridge
end OAI.NumberTheory.Langlands
