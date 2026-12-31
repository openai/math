module

public import OAI.NumberTheory.Langlands.Arrows.Bridge
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
import OAI.NumberTheory.Langlands.Arrows.Scene.RangeLens
import OAI.NumberTheory.Langlands.ArrowSceneBasic
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Indicator realization

Restrict to the lamp sublattice; it is closed even under taking grades of
biproducts, by padding with lamps and reading lattice operations.
-/

public section
namespace OAI.NumberTheory.Langlands.Arrows.Scene

open Geometry.Langlands

variable {C : Ac.{0}} (S : Scene C)

open MeasureTheory

private theorem scalar (t : ℝ) : max (t - 1/2) 0 = t/2 ↔ t^2 = t := by
  rw [← sub_eq_zero (a := t^2), show t^2 - t = t*(t-1) by ring, mul_eq_zero, sub_eq_zero]
  constructor
  · rcases le_total (t - 1/2) 0 with h | h
    · rw [max_eq_right h]; intro; left; linarith
    · rw [max_eq_left h]; intro; right; linarith
  · rintro (rfl | rfl) <;> norm_num

private theorem char {X} (x : S.P X) :
    IsLamp x ↔ 0 ≤ x ∧ x ≤ S.anchor X 1 ∧ dist x 0 ^ 2 = rk x := by
  rw [S.isLamp_iff]
  refine and_congr_right fun lo => and_congr_right fun hi => ?_
  have l := (le_ae_displacement 0 x (s := 0)).mpr (by simpa)
  have h := (ae_displacement_le 0 x (s := 1)).mpr hi
  have sq : ∀ᵐ t ∂displacement 0 x, t ^ 2 ≤ t := by
    filter_upwards [l, h] with t ht h'
    nlinarith
  have mx : ∀ᵐ t ∂displacement 0 x, max (t - 1/2) 0 ≤ t/2 := by
    filter_upwards [l, h] with t ht h'
    exact max_le (by linarith) (by linarith)
  have i : Integrable (fun t => t) (displacement 0 x) := integrable_displacement ..
  have iq : Integrable (fun t => t^2) (displacement 0 x) :=
    i.mono_nonneg (by fun_prop) (.of_forall (fun _ => sq_nonneg _)) sq
  have im : Integrable (fun t => max (t - 1/2) 0) (displacement 0 x) :=
    (i.sub (integrable_const _)).sup (integrable_const _)
  have e := integral_displacement 0 x
  rw [S.rk_zero, sub_zero] at e
  rw [anchor, ← integral_max_displacement, ← e, ← integral_div,
    integral_eq_iff_of_ae_le im (i.div_const _) mx,
    dist_comm, dist_eq_d₂, ← integral_sq_displacement, integral_eq_iff_of_ae_le iq i sq]
  simp only [Filter.EventuallyEq, scalar]

variable [LampAPI.{0}] [S.IsCone]

private def lampArrow : ArrowSys (fun X => Lamp (S.P X)) where
  arr x f y := S.arrow.arr x.val f y.val
  arr_zero _ _ := S.arrow.arr_zero ..
  arr_add := S.arrow.arr_add
  arr_neg := S.arrow.arr_neg
  arr_id := S.arrow.arr_id
  arr_seq := S.arrow.arr_seq
  pair x y := ⟨_, S.isLamp_pair x.isLamp y.isLamp⟩
  pair_fst _ _ := S.arrow.pair_fst ..
  pair_snd _ _ := S.arrow.pair_snd ..
  pair_inl _ _ := S.arrow.pair_inl ..
  pair_inr _ _ := S.arrow.pair_inr ..
  tr e x := ⟨_, S.isLamp_tr e x.isLamp⟩
  tr_hom _ _ := S.arrow.tr_hom ..
  tr_inv _ _ := S.arrow.tr_inv ..
  fst x := ⟨_, (S.isLamp_grade x.isLamp).1⟩
  ker x := ⟨_, (S.isLamp_grade x.isLamp).2⟩
  arr_fst := S.arrow.arr_fst
  arr_ker := S.arrow.arr_ker

private theorem boundLamp : S.lampArrow.Bounds where
  arr_top x f := S.arrow.anti_left (S.arr_anchor f 1) x.le_one
  arr_bot y f := S.arrow.mono_right (S.origin f) y.nonneg

private theorem gradeLamp : S.lampArrow.Grading (fun _ => rk) where
  split x := by
    simp only [Lamp.rk_eq, S.rk_zero, sub_zero]
    exact S.grading.split x.val
  swap x := by
    simp only [Lamp.rk_eq, S.rk_zero, sub_zero]
    exact S.grading.swap x.val
  assoc x := by
    simp only [Lamp.rk_eq, S.rk_zero, sub_zero]
    exact S.grading.assoc x.val

theorem indicatorProof [Bridge] : IndicatorTheorem where
  realize S _ := by
    obtain ⟨D, _, _, _, F, e, dense, test, len⟩ :=
      Bridge.realize S.lampArrow S.boundLamp S.gradeLamp
    let r X u := (e X u).val
    have range X : Set.range (r X) = {x | IsLamp x} := by
      ext x
      exact ⟨by rintro ⟨u,rfl⟩; exact (e X u).isLamp,
        fun h => ⟨(e X).symm ⟨x,h⟩, by dsimp [r]; rw [OrderIso.apply_symm_apply]⟩⟩
    obtain ⟨l, hl⟩ := exists_lens zero_le_one F r test
      (by simpa [r, Lamp.rk_eq, S.rk_zero] using len)
      (by simp [r]) (by simp [r, anchor])
      (by simp [r]) (by simp [r])
      (fun X Y u => by rw [range]; exact (S.isLamp_grade (e _ u).isLamp).1)
      (fun X Y u => by rw [range]; exact (S.isLamp_grade (e _ u).isLamp).2)
    have k X : l.read (X := X) = r X := funext (hl X)
    exact ⟨⟨D, F, dense, l, fun _ => by simp only [k, range, char], fun _ => by simp only [k, range]⟩⟩

end OAI.NumberTheory.Langlands.Arrows.Scene
