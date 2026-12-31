module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.Pack
public import OAI.NumberTheory.Langlands.PrismPost
public import OAI.NumberTheory.Langlands.PrismChart
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Solar strips and specialization

Use the indicator presentation as the generic score chart and postcompose
its prism with the solar map. Thus dilation of a solar rectangle has the
consistency of prism strips. Reference cost matches by the defining ray
limits; invoke a prism lemma for the loss calculation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows.Scene

open Geometry.Langlands

variable {C : Ac.{0}} {S T : Scene C} {X : C}


theorem Solar.isSolar (R : S.Solar T) (X : C) : IsSolar 0 0 (R.app (X := X)) where
  norm x := by rw [← dist_eq_d₂, R.norm, dist_eq_d₂]
  map_shift := R.map_shift
  monotone := R.monotone

variable [S.IsCone] [RecognitionAPI.{0}] (g : S.Indicators)

theorem Indicators.isScoreChart (X : C) :
    IsScoreChart 0 (fun x : S.P X => (g.pack x).toScore) where
  le_iff := g.pack_le_pack
  map_base := congrArg Score2.toScore g.pack_zero
  map_shift x t := congrArg Score2.toScore (g.pack_shift x t)
  map_sup x y := congrArg Score2.toScore (g.pack_sup x y)
  map_inf x y := congrArg Score2.toScore (g.pack_inf x y)
  mass := ((Length.sb_top _ _).trans (g.len_gen X)).symm
  mean x := by rw [g.mean_pack, S.rk_zero, sub_zero]
  covers w u := ⟨dilate w (g.lens.read u), by rw [g.pack_dilate, g.pack_read]; rfl⟩

namespace Solar
variable (R : S.Solar T) (w : T.Windows)

/-- Prism of a solar map over an indicator realization. -/
def prism (R : S.Solar T) (g : S.Indicators) (X : C) :
    Prism (Sb (g.gen X)) (0 : T.P X) :=
  (g.isScoreChart X).prism.post (R.isSolar X)

theorem prism_sends (x : S.P X) :
    (R.prism g X).Sends (g.pack x) (R x) :=
  (((g.isScoreChart X).sandwich x).post (R.isSolar X)).sends

theorem prism_strip (u : Sb (g.gen X)) (a b : ℝ) :
    (R.prism g X).strip a b u = shift (R (dilate (b - a) (g.lens.read u))) a := by
  rcases le_or_gt b a with h | h
  · rw [← dilate_clamp, max_eq_right (sub_nonpos.mpr h), zero_dilate,
      (R.isSolar X).base, Prism.strip_le_case _ h]
  · have k := R.prism_sends g (dilate (b - a) (g.lens.read u))
    rw [g.pack_dilate, g.pack_read] at k
    rw [k.unique ((R.prism g X).sends_scale_ind u (sub_pos.mpr h)),
      Prism.shift_strip, zero_add, sub_add_cancel]

theorem J_eq_prism (x : S.P X) (y : T.P X) :
    R.J x y = (R.prism g X).J (g.pack x) y := by
  rw [J, Prism.J]
  congr 1
  funext s
  rw [← Score2.toScore_scale, ← g.pack_dilate, (R.prism_sends g _).send_eq,
    ← Score2.toScore_zero, ← Score2.dist_eq, ← g.pack_zero (X := X),
    g.dist_pack, ← dist_eq_d₂]

theorem read_sp_prism (u : Sb (g.gen X)) (a b : ℝ) :
    (w.lens a b).read (X := X) (R.sp g w u a b) = (R.prism g X).strip a b u := by
  have m : (R.prism g X).strip a b u ∈ Set.range ((w.lens a b).read (X := X)) := by
    rw [w.range_read]
    refine ⟨Prism.le_strip .., (Prism.strip_mono_right _ _ (le_max_right a b) _).trans ?_⟩
    exact Prism.strip_le _ (le_max_left ..) _
  rw [sp, ← R.prism_strip]
  exact Classical.epsilon_spec m

theorem sp_strict (u : Sb (g.gen X)) :
    Win.Strict (w.win X) (R.sp g w u) ((len g.D).sb u) where
  isSub {_ _ _ _} ac bd := by
    rw [← (w.lens _ _).read_le_read (X := X), w.read_push ac bd,
      R.read_sp_prism, R.read_sp_prism, anchor, Prism.sup_strip_left _ ac]
    exact Prism.strip_mono_right _ _ bd _
  pull {_ _ _} h k := by
    apply (w.lens _ _).read_injective (X := X)
    rw [w.read_pull le_rfl k, R.read_sp_prism, R.read_sp_prism, max_eq_right h]
    exact Prism.inf_strip_right _ h k _
  push {_ _ _} h _ := by
    apply (w.lens _ _).read_injective (X := X)
    rw [w.read_push h le_rfl, R.read_sp_prism, R.read_sp_prism]
    exact Prism.sup_strip_left _ h _ _
  len {a b} h := by
    rw [(w.lens a b).len_sb (X := X), R.read_sp_prism, Prism.rk_strip _ h,
      rk_shift, T.rk_zero, zero_add, mul_comm a, add_sub_cancel_left]
    rfl

/-- Estimate we require from the layer calculation for prism charges. -/
def RectLoss (R : S.Solar T) (g : S.Indicators) : Prop :=
  ∀ {X : C} (u : Sb (g.gen X)) {a b : ℝ}, a ≤ b →
    ∀ y : T.P X, shift 0 a ≤ y → y ≤ shift 0 b →
      (R.prism g X).J (.ind u) y =
        rk ((R.prism g X).strip a b u ⊓ y) - rk (shift (0 : T.P X) a) + a * rk u

theorem laws_of_rect (h : R.RectLoss g) : R.Laws g w where
  mass X := (R.isSolar X).mass
  strict := R.sp_strict g w
  natural {X Y} f {u v} k a b := by
    refine ((w.lens a b).test f ..).mpr ?_
    rw [R.read_sp_prism, R.read_sp_prism]
    rcases le_or_gt b a with e | e
    · rw [Prism.strip_le_case _ e, Prism.strip_le_case _ e]
      exact T.arr_anchor ..
    · rw [R.prism_strip, R.prism_strip]
      exact T.arr_shift _ (R.map_arr (IsCone.arr_dilate (sub_pos.mpr e)
        ((g.lens.test ..).mp k)))
  move_sp {X} u s a b := by
    apply (w.lens _ _).read_injective (X := X)
    rw [w.read_move, R.read_sp_prism, R.read_sp_prism, Prism.shift_strip]
  read_sp u a b := by rw [R.read_sp_prism, R.prism_strip]
  loss {X} u {a b} z := by
    have eq : (R.prism g X).strip a b u = (R.prism g X).strip a (max a b) u := by
      rcases le_total a b with e | e
      · rw [max_eq_right e]
      · rw [max_eq_left e, Prism.strip_le_case _ e, Prism.strip_self]
    rw [R.J_eq_prism g, g.pack_read, Score2.toScore_ind,
      (w.lens _ _).len_sb (X := X), Lens.read_inf, R.read_sp_prism, eq,
      h u (le_max_left a b) _ ((w.lens _ _).anchor_le_read z)
        ((w.lens _ _).read_le_anchor z),
      rk_shift, T.rk_zero, zero_add, mul_comm a (BT.mass _)]
    rfl

end Solar
end OAI.NumberTheory.Langlands.Arrows.Scene
