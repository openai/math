module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strips
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarTitsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Enamel
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Generic identity transport via one place and all dilations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open _root_.Filter

variable [HaveSun] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S}
    {v : ∀ i, (R i).Place} {w : S.Place}
    {A C : ∀ i, Row (R i).B} {B D : Row S.B}
    [∀ i, Full (R i)] [Full S]

/-- The whole specialized ray is transported locally. -/
def Rays (br : PlaceBridge p v w) (q : RowBridge p A B)
    (x : ∀ i, (R i).generic (A i)) (y : S.generic B) : Prop :=
  ∀ t : ℝ, 0 < t → br.Loc q
    (fun i => (v i).canSun (dilate t (x i))) (w.canSun (dilate t y))

variable [Carry.Enamel]

omit [Full S] in
lemma place (br : PlaceBridge p v w) (q : RowBridge p A B)
    {x : ∀ i, (v i).system (A i)} (hx : Frost U x) :
    ∃ y, w.sections.Good y ∧ br.Placed q x y :=
  br.place_from_frost q (SampleAPI.sample br)
    (by intro _ _ _ _ _ _ h; exact h.tendsto_dist) hx

variable {br : PlaceBridge p v w} {q : RowBridge p A B} {d : RowBridge p C D}
    {x x' : ∀ i, (R i).generic (A i)} {y y' : S.generic B}

lemma Rays.act (hx : br.Rays q x y) {g : ∀ i, (A i).Iso (C i)} {h : B.Iso D}
    (hk : q.Akin d g h) :
    br.Rays d (fun i => (R i).generic.act (g i) (x i)) (S.generic.act h y) := by
  intro t ht
  simp_rw [← LMS.act_dilate,LMS.Solar.map_act]
  exact (hx t ht).act hk

lemma Rays.mul (hx : br.Rays q x y)
    {u : ∀ i, (R i).generic (C i)} {z : S.generic D} (hu : br.Rays d u z) :
    br.Rays (q.prod d) (fun i => (R i).generic.mul (x i) (u i)) (S.generic.mul y z) := by
  intro t ht
  simp_rw [← LMS.mul_dilate,LMS.Solar.map_mul]
  exact (hx t ht).mul (hu t ht)

lemma Rays.agree
    (hx : br.Rays q x y) (hx' : br.Rays q x' y') (h : ∀ᶠ i in U.f, x i = x' i) :
    y = y' := by
  rw [← dist_eq_zero]
  refine tendsto_nhds_unique_of_eventuallyEq (w.canSpec.tendsto_ratio y y')
    tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  change dist (w.canSun _) (w.canSun _) / t = 0
  rw [(hx t ht).agree (hx' t ht) (h.mono fun i hi => by rw [hi]),dist_self,zero_div]

lemma sun_drawing (br : PlaceBridge p v w)
    (d : q.Drawing x y) :
    br.Placed q (fun i => (v i).canSun (x i)) (w.canSun y) := by
  obtain ⟨z,_,hz⟩ := br.place q (d.frost v)
  have hy : w.canSun y ≤ z := by
    rw [w.sun_le_iff]
    intro a b hab
    have hf := br.loc_grow q hab (fun i =>
      (v i).canSpec.sp a b (A i).bdl (((A i).toScore (x i)).ge b))
    rw [LimitSpecAPI.tight br _ w.canSpec q (d.levels b) (d.tight b)] at hf
    refine hf.mono (hz.loc.sup ((br.loc_zero q).shift a)) ?_
    exact Eventually.of_forall fun i =>
      ((v i).sun_le_iff _ _).mp le_rfl a b hab
  have hr : rk z = rk (w.canSun y) := by
    refine tendsto_nhds_unique_of_eventuallyEq hz.loc.tendsto_rk tendsto_const_nhds ?_
    exact Eventually.of_forall fun i => by simp only [LMS.Solar.rk_map,d.rank i]
  rwa [eq_of_le_of_rk_ge hy hr.le]

lemma sun_dilate (br : PlaceBridge p v w) (d : q.Drawing x y) {t : ℝ} (ht : 0 ≤ t) :
    br.Placed q (fun i => (v i).canSun (dilate t (x i))) (w.canSun (dilate t y)) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp_rw [zero_dilate,LMS.Solar.map_zero]
    refine ⟨br.loc_zero q,?_⟩
    intro _ s
    simp_rw [LMS.Sections.rep_zero_exact]
    exact s.reaches_zero q
  · exact br.sun_drawing (d.dilate ht)

lemma rays (br : PlaceBridge p v w)
    (d : q.Drawing x y) : br.Rays q x y :=
  fun _ ht => (br.sun_drawing (d.dilate ht)).loc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
