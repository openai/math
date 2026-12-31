module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Award.RetentionAPI
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.NumberTheory.Langlands.EN.GeoUL.RepAt.Fixed
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.ReadLine

/-! # Full metric ultralimits in retention

P1 fixed:retention. Along a passage with transported place we can also
take the metric limit of the state cones. This allows varying the
finite-alphabet source geometries. To use the exact-marginal
technique, represent each limit state by states of exactly the same
norm; then with these representatives we have full transport of
the printed flags (including every closed level cut). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Award

open EN Lab Arith Carry _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
  {G : Geo finiteKit} {A : Lab finiteKit} {Gs : I → Geo finiteKit}

/-- Unscaled metric ultralimit. -/
def oneScale : ULScale I := ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos⟩

private theorem D_one (i : I) : oneScale.D i = 1 := by simp [ULScale.D, oneScale]

theorem metric_limit [UltraResults] (U : UFrame I)
    [∀ i, IsCone (Gs i)] [∀ i, Split (Gs i)] [∀ i, Control (Gs i)]
    (hr : ∀ i, HasRate (Gs i) 1) :
    ∃ G : Geo finiteKit, IsCone G ∧ Split G ∧ Control G ∧ HasRate G 1 ∧
      Nonempty (GeoUL U.fixedLens oneScale Gs G) := by
  have h (i : I) (A : Lab finiteKit) : rate (Gs i) (U.fixedLens.seq A i) / oneScale.R i =
      1 * Real.log (Nat.card A) :=
    (div_one _).trans (hr i A)
  obtain ⟨G, ⟨L⟩⟩ := UltraResults.geo U.fixedLens oneScale Gs
    (fun A => ⟨_, .of_forall fun i => (h i A).le⟩)
  exact ⟨G, L.cone, L.split, L.control,
    fun A => tendsto_nhds_unique (L.rate A)
      (tendsto_const_nhds.congr fun i => (h i A).symm), ⟨L⟩⟩

private theorem degenerate [Subsingleton A] (x : State G A) : x = 0 := by
  have e : Gate.swap A A = .refl _ :=
    Gate.ext fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h := push_swap x (0 : State G A)
  rw [e, push_refl] at h
  exact (tens_inj.mp h).1

private theorem adjust [IsCone G] [Nontrivial A] (hr : HasRate G 1)
    (x : State G A) (d : ℝ) (hd : 0 ≤ d) :
    ∃ y : State G A, dist y 0 = d ∧ dist y x = |d - dist x 0| := by
  by_cases hx : x = 0
  · have h : 0 < √(rate G A) := by
      rw [hr A, one_mul]
      refine Real.sqrt_pos.2 (Real.log_pos ?_)
      exact_mod_cast (show 1 < Nat.card A from Finite.one_lt_card)
    have e : dist (anchor G A (d / √(rate G A))) 0 = d := by
      rw [dist_anchor_zero, abs_of_nonneg (div_nonneg hd h.le), div_mul_cancel₀ _ h.ne']
    exact ⟨_, e, by rw [hx, e, dist_self, sub_zero, abs_of_nonneg hd]⟩
  · have h : 0 < dist x 0 := dist_pos.mpr hx
    have h' := div_nonneg hd h.le
    refine ⟨dilate (d / dist x 0) x, ?_, ?_⟩
    · rw [dist_dilate_zero x h', div_mul_cancel₀ _ h.ne']
    · rw [dist_dilate_self x h']
      nth_rw 2 [← abs_of_pos h]
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul]

variable (L : GeoUL U.fixedLens oneScale Gs G)

private theorem tendsto_dist {s t} {x y : State G A}
    (hx : L.Rep s x) (hy : L.Rep t y) :
    Tendsto (fun i => dist (s i) (t i)) U.f (𝓝 (dist x y)) := by
  simpa only [D_one, div_one] using hx.dist hy

variable [∀ i, IsCone (Gs i)]

theorem exact_representative (hr : ∀ i, HasRate (Gs i) 1) (x : State G A) :
    ∃ s : ∀ i, State (Gs i) A, L.Rep s x ∧ ∀ i, dist (s i) 0 = dist x 0 := by
  cases subsingleton_or_nontrivial A with
  | inl _ =>
    rw [degenerate x]
    exact ⟨_, L.zero A, fun i => by simp⟩
  | inr _ =>
    obtain ⟨s, hx⟩ := L.exists_rep x
    choose t he ht using fun i => adjust (hr i) (s i) (dist x 0) dist_nonneg
    refine ⟨t, hx.rep_iff.mpr ?_, he⟩
    have h := ((tendsto_dist L hx (L.zero A)).const_sub (dist x 0)).abs
    simpa only [D_one, div_one, ht, sub_self, abs_zero] using h

/-- Retain the full metric ultralimit. -/
theorem varying [HaveSun] [Enamel]
    {R : Arith} {V : I → Arith} {p : Passage U V R} [∀ i, Full (V i)] [Full R]
    {F : ∀ i, Regs finiteKit.groupoid (V i)} {F' : Regs finiteKit.groupoid R}
    (hr : ∀ i, HasRate (Gs i) 1)
    (D : ∀ i, Award (Gs i) (F i)) (j : Junction p F F')
    {v : ∀ i, (V i).Place} {w : R.Place} (br : PlaceBridge p v w) :
    ∃ E : Award G F', ∀ A s (x : State G A),
      L.Rep s x ∧ (∀ i, dist (s i) 0 = dist x 0) →
        (j.row A).Drawing (fun i => (D i).pic (s i)) (E.pic x) := by
  refine cross D j _ (fun _ x => exact_representative L hr x)
    ?_ ?_ (fun h => h.2) (fun hx hy => tendsto_dist L hx.1 hy.1) br
  · rintro _ _ e s x ⟨hx, hs⟩
    exact ⟨hx.push_const e, fun i => by rw [dist_push_zero, dist_push_zero, hs]⟩
  · rintro _ _ s t x y ⟨hx, hs⟩ ⟨hy, ht⟩
    refine ⟨hx.tens hy, fun i => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
    rw [dist_tens_zero_sq, dist_tens_zero_sq, hs, ht]

omit [∀ i, IsCone (Gs i)] in
theorem exact_tag (hr : ∀ i, HasRate (Gs i) 1) (hr' : HasRate G 1)
    {B : Lab finiteKit} (p : Piece A B) :
    L.Rep (fun i => tag (Gs i) p) (tag G p) ∧
    ∀ i, dist (tag (Gs i) p) 0 = dist (tag G p) 0 := by
  have h := L.anchor B (ts := fun _ => 1) (t := 1) (by simp [oneScale])
  refine ⟨(h.tens (L.zero _)).push_const p.coord.symm, ?_⟩
  intro i
  rw [dist_tag_zero, dist_tag_zero, hr i B, hr' B]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Award
