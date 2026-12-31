module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowLink
import OAI.NumberTheory.Langlands.PrismWide
import OAI.NumberTheory.Langlands.PrismScore

/-!
# Specialization formula

Compare P1 `amb:flagproduct`, `calculus:specialize`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet

open Set Arith Arith.Place

variable {R : Arith} [LengthComplete R.G] [Complete R]
    {v : R.Place} (s : Specialization v) [s.Good]

/-- Specialization of a bounded flag by join in the window.

Use D = all of [a,b], or for a finite flag, its actual scores. -/
theorem send_dictionary (B : R.Bundle) {F : Score B.Cut}
    {a b : ℝ} (h : F.InRange a b) (hab : a ≤ b)
    {D : Set ℝ} (sub : D ⊆ Icc a b)
    (cover : ∀ t ∈ Icc a b, F.ge t ≠ ⊥ → ∃ u ∈ D, t ≤ u ∧ F.ge t = F.ge u) :
    ∃ U, v.grow a b B U = (s.prism B).send F ∧
      IsLUB ((fun t => (v.slide a t a b B.obj).push (s.sp a t B (F.ge t))) '' D) U := by
  let P := s.prism B
  let x := P.send F
  let piece (t : ℝ) := (v.slide a t a b B.obj).push (s.sp a t B (F.ge t))
  have hx : P.Sends F x := P.sends_bounded ⟨_, _, h⟩
  have lo := (hx.bounds h).1
  have hi := (hx.bounds h).2
  let U := (v.proj a b B.obj).push (x.part b)
  have hU : v.grow a b B U = x := by
    unfold U
    rw [v.grow_push_part _ _ _ _ hi, min_eq_left hab, Lat.scalarLat_eq, sup_eq_left.mpr lo]
  have hp (t) (ht : t ∈ D) :
      v.grow a b B (piece t) = P.strip a t (F.ge t) := by
    unfold piece P
    rw [v.grow_prefix_slide (sub ht).1 (sub ht).2, s.strip_prism B (sub ht).1]
    rfl
  refine ⟨U, hU, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    change piece t ≤ U
    apply (v.grow_le_grow _ _ _ _ _).mp
    rw [hp _ ht, hU]
    exact hx.strip_le_of_lower lo le_rfl
  · intro V hV
    apply (v.grow_le_grow _ _ _ _ _).mp
    rw [hU]
    apply (hx.wide h hab le_rfl).2
    rintro _ ⟨t, ht, rfl⟩
    have w : t - (b - a) ≤ a := by linarith [ht.2]
    refine (P.strip_mono_left w _ _).trans ?_
    by_cases bot : F.ge t = ⊥
    · rw [bot, P.strip_bot]
      simpa only [min_eq_left hab, Lat.scalarLat_eq] using v.grow_lower a b B V
    obtain ⟨u, hu, htu, he⟩ := cover t ht bot
    refine (P.strip_mono_right a htu _).trans ?_
    rw [he, ← hp _ hu, v.grow_le_grow]
    exact hV ⟨u, hu, rfl⟩

/-- Also, contractive on bounded flags. -/
theorem send_contractive (B : R.Bundle) {F G : Score B.Cut}
    (hf : F.Bounded) (hg : G.Bounded) :
    dist ((s.prism B).send F) ((s.prism B).send G) ≤ F.d2 G := by
  rw [dist_eq_d₂]
  exact ((s.prism B).sends_bounded hf).d₂_le ((s.prism B).sends_bounded hg)

/-- Thus `app` agrees with this formula on bounded flags. -/
theorem app_dictionary [LMS.CompletionTheory.{0}]
    {A : Row R.B} (x : R.generic A) (hb : (A.toScore x).toScore.Bounded) :
    s.app x = ((s.prism A.bdl).send (A.toScore x).toScore).pt :=
  congrArg Weight.val ((s.sends_app x).unique
    (((s.prism A.bdl).sends_bounded hb).post (v.totalSolar A)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet
