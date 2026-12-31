module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates.Orientation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Easel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Changing apartment coordinates: digits, profiles and tests

Companion for Measurements W, K.

Apartment reversal commutes with passage from the untilted projections to
the Witt ones by `ghost_proj` and joint injectivity, hence with the profile
and test constructions (reflecting the depth request too).
Under `DigitLaws`.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates

open DigitRing Glass Zoom Film

variable [DigitLaws] {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
    (S : Spectrum p holds) (t : ℝ) (a : Apt N)
    {O : Type} [CommRing O] (b : Frame O)

theorem digitCuts_swap (c) :
    (S.digitCuts t a.swap).proj (revCell c) = (S.digitCuts t a).proj c := by
  refine AddMonoidHom.ext fun x => ?_
  apply ghost_ext
  intro i
  rw [(S.cutData t _).ghost_proj, (S.cutData t _).ghost_proj, ← revCell_dilate]
  exact DFunLike.congr_fun (proj_swap S t a _) _

theorem glass_swap (c) :
    (cuts S t a.swap b).proj (revCell c) = (cuts S t a b).proj c := by
  refine AddMonoidHom.ext fun z => Cup.ext b fun i => ?_
  rw [cuts_part, cuts_part]
  exact DFunLike.congr_fun (digitCuts_swap S t a c) _

theorem digitCuts_axial (a' : Apt N) {v : Plane} (h : v.re = 0) (r s) :
    (S.digitCuts t a).proj (band v r s) = (S.digitCuts t a').proj (band v r s) := by
  unfold band high low
  apply match_inf <;> ext x <;> apply S.digitProj_half_eq <;> simp [Apt.site, h]

/-- For axial bands one has independence even of apartment, from `Glass.shared`. -/
theorem glass_axial (a' : Apt N) {v : Plane} (h : v.re = 0) (r s) :
    (cuts S t a b).proj (band v r s) = (cuts S t a' b).proj (band v r s) := by
  unfold band high
  apply match_inf <;> apply shared <;> simp [Apt.site, h]

lemma digitProfile_swap (k) (w : DigitRing p (S.A t)) (q) :
    S.digitProfile a.swap k w (flipX q) = S.digitProfile a k w q := by
  unfold Spectrum.digitProfile
  rw [DigitCutData.digitProfile_def, DigitCutData.digitProfile_def,
    ← revCell_involutive.surjective.iSup_comp]
  refine iSup_congr fun c => ?_
  simp only [mem_revCell, flipX_flipX, show (S.cutData t a.swap).digitCuts.proj (revCell c)
    = (S.cutData t a).digitCuts.proj c from digitCuts_swap S t a c]

variable {X : Type} [Finite X] (x : L → X)

lemma capacity_swap (q) :
    S.capacity a.swap t x (flipX q) = S.capacity a t x q := by
  have e : S.Offers a.swap t x (flipX q) = S.Offers a t x q := by
    funext w r
    unfold Spectrum.Offers
    rw [digitProfile_swap]
  rw [Spectrum.capacity_def, Spectrum.capacity_def, e]

theorem profile_swap (r q) :
    S.profile a.swap t x r (flipX q) = S.profile a t x r q := by
  rw [Spectrum.profile, capacity_swap, Spectrum.profile]

lemma accepts_swap (r f) :
    S.Accepts a.swap t x r (f ∘ flipX) ↔ S.Accepts a t x r f := by
  unfold Spectrum.Accepts
  refine and_congr_right fun _ => ?_
  rw [flipX.surjective.forall]
  simp [flipX_flipX, profile_swap]

theorem test_swap [VerticalSystem] [Nontrivial N] (c : LocalScene p N)
    (r : Reading p X) (f : Plane → ℝ) :
    c.test a.swap t r (f ∘ flipX) = c.test a t r f := by
  simp only [LocalScene.test_def, accepts_swap]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates
