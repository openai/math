module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.InternalDetector

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Growth bounds and small returns
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

namespace InternalDetector

omit [Tangent.Current] in
private lemma jump_bound : ∀ᵂ M, ∀ {X : InternalSystem} {s S v}, Availability.Stage S X s v →
    ∀ p, ☆(‖X.X.place (⬡(v p)).y‖) ≤ S.breeze := by
  eventually M =>
  intro X s S v c p
  let u := v p
  have j : RightJump X s p.aut u := c.jump p
  have e (i : ★(X.i)) : cnorm ☆(X.X.place u.y i) ≤ S.breeze := by
    obtain ⟨x,hx⟩ := c.place i
    refine le_trans ?_ (c.good.bound x.prop p)
    unfold RightJump at j
    have hx' : (x : ★ℂ) = _ := hx
    transfer [hx',j]
    rw [hx', ← j.1]
    exact congr_arg norm ((u.spec _).symm.trans (DFunLike.congr_fun j.2.1 _)) |>.le
  transfer +zeta [e]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr e

lemma bulk : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ v : Jump X, Y.bulk (Y.landing (w.give v)) ≤ (2 + ☆(‖X.X.place v.y‖)) ^ d := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩ v
  transfer [h]
  let := w.dec
  obtain ⟨_,e,b⟩ := h.boundedDetector.bulk
  rw [Nat.cast_id] at e
  exact (b v.y).trans (pow_le_pow_right₀ (by linarith [norm_nonneg (X.X.place v.y)]) e)

lemma soft : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v}, Availability.Stage S X s v → ∀ p, S.Soft (Y.bulk (Y.landing (w.give (v p)))) := by
  eventually M =>
  intro X n Y w m d s h S v c p
  have hb : Huge S.breeze := (c.good.k.rpow_of_st (c.good.α_pos.trans c.good.αγ)).exp
  have hj : S.Soft ☆(‖X.X.place (⬡(v p)).y‖) := ⟨1, (‡jump_bound c p).trans (pow_one _).symm.le⟩
  exact (((Poly.ofNat hb 2).add hj hb).pow (by transfer; positivity) d hb).of_le
    (‡bulk h (v p))

omit [Tangent.Current] in
private lemma logs (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ (2+x)^d) :
    Real.log (2+y) ≤ (d+2 : ℝ) * Real.log (2+x) := by
  rw [show (d:ℝ) + 2 = ((d+2:ℕ):ℝ) by simp, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  rw [pow_add]
  have h1 : 1 ≤ (2+x)^d := one_le_pow₀ (by linarith)
  have h2 : 4 ≤ (2+x)^2 := by nlinarith
  nlinarith

lemma low : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S : Scale}, S.Good → ∀ v : Jump X, LowJump X S.k v →
      Y.ReturnEstimates S (Y.landing (w.give v)) := by
  eventually M =>
  intro X n Y w m d s h S c v hv
  apply (((Subpower.natCast c.k d).add (.ofNat c.k 2) c.k).mul hv (by positivity) c.k).of_le
  have b := ‡bulk h v
  transfer [b]
  apply logs _ (norm_nonneg _) _ b
  unfold HodgeEstimate.bulkAt HodgeMetric.bulk HodgeMetric.size HodgeMetric.mass
  positivity
