module

public import OAI.AlgebraicGeometry.ZilberPink.Period.PairPlace
public import OAI.AlgebraicGeometry.ZilberPink.Period.FormPair
public import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound
public import OAI.AlgebraicGeometry.ZilberPink.Period.ScalarCoordinate
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost

/-!
# Pairs preserve goodness
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

namespace AffineSystem
variable {i j k : FI} (A : AffineSystem i) (B : AffineSystem j) (e : k ≃ (i ⊕ j))
local notation "l" => ProductSystem.left (duo A.H B.H)
local notation "r" => ProductSystem.right (duo A.H B.H)

lemma pair_fiber (s) :
    ((A.pair B e).V.fiber s) = (A.V.fiber ((l).lift s)).sum (B.V.fiber ((r).lift s)) := rfl

lemma pair_tr (s t g) :
    (A.pair B e).V.tr s t g = glSum
      (A.V.tr ((l).lift s) ((l).lift t) ((l).sendLift s t g),
       B.V.tr ((r).lift s) ((r).lift t) ((r).sendLift s t g)) := rfl

variable {A B}

lemma pair_degree {L : ℕ} (a : A.ω.degree L) (b : B.ω.degree L) :
    (A.pair B e).ω.degree L := a.pair b e

lemma HasTate.pair_left (t : A.HasTate) :
    (A.pair B e).HasTate := by
  obtain ⟨u,h,q⟩ := t
  refine ⟨.inl u, ?_, ?_⟩
  · intro s v
    erw [pair_fiber, MHS.sum_action, glSum_val]
    exact (h _ v).inl _
  · intro s w g
    have v := q _ _ ((l).sendLift s w g)
    erw [(l).chi_sendLift] at v
    erw [pair_tr, glSum_val]
    exact v.inl _

lemma HasTate.pair_right (t : B.HasTate) :
    (A.pair B e).HasTate := by
  obtain ⟨u,h,q⟩ := t
  refine ⟨.inr u, ?_, ?_⟩
  · intro s v
    erw [pair_fiber, MHS.sum_action, glSum_val]
    exact (h _ v).inr _
  · intro s w g
    have v := q _ _ ((r).sendLift s w g)
    erw [(r).chi_sendLift] at v
    erw [pair_tr, glSum_val]
    exact v.inr _

private lemma cost_mono {c d : ℕ} (h : c ≤ d)
    {u v : ℝ} (hu : 0 ≤ u) (t : u ≤ v) :
    (2+u)^c ≤ (2+v)^d :=
  (pow_le_pow_left₀ (by linarith) (by linarith : 2+u ≤ 2+v) c).trans
    (pow_le_pow_right₀ (by linarith) h)

private lemma growth (ha : A.Good) (hb : B.Good)
    (p : A.patch × B.patch) (x) (hx : x ∈ (A.pair B e).U p) :
    biSize ((A.pair B e).P p x) ≤ (2+‖x‖)^(max A.bud B.bud) := by
  erw [pair_P]
  exact biSize_sum_le
    ((ha.growth p.1 (cutL e x) hx.1).trans
      (cost_mono (le_max_left ..) (norm_nonneg _) (norm_cutL ..)))
    ((hb.growth p.2 (cutR e x) hx.2).trans
      (cost_mono (le_max_right ..) (norm_nonneg _) (norm_cutR ..)))

lemma Good.pair (ha : A.Good) (hb : B.Good) (e : k ≃ (i ⊕ j)) :
    (A.pair B e).Good where
  adjoin := pair_adjoin e ha hb
  four := (ha.four.pull l).sum (hb.four.pull r)
  W s p := sum_W_std (ha.W ((l).lift s) p) (hb.W ((r).lift s) p)
  F s := sum_F_push (ha.F ((l).lift s)) (hb.F ((r).lift s))
  weight := inScale_sum ha.weight hb.weight
  grade := inScale_sum ha.grade hb.grade
  sound := sound_sum (ha.sound.pull l) (hb.sound.pull r)
  coeff := (ha.coeff.mono (l).le).pair (hb.coeff.mono (r).le) e
  gives := (ha.gives.pull ha.sound l).pair (hb.gives.pull hb.sound r)
    (ha.sound.pull l) (hb.sound.pull r) e
  adapted := ha.adapted.pair hb.adapted e
  finite := by
    let := ha.finite
    let := hb.finite
    exact inferInstanceAs (Finite (A.patch × B.patch))
  cover := pair_cover e ha hb
  sa := pair_sa e ha hb
  isOpen := pair_isOpen e ha hb
  preconnected := pair_preconnected e ha hb
  section_lift := pair_section_lift e ha hb
  continuousOn := pair_continuousOn e ha hb
  growth := AffineSystem.growth e ha hb

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
