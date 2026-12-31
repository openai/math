module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.Static
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Increment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.PrismGeo
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampPush
import OAI.ArithmeticGeometry.Langlands.ArithmeticIntersections.SatMonoSp

/-!
# Restriction compatibility of static ramps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.Fits

open Arith Mixed

variable {p : Nat.Primes} {R : Arith} {s : Spindle R} {L : Belt p s} {a : Params p}

lemma sat (h : L.Fits a) : L.inc.SatMono :=
  ⟨h.monic, h.saturated⟩

variable {A} (hs : s.Valid A Set.univ 1) (h : L.Fits a)
include hs h

lemma profile_good {k} (hk : a.Allowed k) : (L.profile k).Good where
  anti := h.level_anti hs k
  affine := by
    refine ⟨-L.b.r.b * L.b.r.area, fun u hu => ?_⟩
    change R.rank (L.level k u).obj = L.b.mass + _
    rw [h.level_rank hs hk hu, Blade.mass]
    ring

variable [Full R] [HaveCanSpec] (v : R.Place) {k : ℤ} {t : ℝ}

/-- Pushing from the belt recovers the blade. -/
lemma push_profile (hk : a.Allowed k) (ht : 0 ≤ t) :
    ((v.reduce 0 t).map L.inc).push ((L.profile k).win v t) =
      ((L.b.target s).ramp k (L.b.color k)).win v t := by
  apply (h.profile_good hs hk).push_win ((Blade.target_good hs h.blade).ramp ..) L.inc ht
  intro u hu
  rw [v.canSpec.push_sp_sat _ _ L.X (L.b.Q s) h.sat]
  refine congrArg _ ?_
  change L.arrow.push (L.arrow.pull (L.b.level s k u)) = L.b.level s k u
  rw [Mor.push_pull, inf_eq_left.mpr (h.le_range hs hk ⟨hu.1.le, hu.2⟩)]

lemma pull_target (hk : a.Allowed k) (ht : 0 ≤ t) :
    ((v.reduce 0 t).map L.inc).pull (((L.b.target s).ramp k (L.b.color k)).win v t) =
      (L.profile k).win v t := by
  rw [← h.push_profile hs v hk ht, (h.sat.reduce_monic ..).pull_push]

variable [LMS.RevalueAPI.{0}] [EvalRank] {v}
  (e : v.Eval) (hx : 0 < L.X.rank)

lemma rank_static (hk : a.Allowed k) (ht : 0 ≤ t) :
    rk (L.static e hx k t) = t * L.b.mass / L.X.rank :=
  (h.profile_good hs hk).rank e hx ht

lemma static_ray (hk : a.Allowed k) : IsGeoRay (L.static e hx k) := by
  have : RankCC (e.system (L.X.row hx)) := BTMetric.rankCC _
  exact ((v.canSpec.prismEval e (L.X.row hx)).isGeoRay
    (fun _ ht => (h.profile_good hs hk).sends_eval e hx ht)).val

lemma continuousOn_static (hk : a.Allowed k) : ContinuousOn (L.static e hx k) (Set.Ici 0) := by
  apply LipschitzOnWith.continuousOn
    (K := nndist (L.static e hx k 1) (L.static e hx k 0))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx' y hy
  rw [h.static_ray hs e hx hk hx' hy, Real.dist_eq, coe_nndist, mul_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt.Fits
