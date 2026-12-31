module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIterFix
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# A continuous dial

Finite dimensional implicit steering, for use in `Prescribe`. Includes
a little vocabulary (`CvStep`) of secants.

`Dial.select`: prescribe outputs with continuous input adjustments, locally
O(residual). Near every "regular" point: meaning we have strict derivative
control in just enough directions for surjectivity. We need continuity on a
neighborhood but need *not* have differentiability, even at the point itself.

Strategy:
* A persistent approximate control test, witnessed locally on regular points.
* Glue the controls continuously (convexity by taking two steps).
* Contract to realize the prescriptions.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

/-- From a to b, on positive infinitesimal scale d; limiting direction v at x. -/
structure CvStep (d : ℋ ℝ) (a b : ℋ E) (x v : E) : Prop where
  tiny : Cv d 0
  pos : Ev (0 < d)
  left : Cv a x
  slope : Cv (d⁻¹ • (b-a)) v

namespace CvStep
variable {d : ℋ ℝ} {a b c : ℋ E} {x v : E}

theorem right (s : CvStep d a b x v) : Cv b x := by
  have r := Cv.congr_ev (s.tiny.smul s.slope) (s.pos.mono fun h => smul_inv_smul₀ h.ne' _)
  simpa using r.add s.left

theorem line (td : Cv d 0) (pos : Ev (0 < d)) (ha : Cv a x) (vel : Cv b v) :
    CvStep d a (a + d • b) x v := by
  refine ⟨td, pos, ha, vel.congr_ev ?_⟩
  evt [pos]; rw [add_sub_cancel_left, inv_smul_smul₀ pos.ne']

theorem move (s : CvStep d a b x v) (h : Cv (d⁻¹ • (c-b)) 0) : CvStep d a c x v where
  tiny := s.tiny
  pos := s.pos
  left := s.left
  slope := by simpa only [← smul_add, sub_add_sub_cancel, zero_add] using h.add s.slope

theorem diff (s : CvStep d a b x v) (t : CvStep d a c x v) :
    Cv (d⁻¹ • (b-c)) 0 := by
  simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self] using s.slope.sub t.slope

theorem mul (s : CvStep d a b x v) {r : ℝ} (rpos : 0 < r) :
    CvStep (d*r) a b x (r⁻¹ • v) where
  tiny := by simpa using s.tiny.mul_const r
  pos := s.pos.mono fun h => mul_pos h rpos
  left := s.left
  slope := by simpa only [mul_inv_rev, mul_smul] using s.slope.const_smul r⁻¹

end CvStep

theorem small_smul {d : ℋ ℝ} {a : ℋ E} {b : ℋ F} {C : ℝ}
    (h : Cv (d • a) 0) (hb : Ev (‖b‖ ≤ C * ‖a‖)) : Cv (d • b) 0 := by
  have z : Cv (C * ‖d • a‖) 0 := by simpa using h.norm.const_mul C
  refine squeeze_zero_norm' ?_ z
  evt [hb]
  rw [norm_smul, norm_smul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end

namespace Dial
variable {m : E → F} {x : E}

@[expose] public section

/-- Strict directional derivative condition for having T as a right inverse. -/
def RightAt (m : E → F) (x : E) (T : F →L[ℝ] E) : Prop :=
  ∀ {a b : ℋ E} {d : ℋ ℝ} {v : F},
    CvStep d a b x (T v) → Cv (d⁻¹ • (m b - m a)) v

/-- Near x, dial inputs continuously so as to reach targets exactly.
Adjustments are O(residual). -/
def Adjusts (m : E → F) (g : E × F → E) (x : E) : Prop :=
  ∃ C : ℝ, ∀ᶠ p in 𝓝 (x, m x), ContinuousAt g p ∧
    m (g p) = p.2 ∧ ‖g p - p.1‖ ≤ C * ‖p.2 - m p.1‖

/-- If already accurate to first order, adjustment doesn't change the step direction. -/
theorem Adjusts.step {g : E × F → E} (hg : Adjusts m g x)
    {a b : ℋ E} {y : ℋ F} {d : ℋ ℝ} {v : E} {w : F}
    (s : CvStep d a b x v)
    (response : Cv (d⁻¹ • (m b - m a)) w)
    (target : CvStep d (m a) y (m x) w) :
    CvStep d a (g (b, y)) x v ∧ Ev (ContinuousAt g (b, y) ∧ m (g (b, y)) = y) := by
  obtain ⟨C, h⟩ := hg
  have e := Cv.ev (s.right.prodMk_nhds target.right) h
  refine ⟨s.move ?_, e.mono fun h => ⟨h.1, h.2.1⟩⟩
  exact small_smul (target.diff ⟨s.tiny, s.pos, target.left, response⟩)
    (e.mono fun h => h.2.2)

end

/-! ## Approximate control -/

private def Test (m : E → F) (a : E) (T : F →L[ℝ] E) (v : F) :=
  ‖m (a + T v) - m a - v‖ ≤ ‖v‖/2

private def Sound (m : E → F) (x : E) (T : F →L[ℝ] E) :=
  ∀ᶠ p in 𝓝 (x, T, (0:F)), Test m p.1 p.2.1 p.2.2

variable {T : F →L[ℝ] E}

private theorem sound_of_seq
    (h : ∀ (a : ℋ E) (S : ℋ (F →L[ℝ] E)) (v : ℋ F),
      Cv a x → Cv S T → Cv v 0 → Ev (Test m a S v)) :
    Sound m x T :=
  eventually_of_follows fun p hp => h p.1 p.2.1 p.2.2
    hp.fst_nhds hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds

private theorem Sound.seq (h : Sound m x T)
    {a : ℋ E} {S : ℋ (F →L[ℝ] E)} {v : ℋ F}
    (ha : Cv a x) (hs : Cv S T) (hv : Cv v 0) : Ev (Test m a S v) :=
  (ha.prodMk_nhds (hs.prodMk_nhds hv)).eventually h

private theorem RightAt.sound [ProperSpace F] (h : RightAt m x T) :
    Sound m x T := by
  apply sound_of_seq
  intro a S v ha hS hv
  by_cases h0 : Ev (v = 0)
  · evt [h0]
    simp only [Test, h0, map_zero, add_zero, sub_self, norm_zero, zero_div, le_refl]
  have hp : Ev (0 < ‖v‖) := (Ev.not_iff.mpr h0).mono fun h => norm_pos_iff.mpr h
  have vn : Ev (‖v‖⁻¹ • v ∈ Metric.closedBall (0:F) 1) := by
    evt [hp]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨v₀, -, hv₀⟩ := exists_cv_mem (isCompact_closedBall _ _) vn
  have hn : Cv ‖v‖ 0 := norm_zero (E := F) ▸ hv.norm
  have q := (h (.line hn hp ha (hS.clm_apply hv₀))).sub hv₀
  rw [sub_self] at q
  have r := q.norm.eventually_le_const (show ‖(0:F)‖ < 1/2 by norm_num)
  evt [hp, r]
  rw [← smul_sub, map_smul, smul_inv_smul₀ hp.ne', norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_one_div] at r
  exact r

-- To test pS + qT, step first along S, then along T.

private theorem test_convex {b : E} {v : F} {S T : F →L[ℝ] E} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1)
    (h₁ : Test m b S (p • v))
    (h₂ : Test m (b + S (p • v)) T (q • v)) :
    Test m b (p • S + q • T) v := by
  have vpq : p • v + q • v = v := by rw [← add_smul, h, one_smul]
  unfold Test at *
  have hsum := (norm_add_le _ _).trans (add_le_add h₂ h₁)
  rw [norm_smul q, norm_smul p, Real.norm_of_nonneg hq, Real.norm_of_nonneg hp,
    ← add_div, ← add_mul, add_comm q, h, one_mul,
    sub_add_sub_comm, sub_add_sub_cancel, add_comm (q • v), vpq] at hsum
  simpa only [map_smul, add_assoc, add_apply, smul_apply] using hsum

private theorem sound_convex (m : E → F) (x : E) :
    Convex ℝ {T | Sound m x T} := by
  intro S hS T hT p q hp hq h
  change Sound _ _ _ at hS hT
  apply sound_of_seq
  intro b U v hb hu hv
  -- Translate both controls by the small perturbation R.
  let R : ℋ (F →L[ℝ] E) := U - (p • S + q • T)
  have hr : Cv R 0 := by simpa using hu.sub_const (p • S + q • T)
  have s (A : F →L[ℝ] E) : Cv (R+A) A := by simpa using hr.add_const A
  have w (a : ℝ) : Cv (a • v) 0 := by simpa using hv.const_smul a
  have hb' := hb.add ((s S).clm_apply (w p))
  rw [map_zero, add_zero] at hb'
  evt [hS.seq hb (s S) (w p), hT.seq hb' (s T) (w q)] with h₁ h₂
  have ht := test_convex hp hq h h₁ h₂
  rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, h, one_smul, show
    R + (p • S + q • T) = U from sub_add_cancel ..] at ht

private theorem Sound.near (h : Sound m x T) : ∀ᶠ y in 𝓝 x, Sound m y T :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (eventually_eventually_nhds.mpr h)

-- Pick controls continuously on the open set where the test is satisfiable.

private theorem controls (m : E → F) :
    ∃ S : E → (F →L[ℝ] E), ∀ x, (∃ T, Sound m x T) →
      (∀ᶠ y in 𝓝 x, ContinuousAt S y) ∧ Sound m x (S x) := by
  classical
  let U := {x | ∃ T, Sound m x T}
  obtain ⟨s, hs⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun x : U => sound_convex m x) (by
      intro x
      obtain ⟨T, h⟩ := x.2
      exact ⟨T, continuous_subtype_val.continuousAt.eventually (Sound.near h)⟩)
  let S x := if h : x ∈ U then s ⟨x, h⟩ else 0
  have c : ContinuousOn S U :=
    continuousOn_iff_continuous_domRestrict.mpr
      (s.continuous.congr (fun x => by simp [S, x.2]))
  refine ⟨S, fun x hx => ?_⟩
  have hu : x ∈ U := hx
  obtain ⟨T, h⟩ := hx
  have n : U ∈ 𝓝 x := (Sound.near h).mono fun _ h => ⟨T, h⟩
  refine ⟨(eventually_eventually_nhds.mpr n).mono fun _ => c.continuousAt, ?_⟩
  simpa only [S, dite_eq_left hu] using! hs ⟨x, hu⟩

/-! ## Solve by contraction -/

/-- Continuous local steering, simultaneously near every point where
we have strict directional control (and continuity on a neighborhood).
See `Adjusts`. -/
public theorem select [ProperSpace F] (m : E → F) :
    ∃ g : E × F → E, ∀ x, (∀ᶠ y in 𝓝 x, ContinuousAt m y) →
      (∃ T, RightAt m x T) → Adjusts m g x := by
  obtain ⟨S, hs⟩ := controls m
  -- Solve m(a + S(a)v)=y for small v, with (a,y) near (x,m x).
  let f (p : E × F) (v : F) := p.2 - (m (p.1 + S p.1 v) - v)
  refine ⟨fun p => p.1 + S p.1 (iterFix (f p) 0), ?_⟩
  rintro x cm ⟨T, h⟩
  obtain ⟨cs, test⟩ := hs x ⟨T, h.sound⟩
  have center : f (x, m x) 0 = 0 := by simp [f]
  obtain ⟨s, ns, ok⟩ := iterFix_near center (by
    apply eventually_of_follows
    intro p hp
    let a : ℋ E := p.1.1
    let u : ℋ F := p.2.1
    let v : ℋ F := p.2.2
    have ca : Cv a x := hp.fst_nhds.fst_nhds
    have c := ca.post cs.self_of_nhds
    have move {w : ℋ F} (hw : Cv w 0) : Cv (a + S a w) x := by
      simpa using ca.add (c.clm_apply hw)
    have cu : Cv u 0 := hp.snd_nhds.fst_nhds
    have cv : Cv v 0 := hp.snd_nhds.snd_nhds
    have cd : Cv (u-v) 0 := by simpa using cu.sub cv
    evt [ca.ev cs, (move cu).ev cm, test.seq (move cv) c cd] with cs cm hit
    constructor
    · have c' : ContinuousAt (fun q : E × F => q.1 + S q.1 u) p.1 :=
        continuousAt_fst.add
          ((cs.comp (f := Prod.fst) (x := p.1) continuousAt_fst).clm_apply continuousAt_const)
      exact continuousAt_snd.sub
        ((cm.comp (f := fun q : E × F => q.1 + S q.1 u) (x := p.1) c').sub continuousAt_const)
    · dsimp only [f]
      rw [dist_sub_left, dist_eq_norm, sub_sub_sub_comm, dist_eq_norm, one_div_mul_eq_div]
      simpa only [Test, map_sub, add_assoc, add_sub_cancel] using hit)
  have lim := continuous_fst.tendsto (x, m x)
  have bd := (cs.self_of_nhds.tendsto.comp lim).norm.eventually_le_const (lt_add_one _)
  refine ⟨(‖S x‖+1)*2, ?_⟩
  filter_upwards [ok, lim.eventually cs, bd] with p hp cp bp
  refine ⟨continuousAt_fst.add ((cp.comp continuousAt_fst).clm_apply hp.1), ?_, ?_⟩
  · symm
    simpa only [f, sub_eq_iff_eq_add', sub_add_cancel] using hp.2.eq
  · rw [add_sub_cancel_left, mul_assoc]
    have err := hp.2.error 0 (mem_of_mem_nhds ns)
    exact ((S _).le_opNorm _).trans
      (mul_le_mul bp (by simpa [f] using err) (norm_nonneg _) (by positivity))

end Dial

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
