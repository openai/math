module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ReadHull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Rays

/-!
## Simultaneous exit with test and W constraints

This file works with abstract operations (interface `SkyModel`),
isolating the properties of the test needed here.
Specialized later using the phase toolkit.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section

namespace BSD.Ad.Ell

open Info Metric CAT InnerProductSpace _root_.Filter Filter Topology

variable {k : ℕ} {L : ℝ} {X D : Type}
  {U V : Type*}
  [MetricSpace U] [CAT0 U] [CompleteSpace U] [WSpace U]
  [MetricSpace V] [CAT0 V] [CompleteSpace V] [WSpace V]



/-- Interface needed from the phase test and readings. -/
structure SkyModel (k : ℕ) (c : ℝ)
    (lower : U → Prop) (test : U → (D → ℂ) → ℝ)
    (read : {A : Type} → (D → A) → U) : Prop where
  dist_read {A B : Type} (f : D → A) (g : D → B) :
    dist (read f) (read g) ≤ √(given f g) + √(given g f)
  test_read {A : Type} (f : D → A) (q) :
    test (read f) q ≤ √2 * √(avg (fun d => ‖q d‖^2)) + 2*√(given q f)
  continuous {u} : lower u → Continuous (test u)
  tiny {u q} : lower u → (∀ d, ‖q d‖ ≤ Exit.hole k) → test u q ≤ c
  add (u q p) : test u (q + p) ≤ test u q + test u p
  convex {t : ℝ} {u v q b} : t ∈ Set.Icc (0:ℝ) 1 →
    test u q ≤ b → test v q ≤ b → test (mix t u v) q ≤ b
  center {u : ℂ → U} {p : ℂ → ℝ} {q : ℂ → D → ℂ} :
    ContinuousOn u W.edge → (∀ ζ ∈ W.edge, lower (u ζ)) →
    HarmonicOnNhd p W.disk →
    (∀ d, Differentiable ℂ (fun ζ => q ζ d)) →
    (∀ ζ ∈ W.edge, test (u ζ) (q ζ) ≤ p ζ) →
    test (W.center u) (q 0) ≤ p 0


/-- Constraints additional to passing the phase test near a step.
We want to be related by `K` to a point near `target`.
-/
structure Conditions (s : Scene k L X D) (lower : U → Prop)
    (read : {A : Type} → (D → A) → U)
    (K : U → V → Prop) (target : (X → ℂ) → V) (B : ℝ) : Prop where
  first {u v} : K u v → lower u
  convex {t : ℝ} {u v u' v'} : t ∈ Set.Icc (0:ℝ) 1 →
    K u v → K u' v' → K (mix t u u') (mix t v v')
  center {u v} : ContinuousOn u W.edge → ContinuousOn v W.edge →
    (∀ ζ ∈ W.edge, K (u ζ) (v ζ)) → K (W.center u) (W.center v)
  disk (z : ℂ → X → ℂ) : (∀ x, Differentiable ℂ (fun ζ => z ζ x)) →
    Set.MapsTo z W.disk s.arena → W.IsDisk (fun ζ => target (z ζ))
  continuous : ContinuousOn target s.arena
  bounded : ∀ v, ∃ M, ∀ z ∈ s.arena, dist v (target z) ≤ M
  knot (n) : ∃ (A : Type) (f : D → A) (v : V),
    s.Good n f ∧ K (read f) v ∧
    ∀ z ∈ s.arena, s.Near z n → dist v (target z) ≤ B


namespace SkyModel

variable {s : Scene k L X D} {lower : U → Prop}
  {read : {A : Type} → (D → A) → U}
variable {test : U → (D → ℂ) → ℝ} {K : U → V → Prop}
  {T : (X → ℂ) → V} {B c : ℝ}

/- Conditions at given price. -/
variable (s read test K T) in
private structure Ok (z : X → ℂ) (y : U × V) (b : ℝ) : Prop where
  related : K y.1 y.2
  nearness : dist y.1 (read s.step) ≤ √(Real.log k) + b
  cost : test y.1 (s.query z) ≤ b
  extra : dist y.2 (T z) ≤ b

private lemma center_bound {u v : ℂ → U} {p : ℂ → ℝ} (hp : HarmonicOnNhd p W.disk)
    (hu : ContinuousOn u W.edge) (hv : W.IsDisk v)
    (hle : ∀ ζ ∈ W.edge, dist (u ζ) (v ζ) ≤ p ζ) :
    dist (W.center u) (v 0) ≤ p 0 := by
  rw [← hv.center]
  apply (W.center_dist hu hv.boundary).trans
  have hp' : HarmonicOnNhd p (closedBall 0 |(1:ℝ)|) := by simpa using hp
  rw [← _root_.InnerProductSpace.HarmonicOnNhd.circleAverage_eq hp']
  apply Real.circleAverage_mono
  · apply ContinuousOn.circleIntegrable zero_le_one
    intro ζ hζ
    exact (hu ζ hζ).dist (hv.boundary ζ hζ)
  · exact (hp.continuousOn.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  · rw [abs_one]
    exact hle


variable (m : SkyModel k c lower test read)
  (h : Conditions s lower read K T B)
include m h

private lemma ok_center {z : ℂ → X → ℂ} (hz : ∀ x, Differentiable ℂ (fun ζ => z ζ x))
    (ha : Set.MapsTo z W.disk s.arena) {p} (hp : HarmonicOnNhd p W.disk)
    {y} (hy : ContinuousOn y W.edge)
    (hb : ∀ ζ ∈ W.edge, Ok s read test K T (z ζ) (y ζ) (p ζ)) :
    ∃ w, Ok s read test K T (z 0) w (p 0) := by
  refine ⟨(W.center (fun ζ => (y ζ).1), W.center (fun ζ => (y ζ).2)), ?_⟩
  exact {
    related := h.center hy.fst hy.snd fun ζ hζ => (hb ζ hζ).related
    nearness := center_bound ((harmonicOnNhd_const _).add hp) hy.fst
      (W.isDisk_const _) fun ζ hζ => (hb ζ hζ).nearness
    cost := m.center hy.fst (fun ζ hζ => h.first (hb ζ hζ).related) hp
      (fun d => s.differentiable_query _ d hz) fun ζ hζ => (hb ζ hζ).cost
    extra := center_bound hp hy.snd (h.disk z hz ha) fun ζ hζ => (hb ζ hζ).extra
  }


private lemma regular :
    Exit.Regular s.arena (Ok s read test K T) where
  feasible z _ := by
    obtain ⟨A,f,v,_,hf,_⟩ := h.knot 0
    refine ⟨max (dist (read f) (read s.step))
      (max (test (read f) (s.query z)) (dist v (T z))), (read f,v), ?_⟩
    exact ⟨hf,(le_max_left ..).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)),
      le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  nonneg ha := dist_nonneg.trans ha.extra
  mono ha hab := ⟨ha.related, ha.nearness.trans (by gcongr), ha.cost.trans hab, ha.extra.trans hab⟩
  convex := by
    refine ⟨(fun t y y' => (mix t y.1 y'.1, mix t y.2 y'.2)),
      by fun_prop, by simp, by simp, ?_⟩
    intro t z b y y' hy hy'
    exact ⟨h.convex t.2 hy.related hy'.related,
      (MixClosed.closedBall ..).mix_mem t.2 hy.nearness hy'.nearness,
      m.convex t.2 hy.cost hy'.cost,
      (MixClosed.closedBall ..).mix_mem t.2 hy.extra hy'.extra⟩
  usc z hz y a b hy hab := by
    have ht : Continuous (fun w => test y.1 (s.query w)) :=
      (m.continuous (h.first hy.related)).comp s.continuous_query
    have hd : ContinuousWithinAt (fun w => dist y.2 (T w)) s.arena z :=
      continuousWithinAt_const.dist (h.continuous z hz)
    filter_upwards [ht.continuousWithinAt.eventually (gt_mem_nhds (hy.cost.trans_lt hab)),
      hd.eventually (gt_mem_nhds (hy.extra.trans_lt hab))] with w h1 h2
    exact ⟨hy.related, hy.nearness.trans (by gcongr), le_of_lt h1, le_of_lt h2⟩
  disk z _ x := by
    classical
    filter_upwards with r
    intro ha p hp y hy hb
    let Y (ζ : ℂ) := if hζ : ζ ∈ W.edge then y ⟨ζ,hζ⟩ else y ⟨1, by simp [Exit.Edge]⟩
    have hY : ContinuousOn Y W.edge := by
      rw [_root_.continuousOn_iff_continuous_domRestrict]
      exact hy.congr (by intro ζ; simp [Y])
    have hd : ∀ i : X, Differentiable ℂ (fun ζ => Exit.move z x (r * ζ) i) := by
      intro i
      exact (Exit.differentiable_move_apply z x i).comp (by fun_prop : Differentiable ℂ (fun ζ : ℂ => r*ζ))
    simpa using ok_center m h hd ha hp hY (fun ζ hζ => by unfold Y; rw [_root_.dite_eq_left hζ]; exact hb ⟨ζ,hζ⟩)


variable [Finite D] [Nonempty D]

private lemma grow [Fintype X] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s.arena, ∃ y, Ok s read test K T z y (C * (1 + ‖z‖)) := by
  obtain ⟨A,f,v,_,hf,_⟩ := h.knot 0
  obtain ⟨M,hM⟩ := h.bounded v
  let C := max (max 0 M) (max (dist (read f) (read s.step))
    (√2 * (2*L+1) + 2*√(bits D)))
  have hC : 0 ≤ C := by simp [C]
  refine ⟨C,hC,fun z hz => ?_⟩
  have hC' : C ≤ C * (1 + ‖z‖) := le_mul_of_one_le_right hC (by simp)
  refine ⟨(read f,v),hf,?_,?_,(hM z hz).trans ((by simp [C] : M ≤ C).trans hC')⟩
  · apply le_add_of_nonneg_of_le (Real.sqrt_nonneg _)
    exact le_trans (by simp [C]) hC'
  have hL := s.ell_bound.pos
  have hZ : √(avg (fun d => ‖s.query z d‖^2)) ≤ (2*L+1) * (1 + ‖z‖) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,avg_le fun d => ?_⟩
    gcongr
    apply (s.norm_query z d).trans
    have : ‖z (s.var d)‖ / s.P ≤ ‖z‖ :=
      (div_le_self (norm_nonneg _) s.P_ge).trans (norm_le_pi_norm _ _)
    nlinarith [norm_nonneg z]
  have hg : √(given (s.query z) f) ≤ √(bits D) * (1 + ‖z‖) :=
    (Real.sqrt_le_sqrt ((given_le ..).trans (shannon_le _))).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by simp))
  apply (m.test_read ..).trans
  calc
    _ ≤ √2 * ((2*L+1) * (1 + ‖z‖)) + 2*(√(bits D) * (1 + ‖z‖)) :=
      add_le_add (by exact mul_le_mul_of_nonneg_left hZ (by positivity))
        (mul_le_mul_of_nonneg_left hg (by norm_num))
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc 2, ← add_mul]
      gcongr
      simp [C]


omit m h in
private lemma sqmass {x a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 1 ≤ M)
    (hx : x ≤ a + b*M) : √x ≤ √a + √b * M := by
  have hm : 0 ≤ M := by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity,hx.trans ?_⟩
  rw [add_sq, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (by gcongr; nlinarith)

omit m h in
private lemma sqmass' {x b M : ℝ} (hb : 0 ≤ b) (hM : 1 ≤ M)
    (hx : x ≤ b*M) : √x ≤ √b * M := by
  simpa using sqmass (a := 0) le_rfl hb hM (by simpa using hx)

private def coeff (L c B : ℝ) :=
  max 1 (max B (max (2*√(7 + 18*L^4))
    (max 0 c + √2 * √(18*L^2) + 2*√(7 + 18*L^4))))

omit m h in
private lemma coeff_pos : 0 < coeff L c B := zero_lt_one.trans_le (le_max_left ..)

private lemma hit [Finite X] (z) (hz : z ∈ s.arena)
    (hh : ∀ x, infDist (z x) (lattice s.τ) ≤ Exit.hole k) :
    ∃ y, Ok s read test K T z y (coeff L c B * Scene.mass k z) := by
  obtain ⟨n,hn⟩ := s.exists_near z hh
  obtain ⟨A,f,v,g,hf,hv⟩ := h.knot n
  let M := Scene.mass k z
  have hM : 1 ≤ M := Scene.mass_one_le z
  have hm : 0 ≤ M := zero_le_one.trans hM
  refine ⟨(read f,v),hf,?_,?_,?_⟩
  · have h₁ := sqmass (Real.log_nonneg s.k_ge) (by positivity) hM (g.given_step_le hn)
    have h₂ := sqmass' (by positivity) hM (g.step_le hn)
    apply ((m.dist_read ..).trans (add_le_add h₁ h₂)).trans
    rw [add_assoc, ← two_mul, ← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simp [coeff]) hm)
  · let q := s.query (s.knot n)
    have h₁ := sqmass' (by positivity) hM hn.moment
    have h₂ := sqmass' (by positivity) hM (g.query_le hn)
    have h₃ : test (read f) (s.query z - q) ≤ max 0 c * M := by
      apply (m.tiny (h.first hf) (fun d => hn.query s d)).trans
      exact (le_max_right ..).trans (le_mul_of_one_le_right (le_max_left ..) hM)
    rw [← sub_add_cancel (s.query z) q]
    apply (m.add ..).trans
    apply (add_le_add h₃ ((m.test_read ..).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (by norm_num))))).trans
    rw [← mul_assoc (√2), ← mul_assoc 2, ← add_assoc, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by simp [coeff]) hm
  · exact (hv z hz hn).trans (le_trans (by simp [coeff])
      (le_mul_of_one_le_right coeff_pos.le hM))


/-- Uniform price bound at start. -/
def bound (L c B : ℝ) := Exit.budget L (L^2) (coeff L c B)

omit m h in
lemma bound_nonneg (hL : 1 ≤ L) : 0 ≤ bound L c B :=
  Exit.budget_nonneg hL (sq_nonneg _) coeff_pos.le

/-- Simultaneous exit theorem. -/
theorem simulate [Finite X] [Nonempty X] :
    ∃ u v, K u v ∧
      dist u (read s.step) ≤ √(Real.log k) + bound L c B ∧
      test u s.q ≤ bound L c B ∧
      dist v (T s.start) ≤ bound L c B := by
  let := Fintype.ofFinite X
  have hx := hit m h
  simp only [Scene.mass, avg, tsum_fintype, Nat.card_eq_fintype_card] at hx
  obtain ⟨y,hy⟩ := Exit.exists_ok s.k_ge s.ell_bound.net s.start_sq coeff_pos
    (regular m h) (grow m h) hx
  exact ⟨y.1,y.2,hy.related,hy.nearness,by simpa [bound] using hy.cost,hy.extra⟩


omit h in
/-- Basic exit without a second target. -/
theorem seed (S : Set U) (hs : W.Stable S) (hl : ∀ x ∈ S, lower x)
    (hr : ∀ (A : Type) (f : D → A), shannon f ≤ Real.log k → read f ∈ S)
    {τ : UpperHalfPlane} (hτ : Bounded τ L) (hk : 1 ≤ k)
    (q : D → ℂ) (hq : ∀ d, ‖q d‖ ≤ L) :
    ∃ u ∈ S, test u q ≤ bound L c 0 := by
  obtain ⟨s,he,hs',hn⟩ := exists_simple hτ hk q hq
  let t := read s.step
  have hc : Conditions s lower read (fun u _ => u ∈ S) (fun _ => t) 0 := by
    exact {
      first := fun h => hl _ h
      convex := fun ht hu hv => hs.mix.mix_mem ht hu hv
      center := fun hu _ h => hs.center_mem hu (fun ζ hζ => h ζ hζ)
      disk := fun _ _ _ => W.isDisk_const _
      continuous := continuousOn_const
      bounded := fun v => ⟨dist v t,fun _ _ => le_rfl⟩
      knot := fun n => by
        obtain ⟨A,f,hf⟩ := hn n
        exact ⟨A,f,t,hf,hr A f (by simpa [hs'] using hf.size),by simp⟩
    }
  obtain ⟨u,_,hu,_,h,_⟩ := m.simulate hc
  exact ⟨u,hu,by rw [← he]; exact h⟩

end SkyModel

end BSD.Ad.Ell

end
end

/-!
# Phase-test model and seed theorem
-/

public section
noncomputable section

namespace BSD.Ad.Ell
open World CAT Info Set Metric InnerProductSpace
open scoped UpperHalfPlane

/-- The abstract exit interface holds across label systems of this world. -/
@[expose] def Model (S : World) (c : ℝ) : Prop :=
  ∀ (D : Type) [Finite D] [Nonempty D],
    SkyModel S.k c (· ∈ S.readHull D) Sky.test (fun f => S.read f 0 1)

section
variable (S : World) (D : Type) [Finite D] [Nonempty D]

private lemma weighted {t a b c : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ha : a ≤ c) (hb : b ≤ c) : (1-t)*a + t*b ≤ c := by
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)

private lemma stable_len_le (r : ℝ) :
    W.Stable {x : S.Sky D | x.len ≤ r} := by
  refine ⟨isClosed_le Sky.continuous_len continuous_const,⟨?_⟩,?_⟩
  · intro t ht x y hx hy
    rw [_root_.Set.mem_ofPred,x.len_mix ht]
    exact weighted ht hx hy
  · intro b hb h
    rw [_root_.Set.mem_ofPred,Sky.len_center hb]
    exact Real.circleAverage_mono_on_of_le_circle
      ((Sky.continuous_len.comp_continuousOn hb).circleIntegrable zero_le_one)
      (by rw [abs_one]; exact h)

end

/-- Phase model, with a uniform tiny budget, once the scale is large. -/
lemma model :
    ∃ c k₀, ∀ S : World, k₀ ≤ S.k → Model S c := by
  obtain ⟨c,_,k₀,hc⟩ := Sky.test_tiny
  refine ⟨c,k₀,fun S h X _ _ => ?_⟩
  exact {
    dist_read := fun f g => by simpa [add_comm] using S.dist_read_le f g zero_le_one
    test_read := Sky.test_read
    continuous := fun hx => (lower_of_mem_readHull hx).continuous_test
    tiny := fun hx hq => hc h (lower_of_mem_readHull hx) fun i =>
      (hq i).trans (Real.exp_le_exp.mpr (by linarith only [S.k_pos]))
    add := Sky.test_add_le
    convex := fun ht h₁ h₂ => (Sky.test_mix _ _ _ ht).trans (weighted ht h₁ h₂)
    center := by
      intro u p q hu hm hp hq hb
      have hp' : HarmonicOnNhd p (closedBall 0 |(1:ℝ)|) := by simpa using hp
      rw [← _root_.InnerProductSpace.HarmonicOnNhd.circleAverage_eq hp']
      refine Sky.test_mean hu ?_ (fun i => (hq i).differentiableOn)
        ((hp.continuousOn.mono sphere_subset_closedBall).circleIntegrable zero_le_one) hb
      exact fun z hz => lower_of_mem_readHull (hm z hz)
  }

lemma seed_impl (B : ℝ) :
    ∃ C > 0, ∃ k₀, ∀ S : World, k₀ ≤ S.k →
    ∀ (X : Type) [Finite X] [Nonempty X] (q : X → ℂ), (∀ x, ‖q x‖ ≤ B) →
      ∃ u ∈ S.readHull X, u.len ≤ Real.log S.k ∧ u.test q ≤ C := by
  obtain ⟨L,_,h⟩ := exists_bounded (K := {UpperHalfPlane.I}) isCompact_singleton
  let L' := max L B
  have hτ : Bounded UpperHalfPlane.I L' := (h _ rfl).mono (le_max_left ..)
  obtain ⟨c,k₀,hc⟩ := model
  refine ⟨max 1 (SkyModel.bound L' c 0), by positivity, k₀, fun S hk X _ _ q hq => ?_⟩
  obtain ⟨u,⟨hu,hl⟩,ht⟩ := (hc S hk X).seed _
    ((S.stable_readHull X).inter (stable_len_le _ _ (Real.log S.k)))
    (fun _ h => h.1) (fun _ f hf => ⟨S.read_mem_hull f, by simpa [S.len_read f zero_le_one]⟩)
    hτ S.hk q (fun x => le_max_of_le_right (hq x))
  exact ⟨u,hu,hl,le_max_of_le_right ht⟩

end BSD.Ad.Ell

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
