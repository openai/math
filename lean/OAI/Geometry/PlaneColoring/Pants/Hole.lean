module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.Convex
public import OAI.Geometry.PlaneColoring.Pants.Polar

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-- A bounded connected opening, with a substitute for the polar angle
on its closed exterior. We don't require it to be a Jordan disk. -/
structure Hole where
  p : ℂ
  D : Set ℂ
  g : ℂ → UnitAddCircle
  op : IsOpen D
  home : p ∈ D
  conn : IsPreconnected D
  small : D ⊆ closedBall p 4
  cont : ContinuousOn g Dᶜ
  diff : RealLift (fun x => g x - polar p x) Dᶜ
  radial : ∀ x ∈ Dᶜ, ∃ a : ℝ, 0 ≤ a ∧ dist (x-p) (a • unit (g x)) ≤ 4
  width : ∀ x ∈ Dᶜ, ∀ y ∈ Dᶜ, 1/2 ≤ dist (g x) (g y) → 1 < dist x y

namespace Hole

/-- Stronger angular bound used for wheels. -/
def Third (H : Hole) : Prop :=
  ∀ x ∈ H.Dᶜ, ∀ y ∈ H.Dᶜ, dist x y ≤ 1.03 → dist (H.g x) (H.g y) < 1/3

variable (H : Hole)

private lemma bounded_bad {x y : ℂ} (hx : x ∈ H.Dᶜ) (hy : y ∈ H.Dᶜ)
    (h : 1/3 ≤ dist (H.g x) (H.g y)) (hd : dist x y ≤ 2) :
    x ∈ closedBall H.p 20 := by
  obtain ⟨a, ha, hx⟩ := H.radial _ hx
  obtain ⟨b, hb, hy⟩ := H.radial _ hy
  let v := a • unit (H.g x)
  let w := b • unit (H.g y)
  have e : ‖v-w‖ ≤ 10 := by
    rw [← dist_eq_norm]
    calc dist v w
        ≤ dist v (x-H.p) + dist (x-H.p) (y-H.p) + dist (y-H.p) w :=
          dist_triangle4 _ _ _ _
      _ ≤ 4+2+4 := by
          rw [dist_comm v, dist_sub_right]
          exact add_le_add (add_le_add hx hd) hy
      _ = 10 := by norm_num
  have e' : a^2+b^2+a*b ≤ ‖v-w‖^2 := le_of_third h ha hb
  have l : a ≤ 10 := by nlinarith only [ha,hb,e,e', norm_nonneg (v-w)]
  rw [mem_closedBall, dist_eq_norm]
  calc ‖x-H.p‖
      ≤ dist (x-H.p) v + ‖v‖ := by
          rw [add_comm,dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
    _ ≤ 4+10 := add_le_add hx (by simpa [v, norm_smul, abs_of_nonneg ha] using l)
    _ ≤ 20 := by norm_num

lemma margin : ∃ δ : ℝ, 0 < δ ∧ δ < 0.01 ∧
    ∀ x ∈ H.Dᶜ, ∀ y ∈ H.Dᶜ, dist x y ≤ 1+3*δ → dist (H.g x) (H.g y) ≤ 1/2 - δ := by
  let K := closedBall H.p 20 ∩ H.Dᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right H.op.isClosed_compl
  let f := fun p : ℂ × ℂ => max (dist p.1 p.2 - 1) (1/2 - dist (H.g p.1) (H.g p.2))
  have c₁ : ContinuousOn (fun p : ℂ × ℂ => H.g p.1) (K ×ˢ K) :=
    H.cont.comp continuousOn_fst fun _ h => h.1.2
  have c₂ : ContinuousOn (fun p : ℂ × ℂ => H.g p.2) (K ×ˢ K) :=
    H.cont.comp continuousOn_snd fun _ h => h.2.2
  have hf : ContinuousOn f (K ×ˢ K) := by
    unfold f
    simp only [dist_eq_norm]
    exact (((continuousOn_fst.sub continuousOn_snd).norm).sub continuousOn_const).sup
      (continuousOn_const.sub (c₁.sub c₂).norm)
  obtain ⟨r, hr, lb⟩ : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K ×ˢ K, r ≤ f p := by
    by_cases h : (K ×ˢ K).Nonempty
    · obtain ⟨p, hp, hmin⟩ := (hk.prod hk).exists_isMinOn h hf
      refine ⟨_, lt_max_iff.mpr ?_, fun _ h => hmin h⟩
      rw [sub_pos, sub_pos]
      exact or_iff_not_imp_right.mpr fun h =>
        H.width _ hp.1.2 _ hp.2.2 (not_lt.mp h)
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨_,hp⟩).elim⟩
  obtain ⟨δ,hδ,hδ'⟩ := exists_between
    (show 0 < min 0.01 (r/3) by positivity)
  obtain ⟨hsmall, hr'⟩ := lt_min_iff.mp hδ'
  refine ⟨δ,hδ,hsmall,?_⟩
  intro x hx y hy hd
  by_contra! e
  have h : 1/3 ≤ dist (H.g x) (H.g y) := by linarith
  have d : dist x y ≤ 2 := by linarith
  have kx := H.bounded_bad hx hy h d
  rw [dist_comm] at h d
  have ky := H.bounded_bad hy hx h d
  have e' : r ≤ max (dist x y - 1) (1/2 - dist (H.g x) (H.g y)) :=
    lb (x,y) ⟨⟨kx,hx⟩,⟨ky,hy⟩⟩
  rcases le_max_iff.mp e' with h|h <;> linarith

private def ofPolar (p : ℂ) (D : Set ℂ) (op : IsOpen D) (home : p ∈ D)
    (conn : IsPreconnected D) (small : D ⊆ closedBall p 4)
    (width : ∀ x ∈ Dᶜ, ∀ y ∈ Dᶜ, 1/2 ≤ dist (polar p x) (polar p y) → 1 < dist x y) :
    Hole where
  p := p
  D := D
  g := polar p
  op := op
  home := home
  conn := conn
  small := small
  cont := continuousOn_polar (fun h => h home)
  diff := by simp only [sub_self]; exact realLift_const _ _
  radial x _ := ⟨dist x p, dist_nonneg, by rw [unit_polar, dist_self]; norm_num⟩
  width := width

private lemma roundThird {p : ℂ} :
    ∀ x ∈ (ball p 0.7)ᶜ, ∀ y ∈ (ball p 0.7)ᶜ, dist x y ≤ 1.03 →
      dist (polar p x) (polar p y) < 1/3 := by
  intro x hx y hy hd
  by_contra! e
  have l := le_of_third e (dist_nonneg (x := x) (y := p)) (dist_nonneg (x := y) (y := p))
  rw [unit_polar, unit_polar, ← dist_eq_norm, dist_sub_right] at l
  simp only [mem_compl_iff, mem_ball, not_lt] at hx hy
  nlinarith [dist_nonneg (x := x) (y := y)]

lemma from_round {F : Set ℂ} {p : ℂ} (h : ∀ x ∈ F, 0.7 < dist p x) :
    ∃ H : Hole, H.p = p ∧ Disjoint (closure H.D) F ∧ H.Third := by
  have width : ∀ x ∈ (ball p 0.7)ᶜ, ∀ y ∈ (ball p 0.7)ᶜ,
      1/2 ≤ dist (polar p x) (polar p y) → 1 < dist x y := by
    intro x hx y hy hm
    by_contra! hd
    linarith [roundThird x hx y hy (by linarith)]
  refine ⟨ofPolar p _ isOpen_ball (mem_ball_self (by norm_num))
    (convex_ball ..).isPreconnected
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) width,
    rfl, disjoint_left.mpr ?_, roundThird⟩
  intro x hx hxf
  have hb : dist x p ≤ 0.7 := closure_ball_subset_closedBall hx
  exact (h x hxf).not_ge (by rwa [dist_comm])

/-- Pairs on opposite rays from `p` whose radii sum to at most one. -/
private def narrow (p : ℂ) : Set (ℂ × ℂ) :=
  (fun z : ℂ × ℝ × ℝ => (p + z.2.1 • z.1, p + z.2.2 • (-z.1))) ''
    (sphere (0 : ℂ) 1 ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ∩ {z | z.1 + z.2 ≤ 1}))

private lemma narrow_compact (p) : IsCompact (narrow p) := by
  refine IsCompact.image ((isCompact_sphere ..).prod
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))) ?_
  fun_prop

private lemma narrow_mem {p u : ℂ} (hu : ‖u‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b ≤ 1) : (p + a • u, p + b • (-u)) ∈ narrow p :=
  ⟨(u,a,b), ⟨by simpa [mem_sphere] using hu, ⟨⟨ha, by dsimp; linarith⟩, hb, by dsimp; linarith⟩, h⟩, rfl⟩

private lemma narrow_shrink {p : ℂ} {K : Set ℂ} (hk : IsCompact K)
    (h : K ×ˢ K ⊆ (narrow p)ᶜ) :
    ∃ t, IsOpen t ∧ K ⊆ t ∧ closure t ×ˢ closure t ⊆ (narrow p)ᶜ := by
  obtain ⟨u,v,hu,hv,hku,hkv,d⟩ := generalized_tube_lemma hk hk
    (narrow_compact p).isClosed.isOpen_compl h
  obtain ⟨t,ht,hkt,ht'⟩ := normal_exists_closure_subset hk.isClosed (hu.inter hv)
    (subset_inter hku hkv)
  exact ⟨t,ht,hkt, fun _ hp => d ⟨(ht' hp.1).1, (ht' hp.2).2⟩⟩

private lemma hits_barrier {p x : ℂ} {K : Set ℂ}
    (hx : x ∉ connectedComponentIn (ball p 4 \ K) p) (hd : dist x p ≤ 1) :
    ∃ a ∈ Icc (0:ℝ) (dist x p), p + a • unit (polar p x) ∈ K := by
  by_contra! h
  let S := (fun a : ℝ => p + a • unit (polar p x)) '' Icc (0:ℝ) (dist x p)
  have hp : p ∈ S := ⟨0, ⟨le_rfl, dist_nonneg⟩, by simp⟩
  have hx' : x ∈ S := ⟨dist x p, ⟨dist_nonneg, le_rfl⟩, by simp only [unit_polar]; abel⟩
  have hc : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  refine hx (hc.subset_connectedComponentIn hp ?_ hx')
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨?_, h a ha⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unit, mul_one,
    Real.norm_eq_abs, abs_of_nonneg ha.1]
  linarith [ha.2]

private lemma width_of_barrier {p : ℂ} {K : Set ℂ}
    (hk : K ×ˢ K ⊆ (narrow p)ᶜ) :
    ∀ x ∈ (connectedComponentIn (ball p 4 \ K) p)ᶜ,
      ∀ y ∈ (connectedComponentIn (ball p 4 \ K) p)ᶜ,
        1/2 ≤ dist (polar p x) (polar p y) → 1 < dist x y := by
  intro x hx y hy hm
  by_contra! h
  have e := unit_eq_neg_of_half hm
  have l : dist x p + dist y p ≤ 1 := by
    rw [← dist_sub_right x y p, ← unit_polar p x, ← unit_polar p y, dist_eq_norm, e,
      smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, norm_unit, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)] at h
    exact h
  obtain ⟨a,ha,hax⟩ := hits_barrier hx ((le_add_of_nonneg_right dist_nonneg).trans l)
  obtain ⟨b,hb,hby⟩ := hits_barrier hy ((le_add_of_nonneg_left dist_nonneg).trans l)
  rw [e] at hby
  exact hk ⟨hax,hby⟩ (narrow_mem (norm_unit _) ha.1 hb.1
    ((add_le_add ha.2 hb.2).trans l))

lemma from_opposite {F : Set ℂ} (hf : IsClosed F) {p : ℂ} (hp : p ∉ F)
    (h : ∀ u : ℂ, ‖u‖ = 1 → ∀ a b : ℝ, 0 < a → 0 < b →
      p + a • u ∈ F → p + b • (-u) ∈ F → 1 < a+b) :
    ∃ H : Hole, H.p = p ∧ Disjoint (closure H.D) F := by
  let K := closedBall p 4 ∩ F
  have hk : IsCompact K := (isCompact_closedBall ..).inter_right hf
  have h' : K ×ˢ K ⊆ (narrow p)ᶜ := by
    rintro _ hxy ⟨⟨u,a,b⟩, ⟨hu, ⟨ha,hb⟩, hab⟩, rfl⟩
    have hx : p + a • u ∈ F := hxy.1.2
    have hy : p + b • (-u) ∈ F := hxy.2.2
    refine (h u (by simpa [mem_sphere] using hu) a b ?_ ?_ hx hy).not_ge hab
    · exact (show 0 ≤ a from ha.1).lt_of_ne (by rintro rfl; simp [hp] at hx)
    · exact (show 0 ≤ b from hb.1).lt_of_ne (by rintro rfl; simp [hp] at hy)
  obtain ⟨t,ht,hkt,hbar⟩ := narrow_shrink hk h'
  have hpt : p ∉ closure t := by
    have hn : (p,p) ∈ narrow p := by simpa using
      (narrow_mem (p := p) (u := 1) (by simp)
        (le_refl (0:ℝ)) (le_refl (0:ℝ)) (by norm_num))
    exact fun hpt => hbar ⟨hpt,hpt⟩ hn
  let D := connectedComponentIn (ball p 4 \ closure t) p
  have hd : D ⊆ ball p 4 \ closure t := connectedComponentIn_subset ..
  have small : D ⊆ closedBall p 4 :=
    hd.trans (sdiff_subset.trans ball_subset_closedBall)
  refine ⟨ofPolar p D ((isOpen_ball.sdiff isClosed_closure).connectedComponentIn)
    (mem_connectedComponentIn ⟨mem_ball_self (by norm_num), hpt⟩)
    isPreconnected_connectedComponentIn small (width_of_barrier hbar), rfl,
    disjoint_left.mpr ?_⟩
  have avoid : closure D ⊆ tᶜ := closure_minimal
    (fun _ hx hy => (hd hx).2 (subset_closure hy)) ht.isClosed_compl
  exact fun {x} hx hy => avoid hx (hkt ⟨closure_minimal small isClosed_closedBall hx, hy⟩)

end Hole
end OAI.Geometry.PlaneColoring.Pants
