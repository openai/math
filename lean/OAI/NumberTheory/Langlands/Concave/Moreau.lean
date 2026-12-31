module

public import OAI.NumberTheory.Langlands.Concave
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Moreau envelopes: existence and gap

Sup convention, following Paper 9 sr-pressure §19.
-/

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]
variable (f : Concave X) {t : ℝ} {y : X}

/-- Closed hypograph. -/
lemma closed {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X} {a : ι → ℝ} {x : X} {b : ℝ}
    (hu : Tendsto u l (𝓝 x)) (ha : Tendsto a l (𝓝 b))
    (h : ∀ᶠ i in l, u i ∈ f.dom ∧ a i ≤ f (u i)) :
    x ∈ f.dom ∧ b ≤ f x := by
  have aux (c) (hc : c < b) : x ∈ f.dom ∧ c ≤ f x := by
    apply (f.isClosed c).mem_of_tendsto hu
    filter_upwards [h, ha.eventually (lt_mem_nhds hc)] with i hi hc
    exact ⟨hi.1, hc.le.trans hi.2⟩
  obtain ⟨c, hc⟩ := exists_lt b
  exact ⟨(aux c hc).1, le_of_forall_lt_imp_le_of_dense fun _ h ↦ (aux _ h).2⟩

variable [CAT0 X]

/-- Global linear upper growth. -/
lemma growth (o : X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ f.dom, f y ≤ C * (1 + dist o y) := by
  obtain ⟨x, hx⟩ := f.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((f.isClosed (f x + 1)).isOpen_compl.mem_nhds (x := x) (by simp))
  let C := |f x| + 1 + (1 + dist x o) / r
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro y hy
  let t := r / (r + dist x y)
  have hpos : 0 < r + dist x y := by positivity
  have ht : 0 ≤ t := (div_pos hr hpos).le
  have ht' : t ≤ 1 := (div_le_one hpos).mpr (by simp)
  have hmem := f.concave.1 hx hy ht ht'
  have hd : interp x y t ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_interp_left x y ht ht']
    rw [show t = r / _ from rfl, div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  have h : (1 - t) * f x + t * f y ≤ f x + 1 :=
    (f.concave.2 hx hy ht ht').trans
      (le_of_not_ge fun h ↦ hball hd ⟨hmem, h⟩)
  unfold t at h
  field_simp at h
  calc
    _ ≤ |f x| + 1 + (dist x o + dist o y) / r := by
      field_simp
      linear_combination h + r * le_abs_self (f x) + dist_triangle x o y
    _ ≤ _ := by
      unfold C
      field_simp
      have : 0 ≤ 1 + dist o y * (dist x o + (|f x| + 1) * r) := by positivity
      linear_combination this

lemma bddAbove (ht : 0 < t) (x : X) :
    BddAbove ((fun y ↦ f y - dist x y ^ 2 / (2*t)) '' f.dom) := by
  obtain ⟨C, -, h⟩ := f.growth x
  refine ⟨C + C^2*t/2, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  dsimp
  field_simp
  linear_combination 2*t * h y hy + sq_nonneg (dist x y - C*t)

lemma le_M (ht : 0 < t) (x : X) (hy : y ∈ f.dom) :
    f y - dist x y ^ 2 / (2*t) ≤ f.M t x :=
  le_csSup (f.bddAbove ht x) ⟨y, hy, rfl⟩

lemma le_M_self (ht : 0 < t) (hy : y ∈ f.dom) : f y ≤ f.M t y := by
  simpa using f.le_M ht y hy

omit [CAT0 X] in
lemma M_le {x : X} {b : ℝ}
    (h : ∀ y ∈ f.dom, f y - dist x y ^ 2 / (2*t) ≤ b) : f.M t x ≤ b :=
  csSup_le (f.nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

private lemma strong (ht : 0 < t) (x : X) :
    StrongGeoConvexOn (1/(2*t)) f.dom (fun y ↦ -(f y - dist x y ^ 2 / (2*t))) := by
  refine ⟨f.concave.1, fun y hy z hz s hs hs' ↦ ?_⟩
  dsimp
  have h := dist_interp_sq_le y z x hs hs'
  rw [dist_comm _ x, dist_comm y x, dist_comm z x] at h
  field_simp
  linear_combination 2*t * f.concave.2 hy hz hs hs' + h

variable [CompleteSpace X]

lemma prox_spec (ht : 0 < t) (x : X) :
    f.prox t x ∈ f.dom ∧ f.M t x = f (f.prox t x) - dist x (f.prox t x)^2 / (2*t) := by
  let F (y : X) := f y - dist x y ^ 2 / (2*t)
  let : Nonempty X := ⟨x⟩
  apply Classical.epsilon_spec (p := fun y ↦ y ∈ f.dom ∧ f.M t x = F y)
  let P (y : X) (a : ℝ) := y ∈ f.dom ∧ a = -F y
  have h : StrongGeoLevels (1/(2*t)) P := (f.strong ht x).levels
  have hne : ∃ y a, P y a := by
    obtain ⟨z, hz⟩ := f.nonempty
    exact ⟨z, _, hz, rfl⟩
  have hb : ∃ b : ℝ, ∀ y a, P y a → b ≤ a := by
    use -f.M t x
    rintro y _ ⟨hy, rfl⟩
    exact neg_le_neg (f.le_M ht x hy)
  refine Exists.imp ?_ (h.exists_min (by positivity) hne hb ?_)
  · rintro p ⟨_, ⟨hp, rfl⟩, hg⟩
    refine ⟨hp, le_antisymm (f.M_le ?_) (f.le_M ht x hp)⟩
    intro y hy
    apply neg_le_neg_iff.mp
    exact (le_add_of_nonneg_right (by positivity)).trans (hg y _ ⟨hy, rfl⟩)
  · intro u a m ha hu ht'
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hu
    have hd : Tendsto (fun n ↦ dist x (u n)^2 / (2*t)) atTop
        (𝓝 (dist x p^2 / (2*t))) :=
      ((tendsto_const_nhds.dist hp).pow 2).div_const _
    obtain ⟨hm, hm'⟩ := f.closed hp (hd.sub ht') (.of_forall fun n ↦
      ⟨(ha n).1, by rw [(ha n).2]; unfold F; linarith⟩)
    exact ⟨p, _, ⟨hm, rfl⟩, by unfold F; linarith⟩

lemma prox_mem (ht : 0 < t) (x : X) : f.prox t x ∈ f.dom :=
  (f.prox_spec ht x).1

lemma M_eq (ht : 0 < t) (x : X) :
    f.M t x = f (f.prox t x) - dist x (f.prox t x)^2 / (2*t) :=
  (f.prox_spec ht x).2

/-- Proximal gap, sr:19:gap. -/
lemma gap (ht : 0 < t) (x : X) (hy : y ∈ f.dom) :
    f y - dist x y^2 / (2*t) + dist (f.prox t x) y^2 / (2*t) ≤ f.M t x := by
  have h := (f.strong ht x).gap (f.prox_mem ht x)
    (fun z hz ↦ neg_le_neg ((f.le_M ht x hz).trans_eq (f.M_eq ht x))) y hy
  rw [f.M_eq ht x]
  linear_combination h

lemma gap' (ht : 0 < t) (x : X) (hy : y ∈ f.dom) :
    dist (f.prox t x) y ^ 2 + 2*t * (f y - f (f.prox t x)) +
      dist x (f.prox t x)^2 ≤ dist x y ^ 2 := by
  have h := f.gap ht x hy
  rw [f.M_eq ht x] at h
  field_simp at h
  linear_combination h

lemma dist_prox_eq_zero (ht : 0 < t) (x : X) (hy : y ∈ f.dom)
    (he : f.M t x ≤ f y - dist x y^2 / (2*t)) : dist (f.prox t x) y = 0 := by
  have h : dist (f.prox t x) y^2 / (2*t) ≤ 0 := by linarith [f.gap ht x hy]
  by_contra hne
  exact h.not_gt (by positivity)

lemma sq_dist_prox_change (g : Concave X) (ht : 0 < t) (x y : X)
    (hf : f.prox t x ∈ g.dom) (hg : g.prox t y ∈ f.dom) :
    dist (f.prox t x) (g.prox t y)^2 ≤ dist x y * dist (f.prox t x) (g.prox t y) +
      t * ((f (f.prox t x) - g (f.prox t x)) - (f (g.prox t y) - g (g.prox t y))) := by
  have h := g.gap' ht y hf
  rw [dist_comm (g.prox t y)] at h
  linear_combination
    (h + f.gap' ht x hg + CAT0.quadrilateral x y (f.prox t x) (g.prox t y))/2

lemma dist_prox_change (g : Concave X) (ht : 0 < t) {L : ℝ} (hL : 0 ≤ L)
    (hd : f.dom = g.dom)
    (h : ∀ x ∈ f.dom, ∀ y ∈ f.dom, (f x - g x) - (f y - g y) ≤ L * dist x y)
    (x y : X) :
    dist (f.prox t x) (g.prox t y) ≤ dist x y + t * L := by
  have hf := f.prox_mem ht x
  have hg : g.prox t y ∈ f.dom := hd.symm ▸ g.prox_mem ht y
  rcases eq_or_lt_of_le (dist_nonneg (x := f.prox t x) (y := g.prox t y)) with he|he
  · rw [← he]
    positivity
  apply (mul_le_mul_iff_right₀ he).mp
  linear_combination f.sq_dist_prox_change g ht x y (hd ▸ hf) hg + t * h _ hf _ hg

lemma dist_prox (ht : 0 < t) (x y : X) :
    dist (f.prox t x) (f.prox t y) ≤ dist x y := by
  simpa using f.dist_prox_change f ht (le_refl 0) rfl (by simp) x y

end OAI.NumberTheory.Langlands.Concave

namespace OAI.NumberTheory.Langlands.Concave
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
variable (f : Concave X) {t : ℝ} {y : X}

lemma prox_eq (ht : 0 < t) (x : X) (hy : y ∈ f.dom)
    (he : f.M t x ≤ f y - dist x y^2 / (2*t)) : f.prox t x = y :=
  dist_eq_zero.mp (f.dist_prox_eq_zero ht x hy he)

lemma prox_eq_of_best (ht : 0 < t) (x : X) (hy : y ∈ f.dom)
    (he : ∀ z ∈ f.dom, f z - dist x z^2 / (2*t) ≤ f y - dist x y^2 / (2*t)) :
    f.prox t x = y :=
  f.prox_eq ht x hy (f.M_le he)

end OAI.NumberTheory.Langlands.Concave
