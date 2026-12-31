module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Coupled
import Mathlib.Tactic.LinearCombination

/-!
# Reading contact movement rates

From a nozzle at a belt, pass from gap bounds at cuts to squared
distances for showers of kindled scores. The common threshold
law allows a *linear* comparison via directed gaps, even when
comparing with a large loss factor. We also note how contact
invariance lets us transport prices across phase-varying gates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open _root_.Filter FinLaw

private lemma gap_transfer (s : Scale) (p : FinLaw ℝ) {f g f' g' : ℝ → ℝ → ℝ}
    {C : ℝ}
    (lf : ∀ i j, f i j ≤ C * f' i j + s (-2000))
    (lg : ∀ i j, g i j ≤ C * g' i j + s (-2000)) :
    s 2 ^ 2 * p.expect (fun i => p.expect (fun j => f i j + g i j)) ≤
      C * (s 2 ^ 2 * p.expect (fun i => p.expect (fun j => f' i j + g' i j))) + s (-1000) := by
  have h := p.expect_mono fun i _ => p.expect_mono fun j _ => add_le_add (lf i j) (lg i j)
  simp only [expect_add, expect_const, expect_const_mul] at h ⊢
  have e := ((s.cap 2).sq.mul ((s.cap (-2000)).add (s.cap (-2000)))).atMost (-1000)
  linear_combination s 2 ^ 2 * h + e

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

def sweep (o : Band B) (f g : o.Cell → Score2 F.Generic) :=
  o.p.expect fun c => dist (D.view o.i (o.d c) (f c)) (D.view o.i (o.d c) (g c)) ^ 2

variable {D} {s : Scale} {b a : Band B} {X : Score2 F.Generic} {w : Belt b a} {P : Patch w F.Generic}

namespace Nozzle

/-- Simultaneous move of two fields of scores. -/
def Move (D : Deck F) (f g f' g' : Sky G → Score2 F.Generic) : Prop :=
  ∀ k, ∃ σ, D.radar.symm σ ∧ litBy σ (f k) (f' k) ∧ litBy σ (g k) (g' k)

variable (n : D.Nozzle s w P)
include n

lemma move {f g f' g' : Sky G → Score2 F.Generic} (hf : ∀ k, Brief (s 2) (f k).toScore)
    (hg : ∀ k, Brief (s 2) (g k).toScore) (m : Move D f g f' g') :
    P.cross s f' g' = P.cross s f g := by
  apply w.air_congr
  filter_upwards [n.invariant] with k hk
  obtain ⟨σ, h, l, r⟩ := m k
  rw [Swatch.pair_at _ (l.samples (hf k)) (r.samples (hg k))]
  simp_rw [l _, r _, hk h]
  rfl

lemma move_motion {f g f' g' : Sky G → Score2 F.Generic} (hf : ∀ k, Brief (s 2) (f k).toScore)
    (hg : ∀ k, Brief (s 2) (g k).toScore) (m : Move D f g f' g') :
    P.motion s f' g' = P.motion s f g := by
  have eq x y : P.motion s x y = P.cross s x x + P.cross s y y - 2 * P.cross s x y := by
    simp only [Patch.motion, Patch.sq, Swatch.sq, Belt.air_sub, Belt.air_add, Belt.air_mul]
    rfl
  have mm k := (m k)
  choose σ a b c using mm
  rw [eq, eq, n.move hf hg m, n.move hf hf (fun k => ⟨_, a k, b k, b k⟩),
    n.move hg hg (fun k => ⟨_, a k, c k, c k⟩)]

lemma motion {f g} (hf : D.Shower s X f) (hg : D.Shower s X g) :
    let p := survey (s 2) X.toScore
    P.motion s f g =
      s 2 ^ 2 * p.expect (fun i => p.expect (fun j =>
        holes w P (bits f (max i j)) (bits g (min i j)) +
        holes w P (bits g (max i j)) (bits f (min i j)))) :=
  n.toGood.gaps hf.samples hg.samples

variable [F.Sound] [ChargeAPI]

section

variable [Scope.SunAPI]

omit n in
private lemma sweep_eq (o : Band B) {f g} (hf : D.Shower s X f) (hg : D.Shower s X g) :
    let p := survey (s 2) X.toScore
    D.sweep o f g =
      s 2 ^ 2 * p.expect (fun i => p.expect (fun j =>
        D.dend o (bits f (max i j)) (bits g (min i j)) +
        D.dend o (bits g (max i j)) (bits f (min i j)))) := by
  dsimp only
  simp only [dend, ← expect_add, expect_comm _ o.p]
  rw [← expect_const_mul]
  refine expect_congr _ fun c _ => ?_
  rw [Score2.dist_eq, (hf.view_samples c ..).d2_sq (hg.view_samples c ..)]
  simp only [D.view_ge, bits]

lemma motion_less {o c C} (low : D.Less s w P o c C)
    {f g} (hf : D.Shower s X f) (hg : D.Shower s X g) :
    P.motion s (f ∘ c) (g ∘ c) ≤ C * D.sweep o f g + s (-1000) := by
  rw [sweep_eq _ hf hg, n.motion (hf.along c) (hg.along c)]
  apply gap_transfer
  · intro i j
    have l := low (hf.coals (max i j)) (hg.coals (min i j))
    exact l
  · intro i j
    have l := low (hg.coals (max i j)) (hf.coals (min i j))
    exact l

lemma sweep_reverse (r : w.Reverse s) {f g} (hf : D.Shower s X f) (hg : D.Shower s X g) :
    D.sweep b f g ≤ P.motion s (f ∘ w.l) (g ∘ w.l) + s (-1000) := by
  rw [← one_mul (P.motion ..), sweep_eq _ hf hg, n.motion (hf.along w.l) (hg.along w.l)]
  apply gap_transfer
  · intro i j
    rw [one_mul]
    have l := n.reverse r (hf.coals (max i j)) (hg.coals (min i j))
    exact l
  · intro i j
    rw [one_mul]
    have l := n.reverse r (hg.coals (max i j)) (hf.coals (min i j))
    exact l

end

lemma motion_generic {f g} (hf : D.Shower s X f) (hg : D.Shower s X g) :
    P.motion s f g ≤
      (w.air fun k => (P.color k).total * dist (f k) (g k) ^ 2) + s (-1000) := by
  let p := survey (s 2) X.toScore
  let t k := (P.color k).total
  let v (x y : Sky G → F.Generic) := w.air fun k => t k * gap (x k) (y k)
  have eq : s 2 ^ 2 * p.expect (fun i => p.expect (fun j =>
        v (bits f (max i j)) (bits g (min i j)) +
        v (bits g (max i j)) (bits f (min i j)))) =
      (w.air fun k => (P.color k).total * dist (f k) (g k) ^ 2) := by
    simp only [v, ← Belt.air_add, ← mul_add, ← Belt.air_expect, ← Belt.air_mul]
    refine congrArg _ (funext fun k => ?_)
    rw [Score2.dist_eq, (hf.samples k).d2_sq (hg.samples k)]
    simp only [expect_const_mul]
    exact mul_left_comm ..
  rw [← eq, n.motion hf hg]
  nth_rewrite 2 [← one_mul (s 2 ^ 2 * _)]
  apply gap_transfer
  · intro i j
    rw [one_mul]
    exact n.generic (hf.coals _) (hg.coals _)
  · intro i j
    rw [one_mul]
    exact n.generic (hg.coals _) (hf.coals _)

lemma motion_upper {f g} (hf : D.Shower s X f) (hg : D.Shower s X g)
    {M : ℝ} (m : ∀ᶠ k in w.weather, dist (f k) (g k) ^ 2 ≤ M^2) :
    P.motion s f g ≤ M^2 + s (-500) := by
  let c := min (M^2) (s 6)
  have hc : s.Cap 6 c := ⟨le_min (sq_nonneg _) (s.nn _), min_le_right ..⟩
  have hcmp : ∀ᶠ k in w.weather,
      0 ≤ (P.color k).total * dist (f k) (g k) ^ 2 ∧
      (P.color k).total * dist (f k) (g k) ^ 2 ≤ (P.color k).total * c := by
    filter_upwards [m, n.nonneg] with k a b
    refine ⟨mul_nonneg b (sq_nonneg _), mul_le_mul_of_nonneg_left (le_min a ?_) b⟩
    rw [show s 6 = s 3 ^ 2 by rw [s.sq];rfl]
    apply pow_le_pow_left₀ dist_nonneg
    refine (dist_triangle _ 0 _).trans ?_
    rw [dist_comm 0]
    exact (add_le_add (hf.each k).norm (hg.each k).norm).trans ((s.cap _).add (s.cap _)).le
  have l := w.air_mono ((n.fair.mul' c).below hcmp) (n.fair.mul' c)
    (hcmp.mono fun _ h => h.2)
  rw [w.air_mul'] at l
  have e := (((s.cap (-2000)).mul hc).add (s.cap (-1000))).atMost (-500)
  have m' : c ≤ M ^ 2 := min_le_left ..
  linear_combination n.motion_generic hf hg + l +
    (mul_le_mul_of_nonneg_right n.total hc.nonneg) + m' + e

end Nozzle
end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
