module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Cutback
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Film
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Torch
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps

/-!
# Exposure at a light pair

Approximate each near-print by a shifted torch, comparing squared costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] {A A' : Lab finiteKit}

namespace Carousel

open Geometry.Langlands

variable (R : Carousel F) {n : ℕ}

variable {s : Scale}

structure Lit (s : Scale) (a x : State (R.Y n) A) : Prop where
  near : s.Cap (-40) (dist a x)
  size : s.Cap 2 (dist a 0)
  width : s.Cap 2 (dist x 0)
  fit : (R.deck n).Fit (R.plot x) (s (-4000))
  fine : (R.T n).Fine x (s 50)

def bright (s : Scale) (x : State (R.Y n) A) := (R.plot x).addConst (s 50)

variable [RackAPI]

lemma light [F.Sound] [ReplicaAPI] [ReplicaGradesAPI]
    {x : State R.Z A} (hx : Tiny R.E s x) :
    ∀ᶠ n in UFrame.omega.f, ∃ y, R.Lit s (R.near x n) y := by
  have b : s (-10000) < s (-4000)^2/2 := by
    rw [s.sq]
    rw [lt_div_iff₀ (by norm_num), mul_comm]
    exact (mul_lt_mul_of_pos_right (by norm_num : (2:ℝ) < 3) (s.pos _)).trans_le
      (((s.const 3).mul (s.cap (-10000))).atMost _)
  have d : s.Cap 1 (dist x 0) := ⟨dist_nonneg, hx.size⟩
  filter_upwards [R.shadow hx.toFree (s.pos _) b (s.mono (m := 50)),
    Metric.tendsto_nhds.mp (R.converges x) _ (s.pos 1)] with n h hn
  obtain ⟨y, f, p, r, _⟩ := h
  have m := ((((s.const 4).mul d.sq).div 50 le_rfl).add ((s.const 7).mul (s.cap (-4000))))

  have u := (m.lower r dist_nonneg).widen (-40)
  have v : dist (R.near x n) 0 ≤ 2 * s 1 := by
    rw [← (R.insert n).dist_eq, (R.insert n).map_zero, two_mul]
    exact (dist_triangle _ x _).trans (add_le_add hn.le d.le)
  refine ⟨y, u, ⟨dist_nonneg, v.trans (s.two.mul (s.cap 1)).le⟩, ⟨dist_nonneg, ?_⟩, p, f⟩
  refine (dist_triangle _ (R.near x n) _).trans ?_
  rw [dist_comm y]
  linarith only [v, u.atMost 1,
    show 3*s 1 ≤ s 2 from ((s.const 3).mul (s.cap 1)).le]

variable {R} {a b x y : State (R.Y n) A}

omit [RackAPI] in
lemma Lit.dist0 (hx : R.Lit s a x) (hy : R.Lit s b y) : s.Cap 3 (dist a b) :=
  (hx.size.add hy.size).lower (dist_triangle_right ..) dist_nonneg

omit [RackAPI] in
lemma Lit.dist1 (hx : R.Lit s a x) (hy : R.Lit s b y) : s.Cap 3 (dist x y) :=
  (hx.width.add hy.width).lower (dist_triangle_right ..) dist_nonneg

lemma Lit.push [F.Sound] (hx : R.Lit s a x) (g : Gate A A') :
    R.Lit s (push g a) (push g x) where
  near := (dist_push g a x).symm ▸ hx.near
  size := by rw [← push_zero _ g, dist_push]; exact hx.size
  width := by rw [← push_zero _ g, dist_push]; exact hx.width
  fit := by
    obtain ⟨c, h⟩ := (R.T n).turn _ (R.pin n A') g
    rw [plot, h]
    exact (R.T n).fit_smul c hx.fit
  fine := (R.T n).fine_push g hx.fine

lemma Lit.torch [F.Sound] (hx : R.Lit s a x) :
    (R.deck n).Torch s (R.bright s x) where
  fit := hx.fit.shift _
  range := (hx.fine.range.addConst _).mono (by rw [neg_add_cancel])
    (((s.cap 50).add (s.cap 50)).atMost 60)
  finite := hx.fine.finite.map _ (fun _ _ h => add_le_add h le_rfl)

lemma plot_dist (R : Carousel F) (x y : State (R.Y n) A) : dist (R.plot x) (R.plot y) = dist x y :=
  (R.T n).dist_draw ..

lemma bright_dist (R : Carousel F) (s : Scale) (x y : State (R.Y n) A) :
    dist (R.bright s x) (R.bright s y) = dist x y :=
  (BTMetric.dist_shift_shift (R.plot x) (R.plot y) (s 50)).trans (R.plot_dist ..)

lemma bright_push (R : Carousel F) (s : Scale) (x : State (R.Y n) A) (g : Gate A A) :
    ∃ c : Circuit, R.bright s (push g x) = c • R.bright s x := by
  obtain ⟨c, h⟩ := (R.T n).turn (R.pin n A) (R.pin n A) g
  refine ⟨c, Score2.toScore_injective ?_⟩
  rw [bright, plot, h, bright, Score2.toScore_smul, Score2.toScore_addConst, Score2.toScore_addConst,
    Score2.toScore_smul, Score.smul_eq, Score.smul_eq, RankMono.mapScore_addConst]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {e : Eye R.X Ω} {t : ℝ}

omit [MeasurableSpace Ω] in
lemma bright_print {W : Type} [Lattice W] {S : Ω → Scope F.Generic W}
    (he : R.K.Sees e S) (ht : 0 < t) (x y : State (R.Y n) A)
    {ω} (h : (S ω).Valid) (s : Scale) :
    (R.deck n).flash (S ω) (R.bright s x) (R.bright s y) t = R.printSq e t x y ω := by
  rw [R.print_eq he ht]
  let v := (R.u n)⁻¹ * t
  have g (z : State (R.Y n) A) : sunspot (S ω) (R.bright s z) v =
      shift (sunspot (S ω) (R.plot z) v) (v * s 50) := by
    have d : dilate v (R.bright s z) = (dilate v (R.plot z)).addConst (v * s 50) :=
      dilate_shift (R.plot z) (mul_nonneg (inv_nonneg.mpr (R.pos n).le) ht.le) (s 50)
    rw [sunspot, d]
    exact (Scope.SunAPI.sunFacts h).1.sun_add ..
  change beam _ _ _ v = beam _ _ _ v
  rw [beam, g, g, BTMetric.dist_shift_shift]; rfl

omit [RackAPI] in
lemma Lit.margin (hx : R.Lit s a x) (hy : R.Lit s b y) :
    (dist a b + dist x y) * (dist a x + dist b y) ≤ s (-30) :=
  (((hx.dist0 hy).add (hx.dist1 hy)).mul (hx.near.add hy.near)).atMost _

omit [RackAPI] in
lemma Lit.fuzz (hx : R.Lit s a x) (hy : R.Lit s b y) :
    dist a b ^ 2 ≤ dist x y ^ 2 + s (-30) := by
  rw [← sub_le_iff_le_add', sq_sub_sq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hx.margin hy)
  rw [dist_comm b y]
  linarith only [dist_triangle4 a x y b]

lemma Lit.more (hx : R.Lit s a x) (hy : R.Lit s b y) (he : e.Law μ) (ht : 0 < t) (ω) :
    R.printSq e t a b ω ≤ R.printSq e t x y ω + s (-30) :=
  (R.print_shift he ht a b x y ω).trans (add_le_add le_rfl (hx.margin hy))

lemma Lit.less (hx : R.Lit s a x) (hy : R.Lit s b y) (he : e.Law μ) (ht : 0 < t) (ω) :
    R.printSq e t x y ω ≤ R.printSq e t a b ω + s (-30) := by
  apply (R.print_shift he ht x y a b ω).trans
  rw [dist_comm x a, dist_comm y b, add_comm (dist x y)]
  exact add_le_add le_rfl (hx.margin hy)

variable [RepEyeAPI] [ReplicaAPI] [MeasurableSpace.CountablyGenerated Ω] [SigmaFinite μ] [NeZero μ]

lemma average [F.Sound] [ReplicaGradesAPI]
    (he : e.Law μ) (ht : 0 < t) {w : Ω → ℝ}
    (hw : Integrable w μ) (hn : 0 ≤ w)
    {M : ℝ} (hm : (∫ ω, w ω ∂μ) ≤ M)
    {x y : State R.Z A} (hx : Tiny R.E s x) (hy : Tiny R.E s y)
    (h : ∀ {n} {a x b y : State (R.Y n) A}, R.Lit s a x → R.Lit s b y →
      (∫ ω, w ω * (dist x y ^ 2 - R.printSq e t x y ω) ∂μ) ≤ M * s (-10)) :
    (∫ ω, w ω * (dist x y ^ 2 - blink (e.repl μ R.d) t x y ω) ∂μ) ≤ M * s (-5) := by
  have := R.cone
  simp only [mul_sub]
  rw [integral_sub (hw.mul_const _) (blink_int (R.replica_law he) ht x y hw), integral_mul_const]
  have d : Tendsto (fun n => dist (R.near x n) (R.near y n)^2) UFrame.omega.f (𝓝 (dist x y^2)) := by
    simpa only [Geo.Embed.dist_eq] using ((R.converges x).dist (R.converges y)).pow 2
  refine le_of_tendsto ((d.const_mul _).sub (R.print_weak he x y t w hw)) ?_
  filter_upwards [R.light hx, R.light hy] with n hx' hy'
  obtain ⟨x', lx⟩ := hx'
  obtain ⟨y', ly⟩ := hy'
  let a := R.near x n
  let b := R.near y n

  have p : (∫ ω, w ω * R.printSq e t x' y' ω ∂μ) ≤
      (∫ ω, w ω * R.printSq e t a b ω ∂μ) + (∫ ω, w ω ∂μ) * s (-30) := by
    rw [← integral_mul_const, ← integral_add (R.print_int he ht a b hw) (hw.mul_const _)]
    refine integral_mono (R.print_int he ht x' y' hw)
      ((R.print_int he ht a b hw).add (hw.mul_const _)) (fun ω => ?_)
    dsimp
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (lx.less ly he ht ω) (hn _)
  specialize h lx ly
  simp only [mul_sub] at h
  rw [integral_sub (hw.mul_const _) (R.print_int he ht x' y' hw), integral_mul_const] at h
  have wn : 0 ≤ ∫ ω, w ω ∂μ := integral_nonneg hn
  have g : s (-10) + 2 * s (-30) ≤ s (-5) :=
    ((s.cap _).add (s.two.mul (s.cap _))).atMost _
  linarith only [mul_le_mul_of_nonneg_left (lx.fuzz ly) wn, h, p,
    mul_le_mul_of_nonneg_left g (wn.trans hm), mul_le_mul_of_nonneg_right hm (s.nn (-30))]

end Carousel
end OAI.NumberTheory.Langlands.BlochKato.Pump
