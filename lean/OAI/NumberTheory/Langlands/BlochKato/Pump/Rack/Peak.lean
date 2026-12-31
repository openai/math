module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Rack
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.FlagNeutral

/-!
# Raw peak of a finite dart cloud

An aim is a mixture of pairings in windows, against fine states drawn
at one frame. We need to pull the optimizer for this aim into the stage,
and then into its fine locus. Here, basic peak estimates and slope control.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

open FinLaw

structure Dart (A : Lab finiteKit) (v : ℝ) where
  i : Bool
  d : B.D
  x : State T.Y A
  fine : T.Fine x v

structure Cloud (A : Lab finiteKit) where
  v : ℝ
  pos : 0 < v
  p : FinLaw (T.Dart A v)
  t : ℝ
  small : 0 < t ∧ t ≤ 1 / 2

variable {T} {v : ℝ}

def Dart.read (a : T.Dart A v) (r : T.Frame A) (Y) :=
  T.D.matchlit a.i a.d Y (T.draw r a.x)

abbrev domain (T : Rack F) := (T.D.pair F.free).dom

namespace Cloud
variable (C : T.Cloud A)

def score (r : T.Frame A) (Y) := C.p.expect fun a => a.read r Y

def gain (r : T.Frame A) (Y) := C.score r Y - T.D.fee Y / C.t

structure Peak (r : T.Frame A) (Y) : Prop where
  mem : Y ∈ T.domain
  eq : C.gain r Y = dist Y 0 ^ 2
  bound : ∀ Z ∈ T.domain, C.gain r Z ≤ pairing Y Z

variable [F.Sound] [RackAPI]

lemma score_zero (r) : C.score r 0 = 0 := by
  simp only [score, Dart.read, Deck.matchlit, T.D.view_zero, zero_pairing, expect_const]

lemma gain_zero (r) : C.gain r 0 = 0 := by
  rw [gain, C.score_zero, T.D.fee_zero, zero_div, sub_self]

lemma gain_dilate (r Y) {t} (ht : 0 ≤ t) :
    C.gain r (dilate t Y) = t * C.gain r Y := by
  have e (a : T.Dart A C.v) : a.read r (dilate t Y) = t * a.read r Y := by
    rw [Dart.read, Deck.matchlit, Score2.dilate_eq, T.D.view_scale, ← Score2.dilate_eq]
    exact pairing_dilate _ _ ht
  simp only [gain, score, e, expect_const_mul, Deck.fee]
  rw [Score2.dilate_eq, T.D.g_scale _ _ _ ht, T.D.g_scale _ _ _ ht]; ring

lemma score_lip (r Y Z) : C.score r Y - C.score r Z ≤ C.v * dist Y Z := by
  rw [score, score, ← expect_sub, mul_comm]
  apply expect_le
  intro a _
  apply le_trans ((abs_le.mp (abs_pairing_sub_le ..)).2)
  rw [T.D.view_norm, ← T.draw_zero r, T.dist_draw]
  exact mul_le_mul (T.D.view_dist ..) a.fine.norm dist_nonneg dist_nonneg

lemma peak {r} (f : Concave (Score2 F.Generic)) (dom : f.dom = T.domain)
    (h : ∀ Y ∈ T.domain, f Y = C.gain r Y) :
    C.Peak r (f.prox 1 0) := by
  let Y := f.prox 1 0
  have hy : Y ∈ T.domain := dom ▸ f.prox_mem zero_lt_one 0
  have w (Z) (hz : Z ∈ T.domain) :
      C.gain r Z - pairing Y Z ≤ C.gain r Y - dist Y 0 ^ 2 := by
    have m := f.gap' zero_lt_one 0 (dom.symm ▸ hz)
    rw [h Z hz, h Y hy, dist_comm 0 Y, dist_comm 0 Z] at m
    rw [pairing]
    linarith
  have m := w 0 T.D.fine_zero.fit.dom
  have d : dilate 2 Y ∈ T.domain := by
    rw [Score2.dilate_eq]
    exact ⟨(T.D.scale_dom _ _ _ zero_lt_two).2 hy.1,
      (T.D.scale_dom _ _ _ zero_lt_two).2 hy.2⟩
  have n := w _ d
  rw [C.gain_zero, pairing_zero] at m
  rw [C.gain_dilate _ _ zero_le_two, pairing_dilate_right _ _ zero_le_two, pairing_self] at n
  have e : C.gain r Y = dist Y 0 ^ 2 := by linarith only [m, n]
  refine show C.Peak r Y from ⟨hy, e, fun Z hz => ?_⟩
  linarith only [w Z hz, e]

end Cloud

abbrev sum (T : Rack F) := (T.D.pair F.free).mix 1 1

lemma sum_eq (T : Rack F) (Y) : T.sum Y = -T.D.fee Y := by
  rw [sum, DegreePair.mix_apply _ zero_lt_one zero_lt_one, one_mul, one_mul, Deck.fee, neg_neg]
  rfl

variable [F.Sound] [RackAPI]

lemma fit {Y} (h : T.sum.SlopeLe Y v) : T.D.Fit Y v := by
  have r := T.D.reserve T.dv.adm_free.finite
  rw [Deck.pay_free] at r
  have a := DegreePair.slopeLe_of_mix zero_lt_one zero_lt_one
    (r.ray zero_lt_one zero_lt_one) h
  simp only [mul_zero, sub_zero, Real.sqrt_sq h.nonneg, div_one] at a
  rintro (_|_); exact a.1; exact a.2

namespace Cloud.Peak

variable {C : T.Cloud A} {r : T.Frame A} {Y Z : Score2 F.Generic}

omit [F.Sound] [RackAPI] in
lemma stiff (p : C.Peak r Y) (hz : Z ∈ T.domain)
    (h : C.gain r Y - dist Y 0 ^ 2 / 2 ≤ C.gain r Z - dist Z 0 ^ 2 / 2) :
    Z = Y := by
  have w := p.bound _ hz
  rw [pairing] at w
  rw [eq_comm, ← dist_eq_zero]
  nlinarith only [h, w, p.eq]

lemma size (p : C.Peak r Y) : dist Y 0 ≤ C.v := by
  have w := C.score_lip r Y 0
  have e := p.eq
  rw [C.score_zero, sub_zero] at w
  rw [gain] at e
  nlinarith only [w, e, C.pos, div_nonneg (T.D.fee_nonneg p.mem) C.small.1.le]

lemma fit (p : C.Peak r Y) : T.D.Fit Y C.v := by
  apply Rack.fit
  refine ⟨p.mem, C.pos.le, fun Z hz => ?_⟩
  rw [T.sum_eq, T.sum_eq]
  have g : C.gain r Z - C.gain r Y ≤ C.v * dist Y Z := by
    rw [p.eq, ← pairing_self]
    apply (sub_le_sub_right (p.bound _ hz) _).trans
    rw [pairing_comm Y Z]
    apply ((abs_le.mp (abs_pairing_sub_le ..)).2).trans
    rw [dist_comm Z, mul_comm]
    exact mul_le_mul_of_nonneg_right p.size dist_nonneg
  have z : (-T.D.fee Z - -T.D.fee Y) / C.t ≤ C.v * dist Y Z * 2 := by
    rw [gain, gain] at g
    rw [sub_div, neg_div, neg_div]
    linarith only [g, C.score_lip r Y Z]
  apply ((div_le_iff₀ C.small.1).mp z).trans
  rw [mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg C.pos.le dist_nonneg) (by linarith [C.small.2])

end Cloud.Peak

lemma fee_clip {Y} (h : Y ∈ T.domain) (a b) :
    Y.clip a b ∈ T.domain ∧ T.D.fee (Y.clip a b) ≤ T.D.fee Y := by
  have ax (i) : Y.clip a b ∈ (F.free.pot i).dom ∧
      T.D.g F.free i Y ≤ T.D.g F.free i (Y.clip a b) := by
    have m : Y ∈ (F.free.pot i).dom := by cases i; exact h.1; exact h.2
    have w := (F.neutral i).lovasz_le_clip Y.toScore a b
    have p := F.free.potentialFacts i
    have n := (p.mem_dom (Y.clip a b)).mpr (ne_bot_of_le_ne_bot ((p.mem_dom Y).mp m) w)
    rw [T.g_eq, T.g_eq]
    refine ⟨n, mul_le_mul_of_nonneg_left ?_ T.pos.le⟩
    rw [← EReal.coe_le_coe_iff, ← p.lovasz_eq m, ← p.lovasz_eq n]
    exact w
  exact ⟨⟨(ax false).1, (ax true).1⟩, neg_le_neg (add_le_add (ax false).2 (ax true).2)⟩

lemma view_clip (T : Rack F) (i d Y a b) :
    T.D.view i d (Y.clip a b) = (T.D.view i d Y).clip a b := by
  ext t
  rw [T.D.view_ge, Score2.toScore_clip, Score.ge_clip,
    Score2.toScore_clip, Score.ge_clip, T.D.view_ge]
  split
  · rw [T.D.tint_top]
  split
  · rfl
  rw [T.D.tint_bot]

lemma Cloud.Peak.range {C : T.Cloud A} {r Y} (p : C.Peak r Y) : Y.InRange (-C.v) C.v := by
  let Z := Y.clip (-C.v) C.v
  obtain ⟨m, h⟩ := fee_clip p.mem (-C.v) C.v
  have w : C.score r Y - C.score r Z ≤ dist Y 0 ^ 2 / 2 - dist Z 0 ^ 2 / 2 := by
    rw [score, score, ← expect_sub]
    apply expect_le
    intro a _
    rw [Dart.read, Dart.read, Deck.matchlit, Deck.matchlit, pairing, pairing, T.D.view_norm,
      T.D.view_norm a.i a.d Z]
    have e := Score2.dist_clip_clip_le (T.D.view a.i a.d Y)
      (T.D.view a.i a.d (T.draw r a.x)) (-C.v) C.v
    have s : (T.draw r a.x).clip (-C.v) C.v = T.draw r a.x := by
      ext1; rw [Score2.toScore_clip, (a.fine.draw r).range.clip_eq]
    rw [← T.view_clip, ← T.view_clip, s] at e
    linarith only [pow_le_pow_left₀ dist_nonneg e 2]
  have e : Z = Y := by
    apply p.stiff m
    rw [gain, gain]
    linarith only [w, div_le_div_of_nonneg_right h C.small.1.le]
  rw [← e]
  exact Y.toScore.inRange_clip (by linarith [C.pos])

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump
