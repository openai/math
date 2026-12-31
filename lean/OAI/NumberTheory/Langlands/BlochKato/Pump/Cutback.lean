module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Carousel
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Tail
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BlochKato.Pump.Rack.Recover
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.BlochKato.Doubling

/-!
# Cutback lemma

Eventually each plotted approximation has controlled clipping error.
Direct debit estimate on the last legs of any exact sequence of doublings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN _root_.MeasureTheory _root_.Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] {A A' : Lab finiteKit}

namespace Carousel

variable (R : Carousel F) {n : ℕ}

variable [RackAPI]

lemma law_place (p q : Place A) (x) :
    (R.K.draw p x).law = (R.K.draw q x).law := by
  obtain ⟨c, h⟩ := q.exists_sends p
  rw [← R.good.cart.draw_sends h, Score2.toScore_smul, Score.smul_eq, RankMono.law_mapScore]
  change (1 : NNReal) • _ = _
  rw [one_smul]

open ArithmeticIntersections.Packet in
lemma law_double (p : Place A) (q : Place (A.prod A)) (x) :
    (R.K.draw q (x ⊗ₑ x)).law = ((R.K.draw p x).law.prod (R.K.draw p x).law).map
      (fun z => z.1 + z.2) := by
  obtain ⟨z, h⟩ := Place.exists_disjoint A (.of_finite p.finite)
  rw [R.law_place q (z.prod p h), R.good.cart.draw_tens]
  obtain ⟨v, l, r⟩ := R.good.cart.sweep.bare.fork (.of_finite z.finite) (.of_finite p.finite) h
  have prop (w : Place A) (t : ℝ) : Supports w.wires ((R.K.draw w x).ge t) :=
    (R.good.cart.draw_on w x).2.1.map (fun y => y.ge t) (fun _ => rfl)
  have el : v.leftHom.mapScore (R.K.draw z x) = (R.K.draw z x).toScore := by ext t; exact l _ (prop _ _)
  have er : v.rightHom.mapScore (R.K.draw p x) = (R.K.draw p x).toScore := by ext t; exact r _ (prop _ _)

  have e := v.law_tensor (R.K.draw z x) (R.K.draw p x)
  rw [IndepPair.tensor, el, er, R.law_place z p] at e
  exact e

lemma draw_norm (p : Place A) (x) : dist (R.K.draw p x) 0 = dist x 0 := by
  rw [← R.good.cart.draw_zero p, R.good.cart.dist_draw]

lemma debit (p : Place A) (q : Place (A.prod A)) (x) {k} (hk : 0 < k) :
    debit (R.K.draw q (x ⊗ₑ x)) k ≤ 2 * debit (R.K.draw p x) k := by
  apply debit_double _ _ (R.K.mean_draw ..) R.good.cart.sweep.bare.one (R.law_double p q x) _ hk
  rw [R.draw_norm, R.draw_norm, dist_tens_zero_sq, two_mul]

omit [RackAPI] in
lemma infinity {k} (hk : 0 < k) : Tendsto (fun m => k / R.u m) atTop atTop := by
  have h : Tendsto (fun m : ℕ => Real.sqrt 2 ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.lt_sqrt_of_sq_lt (by norm_num))
  have h' := h.const_mul_atTop (div_pos hk R.d.property)
  apply h'.congr'
  filter_upwards with m
  dsimp [u, repScale]
  rw [inv_pow, div_mul_eq_div_div, div_inv_eq_mul]

variable [ReplicaAPI] {k ε : ℝ}

def loss (y : State (R.Y n) A) (k : ℝ) :=
  dist ((R.plot y).clip (-k) k) (R.plot y)

lemma starting (x : State R.X (rep n A)) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∃ y,
      R.insert m y = repEmbed R.d x ∧ R.loss y k ≤ 2 * dist (repEmbed R.d x) 0 ^ 2 / k + ε := by
  let X m := R.K.draw (R.pin m A).p (repFurther x m)
  have step m (h : n ≤ m) (r) (hr : 0 < r) :
      Pump.debit (X (m+1)) r ≤ 2 * Pump.debit (X m) r := by
    unfold X
    rw [repFurther_succ x h]
    exact R.debit (A := rep m A) _ _ _ hr
  have b2 (m) : R.u (m+1)^2 * 2 = R.u m ^ 2 := by
    rw [u, repScale_succ_sq]
    exact div_mul_cancel₀ _ (by norm_num)
  filter_upwards [late_clip n X R.u R.pos b2 hk (R.infinity hk) step he, eventually_ge_atTop n] with m hm h
  obtain ⟨y, w⟩ := R.wound (repFurther x m)
  rw [← repEmbed_further R.d x h]
  refine ⟨y, ?_, ?_⟩
  · rw [← w]; rfl
  dsimp only [X] at hm
  rw [← repEmbed_zero R.d R.X A m, dist_repEmbed, loss, R.plot_eq,
    ← R.unwind, w, R.good.cart.draw_dilate, Score2.dilate_eq]
  rw [R.draw_norm] at hm
  exact hm

omit [ReplicaAPI] in
lemma loss_le (y z : State (R.Y n) A) (k : ℝ) : R.loss y k ≤ R.loss z k + 2 * dist y z := by
  have g : dist (R.plot y) (R.plot z) = dist y z := (R.T n).dist_draw _ _ _
  have h : dist ((R.plot y).clip (-k) k) ((R.plot z).clip (-k) k) ≤ dist y z := by
    rw [← g]
    apply Score2.dist_clip_clip_le
  refine (dist_triangle4 _ ((R.plot z).clip (-k) k) (R.plot z) _).trans ?_
  rw [dist_comm (R.plot z), g, loss]
  linarith only [h]

lemma clipping (x : State R.Z A) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n in UFrame.omega.f, ∀ y,
      R.loss y k ≤ 2 * dist x 0 ^ 2 / k + 2 * dist (R.insert n y) x + ε := by
  let f y := 2 * dist y 0 ^ 2 / k + 2 * dist x y
  have h : f x < 2 * dist x 0 ^ 2 / k + ε/2 := by simp [f, he]
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨m, j⟩ := (((cf.tendsto x).comp (repTo_realizer x).tendsto).eventually (gt_mem_nhds h)).exists
  let z := repRealizer x m
  change 2 * dist (repEmbed R.d z) 0 ^ 2 / k + 2 * dist x (repEmbed R.d z) <
    2 * dist x 0 ^ 2 / k + ε/2 at j

  apply Eventually.filter_mono UFrame.omega_le_atTop
  filter_upwards [R.starting z hk (half_pos he)] with n hn y
  obtain ⟨w, e, b⟩ := hn
  refine (R.loss_le y w k).trans ?_
  rw [← (R.insert n).dist_eq, e]
  linarith only [b, j, dist_triangle (R.insert n y) x (repEmbed R.d z)]

end Carousel

/-! ## Clip, remove mean, round -/

lemma amputate {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (one : rk (⊤ : L) = 1) {k : ℝ} (hk : 0 < k)
    (X : Score2 L) (hx : X.mean = 0) :
    ∃ (Y : Score2 L) (f : ℝ → ℝ) (hf : Monotone f), Y.toScore = X.map f hf ∧
      Y.mean = 0 ∧ Y.InRange (-k) k ∧
      dist X Y ≤ dist (X.clip (-(k/2)) (k/2)) X := by
  let z := X.clip (-(k/2)) (k/2)
  let g t := max (min t (k/2)) (-(k/2))
  have gm : Monotone g := fun _ _ h => max_le_max (min_le_min h le_rfl) le_rfl
  refine ⟨z.addConst (-z.mean), (fun t => g t + -z.mean),
    (fun _ _ h => add_le_add (gm h) le_rfl), ?_, ?_, ?_, ?_⟩
  · have e : z.toScore = X.map g gm := X.clip_eq_map ..
    rw [Score2.toScore_addConst]
    conv_lhs => arg 1; rw [e]
    unfold Score.addConst
    exact ((X.realizes.map _ _).map _ _).eq_of (X.realizes.map _ _) (fun _ => rfl)
  · rw [Score2.mean_addConst, one]; ring
  · have h : z.InRange (-(k/2)) (k/2) := Score.inRange_clip X.toScore (by linarith only [hk])
    rw [Score2.toScore_addConst]
    have l1 (c) : (Score.constant c : Score L).L1 := (Score2.constant c).l2.l1
    have a := Score.mean_monotone (l1 _) z.l2.l1 h.1
    have b := Score.mean_monotone z.l2.l1 (l1 _) h.2
    rw [Score.mean_constant, one] at a b
    exact (h.addConst _).mono (by linarith only [b]) (by linarith only [a])
  · rw [dist_comm _ X]
    apply le_of_sq_le_sq _ dist_nonneg
    have e (t) : dist X (z.addConst t)^2 =
        dist X z^2 + 2*t*(z.mean - X.mean) + rk (⊤ : L) * t^2 :=
      BTMetric.dist_shift_right_sq X z t
    rw [e, hx, one]
    change _ ≤ dist X z^2
    linarith only [sq_nonneg z.mean]

namespace Carousel

variable (R : Carousel F) {n : ℕ}
variable [RackAPI] [F.Sound] {k c ε : ℝ}

lemma trim {x : State (R.Y n) A} (h : (R.deck n).Fit (R.plot x) c) (hk : 0 < k) (ck : c ≤ k)
    (he : 0 < ε) :
    ∃ y, (R.T n).Fine y k ∧ (R.deck n).Fit (R.plot y) c ∧
      dist x y ≤ R.loss x (k/2) + ε ∧
      ∀ g : Gate A A, push g x = x → push g y = y := by
  obtain ⟨Z, f, hf, e, m, b, d⟩ := amputate R.good.cart.sweep.bare.one hk (R.plot x) ((R.T n).mean ..)
  obtain ⟨z, hz, sz⟩ := Rack.remap e m
  subst Z
  obtain ⟨y, a, Fy, dy, sy⟩ := (R.T n).round_at (h.map hf e) ck hk b he
  refine ⟨y, a, Fy, (dist_triangle x z y).trans (add_le_add ?_ dy), fun g hx => sy g (sz g hx)⟩
  rw [← (R.T n).dist_draw (R.pin n A)]
  exact d

variable [ReplicaAPI] [ReplicaGradesAPI]

lemma shadow {x : State R.Z A} {h}
    (hx : Free R.E h x) (hc : 0 < c) (hcost : h < c^2/2) (ck : c ≤ k) :
    ∀ᶠ n in UFrame.omega.f, ∃ y,
      (R.T n).Fine y k ∧ (R.deck n).Fit (R.plot y) c ∧
      dist (R.near x n) y ≤ 4 * dist x 0^2 / k + 7*c ∧
      ∀ g : Gate A A, push g x = x → push g y = y := by
  have hk := hc.trans_le ck
  filter_upwards [R.soft hx hc hcost, R.clipping x (half_pos hk) hc,
    Metric.tendsto_nhds.mp (R.converges x) c hc] with n h b a
  obtain ⟨z, f, d, _, s⟩ := h
  obtain ⟨y, q, p, e, sy⟩ := R.trim f hk ck hc
  refine ⟨y, q, p, ?_, fun g hg => sy g (s g hg)⟩
  have t := dist_triangle (R.insert n z) (R.insert n (R.near x n)) x
  rw [(R.insert n).dist_eq, dist_comm z] at t
  specialize b z
  rw [div_div_eq_mul_div, show 2 * dist x 0^2 * 2 = 4 * dist x 0^2 by ring] at b
  linarith only [dist_triangle (R.near x n) z y, t, a, b, d, e]

lemma shadows (x : State R.Z A) (hx : Free R.E 0 x) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ n in UFrame.omega.f, ∃ y,
      (R.T n).Fine y k ∧ (R.T n).fee y ≤ ε ∧
      dist (R.insert n y) x ≤ 10 * dist x 0 ^ 2 / k + ε ∧
      ∀ g : Gate A A, push g x = x → push g y = y := by
  obtain ⟨c, hc, ck, t, u⟩ : ∃ c > 0, c ≤ k ∧ c ≤ ε/10 ∧ c ≤ ε/(2*k) :=
    ⟨_, lt_min hk (lt_min (by positivity) (by positivity)), min_le_left ..,
      (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
  filter_upwards [R.shadow hx hc (by positivity) ck,
    Metric.tendsto_nhds.mp (R.converges x) c hc] with n h a
  obtain ⟨y, f, p, d, s⟩ := h
  refine ⟨y, f, ?_, ?_, s⟩
  · have h := (R.T n).fee_bound ((R.deck n).fine_zero.fit.dom) p
    rw [Deck.fee_zero, sub_zero, dist_comm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (Deck.Fine.norm f) (by positivity)).trans
      ((show 2*c*k = c*(2*k) by ring).le.trans ((le_div_iff₀ (by positivity)).mp u)))
  · refine (dist_triangle _ (R.insert n (R.near x n)) _).trans ?_
    rw [(R.insert n).dist_eq, dist_comm y]
    have h : 4 * dist x 0^2 / k ≤ 10 * dist x 0^2 / k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hk.le
    linarith only [d, a, t, h, hc]

end Carousel
end OAI.NumberTheory.Langlands.BlochKato.Pump
