module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogStep
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FaceNeighborhood
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TwoSlices
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay

/-!
# A full trail from the origin to a polygon vertex
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace Trail
open Set Real FlagGeneration.GrowthBounds
open scoped unitInterval

private lemma start (B : BoundaryPair E ι) :
    ∃ l : ℝ, 1 ≤ l ∧ ∀ (d : Depth) y u, bulk B y ≤ exp d.u → ‖u‖ ≤ exp d.u →
      ∃ r, FaceChart B y u d r ∧ exp (-(l*d.u)) ≤ r/3 := by
  obtain ⟨s,h⟩ := cabin B
  refine ⟨(s.eval 0:ℝ)+3, by linarith [(Nat.cast_nonneg (s.eval 0) : (0:ℝ) ≤ _)],
    fun d y u hy hu => ?_⟩
  obtain ⟨r,k,l⟩ := h 0 d y u hy hu
  refine ⟨r,k,?_⟩
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by have := k.pos; positivity), inv_div,
    add_mul,exp_add,exp_nat_mul,mul_comm (_^_),div_eq_mul_inv]
  apply mul_le_mul _ l.zup (inv_nonneg.mpr k.pos.le) (exp_pos _).le
  linarith [add_one_le_exp (3*d.u),d.one]

lemma pad (C : ℝ) :
    ∃ l : ℝ, 1 ≤ l ∧ ∀ d : ℝ, 1 ≤ d → C*exp d ≤ exp (l*d) := by
  refine ⟨|C|+1, by linarith [abs_nonneg C],fun d hd => ?_⟩
  rw [add_mul,one_mul,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith [le_abs_self C, le_mul_of_one_le_right (abs_nonneg C) hd,add_one_le_exp (|C| *d)]

private lemma radius (b : NearbyMark B) (C : ℝ) :
    ∃ l : ℝ, ∀ {d t : ℝ}, 1 ≤ d → l*d ≤ t → ∀ y, bulk B y ≤ C*exp d →
      ‖Puiseux.q (logRay t)‖ < 2*b.rad y := by
  obtain ⟨p,-,h⟩ := pad C
  refine ⟨b.power*p,fun {d t} hd ht y hy => ?_⟩
  rw [norm_q_logRay]
  refine lt_of_le_of_lt (b := b.rad y) ?_ (by linarith [b.pos y])
  rw [b.formula, exp_neg]
  have k := bulk_pos B y
  rw [mul_assoc] at ht
  apply inv_anti₀ (by positivity)
  exact (pow_le_pow_left₀ k.le (hy.trans (h d hd)) _).trans
    ((exp_nat_mul ..).ge.trans (exp_le_exp.mpr ht))

lemma log_bill {l : ℝ} (hl : 1 ≤ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 1 ≤ d →
      1 ≤ C*log (2*d) ∧ log (2*(l*d)+1) ≤ C*log (2*d) := by
  obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (exp 1+l+1) (show (1:ℝ)<2 by norm_num)
  refine ⟨↑(m+1), by positivity, fun d hd => ?_⟩
  have q := h.le.trans (pow_le_pow_left₀ (by norm_num) (show 2 ≤ 2*d by linarith) m)
  rw [← log_pow,pow_succ]
  constructor
  · rw [← exp_le_exp,exp_log (by positivity)]
    exact ((by linarith : exp 1 ≤ _).trans q).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  · apply log_le_log (by positivity)
    nlinarith [exp_pos 1]

@[expose] def obstacles (B : BoundaryPair E ι) (x u : ι → ℂ) (t : ℝ) :=
  holes B x u 0 ∪ holes B x u (Puiseux.q (logRay t))

omit [Fintype ι] [FiniteDimensional ℚ E] in
lemma obstacle_count (B : BoundaryPair E ι) (x u) (t) :
    (obstacles B x u t).card ≤ span B + span B :=
  (Finset.card_union_le ..).trans (Nat.add_le_add (holes_card ..) (holes_card ..))

structure Course (b : NearbyMark B) (x u : ι → ℂ) (a : ℂ) (t k : ℝ) : Prop where
  safe (i : I) : x + ((i:ℝ)*a:ℂ) • u ∈ B.face.good
  paid (y : B.D.Mark) : center B y = x →
    ∀ {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}, V.Good →
      Step V (b.seat y (logRay t)) (b.seat (leg B y u a) (logRay t))
        (k * cap V.vine.pair)

theorem course (b : NearbyMark B) {c : ℝ} (hc : 1 ≤ c) :
    ∃ T K : ℝ, 0 ≤ K ∧ ∀ {x}, x ∈ B.face.good →
      ∀ {d t : ℝ}, 1 ≤ d → T*d ≤ t → size B x ≤ exp d →
      ∀ {u}, ‖u‖ ≤ exp d →
      ∀ {a}, Away (obstacles B x u t) c a →
        Course b x u a t (K*log (2*d)) := by
  obtain ⟨l,hl,sl⟩ := start B
  obtain ⟨T,rt⟩ := radius b (c^span B + 1)
  obtain ⟨C,hC,bill⟩ := log_bill hl
  have cp : 0 ≤ c := zero_le_one.trans hc
  have ch := one_le_pow₀ (n := span B) hc
  let N := span B + span B
  refine ⟨T, 32*C + 64*((N:ℝ)+1)*(c+1)*2*C, by positivity, ?_⟩
  intro x hx d t hd ht hxu u hu a k
  have ok {v} := k.stable (t := v) Finset.subset_union_left hx
  refine ⟨fun i => (ok i.prop).1,?_⟩
  intro y e n _ _ V hv
  subst x
  have rs z (hz : bulk B z ≤ 2 * exp d) := rt hd ht z
    (hz.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos d).le))
  obtain ⟨r,cab,reach⟩ := sl ⟨d,hd⟩ y u hxu hu
  let atQ s := b.seat (leg B y u s) (logRay t)
  have s0 := step_small hv (f := atQ) (show 0 < r/3 by linarith [cab.pos])
    (show dist ((exp (-(l*d)):ℝ)*a) 0 ≤ (r/3) by
      rw [dist_zero_right, norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_right (exp_pos _).le k.norm).trans reach)
    (fun z hz =>
      have hzr : ‖z‖ < r := by simpa [show 3*(r/3) = r by ring] using hz
      b.slice (cab.leg_slice hzr) analyticAt_const (rs _ (by
        rw [bulk,center_leg B _ _ _ (cab.clear hzr)]; exact (cab.good _ hzr).2)))
  unfold atQ at s0; rw [leg_start] at s0
  have passed (v : ℝ) (h : v ∈ Icc 0 1) :
      corridor B y u (v*a) ∧ ‖Puiseux.q (logRay t)‖ ≤ 2*b.rad (leg B y u (v*a)) := by
    have cl : corridor B y u (v*a) := by
      intro i
      rw [← mul_assoc,← Complex.ofReal_mul]
      exact (ok ⟨mul_nonneg i.prop.1 h.1, (mul_le_of_le_one_left h.1 i.prop.2).trans h.2⟩).1
    refine ⟨cl,(rt hd ht _ ?_).le⟩
    rw [bulk,center_leg B _ _ _ cl,add_mul,one_mul]
    exact (ok h).2.trans (add_le_add (mul_le_mul_of_nonneg_left hxu (pow_nonneg cp _)) hu)
  apply (s0.trans (log_step hv b (one_le_mul_of_one_le_of_one_le hl hd)
    k Finset.subset_union_right (rs y (hxu.trans (by linarith [exp_pos d]))).le
    passed (N := N) (obstacle_count ..))).mono
  have cp' : 0 ≤ cap V.vine.pair := zero_le_one.trans cap_ge_one
  set sq := C*log (2*d)
  calc
    _ ≤ 32*cap V.vine.pair*sq + 64 * cap V.vine.pair *
        (((N:ℝ)+1)*((c+1)*(2*sq))) := by
      apply add_le_add (le_mul_of_one_le_right (by positivity) (bill d hd).1)
      gcongr
      exact (bill d hd).2
    _ = _ := by unfold sq; ring

end Trail
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
