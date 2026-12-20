module
public import OAI.NumberTheory.BSD.C05.Gauss.Centered
import OAI.NumberTheory.BSD.C05.Gauss.Rotate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
import OAI.NumberTheory.RankCircuits.Cash

open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast

public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.GFrame.Studio.State

variable {T : Studio}

@[expose] public section

structure SpinHit (s : T.State) (X : T.P.Swatch) (a : ℝ) (F J B : s.F) : Prop where
  ok : s.ok B
  hit : s.D B X + a * (pair F B + pair J B) = size B ^ 2
  support {w : s.F} : s.ok w → s.D w X + a * (pair F w + pair J w) ≤ pair B w

/-- Mixed optimizer-pay bound. Requests X, Y charged (F,J with
equal weights a and a u² respectively); mixed request Z charged
(F,J with weights −a u, a u respectively). -/
def SpinPay (s : T.State) (X Y Z : T.P.Swatch) (k a u : ℝ) (F J B : s.F) : Prop :=
  T.e X Y + a * (s.D F Y + s.D J Y) + a * u^2 * (s.D F X + s.D J X) +
    (a*u)^2 * size (cadd F J)^2 -
    k * ((-2) * (a*u) * (s.D F Z - s.D J Z) + (a*u)^2 * dist F J ^ 2) ≤
  s.D B Y + a * u^2 * (pair F B + pair J B)

class Spin : Prop where
  obtain_pay {T : Studio} (s : T.State) (i : T.P.I) (x y : T.P.axis i → ℝ)
      {a : ℝ} (ha : 0 ≤ a) (u : ℝ) {F J : s.F} (hF : s.ok F) (hJ : s.ok J) :
    ∃ B, s.SpinHit (T.P.probe i x) a F J B ∧
      s.SpinPay (T.P.probe i x) (T.P.probe i y) (T.P.mix i x y) (T.P.k i) a u F J B
  usc {T : Studio} (s : T.State) :
    UpperSemicontinuousOn (fun z => s.D z.1 z.2)
      ({x | s.ok x} ×ˢ Set.Ici 0)

def spinWeight (k : ℝ) : ℝ := 1 / (4*k)

def demand (s : T.State) (k h : ℝ) (X Y Xp Xm : T.P.Swatch) : ℝ :=
  T.e X Y + (spinWeight k - k/4) * (s.D (s.G Xp) Y + s.D (s.G Xm) Y) +
  (k / (8*h^2)) * (size (s.G Xp)^2 + size (s.G Xm)^2 - 2 * size (s.G X)^2)

end

lemma spinWeight_pos {k : ℝ} (hk : 0 < k) : 0 < spinWeight k := by
  unfold spinWeight
  positivity

section SpinHit

variable [Palette]
variable {s : T.State} {X Y Z : T.P.Swatch} {F J B : s.F} {k h a : ℝ}

lemma SpinHit.size_le (q : s.SpinHit X a F J B) (hX : 0 ≤ X) (ha : 0 ≤ a) :
    size B ≤ size (s.G X) + a * size (cadd F J) := by
  have hi : size B ^ 2 ≤ (size (s.G X) + a * size (cadd F J)) * size B := by
    rw [← q.hit, add_mul, mul_assoc]
    exact add_le_add (s.D_le hX q.ok) (mul_le_mul_of_nonneg_left
      ((pair_cadd ..).trans (pair_le ..)) ha)
  cash only [hi, ha, size_nonneg (s.G X), size_nonneg (cadd F J)]

lemma SpinHit.dist_le (q : s.SpinHit X a F J B) (hX : 0 ≤ X) (ha : 0 ≤ a) :
    dist B (dil (1+2*a) (s.G X)) ≤ a * (dist F (s.G X) + dist J (s.G X)) := by
  let C := dil (1+2*a) (s.G X)
  have hC : s.ok C := s.ok_dil _ (s.ok_G hX)
  have hr : 0 ≤ 1+2*a := by positivity
  have hit : s.D C X + 2*a * pair (s.G X) C = size C ^ 2 := by
    rw [s.D_dil hr (s.ok_G hX), s.G_hit hX, pair_dil_right hr, pair_self, size_dil hr]
    ring
  have sup : s.D B X + 2*a * pair (s.G X) B ≤ pair C B := by
    rw [pair_dil_left hr]
    linarith only [s.G_support hX q.ok]
  have d : dist B C ^ 2 ≤ a * (dist F (s.G X) + dist J (s.G X)) * dist B C := by
    rw [dist_sq_eq]
    rw [pair_comm C B] at sup
    linear_combination (q.support hC) + sup - q.hit - hit +
      a * (four_point F (s.G X) B C) + a * (four_point J (s.G X) B C)
  have r : 0 ≤ a * (dist F (s.G X) + dist J (s.G X)) := by positivity
  change dist B C ≤ _
  cash only [d, r]

private lemma spin_slack (q : s.SpinHit X a F J B) (hX : 0 ≤ X)
    (ha : 0 ≤ a) (w : k*a = 1/4) :
    pair F B + pair J B ≤
      size (s.G X)^2 + (size F ^ 2 + size J ^ 2)/2 +
        a * size (cadd F J)^2 - k*a * dist F J ^ 2 := by
  refine (pair_cadd ..).trans ((pair_le ..).trans ((mul_le_mul_of_nonneg_left
    (q.size_le hX ha) (size_nonneg _)).trans ?_))
  rw [w]
  linear_combination (sq_nonneg (size (cadd F J) - 2*size (s.G X))) / 4 +
    (size_sq_cadd F J) / 4 + (dist_sq_eq F J) / 4

private lemma spin_demand (hk : 0 < k) (hh : 0 < h) (hX : 0 ≤ X)
    (q : s.SpinHit X (spinWeight k) F J B)
    (pay : s.SpinPay X Y Z k (spinWeight k) (k/h) F J B)
    (f : s.D F X + 2*h * s.D F Z + h^2 * s.D F Y = size F ^ 2)
    (j : s.D J X + 2*(-h) * s.D J Z + (-h)^2 * s.D J Y = size J ^ 2) :
    T.e X Y + (spinWeight k - k/4) * (s.D F Y + s.D J Y) +
      (k / (8*h^2)) * (size F^2 + size J^2 - 2 * size (s.G X)^2) ≤ s.D B Y := by
  have w : k * spinWeight k = 1/4 := by unfold spinWeight; field_simp
  have slack := mul_le_mul_of_nonneg_left (spin_slack q hX (spinWeight_pos hk).le w)
    (mul_nonneg (spinWeight_pos hk).le (sq_nonneg (k/h)))
  unfold SpinPay at pay
  have c₁ : k / 4 = spinWeight k * (k/h)^2 * h^2 := by unfold spinWeight; field_simp
  have c₂ : k / (8*h^2) = spinWeight k * (k/h)^2 / 2 := by unfold spinWeight; field_simp; ring
  rw [c₁,c₂]
  linear_combination pay + slack - spinWeight k * (k/h)^2 * (f + j) +
    (2 * spinWeight k * (k/h) * (s.D F Z - s.D J Z)) * div_mul_cancel₀ k hh.ne'

end SpinHit

variable [Palette] [Spin]
variable (s : T.State) (i : T.P.I) (x y : T.P.axis i → ℝ)

theorem demand_le {h : ℝ} (hh : 0 < h) :
    let X := T.P.probe i x
    let Y := T.P.probe i y
    let Xp := T.P.probe i (x + h • y)
    let Xm := T.P.probe i (x + (-h) • y)
    let k := T.P.k i
    let a := spinWeight k
    ∃ B, s.ok B ∧ s.demand k h X Y Xp Xm ≤ s.D B Y ∧
      dist B (dil (1+2*a) (s.G X)) ≤ a * (dist (s.G Xp) (s.G X) + dist (s.G Xm) (s.G X)) ∧
      size B ≤ size (s.G X) + a * (size (s.G Xp) + size (s.G Xm)) := by
  intro X Y Xp Xm k a
  have hk : 0 < k := T.P.k_pos i
  have ha : 0 ≤ a := (spinWeight_pos hk).le
  have hX : 0 ≤ X := T.P.probe_nonneg i x
  have hp : 0 ≤ Xp := T.P.probe_nonneg i _
  have hm : 0 ≤ Xm := T.P.probe_nonneg i _
  obtain ⟨B,q,pay⟩ := Spin.obtain_pay s i x y ha (k/h) (s.ok_G hp) (s.ok_G hm)
  have expand (j : s.F) (r : ℝ) :
      s.D j X + 2*r * s.D j (T.P.mix i x y) + r^2 * s.D j Y =
        s.D j (T.P.probe i (x + r • y)) := by
    rw [T.P.probe_add, T.P.probe_smul, T.P.mix_smul_right, map_add, map_add,
      map_smul, map_smul, map_smul]
    dsimp [X,Y]
    ring
  refine ⟨B,q.ok,spin_demand hk hh hX q pay ((expand _ h).trans (s.G_hit hp))
    ((expand _ (-h)).trans (s.G_hit hm)), q.dist_le hX ha, (q.size_le hX ha).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (size_cadd_le ..) ha)

/-- Reduced demand; subtract a bounded second difference term so the
result has a convenient integrable upper bound independent of step. -/
@[expose] def request (s : T.State) (k h : ℝ) (X Y Xp Xm : T.P.Swatch) : ℝ :=
  T.e X Y + (spinWeight k - k/4) * (s.D (s.G Xp) Y + s.D (s.G Xm) Y) +
  (k / (8*h^2) - spinWeight k) *
    (size (s.G Xp)^2 + size (s.G Xm)^2 - 2 * size (s.G X)^2)

omit [Palette] [Spin] in
private lemma request_eq (k h : ℝ) (X Y Xp Xm : T.P.Swatch) :
    s.request k h X Y Xp Xm = s.demand k h X Y Xp Xm - spinWeight k *
      (size (s.G Xp)^2 + size (s.G Xm)^2 - 2 * size (s.G X)^2) := by
  unfold request demand
  ring

lemma request_bound {h : ℝ} (hh : 0 < h) :
    let X := T.P.probe i x
    let Y := T.P.probe i y
    let Xp := T.P.probe i (x + h • y)
    let Xm := T.P.probe i (x + (-h) • y)
    let k := T.P.k i
    s.request k h X Y Xp Xm ≤
      size (s.G X) * size (s.G Y) + spinWeight k *
        (2 * size (s.G X)^2 + size (s.G Y)^2) := by
  intro X Y Xp Xm k
  obtain ⟨B,ok,lo,_,hi⟩ := s.demand_le i x y hh
  have ub := lo.trans ((s.D_le (T.P.probe_nonneg i y) ok).trans
    (mul_le_mul_of_nonneg_left hi (size_nonneg _)))
  rw [s.request_eq]
  have alg : 0 ≤ size (s.G Y)^2 + size (s.G Xp)^2 + size (s.G Xm)^2 -
      size (s.G Y) * (size (s.G Xp) + size (s.G Xm)) := by
    nlinarith only [sq_nonneg (size (s.G Y) - size (s.G Xp)), sq_nonneg (size (s.G Y) - size (s.G Xm))]
  have alg' := mul_nonneg (spinWeight_pos (T.P.k_pos i)).le alg
  linear_combination ub + alg'

lemma request_asymptotic :
    let X := T.P.probe i x
    let Y := T.P.probe i y
    let Q := fun r : ℝ => T.P.probe i (x + r • y)
    let k := T.P.k i
    let a := spinWeight k
    ∀ c, (1+2*a) * s.D (s.G X) Y < c →
      ∀ᶠ h in 𝓝[>] 0, s.request k h X Y (Q h) (Q (-h)) < c := by
  intro X Y Q k a c hc
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hX := T.P.probe_nonneg i x
  have hY := T.P.probe_nonneg i y
  have ha : 0 ≤ a := (spinWeight_pos (T.P.k_pos i)).le
  let C := dil (1+2*a) (s.G X)
  have db : s.D C Y < b := by
    rw [s.D_dil (by positivity) (s.ok_G hX)]
    exact hb
  obtain ⟨ε, hε, close⟩ := Metric.mem_nhdsWithin_iff.mp
    (Spin.usc s (C,Y) ⟨s.ok_dil _ (s.ok_G hX), hY⟩ _ db)
  have q0 : Q 0 = X := by simp [Q,X]
  have contQ : Continuous Q := by
    unfold Q
    fun_prop
  have cont : Continuous (fun h => s.G (Q h)) :=
    s.continuousOn_G.comp_continuous contQ (fun _ => T.P.probe_nonneg i _)
  let rad := fun h => a * (dist (s.G (Q h)) (s.G X) + dist (s.G (Q (-h))) (s.G X))
  let adj := fun h => a * (size (s.G (Q h))^2 + size (s.G (Q (-h)))^2 - 2 * size (s.G X)^2)
  have cont' : Continuous (fun h => s.G (Q (-h))) := cont.comp continuous_neg
  have cr : Continuous rad := by unfold rad; fun_prop
  have ca : Continuous adj := by unfold adj; fun_prop
  have r0 : rad 0 < ε := by simpa [rad,q0]
  have a0 : b - c < adj 0 := by simpa [adj,q0,two_mul]
  have ev : ∀ᶠ h in 𝓝 (0:ℝ), rad h < ε ∧ b-c < adj h :=
    ((cr.tendsto 0).eventually (gt_mem_nhds r0)).and ((ca.tendsto 0).eventually (lt_mem_nhds a0))
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ev]
    with h hh ⟨hr,hadj⟩
  obtain ⟨B,ok,lo,d,_⟩ := s.demand_le i x y hh
  have ub : s.D B Y < b := close (a := (B,Y)) ⟨by simpa [Metric.mem_ball,Prod.dist_eq] using d.trans_lt hr, ok,hY⟩
  rw [s.request_eq]
  exact (sub_lt_sub (lo.trans_lt ub) hadj).trans_eq (by ring)

end OAI.NumberTheory.BSD.GFrame.Studio.State

end
end

noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.BSD.GFrame.Studio.State
open Paints

private lemma pass {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {μ : Measure E} [Tame μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (F : ι → E → ℝ) (g B : E → ℝ) {a : ℝ}
    (h : ∀ x c, g x < c → ∀ᶠ n in l, F n x < c)
    (hbound : ∀ᶠ n in l, ∀ x, F n x ≤ B x)
    (hav : Tendsto (fun n => av μ (F n)) l (𝓝 a))
    (hF : ∀ n, Slow (F n)) (hg : Slow g) (hB : Slow B) :
    a ≤ av μ g := by
  have lim : Tendsto (fun n => av μ (fun x => max (F n x) (g x))) l (𝓝 (av μ g)) := by
    rw [hg.av_eq]
    simp only [((hF _).max hg).av_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => max |B x| |g x|) ?_ ?_
      ((hB.abs.max hg.abs).integrable) ?_
    · exact .of_forall fun n => ((hF n).max hg).integrable.aestronglyMeasurable
    · refine hbound.mono fun n hn => .of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      refine abs_le.mpr ⟨neg_le.mpr ?_, ?_⟩
      · exact (neg_le_neg (le_max_right ..)).trans ((neg_le_abs _).trans (le_max_right ..))
      · exact max_le_max ((hn x).trans (le_abs_self _)) (le_abs_self _)
    · refine .of_forall fun x => tendsto_order.mpr ⟨?_,?_⟩
      · exact fun b hb => .of_forall fun n => hb.trans_le (le_max_right ..)
      · exact fun b hb => (h x b hb).mono fun _ hn => max_lt hn hb
  exact le_of_tendsto_of_tendsto' hav lim fun n =>
    av_mono (fun x => le_max_left ..) (hF n) ((hF n).max hg)

variable {T : Studio}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (s : T.State) (i : T.P.I) (L : E →ₗ[ℝ] (T.P.axis i → ℝ))

private def Q (T : Studio) (i : T.P.I) (L : E →ₗ[ℝ] (T.P.axis i → ℝ))
    (x : E) : T.P.Swatch := T.P.probe i (L x)

local notation "A" => Q T i L

private lemma Qpos (x : E) : 0 ≤ A x :=
  T.P.probe_nonneg i _

private lemma Q_smul (r : ℝ) (x : E) : A (r • x) = r^2 • A x := by
  unfold Q; rw [map_smul, T.P.probe_smul]

private def Dxy (x y : E) : ℝ :=
  s.D (s.G (A x)) (A y)

variable [FiniteDimensional ℝ E]

private lemma contQ : Continuous A :=
  (T.P.continuous_probe i).comp L.continuous_of_finiteDimensional

private lemma slowQ : Slow A :=
  T.P.slow_probe i (.lm L)

variable [Palette]

private lemma slowD [Spin] : Slow (fun z : E × E => Dxy s i L z.1 z.2) := by
  borelize (E × E)
  refine Slow.of_stronglyMeasurable ?_
    (g := fun z => max (-T.e (A z.1) (A z.2)) (size (s.G (A z.2)) * size (s.G (A z.1))))
    ?_ ?_
  · suffices h : UpperSemicontinuous (fun z : E × E => Dxy s i L z.1 z.2) from
      h.measurable.stronglyMeasurable
    let f : E × E → _ := fun z => (s.G (A z.1), A z.2)
    have cf : Continuous f :=
      (s.continuous_G.comp ((contQ i L).comp continuous_fst)).prodMk
        ((contQ i L).comp continuous_snd)
    intro z b h
    let S := ({x | s.ok x} ×ˢ Set.Ici (0 : T.P.Swatch))
    have hs (w : E × E) : f w ∈ S := ⟨s.ok_G (Qpos i L w.1), Qpos i L w.2⟩
    have tend : Tendsto f (𝓝 z) (𝓝[S] f z) :=
      tendsto_nhdsWithin_iff.mpr ⟨cf.tendsto z, .of_forall hs⟩
    exact tend.eventually (Spin.usc s (f z) (hs z) b h)
  · have := slowQ i L; fun_prop
  · intro z
    have hx := Qpos i L z.1
    have hy := Qpos i L z.2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨neg_le.mpr ((neg_le_neg ((s.e_le_b hx hy).trans
      (s.G_bonus hx hy))).trans (le_max_left ..)),
      (s.D_le hy (s.ok_G hx)).trans (le_max_right ..)⟩

private lemma slowD_comp [Spin] {Ω : Type*} [PseudoMetricSpace Ω] {f g : Ω → E}
    (hf : Slow f) (hg : Slow g) : Slow (fun x => Dxy s i L (f x) (g x)) :=
  (slowD s i L).comp (g := fun x => (f x, g x)) (hf.prodMk hg)

attribute [local fun_prop] slowD_comp slowQ

/-! ### Two rotation identities -/

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] [Centered μ]

private lemma Mstep (h : ℝ) :
    av (μ.prod μ) (fun z => size (s.G (A (z.1 + h • z.2)))^2) =
      (1+h^2)^2 * av μ (fun x => size (s.G (A x))^2) := by
  let r := √(1+h^2)
  have hr : r^2 = 1+h^2 := Real.sq_sqrt (by positivity)
  have e := av_identDistrib (gaussian_mix_scaled μ (show 1^2+h^2=r^2 by rw [hr,one_pow]))
    (fun x => size (s.G (A x))^2)
  simp only [one_smul] at e
  rw [e, ← av_const_mul]
  refine av_congr fun x => ?_
  rw [Q_smul, s.G_smul (sq_nonneg _) (Qpos i L x), size_dil (sq_nonneg _), hr, mul_pow]

omit [FiniteDimensional ℝ E] [Palette] [MeasurableSpace E] [BorelSpace E] in
private lemma rot_alg (h r : ℝ) (hr : r^2 = 1+h^2) (hne : r ≠ 0) (x y : E) :
    let u := r⁻¹ • x - (h/r) • y
    let v := (h/r) • x + r⁻¹ • y
    u + h • v = r • x ∧ r • v = h • x + y := by
  dsimp
  have e : r⁻¹ + h*(h/r) = r := by field_simp; rw [hr]
  have e' : h*r⁻¹ = h/r := (div_eq_mul_inv h r).symm
  constructor
  · rw [smul_add, smul_smul, smul_smul, e', add_comm ((h * (h/r)) • x),
      ← add_assoc, sub_add_cancel, ← add_smul, e]
  · rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hne, mul_div_cancel₀ _ hne, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rot_Dxy (h r : ℝ) (hr : r^2 = 1+h^2) (hne : r ≠ 0) (x y : E) :
    let u := r⁻¹ • x - (h/r) • y
    let v := (h/r) • x + r⁻¹ • y
    Dxy s i L (u + h • v) v = Dxy s i L x (h • x + y) := by
  intro u v
  obtain ⟨e₁,e₂⟩ := rot_alg h r hr hne x y
  rw [e₁, ← e₂]
  unfold Dxy
  rw [Q_smul, Q_smul, s.G_smul (sq_nonneg _) (Qpos i L x),
    s.D_dil (sq_nonneg _) (s.ok_G (Qpos i L x)), map_smul]
  rfl

omit [Palette] [BorelSpace E] in
private lemma av_Q_shift (x : E) :
    av μ (fun y => A (x+y)) = A x + av μ A := by
  let f := (T.P.mixB i (L x)).comp L
  have e (y : E) : A (x+y) = A x + A y + (2:ℝ) • f y := by
    unfold Q; rw [map_add, T.P.probe_add]; rfl
  simp only [e, av_add, av_const, av_smul, Centered.linear, smul_zero, add_zero]

private lemma Dstep [Spin] (h : ℝ) :
    av (μ.prod μ) (fun z => Dxy s i L (z.1 + h • z.2) z.2) =
      h^2 * av μ (fun x => size (s.G (A x))^2) +
      av μ (fun x => s.D (s.G (A x)) (av μ A)) := by
  let r := √(1+h^2)
  have hr : r^2 = 1+h^2 := Real.sq_sqrt (by positivity)
  have hne : r ≠ 0 := by unfold r; positivity
  have rot := gaussian_rotate μ (show (r⁻¹)^2 + (h/r)^2 = 1 by field_simp; rw [hr])
  rw [← av_comp rot _]
  simp only [rot_Dxy s i L h r hr hne]
  rw [av_fubini _, ← av_const_mul, ← av_add]
  refine av_congr fun x => ?_
  dsimp only [Dxy]
  rw [av_clm, av_Q_shift, map_add, Q_smul, map_smul, s.G_hit (Qpos i L x)]
  rfl

/-! ### Average of request -/

local notation "k" => T.P.k i
local notation "w" => spinWeight k

private def req (h : ℝ) (z : E × E) : ℝ :=
  T.e (A z.1) (A z.2) + (w - k/4) *
    (Dxy s i L (z.1 + h • z.2) z.2 + Dxy s i L (z.1 + (-h) • z.2) z.2) +
    (k / (8*h^2) - w) *
      (size (s.G (A (z.1 + h • z.2)))^2 + size (s.G (A (z.1 + (-h) • z.2)))^2 -
        2 * size (s.G (A z.1))^2)

omit [Palette] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma req_eq (h : ℝ) (z : E × E) :
    req s i L h z = s.request k h (A z.1) (A z.2)
      (T.P.probe i (L z.1 + h • L z.2))
      (T.P.probe i (L z.1 + (-h) • L z.2)) := by
  rw [← map_smul, ← map_smul, ← map_add, ← map_add]; rfl

variable [Spin]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma slow_req (h : ℝ) : Slow (req s i L h) := by
  unfold req
  fun_prop

local notation "M" => av μ (fun x => size (s.G (A x))^2)
local notation "H" => av μ (fun x => s.D (s.G (A x)) (av μ A))
local notation "e₀" => T.e (av μ A) (av μ A)

private lemma av_req {h : ℝ} (hh : h ≠ 0) :
    av (μ.prod μ) (req s i L h) =
      e₀ + (2*w - k/2) * (h^2 * M + H) +
        (k / 8 - w * h^2) * ((4 + 2*h^2) * M) := by
  have c : av (μ.prod μ) (fun z => size (s.G (A z.1))^2) = M :=
    av_comp measurePreserving_fst (fun x => size (s.G (A x))^2)
  unfold req
  simp only [av_add,av_const_mul,av_sub,Dstep,Mstep,c,neg_sq]
  rw [T.e.av_prod μ μ A A]
  generalize e₀ = b, M = m, H = d, w = t, k = p
  field_simp
  ring

private lemma lim_av_req :
    Tendsto (fun h => av (μ.prod μ) (req s i L h)) (𝓝[>] 0)
      (𝓝 (e₀ + (2*w - k/2) * H + k/2 * M)) := by
  let f (h : ℝ) := e₀ + (2*w - k/2) * (h^2 * M + H) +
        (k / 8 - w * h^2) * ((4 + 2*h^2) * M)
  have e : f 0 = e₀ + (2*w - k/2) * H + k/2 * M := by unfold f; ring
  rw [← e]
  have cont : Continuous f := by unfold f; fun_prop
  refine ((cont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h)
  exact (av_req s i L μ hh.ne').symm

private lemma Dind :
    av (μ.prod μ) (fun z => Dxy s i L z.1 z.2) = H := by
  simpa using Dstep s i L μ 0

private lemma av_estimate : e₀ + k/2 * M ≤ (1+k/2) * H := by
  have q : e₀ + (2*w - k/2) * H + k/2 * M ≤
      av (μ.prod μ) (fun z => (1+2*w) * Dxy s i L z.1 z.2) := by
    refine pass (req s i L) _ (fun z =>
      size (s.G (A z.1)) * size (s.G (A z.2)) +
        w * (2 * size (s.G (A z.1))^2 + size (s.G (A z.2))^2))
      ?_ ?_ (lim_av_req s i L μ) (slow_req s i L) (by fun_prop) (by fun_prop)
    · intro z c hc
      simp only [req_eq]
      exact s.request_asymptotic i (L z.1) (L z.2) c hc
    · filter_upwards [eventually_mem_nhdsWithin] with h (hh : 0 < h) z
      rw [req_eq]
      exact s.request_bound i (L z.1) (L z.2) hh
  rw [av_const_mul, Dind] at q
  linear_combination q

omit [Centered μ] in
private lemma Dpair :
    H ≤ av μ (fun x => pair (s.G (av μ A)) (s.G (A x))) := by
  have hA := T.P.nonneg_av μ (Qpos i L)
  have hs : Slow (fun x => s.D (s.G (A x)) (av μ A)) := by
    have hg : Slow (fun x => av μ (fun y => Dxy s i L x y)) :=
      slow_av (slowD s i L)
    exact hg.congr fun x => av_clm μ (s.D (s.G (A x))) A
  exact av_mono (fun x => s.G_support hA (s.ok_G (Qpos i L x))) hs

public lemma gaussian_estimate :
    let X := fun x => T.P.probe i (L x)
    let Y := av μ X
    T.e Y Y + k/2 * av μ (fun x => size (s.G (X x)) ^ 2) ≤
      (1 + k/2) * av μ (fun x => pair (s.G Y) (s.G (X x))) := by
  have hk : 0 < k := T.P.k_pos i
  exact (av_estimate s i L μ).trans
    (mul_le_mul_of_nonneg_left (Dpair s i L μ) (by positivity))

end OAI.NumberTheory.BSD.GFrame.Studio.State
