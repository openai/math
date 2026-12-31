module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall

/-!
# Semiclassical product estimates

Positive integer orders on the unit torus, semiclassical width `p⁻¹`.
For an asymmetric estimate, bound low derivatives (relative to each
factor) in supremum. This avoids Bernstein losses. Handle weak derivatives
by recursing on *finite differences*, which preserves continuity through
all orders.

`TorC` and `TorH` denote the scaled C^k and Sobolev bounds on the torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Ultra.Grow
open Ultra Micro Filter MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Micro

/-! ## Finite differences -/

def trn (a : V n) (f : V n → E) : V n → E := fun x => f (x + a)

@[expose] public def dquo (i : Fin n) (t : ℝ) (f : V n → E) : V n → E :=
  fun x => t⁻¹ • (f (x + t • Pi.single i 1) - f x)

section

variable {f : V n → E} {w : Wt (Λ n)} {s r : ℝ}

lemma ray_trn (hp : TPer f) (hc : Continuous f) (L : E →L[ℝ] ℝ) (a : V n) (k) :
    rayAnalyze L (trn a f) k = osc k a * rayAnalyze L f k := by
  have hg : Continuous fun x => (L (f x) : ℂ) :=
    Complex.continuous_ofReal.comp (L.continuous.comp hc)
  exact (hp.map (fun v => (L v : ℂ))).analyze_comp_add (hg.integrableOn_Icc) a k

lemma TorBall.trn' (hf : TorBall w f r) (a : V n) :
    TorBall w (trn a f) r where
  per := hf.per.comp_add a
  continuous := hf.continuous.comp (continuous_id.add continuous_const)
  nonneg := hf.nonneg
  bound L := by
    change Ball _ (rayAnalyze L _) _
    apply (hf.ray L).of_le
    intro k
    rw [ray_trn hf.per hf.continuous, norm_mul, norm_osc, one_mul]

lemma ray_dquo (hp : TPer f) (hc : Continuous f) (L : E →L[ℝ] ℝ)
    (i : Fin n) (k : Λ n) :
    let y := diffOp i (rayAnalyze L f) k
    let F := fun t => rayAnalyze L (dquo i t f) k
    Tendsto F (𝓝[≠] 0) (𝓝 y) ∧ ∀ t, ‖F t‖ ≤ ‖y‖ := by
  intro y F
  let v : V n := Pi.single i 1
  let G (t : ℝ) := osc k (t • v) * rayAnalyze L f k
  have e : F = slope G 0 := by
    funext t
    change rayAnalyze L (t⁻¹ • (trn (t • v) f - f)) k = _
    rw [map_smul, map_sub, slope_def_module]
    simp only [Pi.smul_apply, Pi.sub_apply, ray_trn hp hc, sub_zero, G, zero_smul,
      osc_at_zero, one_mul]
  have d (t : ℝ) : HasDerivAt G (osc k (t • v) * y) t := by
    have hv : HasDerivAt (fun u : ℝ => u • v) v t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
    have hh : HasDerivAt (fun u => osc k (u • v)) (pd i (osc k) (t • v)) t :=
      HasFDerivAt.comp_hasDerivAt t (l := osc k) (l' := fderiv ℝ _ _)
        ((contDiff_osc k).differentiable one_ne_zero (t • v)).hasFDerivAt hv
    rw [show osc k (t • v) * y = pd i (osc k) (t • v) * rayAnalyze L f k by
      dsimp only [y]; rw [pd_osc, diffOp_apply]; ring]
    exact hh.mul_const _
  rw [e]
  constructor
  · simpa only [zero_smul, osc_at_zero, one_mul] using (d 0).tendsto_slope
  · intro t
    have h : ‖G t - G 0‖ ≤ ‖y‖ * ‖t - 0‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => (d x).differentiableAt)
        (fun x _ => by rw [(d x).deriv, norm_mul, norm_osc, one_mul]) trivial trivial
    rw [slope_def_module, norm_smul, norm_inv]
    rcases eq_or_ne (t - 0) 0 with hz|hz
    · simp [hz]
    · rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz), mul_comm]; exact h

public lemma TorBall.diffQuot (hf : TorBall (sob (s + 1)) f r) (i : Fin n) (t : ℝ) :
    TorBall (sob s) (dquo i t f) r where
  nonneg := hf.nonneg
  per := ((hf.per.comp_add _).sub hf.per).const_smul _
  continuous := by
    have := hf.continuous
    unfold dquo
    fun_prop
  bound L := by
    change Ball _ (rayAnalyze L _) _
    apply Ball.of_le _ (fun k => (ray_dquo hf.per hf.continuous L i k).2 t)
    simpa only [one_mul] using (bd_diffOp_sob s i).ap (hf.ray L)

public lemma TorBall.of_diffQuot (hf : TorBall (sob s) f r)
    (hd : ∀ i t, TorBall (sob s) (dquo i t f) r) :
    TorBall (sob (s + 1)) f (Real.sqrt (1 + n) * r) where
  per := hf.per
  continuous := hf.continuous
  nonneg := mul_nonneg (Real.sqrt_nonneg _) hf.nonneg
  bound L := by
    rw [sob_add]
    apply (hf.ray L).of_diffOp (b := fun _ => ‖L‖ * r)
    · intro i
      apply Ball.of_tendsto
        (tendsto_pi_nhds.mpr fun k => (ray_dquo hf.per hf.continuous L i k).1)
      exact Eventually.of_forall fun t => (hd i t).ray L
    · exact mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hf.nonneg)
    · apply le_of_eq
      rw [mul_pow ‖L‖ (Real.sqrt _ * _), mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end

end Micro

namespace Ultra.GBound

variable {b : Budget} {f : Hy (V n → E)} {A : Hy ℝ} {s : ℝ}

public lemma tor_dquo (hf : f ≲g[b, torGauge (sob (s + 1))] A)
    (i : Fin n) (t : Hy ℝ) : dquo i t f ≲g[b, torGauge (sob s)] A := by
  rcases hf with ⟨r, hf, h⟩
  exact ⟨r, hf.mono fun hg => TorBall.diffQuot hg .., h⟩

public lemma tor_of_dquo (hf : f ≲g[b, torGauge (sob s)] A)
    (hd : ∀ i (t : Hy ℝ), dquo i t f ≲g[b, torGauge (sob s)] A) :
    f ≲g[b, torGauge (sob (s + 1))] A := by
  let F : Hy (Option (Fin n) × ℝ → V n → E) :=
    fun z => Option.casesOn z.1 f (fun i => dquo i z.2 f)
  have h (z : Hy (Option (Fin n) × ℝ)) : F z ≲g[b, torGauge (sob s)] A := by
    have : ∃ i, Ev (z.1 = i) :=
      Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_, rfl⟩)
    obtain ⟨_|i, he⟩ := this
    · exact hf.congr (he.mono fun h => by dsimp only [F]; rw [h])
    · exact (hd i z.2).congr (he.mono fun h => by dsimp only [F]; rw [h])
  obtain ⟨t, hb, _, ht⟩ :=
    (torGauge_evValid (sob s)).uniform_const (fun _ => True) F A (fun z _ => h z)
  refine ⟨Real.sqrt (1 + n) * t, ht.mono fun hu => ?_, (b.of_bound (.const_mul _ .rfl)).trans hb⟩
  exact TorBall.of_diffQuot (hu (none, 0) trivial) (fun i t => hu (some i, t) trivial)

public lemma tor_weigh {p : Hy ℝ} {t u : ℝ} (hp : Ev (0 < p))
    (hs : f ≲g[b, torGauge (sob s)] (p ^ s * A))
    (ht : f ≲g[b, torGauge (sob t)] (p ^ t * A))
    (hsu : s ≤ u) (hut : u ≤ t) :
    f ≲g[b, torGauge (sob u)] (p ^ u * A) := by
  obtain h|rfl := hsu.lt_or_eq
  swap; · exact hs
  obtain h'|rfl := hut.lt_or_eq
  swap; · exact ht
  let a := (u - s) / (t - s)
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by
    have hdn := sub_pos.mpr (h.trans h')
    exact ⟨div_pos (sub_pos.mpr h) hdn, (div_lt_one hdn).mpr (by linarith)⟩
  have e : (1 - a) * s + a * t = u := by
    have hab : a * (t - s) = u - s := div_mul_cancel₀ _ (sub_ne_zero.mpr (h.trans h').ne')
    linarith
  rw [← e]
  apply (hs.tor_interp ht ha).trans
  refine ⟨1, b.const 1, Ev.of_forall one_pos, hp.mono fun hx => ?_⟩
  simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  rw [abs_of_nonneg (by positivity),
    abs_of_nonneg (show 0 ≤ (_ ^ (a : ℝ) : ℝ) * _ from by positivity),
    mul_mul_mul_comm, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
    ← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_pos.mpr ha.2).le ha.1.le,
    sub_add_cancel, Real.rpow_one, one_mul, mul_comm s, mul_comm t]

lemma tor_shift (hf : f ≲g[b, torGauge (sob s)] A) (a : Hy (V n)) :
    trn a f ≲g[b, torGauge (sob s)] A := by
  rcases hf with ⟨r, hf, h⟩
  exact ⟨r, hf.mono fun hg => TorBall.trn' hg _, h⟩

end Ultra.GBound

namespace Micro

variable {b : Budget} {p A B : Hy ℝ} {f f' : Hy (V n → E)} {k : ℕ}

/-! ## Product estimates -/

/-- Semiclassically scaled Sobolev control through order `k`. -/
public structure TorH (b : Budget) (p : Hy ℝ) (k : ℕ) (A : Hy ℝ)
    (f : Hy (V n → E)) : Prop where
  low : f ≲g[b, torGauge (sob 0)] A
  high : f ≲g[b, torGauge (sob k)] (p ^ (k : ℝ) * A)

namespace TorH

public lemma level (hf : TorH b p k A f) (hp : Ev (0 < p)) {s : ℝ} (hs : 0 ≤ s) (hk : s ≤ k) :
    f ≲g[b, torGauge (sob s)] (p ^ s * A) :=
  GBound.tor_weigh hp (by simp only [Real.rpow_zero, one_mul]; exact hf.low) hf.high hs hk

public lemma of_le (hf : TorH b p k A f) (hp : Ev (0 < p)) {j : ℕ} (h : j ≤ k) :
    TorH b p j A f :=
  ⟨hf.low, hf.level hp (by positivity) (by exact_mod_cast h)⟩

public lemma trans (hf : TorH b p k A f) (h : A ≲[b] B) : TorH b p k B f :=
  ⟨hf.low.trans h, hf.high.trans ((Budget.Bound.refl _).mul h)⟩

lemma shift (hf : TorH b p k A f) (a : Hy (V n)) : TorH b p k A (trn a f) :=
  ⟨hf.low.tor_shift a, hf.high.tor_shift a⟩

lemma up (hp : Ev (0 < p)) (s : ℝ) :
    Ev (p ^ (s + 1) * A = p ^ s * (p * A)) :=
  hp.mono fun hx => by rw [Real.rpow_add hx, Real.rpow_one, mul_assoc]

lemma dq (hf : TorH b p (k + 1) A f) (hp : Ev (0 < p)) (i : Fin n) (t : Hy ℝ) :
    TorH b p k (p * A) (dquo i t f) where
  low := by
    have hl := hf.level hp (s := 0 + 1) (by norm_num) (by push_cast; linarith)
    apply GBound.tor_dquo
    simpa only [zero_add, Real.rpow_one] using hl
  high := by
    apply GBound.tor_dquo
    have hl := hf.high
    simp only [Nat.cast_add, Nat.cast_one] at hl
    apply hl.trans
    exact b.of_bound (.of_ev_eq (up hp _))

lemma of_dq (hf : TorH b p k A f) (hp : Ev (1 ≤ p))
    (hd : ∀ i (t : Hy ℝ), TorH b p k (p * A) (dquo i t f)) :
    TorH b p (k + 1) A f := by
  have hu : Ev (p ^ ((k : ℝ) + 1) * A = p ^ (k : ℝ) * (p * A)) :=
    up (hp.mono fun h => one_pos.trans_le h) _
  refine ⟨hf.low, ?_⟩
  simp only [Nat.cast_add, Nat.cast_one]
  suffices f ≲g[b, torGauge (sob ((k : ℝ) + 1))] (p ^ (k : ℝ) * (p * A)) from
    this.trans (b.of_bound (.of_ev_eq (hu.mono fun h => h.symm)))
  have hm : A ≲[b] p * A := by
    refine b.of_bound (.of_abs_le (hp.mono fun hx => ?_))
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (hx.trans (le_abs_self _))
  exact (hf.trans hm).high.tor_of_dquo fun i t => (hd i t).high

public lemma add (hf : TorH b p k A f) (hg : TorH b p k A f') :
    TorH b p k A (f + f') :=
  ⟨(torGauge_evValid _).add hf.low hg.low, (torGauge_evValid _).add hf.high hg.high⟩

public lemma congr (hf : TorH b p k A f) (h : Ev (f = f')) :
    TorH b p k A f' := ⟨hf.low.congr h, hf.high.congr h⟩

end TorH

/-- Scaled sup and derivative bounds through order `k`. -/
public structure TorC (b : Budget) (p : Hy ℝ) (k : ℕ) (A : Hy ℝ)
    (f : Hy (V n → E)) : Prop where
  per : Ev (TPer f)
  jet (x : Hy (V n)) : JetAt b k A (fun y => f (x + p⁻¹ • y)) 0

namespace TorC

public lemma of_le (hf : TorC b p k A f) {j : ℕ} (h : j ≤ k) :
    TorC b p j A f :=
  ⟨hf.per, fun x => (hf.jet x).of_le (Ev.of_forall h)⟩

public lemma val (hf : TorC b p k A f) (x : Hy (V n)) : ‖f x‖ ≲[b] A := by
  simpa only [smul_zero, add_zero] using (hf.jet x).val

lemma shift (hf : TorC b p k A f) (a : Hy (V n)) : TorC b p k A (trn a f) where
  per := hf.per.mono fun h => h.comp_add _
  jet x := (hf.jet (x + a)).congr (Ev.of_forall (Eventually.of_forall fun y =>
    by simp only [trn, add_right_comm x _ a]))

lemma jet_any (hf : TorC b p k A f) (x z : Hy (V n)) :
    JetAt b k A (fun y => f (x + p⁻¹ • y)) z := by
  have h := (hf.jet (x + p⁻¹ • z)).congr_point (y := -z + z)
    (Ev.of_forall (neg_add_cancel _).symm)
  apply (h.comp_add_left (-z)).congr
  exact Ev.of_forall (Eventually.of_forall fun y =>
    by simp only [smul_add, smul_neg, add_assoc, add_neg_cancel_left])

variable [FiniteDimensional ℝ E]

lemma dq (hf : TorC b p (k + 1) A f) (hp : Ev (0 < p)) (i : Fin n) (t : Hy ℝ) :
    TorC b p k (p * A) (dquo i t f) where
  per := hf.per.mono fun h => ((h.comp_add _).sub h).const_smul _
  jet x := by
    let v := (Pi.single i (1 : ℝ) : V n)
    let a : Hy (V n) := p • (t • v)
    have ha : ‖a‖ ≲[b] p * t := by
      simp only [a, norm_smul, Real.norm_eq_abs]; ugrow []
    have hj : JetAt b k 1 (fun y : V n => y) 0 :=
      JetAt.id (by simp only [norm_zero]; ugrow [])
    have hh := JetAt.comp_sub_centered (f := fun y => y + a) (g := fun y => y)
      (A := p * t) (k := k) (x := 0)
      (by simp only [add_sub_cancel_left]; exact JetAt.const ha)
      (by simpa only [zero_add, add_sub_cancel_right] using hj)
      (by simpa only [sub_zero] using hj)
      (fun z _ => hf.jet_any x z)
      (.const ..)
    have hg := hh.const_smul (c := t⁻¹) (Budget.Bound.refl _)
    refine (hg.mono (B := p * A) (by ugrow [])).congr ?_
    refine hp.mono fun hx => Eventually.of_forall fun y => ?_
    simp only [dquo, v, a, smul_add, inv_smul_smul₀ hx.ne', add_assoc]

end TorC

lemma tor_dom [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Hy (V n → F)}
    (hf : f ≲g[b, torGauge (sob 0)] A)
    (hp : Ev (TPer g)) (hc : Ev (Continuous g))
    (h : ∀ x : Hy (V n), ‖g x‖ ≲[b] ‖f x‖ * B) :
    g ≲g[b, torGauge (sob 0)] (A * B) := by
  simp only [sob_zero] at hf ⊢
  obtain ⟨r, hr, ha⟩ := hf
  obtain ⟨C, hC, hpos, hu⟩ := b.uniform (fun _ => True)
    (fun x => ‖g x‖) (fun x => ‖f x‖ * B) (fun x _ => h x)
  refine ⟨frameCost E * (|C * B| * r), ?_, by ugrow [ha,b.bound_one.mpr hC]⟩
  filter_upwards [hr,hpos,hp,hc,hu] with _ (hr : TorBall _ _ _) hpos hp hc hu
  refine (hr.smul (C * B)).one_dom hp hc fun x => ?_
  refine ((le_abs_self _).trans (hu x trivial)).trans ?_
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos hpos,abs_of_nonneg (norm_nonneg _),mul_assoc,mul_comm ‖f x‖]

public lemma TorC.cont (hf : TorC b p k A f) (hp : Ev (0 < p)) :
    Ev (Continuous f) := by
  have h (x : Hy (V n)) : Ev (ContinuousAt f x) := by
    apply ((hf.jet x).cd.and hp).mono
    rintro i ⟨hc, h⟩
    have hg : ContinuousAt (fun y => p • (y - x)) x :=
      by fun_prop
    have he := hc.continuousAt.comp_of_eq hg (by simp)
    simpa only [Function.comp_def, inv_smul_smul₀ h.ne', add_sub_cancel] using he
  have ht := ev_forall.mpr h
  exact ht.mono fun hc => continuous_iff_continuousAt.mpr hc

namespace TorH

variable [FiniteDimensional ℝ E]
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {g : Hy (V n → F)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma prod_step (L : E →L[ℝ] F →L[ℝ] G) {f : V n → E} {g : V n → F} (i : Fin n) (t : ℝ) :
    (fun x => L (dquo i t f x) (trn (t • Pi.single i 1) g x)) +
      (fun x => L (f x) (dquo i t g x)) =
      dquo i t (fun x => L (f x) (g x)) := by
  funext x
  dsimp only [dquo, trn, Pi.add_apply]
  simp only [map_smul, map_sub, smul_apply, sub_apply, ← smul_add, sub_add_sub_cancel]

public lemma mulC (L : E →L[ℝ] F →L[ℝ] G) (hf : TorH b p k A f)
    (hg : TorC b p k B g) (hp : Ev (1 ≤ p)) :
    TorH b p k (A * B) (fun x => L (f x) (g x)) := by
  have hp' : Ev (0 < p) := hp.mono fun h => one_pos.trans_le h
  induction k generalizing A B f g with
  | zero =>
    have h : (fun x => L (f x) (g x)) ≲g[b, torGauge (sob 0)] (A * B) := by
      refine tor_dom hf.low ((hf.low.tor_per.and hg.per).mono
        fun h => h.1.map₂ h.2 (fun x y => L x y)) ((hf.low.tor_continuous.and (hg.cont hp')).mono
        fun h => (L.continuous.comp h.1).clm_apply h.2) ?_
      intro x
      ugrow [show Ev _ from Ev.of_forall (L.le_opNorm₂ (f x) (g x)), hg.val x]
    exact ⟨h, by simpa only [Nat.cast_zero, Real.rpow_zero, one_mul]⟩
  | succ k ih =>
    have hf' := hf.of_le hp' (Nat.le_succ k)
    have hg' := hg.of_le (Nat.le_succ k)
    refine (ih hf' hg').of_dq hp fun i t => ?_
    have a := ih (hf.dq hp' i t) (hg'.shift (t • Pi.single i 1))
    have b' := ih hf' (hg.dq hp' i t)
    simp only [mul_assoc] at a
    exact (a.add (b'.trans (by ugrow []))).congr (.of_forall (prod_step ..))

/-- Product rule estimate: if enough low derivatives of both factors are bounded in sup,
then top-order L² estimates pass to a bilinear product. Only the *sum* of the two
orders of sup-norm control needs to cover the order of estimation. -/
public lemma tame (L : E →L[ℝ] F →L[ℝ] G) {i j : ℕ} {a d R : Hy ℝ}
    (hf : TorH b p k A f) (hg : TorH b p k B g)
    (hc : TorC b p i a f) (hd : TorC b p j d g)
    (hp : Ev (1 ≤ p)) (hk : k ≤ i + j)
    (hs : A * d ≲[b] R) (ht : a * B ≲[b] R) :
    TorH b p k R (fun x => L (f x) (g x)) := by
  have hp' : Ev (0 < p) := hp.mono fun h => one_pos.trans_le h
  induction k generalizing i j a d A B R f g with
  | zero => exact (hf.mulC L (hd.of_le (Nat.zero_le _)) hp).trans hs
  | succ k ih =>
    obtain _|i := i
    · exact (hf.mulC L (hd.of_le (by omega)) hp).trans hs
    obtain _|j := j
    · exact (hg.mulC L.flip (hc.of_le (by omega)) hp).trans (by ugrow [ht])
    have hf' := hf.of_le hp' (Nat.le_succ k)
    have hg' := hg.of_le hp' (Nat.le_succ k)
    refine (ih hf' hg' hc hd (by omega) hs ht).of_dq hp fun m t => ?_
    refine TorH.congr (TorH.add ?_ ?_) (.of_forall (prod_step ..))
    · exact ih (hf.dq hp' m t) (hg'.shift _) (hc.dq hp' m t) (hd.shift _)
        (by omega) (by ugrow [hs]) (by ugrow [ht])
    · exact ih hf' (hg.dq hp' m t) hc (hd.dq hp' m t)
        (by omega) (by ugrow [hs]) (by ugrow [ht])

end TorH

public lemma TorC.toH [TorBoxAPI] [FiniteDimensional ℝ E]
    (hf : TorC b p k A f) (hp : Ev (1 ≤ p)) : TorH b p k A f := by
  have h : TorH b p k 1 (fun _ : V n => (1 : ℝ)) := by
    constructor <;> apply GBound.tor_const
    · ugrow []
    · have hh : Ev (1 ≤ p ^ (k : ℝ)) :=
        hp.mono fun hx => Real.one_le_rpow hx (by positivity)
      ugrow [hh]
  have mul := h.mulC (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) hf hp
  simpa using mul

/-! ## Embeddings -/

end Micro

namespace Ultra.JetAt

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {b : Budget} {p A : Hy ℝ} {g : Hy (X → E)} {x : Hy X} {k : ℕ}

public lemma of_iter_std (h : Ev (ContDiffAt ℝ k g x))
    (hi : ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j g x‖ ≲[b] A) :
    JetAt b k A g x := by
  refine of_iter h fun i hik => ?_
  obtain ⟨j, hj⟩ := std_zero_iff.mp ((Std.const k).of_le hik)
  have hjk : Ev (j ≤ k) := by
    filter_upwards [hj, hik] with _ he h using he ▸ h
  refine .trans (.of_ev_eq ?_) (hi j (ev_const.mp hjk))
  filter_upwards [hj] with _ he; rw [he]

lemma iter_zoom (hp : Ev (1 ≤ p)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => g (x + p⁻¹ • y)) 0‖ ≲[b] A ↔
      ‖iteratedFDeriv ℝ j g x‖ ≲[b] p ^ (j : ℝ) * A := by
  have hh : Ev (‖iteratedFDeriv ℝ j (fun y => g (x + p⁻¹ • y)) 0‖ =
      |(p ^ (j : ℝ))⁻¹| * ‖iteratedFDeriv ℝ j g x‖) := by
    filter_upwards [hp] with _ h
    rw [Stat.iter_rescale _ _ _ (by positivity), norm_smul, inv_pow, Real.rpow_natCast,
      Real.norm_eq_abs]
  constructor <;> intro h <;> ugrow [hh, h, hp]

public lemma zoom_iff (hp : Ev (1 ≤ p)) :
    JetAt b k A (fun y => g (x + p⁻¹ • y)) 0 ↔
      ∀ j : ℕ, j ≤ k → JetAt b j (p ^ (j : ℝ) * A) g x := by
  constructor
  · intro h j hj
    refine of_iter_std ?_ fun i hi => ?_
    · filter_upwards [hp, (h.of_le (Ev.of_forall hj)).cd] with _ hp h
      have h' : ContDiffAt ℝ j (fun y => p • (y - x)) x := by fun_prop
      have hc := h.comp_of_eq x h' (by simp) (by simp)
      simpa only [Function.comp_def, inv_smul_smul₀ (show p ≠ 0 by positivity),
        add_sub_cancel, contDiffWithinAt_univ] using hc
    · apply ((iter_zoom hp i).mp (h.iter (Ev.of_forall (hi.trans hj)))).trans
      have hu : Ev (p ^ (i : ℝ) ≤ p ^ (j : ℝ)) :=
        hp.mono fun h => Real.rpow_le_rpow_of_exponent_le h (by exact_mod_cast hi)
      ugrow [hp, hu]
  · intro h
    refine of_iter_std ?_ fun j hj => (iter_zoom hp j).mpr ((h j hj).iter (Ev.of_forall le_rfl))
    filter_upwards [(h k le_rfl).cd] with _ h
    have h' : ContDiffAt ℝ k (fun y => x + p⁻¹ • y) 0 := by fun_prop
    exact h.comp_of_eq 0 h' (by simp) (by simp)

end Ultra.JetAt

namespace Micro

variable {b : Budget} {p A : Hy ℝ} {f : Hy (V n → E)} {k m : ℕ}

public lemma TorH.toC [TorBoxAPI] [FiniteDimensional ℝ E]
    (hf : TorH b p k A f) (hp : Ev (1 ≤ p)) {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (hk : (m : ℝ) + s ≤ k) :
    TorC b p m (p ^ s * A) f := by
  refine ⟨hf.low.tor_per, fun x => (JetAt.zoom_iff hp).mpr fun j hj => ?_⟩
  have h : (j : ℝ) + (n : ℝ) / 2 < j + s := by linarith
  have hj' : (j : ℝ) + s ≤ k := (by gcongr : _ ≤ (m : ℝ) + s).trans hk
  have hp' : Ev (0 < p) := hp.mono fun h => one_pos.trans_le h
  apply ((hf.level hp' (le_of_lt (lt_of_le_of_lt (by positivity) h)) hj').tor_jetAt h x).mono
  exact .of_ev_eq (hp'.mono fun h => by rw [Real.rpow_add h, mul_assoc])

end Micro

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
