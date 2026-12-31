module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Quadrature
import OAI.Analysis.AsymptoticField.MatrixCD


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-- One test state of one listener. -/
structure View (b : Room) where
  σ : Type
  L : Listener σ
  laws : Listener.Laws b.R b.W b.ε b.T L
  s : σ

variable {b : Room} {P : Play}

namespace View

variable (v : View b)

/-- Actual passive map at time t, pulled back by command. -/
def back (P : Play) (t z : 𝓡) (x : AsymptoticVector3) :=
  P.b t (v.L.hear P v.s z t x)

/-- Drift at time t. -/
def drift (P : Play) (t z : 𝓡) (x : AsymptoticVector3) :=
  v.back P t z x - x

/-- Drift coefficient. -/
def coeff (P : Play) (k : ℕ) (t : 𝓡) (x : AsymptoticVector3) :=
  dcoeff (fun z => v.drift P t z x) k

/-- Potential leading field (endpoint drift coefficient). -/
def lead (P : Play) (n : ℕ) : AsymptoticVector3 → AsymptoticVector3 :=
  v.coeff P n 1

end View

/-- Grade n: drift vanishes through order n-1. -/
structure Grade (b : Room) (n : ℕ) (P : Play) : Prop extends Ready b P where
  pos : 0 < n
  zero (v : View b) ⦃k x⦄ : k < n → x ∈ b.safe → v.lead P k x = 0

variable {x : AsymptoticVector3} {t z : 𝓡}

lemma late : (1 : 𝓡) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one

namespace Ready

variable (hp : Ready b P) (v : View b)
include hp

lemma faith : Faithful b.R v.L P v.s :=
  v.laws.faithful hp.toSound hp.sealed v.s

lemma backDisc (ht : t ∈ Icc 0 1) (hx : x ∈ b.safe) :
    WDisc x 1 (fun z => v.back P t z x) := by
  have h := (Sound.move hp.toSound t).back.disc
    ((Sound.move hp.toSound t).unit (b.spot.sub hx)) ((hp.faith v).disc ht hx)
  rw [(Sound.move hp.toSound t).left x] at h
  exact h

lemma disc (ht : t ∈ Icc 0 1) (hx : x ∈ b.safe) :
    BDisc (fun z => v.drift P t z x) 1 :=
  (hp.backDisc v ht hx).bdisc_sub

lemma vol (hz : ‖z‖ < 1) : Vol b.safe (v.back P 1 z) := by
  have h := hp.faith v
  have a : Vol b.safe (v.L.hear P v.s z 1) :=
    ⟨⟨b.spot, h.reg hz, fun _ hx => h.space hz hx⟩, fun _ hx => h.det hz hx⟩
  exact a.post (Sound.move hp.toSound 1).symm.toVol

lemma fine (hz : ‖z‖ < 1) : Fine b.safe (v.drift P 1 z) :=
  (hp.vol v hz).toFine.sub (.id b.spot)

/-- Time dependence of a drift coefficient: NI. -/
lemma time (k) (hx : x ∈ b.safe) :
    NearlyInternalOn (fun t => v.coeff P k t x) (Icc 0 1) :=
  BDisc.ni_dcoeff (fun _ ht => hp.disc v ht hx)
    (fun _ hz => (hp.good.ni_b.comp (NearlyInternalOn.id.prod ((hp.faith v).time hz hx))
      (fun _ _ => ⟨trivial, trivial⟩)).sub (.const x)) k

/-- Spatial estimates pass to each endpoint drift coefficient. -/
lemma field (n) : Fine b.safe (v.lead P n) := by
  refine Fine.of_line b.spot (BDisc.ni_dcoeff (fun _ hx => hp.disc v late hx)
    (fun _ hz => (hp.fine v hz).ni) n) ?_
  intro x hx w hw
  exact BDisc.param_dcoeff (fun _ hz => (hp.fine v hz).line hx hw)
    (fun _ hz => hp.disc v late (b.spot.region.add_smul hx hw hz)) n

lemma early_zero (k) (hx : x ∈ b.safe) : v.coeff P k 0 x = 0 := by
  unfold View.coeff View.drift View.back
  refine Eq.trans (dcoeff_congr (g := fun _ => 0) ?_ _) (dcoeff_zero_fn k)
  intro z hz
  have a := (Sound.move hp.toSound 0).left x
  rw [hp.start] at a
  rw [(hp.faith v).start hz hx, show P.b 0 x = x from a, sub_self]

lemma grade_one : Grade b 1 P := by
  refine ⟨hp, Nat.one_pos, fun v k x hk hx => ?_⟩
  rw [show k = 0 by omega, View.lead, View.coeff, dcoeff_zero, View.drift,
    (hp.backDisc v late hx).center, sub_self]

end Ready

variable {n : ℕ}

lemma Grade.next (hg : Grade b n P)
    (h : ∀ (v : View b), ∀ x ∈ b.safe, v.lead P n x = 0) : Grade b (n + 1) P := by
  refine ⟨hg.toReady, Nat.succ_pos _, fun v k x hk hx => ?_⟩
  rcases (Nat.le_of_lt_succ hk).lt_or_eq with hk | rfl
  · exact hg.zero v hk hx
  · exact h v x hx

lemma muted_of_grades (hg : ∀ k, Grade b (k + 1) P) : Muted b.R b.W b.ε b.T P := by
  intro σ L hl s z x hz hx
  let v : View b := ⟨σ, L, hl, s⟩
  have hp := (hg 0).toReady
  have h : v.back P 1 z x - x = 0 :=
    (hp.disc v late hx).eq_of_dcoeff_eq (.const 0)
      (fun k => ((hg k).zero v (Nat.lt_succ_self k) hx).trans (dcoeff_zero_fn k).symm) hz
  exact ((Sound.move hp.toSound 1).right _).symm.trans (congrArg (P.f 1) (sub_eq_zero.mp h))

/-! ### First nonzero coefficient and its limit -/

lemma remainder {f : 𝓡 → AsymptoticVector3} (hf : BDisc f 1)
    (h : ∀ k < n, dcoeff f k = 0) (hz : ‖z‖ < 1) :
    ‖f z - z ^ n • dcoeff f n‖ ≤ ‖z‖ ^ (n + 1) := by
  have q := hf.remainder_le (n + 1) hz
  rwa [mul_one, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk => by rw [h k (Finset.mem_range.mp hk), smul_zero]),
    zero_add] at q

private lemma coeff_limit {f : 𝓡 → AsymptoticVector3}
    (hf : BDisc f 1) (h : ∀ k < n, dcoeff f k = 0) :
    Tendsto (fun z => (z ^ n)⁻¹ • f z) (𝓝[≠] 0) (𝓝 (dcoeff f n)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min zero_lt_one hε))]
    with z (hne : z ≠ 0) hz
  have ⟨h₁, h₂⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ (norm_pos_iff.mpr (pow_ne_zero n hne)),
    ← norm_smul, smul_sub, smul_inv_smul₀ (pow_ne_zero n hne), norm_pow]
  refine (remainder hf h h₁).trans_lt ?_
  rw [pow_succ]
  exact mul_lt_mul_of_pos_left h₂ (pow_pos (norm_pos_iff.mpr hne) _)

private lemma linear {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : Fine b.safe f) (hx : x ∈ b.safe) (w) :
    dcoeff (fun t : 𝓡 => f (x + t • w)) 1 = dirDerivWithin univ w f x := by
  rw [dcoeff_one]; exact (hasDerivAt_dirDerivWithin_line (hf.jet hx).reg.diff w).deriv

section
variable (hg : Grade b n P) (v : View b)
include hg

private lemma diff_limit (hx : x ∈ b.safe) {w} (hw : w ∈ U) :
    Tendsto (fun z => (z ^ n)⁻¹ • dirDerivWithin univ w (v.drift P 1 z) x) (𝓝[≠] 0)
      (𝓝 (dirDerivWithin univ w (v.lead P n) x)) := by
  let f (z t : 𝓡) := v.drift P 1 z (x + t • w)
  have h₁ (t) (ht : ‖t‖ < 1) : BDisc (fun z => f z t) 1 :=
    hg.disc v late (b.spot.region.add_smul hx hw ht)
  have h₂ (z) (hz : ‖z‖ < 1) : BDisc (f z) 1 := (hg.fine v hz).line hx hw
  -- g is the derivative in direction w; it's convenient to express
  -- it as a coefficient, so to get its expansion we simply commute.
  let g z := dcoeff (f z) 1
  have c (k) : dcoeff g k = dcoeff (fun t : 𝓡 => v.lead P k (x + t • w)) 1 :=
    BDisc.dcoeff_comm h₁ h₂ k 1
  have h (k) (hk : k < n) : dcoeff g k = 0 := (c k).trans
    ((dcoeff_congr (fun _ ht => hg.zero v hk (b.spot.region.add_smul hx hw ht)) 1).trans
      (dcoeff_zero_fn 1))
  rw [← linear (hg.field v n) hx w, ← c]
  refine (coeff_limit (BDisc.param_dcoeff h₁ h₂ 1) h).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)] with z hz
  exact congrArg _ (linear (hg.fine v (mem_ball_zero_iff.mp hz)) hx w)

private lemma jac_limit (hx : x ∈ b.safe) :
    Tendsto (fun z => (z ^ n)⁻¹ • jacobianWithin univ (v.drift P 1 z) x) (𝓝[≠] 0)
      (𝓝 (jacobianWithin univ (v.lead P n) x)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hj : asymptoticUnitVec j ∈ U := (norm_asymptoticUnitVec j).le
  exact tendsto_pi_nhds.mp (diff_limit hg v hx hj) i

end

private lemma trace_zero {D : 𝓡 → Matrix (Fin 3) (Fin 3) 𝓡} {M} (hn : 0 < n)
    (h : Tendsto (fun z => (z ^ n)⁻¹ • D z) (𝓝[≠] 0) (𝓝 M))
    (he : ∀ᶠ z in 𝓝[≠] 0, (1 + D z).det = 1) :
    M.trace = 0 := by
  have hd : DifferentiableAt 𝓡 Matrix.det (1 : Matrix (Fin 3) (Fin 3) 𝓡) := RegularAt.id.det.diff
  have hM := dirDerivWithin_det (F := fun x => x) (x := 1) differentiableAt_id M
  rw [dirDerivWithin_id_univ, Matrix.adjugate_one, one_mul, dirDerivWithin_univ] at hM
  rw [← hM]
  have hz : Tendsto (fun z : 𝓡 => z ^ n) (𝓝[≠] 0) (𝓝 0) := by
    have hz : Tendsto id (𝓝[≠] (0 : 𝓡)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow hn.ne'] using! hz.pow n
  have hD : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
    have w := hz.smul h
    rw [zero_smul] at w
    refine w.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact smul_inv_smul₀ (pow_ne_zero n hz) _
  refine tendsto_nhds_unique
    (hd.hasFDerivAt.hasFDerivWithinAt.lim (s := univ) hD (.of_forall fun _ => trivial) h)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [he] with z hz
  rw [hz, Matrix.det_one, sub_self, smul_zero]

/-- That the grade-n leading field is divergence-free follows by linearizing the
determinant at identity: the drift Jacobian, divided by the nth power, approaches
the Jacobian of that field. -/
lemma Grade.windless (hg : Grade b n P) (v : View b) : Windless b (v.lead P n) := by
  refine ⟨hg.field v _, fun x hx => trace_zero hg.pos (jac_limit hg v hx) ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)] with z hz
  have h := hg.vol v (mem_ball_zero_iff.mp hz)
  change (1 + jacobianWithin univ (v.back P 1 z - id) x).det = 1
  rw [jacobianWithin_sub (h.jet hx).reg.diff differentiableAt_id, jacobianWithin_id,
    add_sub_cancel, h.det hx]

/-! ### Increment along a call -/

def View.update (v : View b) (s : v.σ) : View b := { v with s }

/-- Pullback of an error vector at A x by the command A with inverse Z. -/
def pull (A Z : AsymptoticVector3 → AsymptoticVector3)
    (x u : AsymptoticVector3) := dirDerivWithin univ u Z (A x)

private lemma heard_unit (hp : Ready b P) (v : View b) (hx : x ∈ b.safe) (hz : ‖z‖ < 1) :
    v.L.hear P v.s z 1 x ∈ U :=
  ((hp.faith v).space hz hx).norm

/-- State stability gives corresponding stability of all coefficients. -/
private lemma lead_stable (hp : Ready b P) (v : View b) (s : v.σ) {r : ℝ} (hr : r < 1)
    (k) (hx : x ∈ b.safe)
    (h : ∀ z, ‖z‖ < 1 → ‖v.L.hear P s z 1 x - v.L.hear P v.s z 1 x‖ ≤ r) :
    ‖(v.update s).lead P k x - v.lead P k x‖ ≤ r := by
  have h₁ := hp.disc (v.update s) late hx
  have h₂ := hp.disc v late hx
  rw [View.lead, View.lead, View.coeff, View.coeff, ← h₁.dcoeff_sub h₂]
  apply BDisc.norm_dcoeff_le
  refine ⟨(h₁.sub h₂).tate, fun {z} hz => ?_⟩
  have d := h z hz
  rw [View.drift, View.drift, sub_sub_sub_cancel_right]
  exact ((Sound.move hp.toSound 1).back.lip (heard_unit hp v hx hz) (d.trans_lt hr)).trans d

/-- Error after changing input coordinates by a fine map. -/
private lemma change_error {n : ℕ}
    {f : AsymptoticVector3 → AsymptoticVector3} {x y w u : AsymptoticVector3}
    (hf : Fine U f) (hx : x ∈ U) (hn : 0 < n) (hz : ‖z‖ < 1)
    (hy : ‖y - x‖ ≤ ‖z‖)
    (h : ‖w - y‖ ≤ ‖z‖ ^ n)
    (e : ‖w - y - z ^ n • u‖ ≤ ‖z‖ ^ (n + 1)) :
    ‖f w - f y - z ^ n • dirDerivWithin univ u f x‖ ≤ ‖z‖ ^ (n + 1) := by
  have hw : ‖w - x‖ ≤ ‖z‖ :=
    um_trans (h.trans (pow_le_of_le_one (norm_nonneg _) hz.le hn.ne')) hy
  have a := (hf.approx hx hz hy hw).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [← pow_succ'] at a
  apply um_trans a
  have q := (hf.dirDerivWithin_le hx _).trans e
  rwa [dirDerivWithin, map_sub, map_smul] at q

variable {a d : 𝓡}

/-- Can substitute u as leading error at x, if it's within shooting distance. -/
private lemma inside_error (hg : Grade b n P) (v : View b)
    (hd : ‖d‖ ≤ 1) (hz : ‖z‖ < 1) (hx : x ∈ b.safe)
    {u} (hu : ‖v.lead P n x - u‖ ≤ ‖z‖) :
    ‖v.drift P 1 (d * z) x‖ ≤ ‖z‖ ^ n ∧
    ‖v.drift P 1 (d * z) x - z ^ n • d ^ n • u‖ ≤ ‖z‖ ^ (n + 1) := by
  have le : ‖d * z‖ ≤ ‖z‖ := by
    exact um_mul_left hd le_rfl
  have pow (k) : ‖d * z‖ ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) le k
  have lt := le.trans_lt hz
  have F := hg.disc v late hx
  have low (k) (hk : k < n) : dcoeff (fun z => v.drift P 1 z x) k = 0 := hg.zero v hk hx
  constructor
  · exact (F.norm_le_of_dcoeff_eq_zero low lt).trans (by rw [mul_one]; exact pow _)
  · apply um_trans ((remainder F low lt).trans (pow _))
    rw [smul_smul, mul_comm (z ^ n), ← mul_pow, ← smul_sub, norm_smul, norm_pow, pow_succ]
    exact mul_le_mul (pow _) hu (norm_nonneg _) (by positivity)

variable {Q : Play}

lemma Plays.back (h : Plays b.R (Icc 0 1) P Q a d) (hp : Ready b P) (hq : Ready b Q) :
    P.b (a + d) = P.b a ∘ Q.b 1 := by
  funext u
  apply (Sound.move hp.toSound (a + d)).left.injective
  have e := h.map late
  rw [mul_one] at e
  rw [(Sound.move hp.toSound _).right u, e, Function.comp_apply,
    Function.comp_apply, (Sound.move hp.toSound a).right _,
    (Sound.move hq.toSound 1).right u]

private lemma approx_call (hp : Ready b P) (hq : Grade b n Q)
    (h : Plays b.R (Icc 0 1) P Q a d)
    (v : View b) (hx : x ∈ b.safe) (hz : ‖z‖ < 1) :
    ‖v.drift P (a + d) z x - v.drift P a z x -
      z ^ n • d ^ n • pull (P.f a) (P.b a) x (v.lead Q n (P.f a x))‖ ≤ ‖z‖ ^ (n + 1) := by
  obtain ⟨s, e, j⟩ := v.laws.restart hp.toSound hp.sealed hq.toSound hq.sealed h v.s hz hx
  -- Actual start of the subpulse. This has to be safe to use the formula,
  -- hence the hypothesis on the cut map.
  let y := v.L.hear P v.s z a x
  have hX : P.f a x ∈ b.safe := h.seam.safe hx
  have near : ‖y - P.f a x‖ ≤ ‖z‖ := by
    have he := ((hp.faith v).disc h.start hx).lipschitz hz
    rwa [mul_one] at he
  have hy : y ∈ b.safe := b.spot.near hX (near.trans_lt hz)
  -- Both changes (of state, of position) are cheap in leading order.
  have hlead : ‖(v.update s).lead Q n y - v.lead Q n (P.f a x)‖ ≤ ‖z‖ :=
    um_trans (lead_stable hq.toReady v s hz n hy (fun _ ht => j ht hy))
      (((hq.field v n).lip hX (near.trans_lt hz)).trans near)
  obtain ⟨h₁, h₂⟩ := inside_error hq (v.update s) h.unit hz hy hlead
  unfold View.drift View.back
  rw [sub_sub_sub_cancel_right, e, h.back hp hq.toReady, pull, dirDerivWithin, ← map_smul]
  exact change_error (w := (v.update s).back Q 1 (d * z) y)
    (Sound.move hp.toSound a).back (b.spot.sub hX)
    hq.pos hz near h₁ h₂

/-- Pullback rule for leading error when a subpulse is played. -/
lemma increment (hp : Ready b P) (hq : Grade b n Q)
    (h : Plays b.R (Icc 0 1) P Q a d)
    (v : View b) (hx : x ∈ b.safe) {k} (hk : k ≤ n) :
    v.coeff P k (a + d) x - v.coeff P k a x =
      if k = n then d ^ n • pull (P.f a) (P.b a) x (v.lead Q n (P.f a x)) else 0 := by
  have F := hp.disc v h.finish hx
  have G := hp.disc v h.start hx
  rw [View.coeff, View.coeff, ← F.dcoeff_sub G, ← BDisc.dcoeff_monomial (K := 𝓡)]
  refine (F.sub G).dcoeff_eq_of_le (n := n + 1) (C := 1)
    (.monomial n le_rfl) ?_ k (Nat.lt_succ_of_le hk)
  intro z hz
  rw [mul_one]
  exact approx_call hp hq h v hx hz

/-! ### Telescope -/

/-- Playing a positive list of pulses, with legal prefix at each call. -/
structure Collage (b : Room) (P : Play) (m : Hyper ℕ) (q : Hyper ℕ → Play)
    (a d : Hyper ℕ → 𝓡) : Prop extends Ready b P where
  size : m.Poly
  ni : NearlyInternalOn a (Iic m)
  first : a 0 = 0
  last : a m = 1
  step ⦃i⦄ : i < m → a (i + 1) = a i + d i
  plays ⦃i⦄ : i < m → Plays b.R (Icc 0 1) P (q i) (a i) (d i)

namespace Collage

variable {m : Hyper ℕ} {q : Hyper ℕ → Play} {a d : Hyper ℕ → 𝓡}
variable (h : Collage b P m q a d) (v : View b)
include h

lemma maps : MapsTo a (Iic m) (Icc 0 1) := by
  intro i (hi : i ≤ m)
  rcases hi.lt_or_eq with hi | rfl
  · exact (h.plays hi).start
  · rw [h.last]; exact late

lemma tally (k) (hx : x ∈ b.safe) :
    Tally m (fun i => v.coeff P k (a i + d i) x - v.coeff P k (a i) x)
      (v.lead P k x) := by
  have tel := Tally.telescope h.size ((h.time v k hx).comp h.ni h.maps)
  rw [h.first, h.last, h.early_zero v k hx, sub_zero] at tel
  exact tel.congr fun _ hi => by rw [h.step hi]

lemma grade (hn : 0 < n) (hg : ∀ i < m, Grade b n (q i)) : Grade b n P := by
  refine ⟨h.toReady, hn, fun v k x hk hx => ?_⟩
  refine ((h.tally v k hx).congr ?_).unique (.zero h.size)
  intro i hi
  rw [increment h.toReady (hg i hi) (h.plays hi) v hx hk.le, ite_eq_right hk.ne]

-- Thus we get the leading term of the whole. No need to assume in
-- advance that the listener works jointly NI over all calls.
lemma lead (hg : ∀ i < m, Grade b n (q i)) (hx : x ∈ b.safe) :
    Tally m (fun i => d i ^ n • pull (P.f (a i)) (P.b (a i)) x
      (v.lead (q i) n (P.f (a i) x))) (v.lead P n x) := by
  refine (h.tally v n hx).congr fun i hi => ?_
  rw [increment h.toReady (hg i hi) (h.plays hi) v hx le_rfl, ite_eq_left rfl]

end Collage

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
