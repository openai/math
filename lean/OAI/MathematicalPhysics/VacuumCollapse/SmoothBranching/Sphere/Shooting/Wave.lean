module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting.Band

/-!
# Incoming wave solver

We solve the band equations from initial data with q nonzero, including the
arrival at q=0. Applies both

* to incoming primary matter (q negative, first chart), and
* to matter propagating through the exterior up to & through a second
  horizon, simple or double (q initially positive, opposite chart).

Time orientation: y is a common radial variable -- chart coordinate = s y
where s is a sign. At the base point, s q < 0.

First: solver mechanism. Two admissibility regimes / modes (high and
low regularity). The second part supplies the API, unifies modes and proves
continuation. See the summary before `Wave.front`.

The equation for the tail packet has a homogeneous term with coefficient
1/q. We use its damping in the incoming direction; and use a power clock
of large odd order N to smooth the problem through simple horizons, where
the actual tail may have low regularity. Through high-regularity horizons,
including possible double horizons, we can set N = 1.

With y as above, we actually solve in time t:
```
ζ' = k
q = -s ζ^N
y' = N ζ^(N-1)
```
k and l are the only unknowns needed in the solver: use explicit
transmission formulas for the packets, with the cut damping factor
(exp of minus the integral of N/ζ, cut to zero after encountering a zero
of ζ). This gives a Volterra problem. Admissibility just tests the zone
and the zeros of ζ. The Volterra functionals are smooth on this domain
because the damping is smooth there, including in the quotients needed in
the equations. See V C5 and SB Xb1 for the related damping mechanisms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped RealArith

open Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval FastInstances FastInstances.Normed Normed

section

variable {n : ℕ}

/-! ## Accumulating the transverse multiplier -/

section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Hist

def withArg (r : Hist P E × ℝ) : Hist (P × ℝ) E :=
  (((r.1.1.1, r.2), r.1.1.2),r.1.2)

def without (z : Hist (P × ℝ) E) : Hist P E × ℝ :=
  (((z.1.1.1, z.1.2),z.2),z.1.1.2)

lemma cdWithArg {r : Hist P E × ℝ} : ContDiffAt ℝ n withArg r :=
  ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.fst.snd).prodMk contDiffAt_fst.snd

lemma cdWithout {z : Hist (P × ℝ) E} : ContDiffAt ℝ n without z :=
  ((contDiffAt_fst.fst.fst.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd).prodMk contDiffAt_fst.fst.snd

lemma fiberAccum {g : Hist P E → Packet} {z : Hist P E}
    (hc : ∀ s, ContDiffAt ℝ n g (z.pre s)) (hf : ∀ s, Fiber n g (z.pre s)) :
    Fiber n (accum g) z := by
  intro e he
  have h : ContDiffAt ℝ n (accum (tracePacket g ∘ without)) (withArg (z,e)) :=
    cdAccum (fun s => (hf s e he).comp (f := without) _ cdWithout)
  refine (h.comp _ cdWithArg).congr_of_eventuallyEq ?_
  have hev := ev_pre fun s => (hc s).eventually (by simp)
  filter_upwards [continuousAt_fst.eventually hev] with r hr
  let f (s : I) := g (r.1.pre s)
  have cf : Continuous f :=
    continuous_iff_continuousAt.mpr fun s => (hr s).continuousAt.comp
      ((continuous_pre.comp (continuous_const.prodMk continuous_id)).continuousAt)

  let L : Packet →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (band.proj r.2)
  have heq : L (intI f 1) = intI (fun u => L (f u)) 1 :=
    (L.intervalIntegral_comp_comm ((cf.comp continuous_clip).intervalIntegrable _ _)).symm
  exact congrArg (r.1.1.2 • ·) heq

end Hist

def expPacket : Packet → Packet := nem Real.exp

lemma expPacket_eval (a : Packet) (e : band.S) : expPacket a e = Real.exp (a e) :=
  nem_apply a.continuous.rexp e

lemma expPacket_pos (a : Packet) (e : band.S) : 0 < expPacket a e := by
  rw [expPacket_eval]; exact Real.exp_pos _

@[simp] lemma expPacket_zero : expPacket 0 = 1 := by ext e; simp [expPacket_eval]

lemma expPacket_cd {a : Packet} : ContDiffAt ℝ n expPacket a :=
  contDiffAt_nem (fun _ => contDiffAt_id.exp) (by simp)

lemma Fiber.exp {g : P → Packet} {p : P} (h : Fiber n g p) :
    Fiber n (fun x => expPacket (g x)) p := by
  intro e he
  unfold tracePacket Box.lift
  simp only [expPacket_eval]
  exact (h e he).exp

lemma Fiber.neg {g : P → Packet} {p : P} (h : Fiber n g p) : Fiber n (fun x => -g x) p :=
  fun _ he => (h _ he).neg

lemma expPacket_deriv {g : ℝ → Packet} {g' : Packet} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun u => expPacket (g u)) (expPacket (g t) * g') t := by
  have hd := dir ((expPacket_cd (n := 1)).differentiableAt (by simp)) h
  refine hd.congr_deriv ?_
  ext e
  have he := band.eval_deriv hd e
  simp only [expPacket_eval] at he
  rw [ContinuousMap.mul_apply,expPacket_eval]
  exact he.unique (band.eval_deriv h e).exp

end

lemma packet_da {g : ℝ → State} {M : ℝ → Packet} {a₀ : Packet} {t : ℝ}
    (ha : ∀ᶠ u in 𝓝 t, (g u).a = a₀ * expPacket (M u))
    (hM : HasDerivAt M (μ (g t).o.q) t) :
    HasDerivAt (fun u => (g u).a) (g t).da t := by
  refine (((expPacket_deriv hM).const_mul a₀).congr_of_eventuallyEq ha).congr_deriv ?_
  rw [State.da, ha.self_of_nhds, ← mul_assoc, mul_comm]

lemma packet_db {g : ℝ → State} {M : ℝ → Packet} {b₀ : Packet} {d : ℝ → ℝ} {t : ℝ}
    (hb : ∀ᶠ u in 𝓝 t, (g u).b = d u • (b₀ * expPacket (-(M u))))
    (hM : HasDerivAt M (μ (g t).o.q) t)
    (hd : HasDerivAt d ((g t).o.q⁻¹ * d t) t) :
    HasDerivAt (fun u => (g u).b) (g t).db t := by
  refine ((hd.smul ((expPacket_deriv hM.neg).const_mul b₀)).congr_of_eventuallyEq hb).congr_deriv ?_
  rw [State.db, hb.self_of_nhds]
  ext e
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,ContinuousMap.neg_apply,smul_eq_mul,Pi.neg_apply]
  rarith

/-! ## Inputs -/

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

/-- A family of incoming waves. Orientation sign s. Define `Good` below
to give the open domain in parameters where this works. -/
structure Wave (n : ℕ) where
  s : ℝ
  sq : s * s = 1
  seed : Plane → State
  base : Plane → ℝ
  order : 2 ≤ n

namespace Wave

/-- Horizon rates below this threshold will give high regularity. -/
def tiny (n : ℕ) := (2 + Damp.loss n + (depth n : ℝ))⁻¹

lemma tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity

variable {w : Wave n} {p : Plane}

lemma order_pos (w : Wave n) : 0 < n := Nat.lt_of_lt_of_le (by decide) w.order

lemma s_ne (w : Wave n) : w.s ≠ 0 := by intro h; have := w.sq; simp [h] at this

lemma cancel (w : Wave n) (x : ℝ) : w.s * (w.s * x) = x := by rw [← mul_assoc,w.sq,one_mul]

structure Good (w : Wave n) (p : Plane) : Prop where
  seed : State.High n w.seed p
  lock : ∀ᶠ u in 𝓝 p, (w.seed u).o.Lock
  sign : 0 < -w.s * (w.seed p).o.q
  base : ContDiffAt ℝ n w.base p

lemma Good.eventually (h : w.Good p) : ∀ᶠ u in 𝓝 p, w.Good u := by
  have hs := continuousAt_const.mul (State.cdQ h.seed.cd).continuousAt |>.eventually (lt_mem_nhds h.sign)
  filter_upwards [h.seed.eventually,h.lock.eventually_nhds,hs,h.base.eventually (by simp)]
    using fun _ => Good.mk

/-! ## Modes and damping margins -/

structure Mode (n : ℕ) extends Wave n where
  high : Bool

namespace Mode

variable (m : Mode n)

def pow := if m.high then 0 else 2*(2*Damp.loss n + 8)
def N := m.pow + 1

lemma even : Even m.pow := by
  unfold pow
  split
  · exact ⟨0,rfl⟩
  · exact even_two_mul _

lemma odd : Odd m.N := m.even.add_one
lemma N_pos : 0 < m.N := Nat.succ_pos _
lemma N_pos' : 0 < (m.N : ℝ) := by exact_mod_cast m.N_pos

/-- Admissible k at horizons. -/
def rates := if m.high then Ioi (-tiny n) else Ioo (-5/4 : ℝ) 0

lemma rates_open : IsOpen m.rates := by
  unfold rates
  split
  · exact isOpen_Ioi
  · exact isOpen_Ioo

lemma rates_neg (hl : ¬ m.high) {k} (hk : k ∈ m.rates) : k < 0 := by
  rw [rates, ite_eq_right hl] at hk
  exact hk.2

/-- Margin for d^i / ζ^j. -/
def Margin (i j : ℕ) : Prop :=
  ∀ k ∈ m.rates,
    0 < i * (m.N : ℝ) + j*k ∧
    0 < i * (m.N : ℝ) + ((j : ℝ) + Damp.loss n)*k

private lemma margin_aux {i j : ℕ} {c : ℝ}
    (hc : 0 < c) (hr : ∀ k ∈ m.rates, -c < k)
    (hm : ((j:ℝ) + Damp.loss n)*c < i * (m.N : ℝ)) :
    m.Margin i j :=
  fun k hk => by
    have h := hr k hk
    have hl : 0 ≤ (Damp.loss n : ℝ) := by positivity
    have hj : 0 ≤ (j:ℝ) := by positivity
    constructor
    · rarith [hm,hl*hc,h*hj]
    · rarith [hm,h*hj,h*hl]

lemma pow_zero (hh : m.high) : m.pow = 0 := ite_eq_left hh
lemma N_one (hh : m.high) : m.N = 1 := by rw [N,m.pow_zero hh]

private lemma margin_high (hh : m.high) {i j : ℕ}
    (h : (j:ℝ) + Damp.loss n < i * (2 + Damp.loss n + (depth n : ℝ))) :
    m.Margin i j := by
  refine m.margin_aux (tiny_pos n) (by rw [rates,ite_eq_left hh]; exact fun _ hk => hk) ?_
  rwa [tiny, m.N_one hh, Nat.cast_one,mul_one,mul_inv_lt_iff₀ (by positivity)]

private lemma margin_low (hl : ¬ m.high) {i j : ℕ}
    (h : ((j:ℝ) + Damp.loss n)*(5/4) < i * (m.N : ℝ)) :
    m.Margin i j :=
  m.margin_aux (by rarith : (0:ℝ)<5/4)
    (by rw [rates,ite_eq_right hl]; exact fun _ hk => by rarith [hk.1]) h

lemma margin_base : m.Margin 1 0 := by
  by_cases hh : m.high
  · apply m.margin_high hh
    push_cast
    rarith [show 0 ≤ (depth n : ℝ) by positivity]
  · apply m.margin_low hh
    rw [N,pow,ite_eq_right hh]; push_cast
    rarith [show 0 ≤ (Damp.loss n : ℝ) by positivity]

lemma margin_sq : m.Margin 2 (m.N+1) := by
  have hn : 0 ≤ (Damp.loss n : ℝ) := by positivity
  by_cases hh : m.high
  · apply m.margin_high hh
    rw [m.N_one hh]; push_cast
    rarith [hn,show 0 ≤ (depth n : ℝ) by positivity]
  · apply m.margin_low hh
    rw [N,pow,ite_eq_right hh]; push_cast
    rarith [hn]

lemma margin_tail (hh : m.high) : m.Margin 1 (depth n) := by
  apply m.margin_high hh
  push_cast
  rarith

/-! ## The Volterra functionals -/

open Hist

abbrev H := Hist Plane (ℝ × ℝ)

def k (z : H) := z.last.1
def l (z : H) := z.last.2

def start (p : Plane) := (-m.s * (m.seed p).o.q) ^ (m.N : ℝ)⁻¹
def ζ (z : H) := m.start z.1.1 + accum k z
def q (z : H) := -m.s * m.ζ z ^ m.N
def speed (z : H) := m.N * m.ζ z ^ m.pow
def v (z : H) := m.s * m.speed z
def y (z : H) := m.base z.1.1 + accum m.speed z

structure Ok (z : H) : Prop where
  good : m.Good z.1.1
  zone : m.q z ∈ zone
  root : m.ζ z = 0 → 0 < z.1.2 ∧ k z ∈ m.rates

def Fine (z : H) : Prop := ∀ s, m.Ok (z.pre s)

variable {z : H}

lemma k_cd : ContDiffAt ℝ n k z := cdLast.fst
lemma l_cd : ContDiffAt ℝ n l z := cdLast.snd

lemma start_pos (h : m.Good p) : 0 < m.start p := Real.rpow_pos_of_pos h.sign _

lemma start_pow (h : m.Good p) : m.start p ^ m.N = -m.s * (m.seed p).o.q :=
  Real.rpow_inv_natCast_pow h.sign.le m.N_pos.ne'

lemma start_cd (h : m.Good p) : ContDiffAt ℝ n m.start p :=
  (contDiffAt_const.mul (State.cdQ h.seed.cd)).rpow contDiffAt_const h.sign.ne'

lemma ζ_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.ζ z :=
  ((m.start_cd h).comp z contDiffAt_fst.fst).add (cdAccum fun _ => k_cd)

lemma q_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.q z :=
  contDiffAt_const.mul ((m.ζ_cd h).pow _)

lemma speed_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.speed z :=
  contDiffAt_const.mul ((m.ζ_cd h).pow _)

lemma v_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.v z :=
  contDiffAt_const.mul (m.speed_cd h)

lemma y_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.y z :=
  (h.base.comp z contDiffAt_fst.fst).add (cdAccum fun _ => m.speed_cd h)

lemma q_zero : m.q z = 0 ↔ m.ζ z = 0 := by
  rw [q,mul_eq_zero_iff_left (neg_ne_zero.mpr m.s_ne),pow_eq_zero_iff m.N_pos.ne']

lemma ζ_pow : m.ζ z ^ m.N = -m.s * m.q z := by rw [q,← mul_assoc,neg_mul_neg,m.sq,one_mul]

lemma speed_nn : 0 ≤ m.speed z := mul_nonneg m.N_pos'.le (m.even.pow_nonneg _)
lemma speed_high (hh : m.high) : m.speed z = 1 := by simp [speed,m.pow_zero hh,m.N_one hh]
lemma speed_pos (hn : m.ζ z ≠ 0) : 0 < m.speed z :=
  mul_pos m.N_pos' (lt_of_le_of_ne (m.even.pow_nonneg _) (pow_ne_zero _ hn).symm)

variable {m}

lemma Ok.eventually (h : m.Ok z) : ∀ᶠ u in 𝓝 z, m.Ok u := by
  suffices r : ∀ᶠ u in 𝓝 z, m.ζ u = 0 → 0 < u.1.2 ∧ k u ∈ m.rates by
    filter_upwards [continuousAt_fst.fst.eventually h.good.eventually,
      (m.q_cd h.good).continuousAt.eventually (zone_open.mem_nhds h.zone), r] using
      fun _ => Ok.mk
  by_cases hz : m.ζ z = 0
  · filter_upwards [continuousAt_fst.snd.eventually (lt_mem_nhds (h.root hz).1),
      (k_cd (n := 0)).continuousAt.eventually (m.rates_open.mem_nhds (h.root hz).2)]
      with u hu hk
    exact fun _ => ⟨hu,hk⟩
  · exact ((m.ζ_cd h.good).continuousAt.eventually_ne hz).mono fun _ hu he => (hu he).elim

lemma Fine.ok (h : m.Fine z) : m.Ok z := by simpa using h 1
lemma Fine.pre (h : m.Fine z) (s : I) : m.Fine (z.pre s) := fun _ => by rw [pre_pre]; exact h _

/-! ### Damping -/

variable (m)

def slope (z : H) := z.1.2 • path k z

def dInput (z : H) : Damp.Input :=
  ((m.start z.1.1, slope z), ContinuousMap.const _ (z.1.2 * m.N))

def d (z : H) := Damp.D (m.dInput z)
def Live (z : H) := ∀ s : I, 0 < m.ζ (z.pre s)

lemma slope_eval (z : H) (s : I) : slope z s = z.1.2 * k (z.pre s) := by
  rw [slope,ContinuousMap.smul_apply, path_eval (fun _ => (k_cd (n := 0)).continuousAt)]
  rfl

lemma dInput_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.dInput z :=
  (((m.start_cd h).comp z contDiffAt_fst.fst).prodMk
    (contDiffAt_fst.snd.smul (cdPath fun _ => k_cd))).prodMk
    ((pathConstL I).contDiff.comp_contDiffAt z (contDiffAt_fst.snd.mul contDiffAt_const))

lemma damp_ζ (z : H) (s : I) : Damp.q (m.dInput z) s = m.ζ (z.pre s) := by
  rw [Damp.q_eval,ζ, accum_pre' (fun _ => (k_cd (n := 0)).continuousAt)]
  change _ + intIL (slope z) s = _
  rw [slope,map_smul]; rfl

lemma damp_one (z : H) : Damp.q (m.dInput z) 1 = m.ζ z := by rw [m.damp_ζ,pre_one]

lemma live_iff : m.Live z ↔ Damp.Ok (m.dInput z) := by simp [Live,Damp.Ok,m.damp_ζ]

lemma d_pos (h : m.Live z) : 0 < m.d z := Damp.D_pos (m.live_iff.mp h)
lemma d_zero (h : ¬ m.Live z) : m.d z = 0 := Damp.D_fail (mt m.live_iff.mpr h)

lemma d_nn (z : H) : 0 ≤ m.d z := by
  by_cases h : m.Live z
  · exact (m.d_pos h).le
  · exact (m.d_zero h).ge

lemma d_formula (h : m.Live z) :
    m.d z = Real.exp (-accum (fun u => m.N / m.ζ u) z) := by
  rw [d,Damp.D_ok (m.live_iff.mp h)]
  simp only [intI,m.damp_ζ]
  unfold accum intI
  simp only [dInput, ContinuousMap.const_apply,mul_div_assoc,
    intervalIntegral.integral_const_mul,smul_eq_mul]

private def extra (i j : ℕ) (z : H) : Damp.Input :=
  ((m.dInput z).1, (i:ℝ) • (m.dInput z).2 + (j:ℝ) • (m.dInput z).1.2)

private lemma extra_cd (h : m.Fine z) {i j : ℕ} (hm : m.Margin i j) :
    ContDiffAt ℝ n Damp.D (m.extra i j z) := by
  refine Damp.cdD (m.start_pos h.ok.good) (fun s hz => ?_)
  change Damp.q (m.dInput z) s = 0 at hz
  rw [m.damp_ζ] at hz
  obtain ⟨ht,hk⟩ := (h s).root hz
  rw [pre_time] at ht
  have ht' := pos_of_mul_pos_left ht s.property.1
  obtain ⟨hl,hr⟩ := hm _ hk
  simp only [extra,dInput,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.const_apply,slope_eval,smul_eq_mul]
  exact ⟨by rarith [hl*ht'],by rarith [hr*ht']⟩

lemma d_div_cd (h : m.Fine z) {i j : ℕ} (hi : 0 < i) (hm : m.Margin i j) :
    ContDiffAt ℝ n (fun u => m.d u ^ i / m.ζ u ^ j) z := by
  have he : (fun u => m.d u ^ i / m.ζ u ^ j) =
      fun u => Damp.D (m.extra i j u) / (m.dInput u).1.1 ^ j :=
    funext fun u => by rw [← m.damp_one,d,Damp.D_div _ hi]; rfl
  have cd := m.dInput_cd h.ok.good
  rw [he]
  exact ((m.extra_cd h hm).comp (f := m.extra i j) z (cd.fst.prodMk
    (((contDiffAt_const (c := (i:ℝ))).smul cd.snd).add
      ((contDiffAt_const (c := (j:ℝ))).smul cd.fst.snd)))).div
    (cd.fst.fst.pow _) (pow_ne_zero _ (m.start_pos h.ok.good).ne')

lemma d_cd (h : m.Fine z) : ContDiffAt ℝ n m.d z := by
  simpa using m.d_div_cd h Nat.one_pos m.margin_base

lemma d_tail_cd (h : m.Fine z) (hh : m.high) :
    ContDiffAt ℝ n (fun u => m.d u / m.q u ^ depth n) z := by
  have he : (fun u => m.d u / m.q u ^ depth n) =
      fun u => m.d u ^ 1 / m.ζ u ^ depth n / (-m.s) ^ depth n :=
    funext fun u => by
      rw [q,m.N_one hh,pow_one,pow_one,mul_pow,div_eq_mul_inv,mul_inv_rev,
        ← mul_assoc,← div_eq_mul_inv,← div_eq_mul_inv]
  rw [he]
  exact (m.d_div_cd h Nat.one_pos (m.margin_tail hh)).div_const _

variable {m}

lemma Live.pos (h : m.Live z) : 0 < m.ζ z := by simpa using h 1
lemma Live.pre (h : m.Live z) (s : I) : m.Live (z.pre s) := fun _ => by rw [pre_pre]; exact h _

lemma Live.eventually (h : m.Live z) (hg : m.Good z.1.1) : ∀ᶠ u in 𝓝 z, m.Live u :=
  ev_pre fun s => (m.ζ_cd (z := z.pre s) hg).continuousAt.eventually (lt_mem_nhds (h s))

/-! ### State -/

variable (m)

def dr (z : H) := -m.v z * l z
def r (z : H) := (m.seed z.1.1).o.r + accum m.dr z

def dM (z : H) := m.v z • μ (m.q z)
def M := accum m.dM

def a (z : H) := (m.seed z.1.1).a * expPacket (m.M z)
def b₀ (z : H) := (m.seed z.1.1).b * expPacket (-m.M z)
def b (z : H) := m.d z • m.b₀ z

def state (z : H) : State := .mk (m.q z) (k z) (m.r z) (l z) (m.a z) (m.b z)

@[simp] lemma state_q : (m.state z).o.q = m.q z := rfl
@[simp] lemma state_k : (m.state z).o.k = k z := rfl
@[simp] lemma state_r : (m.state z).o.r = m.r z := rfl
@[simp] lemma state_l : (m.state z).o.l = l z := rfl
@[simp] lemma state_a : (m.state z).a = m.a z := rfl
@[simp] lemma state_b : (m.state z).b = m.b z := rfl

lemma occ_a : occ (m.a z) = occ (m.seed z.1.1).a :=
  occ_mul _ (fun _ => (expPacket_pos ..).ne')

lemma occ_b (h : m.Live z) : occ (m.b z) = occ (m.seed z.1.1).b :=
  (occ_smul (m.d_pos h).ne' _).trans (occ_mul _ fun _ => (expPacket_pos ..).ne')

lemma b_zero (h : ¬ m.Live z) : m.b z = 0 := by rw [b,m.d_zero h,zero_smul]

lemma ok_state (h : m.Ok z) : (m.state z).Ok where
  zone := h.zone
  a := h.good.seed.ok.a.mul (fun _ => (expPacket_pos ..).le)
  b := (h.good.seed.ok.b.mul (fun _ => (expPacket_pos ..).le)).smul (m.d_nn z)
  zero hz := m.b_zero fun hl => hl.pos.ne' (m.q_zero.mp hz)

lemma dr_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.dr z :=
  (m.v_cd h).neg.mul l_cd

lemma high_seed (h : m.Good z.1.1) : State.High n (fun u : H => m.seed u.1.1) z :=
  h.seed.comp (f := fun u : H => u.1.1) contDiffAt_fst.fst

lemma r_cd (h : m.Good z.1.1) : ContDiffAt ℝ n m.r z :=
  (State.cdR (m.high_seed h).cd).add (cdAccum fun _ => m.dr_cd h)

lemma dM_cd (h : m.Ok z) : ContDiffAt ℝ n m.dM z :=
  (m.v_cd h.good).smul ((μ_cd h.zone).comp z (m.q_cd h.good))

lemma M_cd (h : m.Fine z) : ContDiffAt ℝ n m.M z :=
  cdAccum fun s => m.dM_cd (h s)

lemma M_fiber (h : m.Fine z) : Fiber n m.M z :=
  fiberAccum (fun s => m.dM_cd (h s)) (fun s =>
    ((μ_fiber (h s).zone).comp (m.q_cd (h s).good)).smul (m.v_cd (h s).good))
lemma a_cd (h : m.Fine z) : ContDiffAt ℝ n m.a z :=
  (State.cdA (m.high_seed h.ok.good).cd).mul (expPacket_cd.comp z (m.M_cd h))

lemma b₀_cd (h : m.Fine z) : ContDiffAt ℝ n m.b₀ z :=
  (State.cdB (m.high_seed h.ok.good).cd).mul (expPacket_cd.comp z (m.M_cd h).neg)

lemma a_fiber (h : m.Fine z) : Fiber n m.a z :=
  (m.high_seed h.ok.good).a.mul (m.M_fiber h).exp

lemma b₀_fiber (h : m.Fine z) : Fiber n m.b₀ z :=
  (m.high_seed h.ok.good).b.mul (m.M_fiber h).neg.exp

lemma b_fiber (h : m.Fine z) : Fiber n m.b z := (m.b₀_fiber h).smul (m.d_cd h)

lemma state_cd (h : m.Fine z) : ContDiffAt ℝ n m.state z :=
  State.cdMk (m.q_cd h.ok.good) k_cd (m.r_cd h.ok.good) l_cd
    (m.a_cd h) ((m.d_cd h).smul (m.b₀_cd h))

lemma high_state (h : m.Fine z) (hh : m.high ∨ m.ζ z ≠ 0) :
    State.High n m.state z := by
  have ho := h.ok.eventually.mono fun _ => m.ok_state
  rcases hh with hh | hz
  · refine ⟨ho,m.state_cd h,m.a_fiber h,?_⟩
    refine ((m.b₀_fiber h).smul (m.d_tail_cd h hh)).congr (Eventually.of_forall fun _ => ?_)
    simp [State.tail,b,smul_smul,div_eq_inv_mul]
  · exact State.High.of_ne (mt m.q_zero.mp hz) ho (m.state_cd h) (m.a_fiber h) (m.b_fiber h)

/-- Needed power margin in the focusing equation. -/
def cut (z : H) := (m.state z).B / m.ζ z ^ (m.N + 1)

lemma cut_cd (h : m.Fine z) : ContDiffAt ℝ n m.cut z := by
  have he : m.cut = fun u =>
      (m.d u ^ 2 / m.ζ u ^ (m.N + 1)) * mass (m.r u) (m.b₀ u) := by
    funext u
    change mass (m.r u) (m.d u • m.b₀ u) / _ = _
    rw [mass_smul,mul_div_right_comm]
  rw [he]
  exact (m.d_div_cd h (by decide) m.margin_sq).mul (mass_cd (m.r_cd h.ok.good) (m.b₀_cd h))

lemma B_div_cd (h : m.Fine z) :
    ContDiffAt ℝ n (fun u => (m.state u).B / (m.state u).o.q) z := by
  have he : (fun u => (m.state u).B / (m.state u).o.q) =
      fun u => (m.cut u * m.ζ u) / -m.s := by
    funext u
    rw [state_q,q,cut]
    by_cases hn : m.ζ u = 0
    · simp [hn,m.N_pos.ne']
    rw [pow_succ]
    field_simp
  rw [he]
  exact ((m.cut_cd h).mul (m.ζ_cd h.ok.good)).div_const _

/-! ### Solver -/

def vel (z : H) :=
  (m.v z * (m.state z).dk0, m.v z * (m.state z).dl0 - (m.s * m.N)*m.cut z)

lemma vel_eq (h : m.Ok z) :
    m.vel z = (m.v z * (m.state z).o.dk, m.v z * (m.state z).o.dl) := by
  rw [vel,(m.ok_state h).dk,(m.ok_state h).dl, mul_sub]
  congr 2
  have hs : (-m.s)^2 = 1 := by rw [neg_sq,pow_two,m.sq]
  rw [cut,v,speed,state_q,q,mul_pow,hs,one_mul]
  by_cases hn : m.ζ z = 0
  · simp [hn,m.N_pos.ne']
  have he : m.ζ z ^ m.N = m.ζ z ^ m.pow * m.ζ z := pow_succ ..
  rw [pow_succ,he]
  field_simp

lemma vel_cd (h : m.Fine z) : ContDiffAt ℝ n m.vel z :=
  ((m.v_cd h.ok.good).mul ((State.dk0_cd (s := m.state z) h.ok.zone).comp z
    (m.state_cd h))).prodMk
    (((m.v_cd h.ok.good).mul ((State.dl0_cd (s := m.state z) h.ok.zone).comp z
      (m.state_cd h))).sub (contDiffAt_const.mul (m.cut_cd h)))

def solve : Volterra n Plane (ℝ × ℝ) where
  velocity := m.vel
  init p := ((m.seed p).o.k,(m.seed p).o.l)
  ok := m.Ok
  order := m.order_pos
  cdVelocity h := m.vel_cd h
  cdInit h := (State.cdK (Fine.ok h).good.seed.cd).prodMk (State.cdL (Fine.ok h).good.seed.cd)
  evOk h := (Fine.ok h).eventually

/-! ## Solution in t -/

def Reach (p : Plane) (t : ℝ) := m.solve.Reach p t

abbrev arg (p : Plane) (t : ℝ) := m.solve.arg p t

variable {t : ℝ}

lemma accum_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : z.1.2 = 0) (f : H → F) : accum f z = 0 := by simp [accum,h]

lemma ζ_zero (h : z.1.2 = 0) : m.ζ z = m.start z.1.1 := by rw [ζ,accum_zero h,add_zero]

lemma y_zero (p : Plane) : m.y (m.arg p 0) = m.base p := by rw [y,accum_zero rfl,add_zero]; rfl

lemma q_init (h : z.1.2 = 0) (hg : m.Good z.1.1) :
    m.q z = (m.seed z.1.1).o.q := by
  rw [q,m.ζ_zero h,m.start_pow hg,← mul_assoc,neg_mul_neg,m.sq,one_mul]

lemma d_init (h : z.1.2 = 0) (hg : m.Good z.1.1) : m.d z = 1 := by
  have hl : m.Live z := fun s => by
    rw [m.ζ_zero (by rw [pre_time,h,zero_mul])]
    exact m.start_pos hg
  rw [m.d_formula hl,accum_zero h,neg_zero,Real.exp_zero]

lemma reach_zero (hg : m.Good p) : m.Reach p 0 := by
  have hz : (m.solve.start p).1.2 = 0 := rfl
  refine Volterra.reach_zero (v := m.solve) ⟨hg,?_,?_⟩
  · rw [m.q_init hz hg]; exact hg.seed.ok.zone
  · rw [m.ζ_zero hz]; exact fun he => ((m.start_pos hg).ne' he).elim

variable {m}

namespace Reach

lemma raw (h : m.Reach p t) : m.solve.Reach p t := h
lemma fine (h : m.Reach p t) : m.Fine (m.arg p t) := h.raw.sol.good
lemma ok (h : m.Reach p t) : m.Ok (m.arg p t) := h.raw.ok
lemma good (h : m.Reach p t) : m.Good p := h.ok.good
lemma ev (h : m.Reach p t) : ∀ᶠ u in 𝓝 t, m.Reach p u := h.raw.eventually_t

lemma init (h : m.Reach p 0) : m.state (m.arg p 0) = m.seed p := by
  have hz : (m.arg p 0).1.2 = 0 := rfl
  have hM : m.M (m.arg p 0) = 0 := accum_zero hz _
  have hd := m.d_init hz h.good
  have hk := congrArg Prod.fst h.raw.value_zero
  have hl := congrArg Prod.snd h.raw.value_zero
  refine State.ext (m.q_init hz h.good) hk ?_ hl ?_ ?_
  · rw [state_r,r,accum_zero hz,add_zero]; rfl
  · rw [state_a,a,hM,expPacket_zero,mul_one]; rfl
  · rw [state_b,b,b₀,hM,hd,neg_zero,expPacket_zero,mul_one,one_smul]; rfl

lemma dy (h : m.Reach p t) :
    HasDerivAt (fun u => m.y (m.arg p u)) (m.speed (m.arg p t)) t :=
  (h.raw.dAccum (fun s => m.speed_cd (h.fine s).good)).const_add (m.base p)

lemma dζ (h : m.Reach p t) :
    HasDerivAt (fun u => m.ζ (m.arg p u)) (k (m.arg p t)) t :=
  (h.raw.dAccum (fun _ => k_cd)).const_add (m.start p)

lemma dq (h : m.Reach p t) :
    HasDerivAt (fun u => m.q (m.arg p u)) (m.v (m.arg p t) * -k (m.arg p t)) t := by
  have he : m.N - 1 = m.pow := Nat.add_sub_cancel ..
  refine ((h.dζ.pow m.N).const_mul _).congr_deriv ?_
  rw [he,v,speed]
  rarith

lemma dkl (h : m.Reach p t) :
    HasDerivAt (fun u => (k (m.arg p u),l (m.arg p u)))
      (m.v (m.arg p t) * (m.state (m.arg p t)).o.dk,
       m.v (m.arg p t) * (m.state (m.arg p t)).o.dl) t :=
  h.raw.deriv.congr_deriv (m.vel_eq h.ok)

lemma drv (h : m.Reach p t) :
    HasDerivAt (fun u => m.r (m.arg p u)) (m.dr (m.arg p t)) t :=
  (h.raw.dAccum (fun s => m.dr_cd (h.fine s).good)).const_add (m.seed p).o.r

lemma dM' (h : m.Reach p t) :
    HasDerivAt (fun u => m.M (m.arg p u)) (m.dM (m.arg p t)) t :=
  h.raw.dAccum fun s => m.dM_cd (h.fine s)

lemma dd (h : m.Reach p t) :
    HasDerivAt (fun u => m.d (m.arg p u))
      (-(m.N / m.ζ (m.arg p t)) * m.d (m.arg p t)) t := by
  by_cases hl : m.Live (m.arg p t)
  · have hev := h.raw.contArg.eventually (hl.eventually h.good)
    have hd := h.raw.dAccum (g := fun z => (m.N : ℝ) / m.ζ z)
      (fun s => contDiffAt_const.div (m.ζ_cd (h.fine s).good) (hl s).ne')
    refine (hd.neg.exp.congr_of_eventuallyEq (hev.mono fun _ h => m.d_formula h)).congr_deriv ?_
    rw [m.d_formula hl]
    exact mul_comm ..
  · have cf := ((m.d_cd h.fine).comp (p,t) h.raw.cdArg).comp
      (f := fun u => (p,u)) t (contDiffAt_const.prodMk contDiffAt_id)
    have hd := (cf.differentiableAt (by exact_mod_cast m.order_pos.ne')).hasDerivAt
    have hm : IsLocalMin (fun u => m.d (m.arg p u)) t :=
      Eventually.of_forall (fun u => le_trans (m.d_zero hl).le (m.d_nn _))
    exact hd.congr_deriv ((hm.hasDerivAt_eq_zero hd).trans (by rw [m.d_zero hl,mul_zero]))

lemma isolated (h : m.Reach p t) (hl : ¬ m.high) :
    ∀ᶠ u in 𝓝[≠] t, m.ζ (m.arg p u) ≠ 0 := by
  by_cases hz : m.ζ (m.arg p t) = 0
  · exact h.dζ.eventually_ne (m.rates_neg hl (h.ok.root hz).2).ne
  · exact (h.dζ.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds

lemma speed_punctured (h : m.Reach p t) :
    ∀ᶠ u in 𝓝[≠] t, 0 < m.speed (m.arg p u) := by
  by_cases hh : m.high
  · exact Eventually.of_forall fun _ => by rw [m.speed_high hh]; exact zero_lt_one
  · exact (h.isolated hh).mono (fun _ => m.speed_pos)

end Reach

variable (m)

lemma v_div_q : m.v z / m.q z = -(m.N / m.ζ z) := by
  have he : m.ζ z ^ m.N = m.ζ z ^ m.pow * m.ζ z := pow_succ ..
  rw [v,q,speed,he]
  by_cases hz : m.ζ z = 0
  · simp [hz]
  field_simp [m.s_ne]

/-! ## Returning to the radial variable -/

def clock : m.solve.Clock where
  read p t := m.y (m.arg p t)
  speed p t := m.speed (m.arg p t)
  cd {p t} h := (m.y_cd (z := m.arg p t) (Reach.good h)).comp
    (f := Function.uncurry m.solve.arg) (p,t) h.cdArg
  deriv h := Reach.dy h
  nonneg _ := m.speed_nn
  punctured h := Reach.speed_punctured h

def Shows (p : Plane) (x : ℝ) := m.clock.Shows p x

abbrev time := m.clock.time
def hist (p : Plane) (x : ℝ) := m.arg p (m.time p x)
def field (p : Plane) (x : ℝ) := m.state (m.hist p x)

lemma shows_base (h : m.Good p) : m.Shows p (m.base p) :=
  ⟨0,m.reach_zero h,m.y_zero p⟩

lemma time_base (h : m.Good p) : m.time p (m.base p) = 0 :=
  Volterra.Clock.inv (m.reach_zero h).raw (m.y_zero p)

lemma field_base (h : m.Good p) : m.field p (m.base p) = m.seed p := by
  rw [field,hist,m.time_base h]; exact (m.reach_zero h).init

variable {m} {x u : ℝ}

lemma Reach.shows (h : m.Reach p t) : m.Shows p (m.y (m.arg p t)) :=
  ⟨t,h,rfl⟩

lemma Reach.time (h : m.Reach p t) : m.time p (m.y (m.arg p t)) = t :=
  m.clock.time_read h

lemma Reach.hist (h : m.Reach p t) : m.hist p (m.y (m.arg p t)) = m.arg p t := by
  rw [Mode.hist,h.time]

namespace Shows

lemma raw (h : m.Shows p x) : m.clock.Shows p x := h
lemma reach (h : m.Shows p x) : m.Reach p (m.time p x) := h.raw.reach
lemma read (h : m.Shows p x) : m.y (m.hist p x) = x := h.raw.read
lemma good (h : m.Shows p x) : m.Good p := h.reach.good
lemma fine (h : m.Shows p x) : m.Fine (m.hist p x) := h.reach.fine
lemma ok (h : m.Shows p x) : (m.field p x).Ok := m.ok_state h.fine.ok
lemma eventually (h : m.Shows p x) : ∀ᶠ r in 𝓝 (p,x), m.Shows r.1 r.2 := h.raw.eventually
lemma ev (h : m.Shows p x) : ∀ᶠ u in 𝓝 x, m.Shows p u := h.raw.eventually_y

lemma time_lt (h : m.Shows p x) (hu : m.Shows p u) :
    m.time p x < m.time p u ↔ x < u := by
  rw [← m.clock.mono.lt_iff_lt h.reach hu.reach,h.raw.read,hu.raw.read]

lemma time_le (h : m.Shows p x) (hu : m.Shows p u) :
    m.time p x ≤ m.time p u ↔ x ≤ u := by rw [← not_lt,hu.time_lt h,not_lt]

lemma time_inj (h : m.Shows p x) (hu : m.Shows p u) (he : m.time p x = m.time p u) :
    x = u :=
  le_antisymm ((h.time_le hu).mp he.le) ((hu.time_le h).mp he.ge)

lemma time_seg (h : m.Shows p x) (hu : u ∈ uIcc (m.base p) x) :
    m.Shows p u ∧ m.time p u ∈ uIcc 0 (m.time p x) := by
  have hb := (m.reach_zero h.good).raw
  have he : m.clock.read p 0 = m.base p := m.y_zero p
  rcases mem_uIcc.mp hu with h'|h'
  · obtain ⟨ha,ht⟩ := Volterra.Clock.between (c := m.clock) (y := u) hb h.raw.reach
      (by rwa [he,h.raw.read])
    exact ⟨ha,mem_uIcc.mpr (.inl ht)⟩
  · obtain ⟨ha,ht⟩ := Volterra.Clock.between (c := m.clock) (y := u) h.raw.reach hb
      (by rwa [he,h.raw.read])
    exact ⟨ha,mem_uIcc.mpr (.inr ht)⟩

lemma seg (h : m.Shows p x) (hu : u ∈ uIcc (m.base p) x) : m.Shows p u := (h.time_seg hu).1

lemma cont_time (h : m.Shows p x) : ContinuousAt (Function.uncurry m.time) (p,x) :=
  h.raw.contTime

lemma cont_hist (h : m.Shows p x) : ContinuousAt (Function.uncurry m.hist) (p,x) :=
  h.reach.raw.cdArg.continuousAt.comp (g := Function.uncurry m.arg)
    (f := fun r : Space => (r.1,m.time r.1 r.2))
    (continuousAt_fst.prodMk h.cont_time)

lemma cont (h : m.Shows p x) : ContinuousAt (Function.uncurry m.field) (p,x) :=
  (m.state_cd h.fine).continuousAt.comp (f := Function.uncurry m.hist) h.cont_hist

lemma high (h : m.Shows p x) (hh : m.high ∨ (m.field p x).o.q ≠ 0) :
    State.High n (Function.uncurry m.field) (p,x) := by
  have hh' : m.high ∨ m.ζ (m.hist p x) ≠ 0 :=
    hh.imp_right fun hn => mt m.q_zero.mpr hn
  have hs : 0 < m.clock.speed p (m.time p x) := by
    change 0 < m.speed (m.hist p x)
    rcases hh' with hh|hn
    · rw [m.speed_high hh]; exact zero_lt_one
    · exact m.speed_pos hn
  exact (m.high_state h.fine hh').comp (f := Function.uncurry m.hist)
    (h.reach.raw.cdArg.comp (f := fun r : Space => (r.1,m.time r.1 r.2)) (p,x)
      (contDiffAt_fst.prodMk (h.raw.cdTime hs.ne')))

/-! ### Physical dynamics -/

private lemma chain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : H → F} {g' : F}
    (h : m.Shows p (m.s*x)) (hs : 0 < m.speed (m.hist p (m.s*x)))
    (hg : HasDerivAt (fun t => g (m.arg p t)) (m.v (m.hist p (m.s*x)) • g')
      (m.time p (m.s*x))) :
    HasDerivAt (fun u => g (m.hist p (m.s*u))) g' x := by
  refine (hg.scomp (h := fun u => m.time p (m.s*u)) x
    ((h.raw.dTime hs.ne').comp x ((hasDerivAt_id' x).const_mul m.s))).congr_deriv ?_
  change ((m.speed (m.hist p (m.s*x)))⁻¹ * (m.s*1)) • (_ • g') = g'
  rw [mul_one,v,smul_smul,mul_assoc,m.cancel,inv_mul_cancel₀ hs.ne',one_smul]

private lemma run_high (h : m.Shows p (m.s*x))
    (hh : m.high ∨ (m.field p (m.s*x)).o.q ≠ 0) :
    State.Run (fun u => m.field p (m.s*u)) x := by
  have hs : 0 < m.speed (m.hist p (m.s*x)) := by
    rcases hh with hh|hn
    · rw [m.speed_high hh]; exact zero_lt_one
    · exact m.speed_pos (mt m.q_zero.mpr hn)
  have hi := (h.high hh).comp (f := fun u => (p,m.s*u))
    (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id))
  have dM := h.chain (g := m.M) (g' := μ (m.field p (m.s*x)).o.q) hs h.reach.dM'
  exact hi.run m.order (h.chain (g := m.q) hs h.reach.dq)
    (h.chain (g := k) hs h.reach.dkl.fst)
    (h.chain (g := m.r) hs (h.reach.drv.congr_deriv (by
      change -m.v _ * l _ = _ * -l _; rw [neg_mul,mul_neg]; rfl)))
    (h.chain (g := l) hs h.reach.dkl.snd)
    (packet_da (a₀ := (m.seed p).a) (Eventually.of_forall fun _ => rfl) dM)
    (fun _ => packet_db (b₀ := (m.seed p).b) (d := fun u => m.d (m.hist p (m.s*u)))
      (Eventually.of_forall fun _ => rfl) dM
      (h.chain hs (h.reach.dd.congr_deriv (by
        rw [← m.v_div_q,div_eq_mul_inv,mul_assoc]; rfl))))

theorem run (h : m.Shows p (m.s*x)) :
    State.Run (fun u => m.field p (m.s*u)) x := by
  by_cases hh : m.high
  · exact h.run_high (.inl hh)
  by_cases hz : (m.field p (m.s*x)).o.q = 0
  swap
  · exact h.run_high (.inr hz)
  let f (u : ℝ) := (p,m.s*u)
  have cf : ContinuousAt f x := continuousAt_const.prodMk (continuousAt_const.mul continuousAt_id)
  have he : ∀ᶠ u in 𝓝 x, m.Shows p (m.s*u) := cf.eventually h.eventually
  have ht : Tendsto (fun u => m.time p (m.s*u)) (𝓝[≠] x) (𝓝[≠] (m.time p (m.s*x))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(h.cont_time.comp (f := f) cf).continuousWithinAt,?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hn
    exact fun he => hn (mul_left_cancel₀ m.s_ne (hu.time_inj h he))
  have hn : ∀ᶠ u in 𝓝[≠] x, (m.field p (m.s*u)).o.q ≠ 0 :=
    (ht.eventually (h.reach.isolated hh)).mono fun _ hu => mt m.q_zero.mp hu
  have ho := he.mono fun _ hu => hu.ok
  have cg := h.cont.comp (f := f) cf
  refine State.run_zero ho cg hz hn
    ((hn.and (he.filter_mono nhdsWithin_le_nhds)).mono fun _ hu => hu.2.run_high (.inr hu.1))
    ?_ (State.qD_cont ho cg ?_)
  · intro e he
    exact ((m.a_fiber h.fine e he).comp (f := fun u => (m.hist p (m.s*x),u)) e
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by exact_mod_cast m.order_pos.ne')
  · exact (m.B_div_cd h.fine).continuousAt.comp
      (f := fun u => m.hist p (m.s*u)) (h.cont_hist.comp (f := f) cf)

/-! ### Support and constraints -/

private lemma seg_mul_map {a b : ℝ} (r : ℝ) (hx : x ∈ uIcc a b) :
    r*x ∈ uIcc (r*a) (r*b) :=
  ((convex_uIcc (r*a) (r*b)).linear_preimage (LinearMap.mulLeft ℝ r)).ordConnected.uIcc_subset
    left_mem_uIcc right_mem_uIcc hx

private lemma earlier {a b : ℝ} (hx : x ∈ uIcc a b) (hu : u ∈ uIcc x b) :
    x ∈ uIcc a u := by
  rcases mem_uIcc.mp hx with hx | hx
  · rw [uIcc_of_le hx.2] at hu
    exact mem_uIcc.mpr (.inl ⟨hx.1,hu.1⟩)
  · rw [uIcc_of_ge hx.1] at hu
    exact mem_uIcc.mpr (.inr ⟨hu.2,hx.2⟩)

private lemma physical_seg (h : m.Shows p x) (hu : u ∈ uIcc (m.s*m.base p) (m.s*x)) :
    m.Shows p (m.s*u) :=
  h.seg (by simpa only [m.cancel] using seg_mul_map m.s hu)

lemma run_seg (h : m.Shows p x) (u : ℝ) (hu : u ∈ uIcc (m.s*m.base p) (m.s*x)) :
    State.Run (fun v => m.field p (m.s*v)) u :=
  (h.physical_seg hu).run

lemma lock (h : m.Shows p x) : (m.field p x).o.Lock := by
  rw [← m.cancel x]
  refine Point.propagate (g := fun v => (m.field p (m.s*v)).o) (convex_uIcc ..)
    (fun u hu => (h.run_seg u hu).point) left_mem_uIcc ?_ right_mem_uIcc
  rw [m.cancel,m.field_base h.good]
  exact h.good.lock.self_of_nhds

lemma hist_pre (h : m.Shows p x) (hu : u ∈ uIcc (m.base p) x) :
    ∃ s : I, (m.hist p x).pre s = m.hist p u := by
  obtain ⟨s,hs⟩ := seg_mul (h.time_seg hu).2
  exact ⟨s,(h.reach.raw.arg_pre s).trans (congrArg _ hs.symm)⟩

lemma pre_hist (h : m.Shows p x) (s : I) :
    ∃ u ∈ uIcc (m.base p) x, (m.hist p x).pre s = m.hist p u := by
  have ht : m.time p x * s ∈ uIcc 0 (m.time p x) := by
    simpa using seg_mul_map (m.time p x) (Icc_subset_uIcc s.property)
  have h0 := m.reach_zero h.good
  have hr := h.reach.raw.mul s
  refine ⟨m.clock.read p (m.time p x * s), ?_,(h.reach.raw.arg_pre s).trans
    (Reach.hist (m := m) hr).symm⟩
  have he : m.clock.read p 0 = m.base p := m.y_zero p
  have hm := (m.clock.mono (p := p)).monotoneOn
  suffices m.clock.read p (m.time p x * s) ∈ uIcc (m.clock.read p 0)
      (m.clock.read p (m.time p x)) by simpa only [he,h.raw.read] using this
  rcases mem_uIcc.mp ht with ht|ht
  · exact Icc_subset_uIcc ⟨hm h0 hr ht.1,hm hr h.reach ht.2⟩
  · exact mem_uIcc.mpr (.inr ⟨hm h.reach hr ht.1,hm hr h0 ht.2⟩)

lemma live_iff (h : m.Shows p x) :
    m.Live (m.hist p x) ↔ ∀ u ∈ uIcc (m.base p) x, 0 < -m.s * (m.field p u).o.q := by
  have he (u : ℝ) : 0 < -m.s * (m.field p u).o.q ↔ 0 < m.ζ (m.hist p u) := by
    rw [field,state_q,← m.ζ_pow,m.odd.pow_pos_iff]
  simp only [he]
  constructor
  · intro hl u hu
    obtain ⟨s,hs⟩ := h.hist_pre hu
    rw [← hs]; exact hl s
  · intro hu s
    obtain ⟨u,hx,he⟩ := h.pre_hist s
    rw [he]; exact hu _ hx

lemma b_zero (h : m.Shows p x) (hu : u ∈ uIcc (m.base p) x) (hz : (m.field p u).o.q = 0) :
    (m.field p x).b = 0 :=
  m.b_zero fun hl => by simpa [hz] using h.live_iff.mp hl _ hu

lemma cut (h : m.Shows p x) :
    State.Cut (fun v => m.field p (m.s*v)) (m.s*m.base p) (m.s*x) := by
  intro u hu hz t ht
  have ht' := uIoo_subset_uIcc_self ht
  exact (h.physical_seg (uIcc_subset_uIcc_right hu ht')).b_zero
    (by simpa only [m.cancel] using seg_mul_map m.s (earlier hu ht')) hz

end Shows

/-! ## A sharper bound at low regularity

To bound the tail divided by q without loss at simple horizons (including
rate 1), use the propagated constraint. This gives joint low regularity.
-/

end Mode

def guard (s : State) :=
  2*s.o.l + s.o.G + 2*s.o.l*(s.o.k-s.o.x) - 1

lemma guard_le {s : State} (ho : s.Ok) (hl : s.o.Lock) :
    s.o.q * guard s ≤ s.o.k + 1 := by
  have ht : 0 ≤ s.total stretch := by
    refine band.int_nn fun e => ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.add_apply,
      State.weight_eval ho.zone stretch_coeff]
    exact mul_nonneg (stretch_pos ho.zone e.property).le (add_nonneg (s.ρ_nn e) (s.τ_nn e))
  unfold guard
  rarith [ho.stride hl,ho.stride hl * s.o.x,ho.balance hl,s.o.x_eq,
    s.o.x_eq * (s.o.k-s.o.x), s.o.G_eq,ht]

lemma guard_cd {s : State} : ContDiffAt ℝ n guard s :=
  (((contDiffAt_const.mul (State.cdL contDiffAt_id)).add State.G_cd).add
    ((contDiffAt_const.mul (State.cdL contDiffAt_id)).mul
      ((State.cdK contDiffAt_id).sub State.x_cd))).sub contDiffAt_const

namespace Mode

open Hist

variable (m : Mode n) {z : H}

private def dg (z : H) := m.v z * guard (m.state z)

private lemma dg_cd (h : m.Fine z) : ContDiffAt ℝ n m.dg z :=
  (m.v_cd h.ok.good).mul (guard_cd.comp (f := m.state) z (m.state_cd h))

private def excess (z : H) :=
  Real.log (m.d z) - Real.log (m.q z) - accum m.dg z

private def barrier (z : H) :=
  Real.exp (accum m.dg z - Real.log ((m.seed z.1.1).o.q))

private lemma seed_ne (h : m.Good p) : (m.seed p).o.q ≠ 0 :=
  right_ne_zero_of_mul h.sign.ne'

private lemma barrier_cd (h : m.Fine z) : ContDiffAt ℝ n m.barrier z :=
  ((cdAccum (fun s => m.dg_cd (h.pre s))).sub
    ((State.cdQ (m.high_seed h.ok.good).cd).log (m.seed_ne h.ok.good))).exp

variable {m} {x t : ℝ}

private lemma excess_down (h : m.Reach p t) (hl : m.Live (m.arg p t)) :
    ∃ e : ℝ, HasDerivAt (fun u => m.excess (m.arg p u)) e t ∧ e ≤ 0 := by
  let z := m.arg p t
  have lock : (m.state z).o.Lock := by
    simpa only [field,h.hist] using h.shows.lock
  have hd := (m.d_pos hl).ne'
  have hn := mt m.q_zero.mp hl.pos.ne'
  refine ⟨_, ((h.dd.log hd).sub (h.dq.log hn)).sub
    (h.raw.dAccum fun s => m.dg_cd (h.fine.pre s)),?_⟩
  change -(m.N / m.ζ z) * m.d z / m.d z - m.v z * -k z / m.q z -
    m.v z * guard (m.state z) ≤ 0
  rw [mul_div_cancel_right₀ _ hd, ← m.v_div_q, mul_div_right_comm]
  have hv : m.v z / m.q z ≤ 0 := by
    rw [m.v_div_q]
    exact neg_nonpos.mpr (div_nonneg m.N_pos'.le hl.pos.le)
  have hg : m.q z * guard (m.state z) ≤ k z + 1 :=
    guard_le (m.ok_state h.ok) lock
  rarith [hv*hg,div_mul_cancel₀ (m.v z) hn * guard (m.state z)]

end Mode
end Wave

lemma anti {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (h : ∀ t ∈ s, ∃ v, HasDerivAt f v t ∧ v ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs
    (fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by obtain ⟨_,hd,hv⟩ := h t (interior_subset ht); rwa [hd.deriv])

lemma mono {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (h : ∀ t ∈ s, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs
    (fun t ht => (h t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by obtain ⟨_,hd,hv⟩ := h t (interior_subset ht); rwa [hd.deriv])

namespace Wave.Mode

open Hist

variable {m : Mode n} {p : Plane} {x t : ℝ}

private lemma d_bound (h : m.Reach p t) (ht : 0 ≤ t) :
    m.d (m.arg p t) ≤ m.barrier (m.arg p t) * |m.q (m.arg p t)| := by
  by_cases hl : m.Live (m.arg p t)
  swap
  · rw [m.d_zero hl]; exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have he : m.excess (m.arg p t) ≤ m.excess (m.arg p 0) := by
    refine anti (convex_Icc 0 t) (f := fun u => m.excess (m.arg p u))
      ?_ ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
    intro u hu
    obtain ⟨s,rfl⟩ := seg_mul (Icc_subset_uIcc hu)
    exact excess_down (h.raw.mul s) (Eq.mp (congrArg m.Live (h.raw.arg_pre s)) (hl.pre s))
  have hz : (m.arg p 0).1.2 = 0 := rfl
  rw [excess,excess,m.d_init hz h.good,Real.log_one,m.q_init hz h.good,accum_zero hz] at he
  unfold barrier
  rw [← Real.exp_log (m.d_pos hl),
    ← Real.exp_log (abs_pos.mpr (mt m.q_zero.mp hl.pos.ne')),Real.log_abs,
    ← Real.exp_add,Real.exp_le_exp]
  have hp : (m.arg p 0).1.1 = (m.arg p t).1.1 := rfl
  rw [hp] at he
  rarith [he]

lemma Shows.low (h : m.Shows p x) :
    State.Low n (Function.uncurry m.field) (p,x) := by
  by_cases hz : (m.field p x).o.q = 0
  swap
  · exact (h.high (.inr hz)).low
  refine ⟨h.eventually.mono (fun _ hu => hu.ok),h.cont,?_,fun hn => h.high (.inr hn)⟩
  have ht : 0 < m.time p x := (h.reach.ok.root (m.q_zero.mp hz)).1
  obtain ⟨K,hK,he⟩ := State.Safe.local_bd
    ((m.barrier_cd h.fine).continuousAt.mul (m.b₀_cd h.fine).continuousAt.norm)
  refine ⟨_,hK,?_⟩
  filter_upwards [h.eventually,h.cont_time.eventually (lt_mem_nhds ht),
    h.cont_hist.eventually he] with r hg ht hk
  let z := m.hist r.1 r.2
  change 0 < m.time r.1 r.2 at ht
  change ‖m.d z • m.b₀ z‖ ≤ K * |m.q z|
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (m.d_nn z)]
  exact (mul_le_mul_of_nonneg_right (d_bound hg.reach ht.le) (norm_nonneg _)).trans
    ((mul_right_comm ..).le.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))

lemma Shows.d_time (h : m.Shows p x) (hz : (m.field p x).o.q ≠ 0) :
    HasDerivAt (m.time p) (m.speed (m.hist p x))⁻¹ x :=
  h.raw.dTime (m.speed_pos (mt m.q_zero.mpr hz)).ne'

lemma Shows.d_ζ (h : m.Shows p x) (hz : (m.field p x).o.q ≠ 0) :
    HasDerivAt (fun u => m.ζ (m.hist p u))
      ((m.field p x).o.k * (m.speed (m.hist p x))⁻¹) x :=
  h.reach.dζ.comp x (h.d_time hz)

end Wave.Mode

end

/-!
## Unified incoming solver and continuation

API for `Wave`. Given a family of incoming data (and an orientation,
determining the initial sign of q) we construct the wave field `Wave.front`.
The radius y increases in the incoming direction; physical coordinate s*y.

* `Here`: existence domain; open, with interval fibers from the base point.
* Equations, joint low regularity, high regularity off horizons, simple-root
  functions even at low regularity.
* `advance`: continuation to a terminal point, including a first zero, under
  boundedness assumptions along the interval. Importantly, no bounds on
  derivatives are required. We can also obtain high regularity through the
  horizon if its rate is sufficiently small.

Internally the field is the common continuation of the two modes from
`Wave`. They agree on overlaps by band uniqueness, using the tail prescription.
For continuation, if up to a putative terminal point the fields exist, with
q nonzero in a compact subset of the zone and k and l bounded, we get limits
of k and l just from one-sided derivative bounds. By a constraint inequality
the limiting k is at least -1 if q tends to zero. Thus there is always a mode
suited to reaching the point. We show it really covers through the terminal
point (using continuation in the Volterra solver). This means one can do all
estimates in the ordinary radial variable and with natural continuation
bounds, without more concern about the power clocks or mode switches.
-/

variable {n : ℕ}

namespace Wave

variable (w : Wave n)

/-! ## Common field of the modes -/

def mode (b : Bool) : Mode n := ⟨w,b⟩

def Here (p : Plane) (x : ℝ) := ∃ b, (w.mode b).Shows p x

def front (p : Plane) (x : ℝ) : State :=
  (w.mode (Classical.epsilon fun b => (w.mode b).Shows p x)).field p x

variable {w} {p : Plane} {x u : ℝ}

private lemma agree {a b : Bool} (ha : (w.mode a).Shows p x) (hb : (w.mode b).Shows p x) :
    (w.mode a).field p x = (w.mode b).field p x := by
  rw [← w.cancel x]
  refine State.unique_cut (v := w.s*x) ha.run_seg hb.run_seg ?_ ha.cut hb.cut
  change (w.mode a).field p (w.s * (w.s * w.base p)) = (w.mode b).field p (w.s * (w.s * w.base p))
  rw [w.cancel]
  exact ((w.mode a).field_base ha.good).trans ((w.mode b).field_base hb.good).symm

namespace Mode.Shows

variable {m : Mode n}

lemma here (h : m.Shows p x) : m.toWave.Here p x :=
  ⟨m.high,h⟩

lemma eq (h : m.Shows p x) : m.toWave.front p x = m.field p x :=
  agree (b := m.high) (Classical.epsilon_spec h.here) h

lemma ev_eq (h : m.Shows p x) :
    Function.uncurry m.toWave.front =ᶠ[𝓝 (p,x)] Function.uncurry m.field :=
  h.eventually.mono fun _ h => h.eq

lemma high_front (h : m.Shows p x) (hh : m.high) :
    State.High n (Function.uncurry m.toWave.front) (p,x) :=
  (h.high (.inl hh)).congr h.ev_eq

end Mode.Shows

lemma Good.here (h : w.Good p) : w.Here p (w.base p) :=
  ((w.mode true).shows_base h).here

lemma Good.front (h : w.Good p) : w.front p (w.base p) = w.seed p :=
  ((w.mode true).shows_base h).eq.trans ((w.mode true).field_base h)

namespace Here

lemma good (h : w.Here p x) : w.Good p :=
  let ⟨_,h⟩ := h; h.good

lemma eventually (h : w.Here p x) : ∀ᶠ r in 𝓝 (p,x), w.Here r.1 r.2 :=
  let ⟨_,h⟩ := h; h.eventually.mono fun _ h => h.here

lemma ev (h : w.Here p x) : ∀ᶠ u in 𝓝 x, w.Here p u :=
  let ⟨_,h⟩ := h; h.ev.mono fun _ h => h.here

lemma seg (h : w.Here p x) (hu : u ∈ uIcc (w.base p) x) : w.Here p u :=
  let ⟨_,h⟩ := h; (h.seg hu).here

lemma low (h : w.Here p x) : State.Low n (Function.uncurry w.front) (p,x) :=
  let ⟨_,h⟩ := h; h.low.congr h.ev_eq

lemma high (h : w.Here p x) (hz : (w.front p x).o.q ≠ 0) :
    State.High n (Function.uncurry w.front) (p,x) := h.low.high hz

lemma cont (h : w.Here p x) : ContinuousAt (Function.uncurry w.front) (p,x) := h.low.cont
lemma cont_x (h : w.Here p x) : ContinuousAt (w.front p) x :=
  h.cont.comp (continuousAt_const.prodMk continuousAt_id)

lemma ok (h : w.Here p x) : (w.front p x).Ok := h.low.ok
lemma lock (h : w.Here p x) : (w.front p x).o.Lock := by
  obtain ⟨b,h⟩ := h
  have he : w.front p x = (w.mode b).field p x := h.eq
  rw [he]
  exact h.lock

lemma occ_a (h : w.Here p x) : occ (w.front p x).a = occ (w.seed p).a := by
  obtain ⟨b,h⟩ := h
  have he : w.front p x = (w.mode b).field p x := h.eq
  rw [he]; exact (w.mode b).occ_a

lemma occ_b (h : w.Here p x)
    (hs : ∀ u ∈ uIcc (w.base p) x, 0 < -w.s * (w.front p u).o.q) :
    occ (w.front p x).b = occ (w.seed p).b := by
  obtain ⟨b,h⟩ := h
  have he : w.front p x = (w.mode b).field p x := h.eq
  rw [he]
  apply (w.mode b).occ_b
  refine h.live_iff.mpr fun u hu => ?_
  rw [← (h.seg hu).eq]; exact hs u hu

lemma b_zero (h : w.Here p x) (hu : u ∈ uIcc (w.base p) x) (hz : (w.front p u).o.q = 0) :
    (w.front p x).b = 0 := by
  obtain ⟨b,h⟩ := h
  have he : w.front p x = (w.mode b).field p x := h.eq
  rw [he]
  apply h.b_zero hu
  rw [← (h.seg hu).eq]; exact hz

/-! ### Physical dynamics -/

lemma run (h : w.Here p (w.s*x)) :
    State.Run (fun t => w.front p (w.s*t)) x := by
  obtain ⟨b,h⟩ := h
  refine (Mode.Shows.run (m := w.mode b) (x := x) h).congr ?_
  exact ((continuousAt_const.mul continuousAt_id).eventually h.ev).mono fun _ h => h.eq

lemma run_here (h : w.Here p x) : State.Run (fun t => w.front p (w.s*t)) (w.s*x) :=
  run (by rw [w.cancel]; exact h)

lemma run_pos (h : w.Here p x) (hs : w.s = 1) : State.Run (w.front p) x := by
  simpa [hs] using h.run_here

lemma run_neg (h : w.Here p (-x)) (hs : w.s = -1) : State.Run (fun t => w.front p (-t)) x := by
  simpa [hs] using h.run_here

private lemma orient {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt (fun t => f (w.s*t)) d (w.s*x)) :
    HasDerivAt f (w.s*d) x := by
  have hd := h.comp x ((hasDerivAt_id' x).const_mul w.s)
  simpa only [Function.comp_def,w.cancel,mul_one,mul_comm d] using hd

lemma dq (h : w.Here p x) :
    HasDerivAt (fun t => (w.front p t).o.q) (-w.s * (w.front p x).o.k) x := by
  simpa only [w.cancel,mul_neg,neg_mul] using
    orient (f := fun t => (w.front p t).o.q) h.run_here.point.dq

lemma dk (h : w.Here p x) :
    HasDerivAt (fun t => (w.front p t).o.k) (w.s * (w.front p x).o.dk) x := by
  simpa only [w.cancel] using orient (f := fun t => (w.front p t).o.k) h.run_here.point.dk

lemma dl (h : w.Here p x) (hz : (w.front p x).o.q ≠ 0) :
    HasDerivAt (fun t => (w.front p t).o.l) (w.s * (w.front p x).o.dl) x := by
  simpa only [w.cancel] using orient (f := fun t => (w.front p t).o.l)
    (h.run_here.point.dl_off (by simpa only [w.cancel]))

end Here

/-! ### Simple-root functions -/

structure Root (w : Wave n) (p : Plane) (x : ℝ) (g : Plane → ℝ) : Prop where
  eq : g p = x
  cd : ContDiffAt ℝ n g p
  root : ∀ᶠ u in 𝓝 p, w.Here u (g u) ∧ (w.front u (g u)).o.q = 0
  graph : ∀ᶠ r in 𝓝 (p,x), (w.front r.1 r.2).o.q = 0 → g r.1 = r.2
  high : State.High n (fun u => w.front u (g u)) p

private lemma root_mode {m : Mode n} (h : m.Shows p x)
    (hz : (m.field p x).o.q = 0) (hk : (m.field p x).o.k ≠ 0) :
    ∃ g, m.toWave.Root p x g := by
  have he := m.q_zero.mp hz
  let t := m.time p x
  have ca : ContDiffAt ℝ n (Function.uncurry m.arg) (p,t) := h.reach.raw.cdArg
  obtain ⟨G,hG,cG,ev,graph⟩ := implicit_scalar m.order_pos
    ((m.ζ_cd (z := m.hist p x) h.good).comp (f := Function.uncurry m.arg) (p,t) ca)
    h.reach.dζ hk
  let H u := m.arg u (G u)
  let g u := m.y (H u)
  have eq : H p = m.hist p x := by simp [H,hG,t,Mode.hist]
  have cH := ca.comp_of_eq p (contDiffAt_id.prodMk cG) (mapsTo_univ _ _) (by simp [hG])
  have ef : ∀ᶠ u in 𝓝 p, m.Reach u (G u) :=
    (continuousAt_id.prodMk cG.continuousAt).eventually (by
      simpa [hG,t] using! h.reach.raw.eventually)
  have eqf : ∀ᶠ u in 𝓝 p, m.front u (g u) = m.state (H u) := by
    filter_upwards [ef] with u hu
    exact hu.shows.eq.trans (congrArg m.state hu.hist)
  have root : ∀ᶠ u in 𝓝 p, m.Here u (g u) ∧ (m.front u (g u)).o.q = 0 := by
    filter_upwards [ef,eqf,ev] with u hu eqf hz
    rw [eqf]
    exact ⟨hu.shows.here,m.q_zero.mpr (hz.trans he)⟩
  refine ⟨g, (congrArg m.y eq).trans h.read, ((m.y_cd (z := m.hist p x) h.good).comp_of_eq
    (f := H) p cH (mapsTo_univ _ _) eq), root, ?_, ?_⟩
  · filter_upwards [h.eventually,(continuousAt_fst.prodMk h.cont_time).eventually graph] with r hr hf hz
    rw [hr.eq] at hz
    have hh : G r.1 = m.time r.1 r.2 := hf.mp ((m.q_zero.mp hz).trans he.symm)
    unfold g H
    rw [hh]; exact hr.read
  · have hf : m.Fine (H p) := eq.symm ▸ h.fine
    refine ⟨root.mono (fun _ h => h.1.ok),
      ((m.state_cd hf).comp (f := H) p cH).congr_of_eventuallyEq eqf,
      ((m.a_fiber hf).comp (f := H) cH).congr (ecomp eqf State.a), Fiber.zero.congr ?_⟩
    filter_upwards [root] with u hu
    simp [State.tail,hu.1.ok.zero hu.2]

theorem Here.root (h : w.Here p x)
    (hz : (w.front p x).o.q = 0) (hk : (w.front p x).o.k ≠ 0) :
    ∃ g, w.Root p x g := by
  obtain ⟨b,h⟩ := h
  have he : w.front p x = (w.mode b).field p x := h.eq
  rw [he] at hz hk
  exact root_mode h hz hk

end Wave

/-! ## Scalar endpoint tools -/

section

variable {a b : ℝ}

lemma limit_of_upper {f : ℝ → ℝ} (C L : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ x in 𝓝[<] b, L ≤ f x ∧ ∃ v, HasDerivAt f v x ∧ v ≤ C) :
    ∃ z, Tendsto f (𝓝[<] b) (𝓝 z) := by
  obtain ⟨a,ha,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  let g x := f x - C*x
  have hm : AntitoneOn g (Ioo a b) := by
    refine anti (convex_Ioo ..) fun x hx => ?_
    obtain ⟨v,hv,hb⟩ := (he hx).2
    exact ⟨_,hv.sub ((hasDerivAt_id' x).const_mul C),by simpa using sub_nonpos.mpr hb⟩
  have hb : BddBelow (g '' Ioo a b) := by
    refine ⟨L-C*b,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact sub_le_sub (he hx).1 (mul_le_mul_of_nonneg_left hx.2.le hc)
  have ht : Tendsto g (𝓝[<] b) (𝓝 (sInf (g '' Ioo a b))) := by
    refine tendsto_order.mpr ⟨fun d hd => ?_,fun d hd => ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT ha] with x hx
      exact hd.trans_le (csInf_le hb (mem_image_of_mem g hx))
    · obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := exists_lt_of_csInf_lt ((nonempty_Ioo.mpr ha).image g) hd
      filter_upwards [Ioo_mem_nhdsLT hy.2] with x hx
      exact (hm hy ⟨hy.1.trans hx.1,hx.2⟩ hx.1.le).trans_lt hy'
  have hid : Tendsto (fun x => x) (𝓝[<] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨_, (ht.add (hid.const_mul C)).congr (fun _ => sub_add_cancel ..)⟩

lemma first_failure {P : ℝ → Prop} (hab : a ≤ b) (ha : P a) (hb : ¬ P b)
    (ho : ∀ x ∈ Icc a b, P x → ∀ᶠ y in 𝓝 x, y ∈ Icc a b → P y) :
    ∃ x ∈ Ioc a b, ¬ P x ∧ ∀ y ∈ Ico a x, P y := by
  let S := {x | x ∈ Icc a b ∧ ¬ P x}
  have hs : IsClosed S := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    by_cases h : x ∈ Icc a b
    · exact (ho x h (by_contra fun hn => hx ⟨h,hn⟩)).mono fun _ hy hz => hz.2 (hy hz.1)
    · exact mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds h) fun _ h hz => h hz.1
  obtain ⟨x,⟨hx,hn⟩,hm⟩ := (isCompact_Icc.of_isClosed_subset hs (fun _ h => h.1)).exists_isMinOn
    ⟨b,⟨hab,le_rfl⟩,hb⟩ continuousOn_id
  exact ⟨_,⟨lt_of_le_of_ne hx.1 (fun e => hn (e ▸ ha)),hx.2⟩,hn,
    fun _ hy => by_contra (fun h => hy.2.not_ge (hm ⟨⟨hy.1,hy.2.le.trans hx.2⟩,h⟩))⟩

lemma below_limit {f : ℝ → ℝ} {x L : ℝ} (hm : StrictMonoOn f (Ico a b))
    (ht : Tendsto f (𝓝[<] b) (𝓝 L)) (hx : x ∈ Ico a b) :
    f x < L := by
  obtain ⟨y,hxy,hy⟩ := exists_between hx.2
  have hy' : y ∈ Ico a b := ⟨hx.1.trans hxy.le,hy⟩
  refine (hm hx hy' hxy).trans_le (ge_of_tendsto ht ?_)
  filter_upwards [Ioo_mem_nhdsLT hy] with z hz
  exact (hm hy' ⟨hy'.1.trans hz.1.le,hz.2⟩ hz.1).le

lemma map_left {f : ℝ → ℝ} {L : ℝ} (hab : a < b)
    (hm : StrictMonoOn f (Ico a b)) (cf : ContinuousOn f (Ico a b))
    (ht : Tendsto f (𝓝[<] b) (𝓝 L)) :
    map f (𝓝[<] b) = 𝓝[<] L := by
  refine le_antisymm (show Tendsto f _ _ from tendsto_nhdsWithin_iff.mpr
    ⟨ht, (eventually_mem_set.mpr (Ico_mem_nhdsLT hab)).mono (fun _ => below_limit hm ht)⟩)
    (fun S hS => ?_)
  obtain ⟨c,hc,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hab hc)
  have ax : a < x := (le_max_left _ _).trans_lt hx
  have fx := below_limit hm ht ⟨ax.le,hx'⟩
  refine mem_of_superset (Ioo_mem_nhdsLT fx) fun s hs => ?_
  obtain ⟨y,hy,hy'⟩ := ((ht.eventually (lt_mem_nhds hs.2)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hx'))).exists
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc hy'.1.le
    (cf.mono (show Icc x y ⊆ Ico a b from fun _ h =>
      ⟨ax.le.trans h.1,h.2.trans_lt hy'.2⟩)) (show s ∈ _ from ⟨hs.1.le,hy.le⟩)
  exact h ⟨((le_max_right _ _).trans_lt hx).trans_le hz.1,hz.2.trans_lt hy'.2⟩

end

/-! ### Volterra continuation from value limits -/

namespace Volterra

variable {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : Volterra n P E} {p : P} {T : ℝ}

lemma limit_value (hT : 0 < T) (hr : ∀ x ∈ Ico 0 T, v.Reach p x)
    {e : E} (ht : Tendsto (v.value p) (𝓝[<] T) (𝓝 e)) :
    ∃ z, v.Limit p T z := by
  let f (x : ℝ) := if x < T then v.value p (max 0 x) else e
  have eq (x : ℝ) (hx : x ∈ Ico 0 T) : v.value p x = f x := by
    simp [f,hx.2,max_eq_right hx.1]
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rcases lt_trichotomy x T with h|rfl|h
    · refine ((hr (max 0 x) ⟨le_max_left .., max_lt hT h⟩).deriv.continuousAt.comp
        (f := fun y => max 0 y) (continuousAt_const.max continuousAt_id)).congr ?_
      filter_upwards [gt_mem_nhds h] with y hy
      exact (ite_eq_left hy).symm
    · rw [continuousAt_iff_continuous_left'_right']
      unfold ContinuousWithinAt
      rw [show f x = e from ite_eq_right (lt_irrefl _)]
      constructor
      · exact ht.congr' ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).mono eq)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (ite_eq_right (not_lt.mpr (le_of_lt hy))).symm
    · refine (continuousAt_const (y := e)).congr ?_
      filter_upwards [lt_mem_nhds h] with y hy
      exact (ite_eq_right hy.not_gt).symm
  let H (x : ℝ) : Hist P E := ((p,x),
    ⟨fun s => f (x*s), cf.comp (continuous_const.mul continuous_subtype_val)⟩)
  have cH : Continuous H :=
    (continuous_const.prodMk continuous_id).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _
        (cf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))
  refine ⟨H T, hT, rfl, hr, cH.continuousAt.continuousWithinAt.tendsto.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hT] with x hx
  symm
  refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
  exact ((hr x hx).arg_eval s).trans (eq _ ⟨mul_nonneg hx.1 s.property.1,
    (mul_le_of_le_one_right hx.1 s.property.2).trans_lt hx.2⟩)

end Volterra

namespace Wave

variable {w : Wave n} {p : Plane} {Y Q K L : ℝ}

/-! ## Reaching a terminal point -/

structure Terminal (w : Wave n) (p : Plane) (Y Q K L : ℝ) : Prop where
  lt : w.base p < Y
  here : ∀ x ∈ Ico (w.base p) Y, w.Here p x
  sign : ∀ x ∈ Ico (w.base p) Y, 0 < -w.s * (w.front p x).o.q
  q : Tendsto (fun x => (w.front p x).o.q) (𝓝[<] Y) (𝓝 Q)
  k : Tendsto (fun x => (w.front p x).o.k) (𝓝[<] Y) (𝓝 K)
  l : Tendsto (fun x => (w.front p x).o.l) (𝓝[<] Y) (𝓝 L)
  zone : Q ∈ zone

lemma Terminal.of_here (h : w.Here p Y) (hlt : w.base p < Y)
    (hs : ∀ x ∈ Ico (w.base p) Y, 0 < -w.s * (w.front p x).o.q) :
    w.Terminal p Y (w.front p Y).o.q (w.front p Y).o.k (w.front p Y).o.l :=
  ⟨hlt,fun _ hx => h.seg (Icc_subset_uIcc (Ico_subset_Icc_self hx)),hs,
    (State.cQ h.cont_x).continuousWithinAt,(State.cK h.cont_x).continuousWithinAt,
    (State.cL h.cont_x).continuousWithinAt,h.ok.zone⟩

lemma Terminal.good (h : w.Terminal p Y Q K L) : w.Good p := (h.here _ ⟨le_rfl,h.lt⟩).good
lemma Terminal.ev (h : w.Terminal p Y Q K L) : ∀ᶠ x in 𝓝[<] Y, x ∈ Ico (w.base p) Y :=
  Ico_mem_nhdsLT h.lt

namespace Mode

private structure Fits (m : Mode n) (p : Plane) (Y Q K L : ℝ) : Prop where
  term : m.Terminal p Y Q K L
  seg : ∀ x ∈ Ico (m.base p) Y, m.Shows p x
  rates : Q = 0 → K ∈ m.rates

namespace Fits

variable {m : Mode n}

private lemma mono (h : Fits m p Y Q K L) : StrictMonoOn (m.time p) (Ico (m.base p) Y) :=
  fun _ hx _ hy => ((h.seg _ hx).time_lt (h.seg _ hy)).mpr

private lemma field_ne (h : Fits m p Y Q K L) {x : ℝ} (hx : x ∈ Ico (m.base p) Y) :
    (m.field p x).o.q ≠ 0 := by
  rw [← (h.seg _ hx).eq]
  exact right_ne_zero_of_mul (h.term.sign _ hx).ne'

private lemma time_nn (h : Fits m p Y Q K L) {x : ℝ} (hx : x ∈ Ico (m.base p) Y) :
    0 ≤ m.time p x := by
  rw [← m.time_base h.term.good]
  exact h.mono.monotoneOn ⟨le_rfl,h.term.lt⟩ hx hx.1

private lemma ζ_pow (h : Fits m p Y Q K L) {x : ℝ} (hx : x ∈ Ico (m.base p) Y) :
    m.ζ (m.hist p x) ^ m.N = -m.s * (m.front p x).o.q := by
  rw [(h.seg _ hx).eq]; exact m.ζ_pow

private lemma ζ_pos (h : Fits m p Y Q K L) {x : ℝ} (hx : x ∈ Ico (m.base p) Y) :
    0 < m.ζ (m.hist p x) :=
  m.odd.pow_pos_iff.mp ((h.ζ_pow hx).symm ▸ h.term.sign _ hx)

private lemma ζ_limit (h : Fits m p Y Q K L) :
    ∃ Z, Tendsto (fun x => m.ζ (m.hist p x)) (𝓝[<] Y) (𝓝 Z) ∧ Z ^ m.N = -m.s * Q := by
  have ht := h.term.q.const_mul (-m.s)
  have hq : 0 ≤ -m.s * Q := ge_of_tendsto ht (h.term.ev.mono fun _ hx => (h.term.sign _ hx).le)
  refine ⟨_,(ht.rpow_const (.inr (inv_nonneg.mpr m.N_pos'.le))).congr' ?_,
    Real.rpow_inv_natCast_pow hq m.N_pos.ne'⟩
  filter_upwards [h.term.ev] with x hx
  rw [← h.ζ_pow hx]
  exact Real.pow_rpow_inv_natCast (h.ζ_pos hx).le m.N_pos.ne'

private lemma time_limit_neg (h : Fits m p Y Q K L) (hk : K < 0) :
    ∃ T, Tendsto (m.time p) (𝓝[<] Y) (𝓝 T) := by
  obtain ⟨Z,ht,_⟩ := h.ζ_limit
  let C := -(2/K)
  have hc : 0 ≤ C := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (by rarith) hk.le)
  have hc' : C*K < -1 := by
    unfold C; rw [neg_mul,div_mul_cancel₀ _ hk.ne]; rarith
  let f x := m.time p x + C * m.ζ (m.hist p x)
  suffices hf : ∃ A, Tendsto f (𝓝[<] Y) (𝓝 A) from
    ⟨_,(hf.choose_spec.sub (ht.const_mul C)).congr (fun _ => add_sub_cancel_right ..)⟩
  apply limit_of_upper 0 0 le_rfl
  filter_upwards [h.term.ev, (h.term.k.const_mul C).eventually (gt_mem_nhds hc')] with x hx hk
  have hs := h.seg _ hx
  have hn := h.field_ne hx
  refine ⟨add_nonneg (h.time_nn hx) (mul_nonneg hc (h.ζ_pos hx).le),_,
    (hs.d_time hn).add ((hs.d_ζ hn).const_mul C),?_⟩
  rw [← hs.eq]
  change C * (m.front p x).o.k < -1 at hk
  rarith [hk * inv_nonneg.mpr (m.speed_nn (z := m.hist p x))]

private lemma time_limit (h : Fits m p Y Q K L) :
    ∃ T, Tendsto (m.time p) (𝓝[<] Y) (𝓝 T) := by
  by_cases hk : K < 0
  · exact h.time_limit_neg hk
  obtain ⟨Z,ht,hZ⟩ := h.ζ_limit
  have hn : Z ^ m.pow ≠ 0 := by
    by_cases hh : m.high
    · simp [m.pow_zero hh]
    refine pow_ne_zero _ ?_
    intro hz
    simp [hz,m.N_pos.ne',m.s_ne,eq_comm] at hZ
    exact hk (m.rates_neg hh (h.rates hZ))
  have ht' : Tendsto (fun x => (m.speed (m.hist p x))⁻¹) (𝓝[<] Y)
      (𝓝 (m.N * Z ^ m.pow)⁻¹) :=
    ((ht.pow _).const_mul _).inv₀ (mul_ne_zero m.N_pos'.ne' hn)
  obtain ⟨C,hC⟩ := exists_gt |(m.N * Z ^ m.pow)⁻¹|
  refine limit_of_upper C 0 ((abs_nonneg _).trans hC.le) ?_
  filter_upwards [h.term.ev, ht'.eventually (gt_mem_nhds ((le_abs_self _).trans_lt hC))]
    with x hx hv
  exact ⟨h.time_nn hx,_,(h.seg _ hx).d_time (h.field_ne hx),hv.le⟩

private lemma shows (h : Fits m p Y Q K L) : m.Shows p Y := by
  obtain ⟨T,ht⟩ := h.time_limit
  have hT : 0 < T := by
    rw [← m.time_base h.term.good]; exact below_limit h.mono ht ⟨le_rfl,h.term.lt⟩
  have hc : ContinuousOn (m.time p) (Ico (m.base p) Y) :=
    fun x hx => ((h.seg x hx).d_time (h.field_ne hx)).continuousAt.continuousWithinAt
  have hm := map_left h.term.lt h.mono hc ht
  have hr (t) (ht' : t ∈ Ico 0 T) : m.Reach p t := by
    obtain ⟨x,hx,hs⟩ := (h.term.ev.and (ht.eventually (lt_mem_nhds ht'.2))).exists
    exact (h.seg _ hx).raw.reach.early ht'.1 hs.le
  have hv : Tendsto (m.solve.value p) (𝓝[<] T) (𝓝 (K,L)) := by
    rw [← hm,tendsto_map'_iff]
    refine (h.term.k.prodMk_nhds h.term.l).congr' ?_
    filter_upwards [h.term.ev] with x hx
    exact congrArg (fun s : State => (s.o.k,s.o.l)) (h.seg _ hx).eq
  obtain ⟨z,hz⟩ := Volterra.limit_value hT hr hv
  have hh : Tendsto (m.hist p) (𝓝[<] Y) (𝓝 z) := by
    have := hz.tendsto; rw [← hm,tendsto_map'_iff] at this; exact this
  have hg : m.Good z.1.1 := by rw [hz.fst]; exact h.term.good
  have hq : m.q z = Q := by
    refine tendsto_nhds_unique ((m.q_cd hg).continuousAt.tendsto.comp hh) (h.term.q.congr' ?_)
    filter_upwards [h.term.ev] with x hx
    exact congrArg (fun s : State => s.o.q) (h.seg _ hx).eq
  have hk : k z = K :=
    tendsto_nhds_unique (((k_cd (n := 0)).continuousAt.tendsto).comp hz.tendsto) (continuous_fst.continuousAt.tendsto.comp hv)
  have hok : m.Ok z := by
    refine ⟨hg,hq.symm ▸ h.term.zone,fun he => ?_⟩
    rw [hk,hz.fst]; exact ⟨hT,h.rates (hq.symm.trans (m.q_zero.mpr he))⟩
  have re := hz.extend hok
  refine ⟨_, re, ?_⟩
  refine tendsto_nhds_unique (((m.clock.deriv re).continuousAt.tendsto).comp ht)
    ((show Tendsto id (𝓝[<] Y) (𝓝 Y) from tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (h.term.ev.mono fun x hx => (h.seg x hx).read.symm))

end Fits

private lemma terminal_shows {m : Mode n} (h : m.Terminal p Y Q K L)
    (hr : Q = 0 → K ∈ m.rates) : m.Shows p Y := by
  by_contra hn
  obtain ⟨x,hx,hn,hs⟩ := first_failure h.lt.le (m.shows_base h.good) hn
    (fun _ _ hx => hx.ev.mono fun _ hu _ => hu)
  apply hn
  rcases hx.2.lt_or_eq with hx'|rfl
  · have he : x ∈ Ico (m.base p) Y := ⟨hx.1.le,hx'⟩
    exact Fits.shows ⟨Terminal.of_here (h.here _ he) hx.1
      (fun _ hu => h.sign _ ⟨hu.1,hu.2.trans hx'⟩),
      hs,fun hz => (right_ne_zero_of_mul (h.sign _ he).ne' hz).elim⟩
  · exact Fits.shows ⟨h,hs,hr⟩

end Mode

lemma Terminal.k_bound (h : w.Terminal p Y Q K L) (hq : Q = 0) : -1 ≤ K := by
  let P := 1-Q*L
  let G := 2*L*P
  let g := 2*L + G + 2*L*(K-(1-2*P)) - 1
  have hp : Tendsto (fun x => (w.front p x).o.p) (𝓝[<] Y) (𝓝 P) :=
    tendsto_const_nhds.sub (h.q.mul h.l)
  have hl := h.l.const_mul 2
  have hg : Tendsto (fun x => guard (w.front p x)) (𝓝[<] Y) (𝓝 g) :=
    ((hl.add (hl.mul hp)).add
      (hl.mul (h.k.sub (tendsto_const_nhds.sub (hp.const_mul 2))))).sub_const _
  have he := le_of_tendsto_of_tendsto (h.q.mul hg) (h.k.add_const 1)
    (h.ev.mono fun x hx => guard_le (h.here x hx).ok (h.here x hx).lock)
  rw [hq,zero_mul] at he
  rarith [he]

lemma Terminal.reach (h : w.Terminal p Y Q K L) : w.Here p Y := by
  by_cases hk : -tiny n < K
  · exact ⟨true, Mode.terminal_shows h fun _ => hk⟩
  · exact ⟨false, Mode.terminal_shows h fun hz => show -5/4 < K ∧ K < 0 from
      ⟨lt_of_lt_of_le (by rarith) (h.k_bound hz),
        (not_lt.mp hk).trans_lt (neg_neg_of_pos (tiny_pos n))⟩⟩

theorem Here.high_first (h : w.Here p Y) (hlt : w.base p < Y)
    (hs : ∀ x ∈ Ico (w.base p) Y, 0 < -w.s * (w.front p x).o.q)
    (hk : -tiny n < (w.front p Y).o.k) :
    State.High n (Function.uncurry w.front) (p,Y) :=
  (Mode.terminal_shows (m := w.mode true) (Terminal.of_here h hlt hs)
    (fun _ => hk)).high_front rfl

private lemma limit_signed {f : ℝ → ℝ} (s : ℝ) (hs : s*s = 1)
    (C B : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ x in 𝓝[<] Y, |f x| ≤ B ∧ ∃ v, HasDerivAt f (s*v) x ∧ v ≤ C) :
    ∃ z, Tendsto f (𝓝[<] Y) (𝓝 z) := by
  have ha : |s| = 1 := by rw [← Real.sqrt_mul_self_eq_abs, hs, Real.sqrt_one]
  obtain ⟨z,hz⟩ := limit_of_upper (b := Y) (f := fun x => s * f x) C (-B) hc (by
    filter_upwards [h] with x hx
    obtain ⟨hf,v,hv,hc⟩ := hx
    have hk : |s * f x| ≤ B := by rwa [abs_mul,ha,one_mul]
    exact ⟨(abs_le.mp hk).1,_,hv.const_mul s,by rwa [← mul_assoc,hs,one_mul]⟩)
  exact ⟨_,(hz.const_mul s).congr fun _ => by rw [← mul_assoc,hs,one_mul]⟩

/-- Continue to an endpoint, possibly the first horizon. -/
theorem advance (hlt : w.base p < Y)
    (hh : ∀ x ∈ Ico (w.base p) Y, w.Here p x)
    (hs : ∀ x ∈ Ico (w.base p) Y, 0 < -w.s * (w.front p x).o.q)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ x in 𝓝[<] Y, (w.front p x).o.q ∈ Icc (-1) 19 ∧
      |(w.front p x).o.k| ≤ C ∧ |(w.front p x).o.l| ≤ C) :
    w.Here p Y := by
  have hev := Ico_mem_nhdsLT hlt
  have hm : -w.s * -w.s = 1 := by rw [neg_mul_neg,w.sq]
  obtain ⟨Q,hQ⟩ := limit_signed (Y := Y) (f := fun x => (w.front p x).o.q) _ hm C 20 hc (by
    filter_upwards [hev,hb] with x hx hb
    exact ⟨abs_le.mpr ⟨by rarith [hb.1.1],by rarith [hb.1.2]⟩,_,(hh _ hx).dq,(abs_le.mp hb.2.1).2⟩)
  obtain ⟨L,hL⟩ := limit_signed (Y := Y) (f := fun x => (w.front p x).o.l) _ w.sq (C^2) C
    (sq_nonneg _) (by
      filter_upwards [hev,hb] with x hx hb
      refine ⟨hb.2.2,_,(hh _ hx).dl (right_ne_zero_of_mul (hs x hx).ne'),?_⟩
      rw [Point.dl]
      exact (sub_le_self _ (w.front p x).o.D_nn).trans (sq_le_sq.mpr (hb.2.2.trans (le_abs_self _))))
  let G := 2*L*(1-Q*L)
  have hG : Tendsto (fun x => (w.front p x).o.G) (𝓝[<] Y) (𝓝 G) :=
    (hL.const_mul _).mul (tendsto_const_nhds.sub (hQ.mul hL))
  obtain ⟨K,hK⟩ := limit_signed (Y := Y) (f := fun x => (w.front p x).o.k) _ hm
    (5 + 3*|G|) C (by positivity) (by
      filter_upwards [hev,hb,hG.eventually (lt_mem_nhds (sub_one_lt G))] with x hx hb hg
      refine ⟨hb.2.1,-(w.front p x).o.dk, by rw [neg_mul_neg]; exact (hh x hx).dk, ?_⟩
      change G-1 < (w.front p x).o.G at hg
      rw [Point.dk]
      rarith [hg, neg_le_abs G,(w.front p x).o.C_nn])
  have hz : Q ∈ Icc (-1) 19 := isClosed_Icc.mem_of_tendsto hQ (hb.mono fun _ h => h.1)
  exact Terminal.reach ⟨hlt,hh,hs,hQ,hK,hL,by exact ⟨by rarith [hz.1],by rarith [hz.2]⟩⟩

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shooting
