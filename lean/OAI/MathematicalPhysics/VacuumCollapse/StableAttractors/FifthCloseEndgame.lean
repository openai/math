module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseLoop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthOuterInput
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCloseFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PowerBall.FifthPlotOn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerComplete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra

/-!
# Contraction and kernel exclusion

This is the endgame of Close.
All mathematical inputs to this module are expressed in `Loop`; in addition
we use only general infrastructure such as prices, regular views, desk
operations, and basic domain/time lemmas. In particular there are no further
requirements on the plant.

* Abstract Picard argument on power balls.
* Strong price: completeness from the two comparison bounds (no saturation
  requirement on the price itself).
* Two strict contractions: `turn` (strong), giving actual solution in powers,
  and `gap` (weak), for making arcs with prescribed total variation.
* Shadowing with small forcing. A single abstract lemma about approaching
  the fixed point with an invariant applies to batch stationarity and also
  to the kernel argument on the past. In the latter we force by the second
  order Taylor remainder along a test arc. Using the plant necessity test
  this makes past agreement an invariant. The resulting metric estimate
  is quadratic. Thus the first coefficient vanishes in the past.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

namespace PowerBall

/-! ### Picard on power balls

By `Fifth.Plot.On`, on a ball, an internal map preserving arcs has a
Lipschitz estimate given by any bound on its image (adjust for domain
radius). We only need discwise analyticity (arcs on the full power
disc in the real parameter), not joint Taylor expansions. Apply also
in equivalent ball norms ("prices").
-/

variable {K : Scale} {E : Type} [AddCommGroup E] [Module ℝ E]
  {B C : PowerBall K E} {a b : ℝ} {x y : ℋ E} {f : ℋ (ℝ → E)}

/-- Continuous comparison of two ball norms. -/
def Shift (B C : PowerBall K E) (b : ℝ) : Prop :=
  ∀ {a} {x : ℋ E}, B.Bd a x → C.Bd (b+a) x

lemma Shift.plot (h : B.Shift C b) (hf : B.Plot .arc f) : C.Plot .arc f :=
  hf.map LinearMap.id (fun _ hx => h hx)

lemma Shift.negl (h : B.Shift C b) (hx : B.Negl x) : C.Negl x :=
  fun c => (h (hx (c-b))).mono (by linarith only)

open Filter

/-- Internal lim for a rate of convergence in powers. -/
def Complete (B : PowerBall K E) : Prop :=
  ∀ (r : ℕ → ℝ), Antitone r → Tendsto r atTop atBot →
    ∃ L : ℋ ((ℕ → E) → E), ∀ u : ℋ (ℕ → E),
      (∀ n, B.Bd (r n) (u (n+1) - u n)) → ∀ n, B.Bd (r n) (L u - u n)

lemma IsSat.picard (h : B.IsSat) : B.Complete :=
  fun r hr _ => ⟨B.iterLimit r, fun _ => h.iterLimit_step hr⟩

lemma Complete.of_shift (h : C.Complete) (ha : B.Shift C a) (hb : C.Shift B b) :
    B.Complete := by
  intro r hr ht
  obtain ⟨L, hL⟩ := h (fun n => a + r n)
    (fun _ _ h => add_le_add le_rfl (hr h)) (tendsto_const_nhds.add_atBot ht)
  refine ⟨L, fun u hu n => ?_⟩
  obtain ⟨m, hl, hm⟩ := ((ht.eventually (eventually_le_atBot (r n - b - a))).and
    (eventually_ge_atTop n)).exists
  exact ((hb (hL _ (fun n => ha (hu n)) m)).mono (by linarith only [hl]) :
    B.Bd (r n) (L u - u m)).sub_trans (tail_bd hr hu hm)

variable {T : ℋ (E → E)}

lemma On.contracts (h : B.On B a b T) (q : b < a) (hx : B.Bd a x) :
    B.ContractsOn (a-b) (B.Bd a) (fun y => T y + x) where
  pos := sub_pos.mpr q
  maps _ hy := ((h.bd hy).mono q.le).add hx
  step _ _ hy hz _ hd := by
    simp only [add_sub_add_right_eq_sub]
    exact (h.lip hy hz hd).mono (by linarith only)

/-- Picard with forcing in an arc: iterates remain arcs; at each parameter
use the contraction estimates, then the uniform limit property for plots. -/
lemma On.solve (h : B.On B a b T) (q : b < a) (hc : B.Complete)
    (hf : B.Arc a f) :
    ∃ p : ℋ (ℝ → E), B.Arc a p ∧
      ∀ t : ℋ ℝ, K.Bd 0 t → B.Negl (T (p t) + f t - p t) := by
  let F : ℋ (ℝ → E → E) := fun t y => T y + f t
  let u : ℋ (ℝ → ℕ → E) := fun t n => (F t)^[n] 0
  have hu (n : ℕ) : B.Arc a (fun t => u t n) := by
    induction n with
    | zero => exact .const .zero
    | succ n ih =>
      simpa only [u, F, Function.iterate_succ_apply'] using! ((h.arc ih).mono q.le).add hf
  let r := fun n : ℕ => a - n*(a-b)
  have hr : Antitone r := fun m n hmn => sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (sub_pos.mpr q).le)
  have ht : Tendsto r atTop atBot := by
    simp only [r, sub_eq_add_neg]
    exact tendsto_const_nhds.add_atBot (tendsto_neg_atBot_iff.mpr
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr q)))
  obtain ⟨L, hL⟩ := hc r hr ht
  let p : ℋ (ℝ → E) := fun t => L (u t)
  have pt (t : ℋ ℝ) (hy : K.Bd 0 t) :
      B.Bd a (p t) ∧ (∀ n, B.Bd (r n) (p t - u t n)) ∧ B.Negl (F t (p t) - p t) := by
    let g (y : ℋ E) : ℋ E := F t y
    have iter (n : ℕ) [Cur] : u t n = g^[n] 0 := (iter_seq (F t) 0 n).symm
    have hs := h.contracts q (hf.bd t hy)
    have dist (n : ℕ) : B.Bd (r n) (p t - u t n) := by
      refine hL _ (fun i => ?_) n
      simp only [iter]
      exact hs.iter_step .zero ((hs.maps _ .zero).sub .zero) i
    have hb : B.Bd a (p t) := by simpa [r, u] using dist 0
    refine ⟨hb, dist, hs.negl_of_iter_limit (a := a) .zero hb ?_⟩
    simpa only [iter] using dist
  refine ⟨p, ⟨fun t ht => (pt t ht).1, Plot.of_approx ?_⟩, fun t ht => (pt t ht).2.2⟩
  intro c
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_le_atBot c)).exists
  exact ⟨_, (hu n).plot, fun t hy => ((pt t hy).2.1 n).mono hn⟩

/-- Also arrange a prescribed base point *exactly*, by translating the
arc by a negligible constant (the discrepancy is negligible by uniqueness). -/
lemma On.solve_through (h : B.On B a b T) (q : b < a) (hc : B.Complete)
    (hf : B.Arc a f) (hx : B.Bd a x) (h0 : Ev (T x + f 0 = x)) :
    ∃ p : ℋ (ℝ → E), B.Arc a p ∧ Ev (p 0 = x) ∧
      ∀ t : ℋ ℝ, K.Bd 0 t → B.Negl (T (p t) + f t - p t) := by
  obtain ⟨p, hp, he⟩ := h.solve q hc hf
  have hneg : B.Negl (x - p 0) := by
    have hp0 := hp.bd 0 .zero
    refine (h.contracts q (hf.bd 0 .zero)).unique hx hp0 (hx.sub hp0).modt
      (.congr .zero ?_) (he 0 .zero)
    evt [h0]
    rw [h0, sub_self]
  have hp' := hp.add (.const (hneg a))
  refine ⟨_, hp', Ev.all (by intro; abel), fun t ht c => ?_⟩
  have hd := ((h.contracts q (hf.bd t ht)).residual (hp'.bd t ht) (hp.bd t ht)
    ((hp'.bd t ht).sub (hp.bd t ht)).modt).mp
    ((hneg c).congr (Ev.all (by intro; abel)))
  simpa only [sub_add_cancel] using! hd.add (he t ht c)

/-- If we have an invariant under iteration with constant forcing,
we can approach the (unforced) fixed point with this invariant, to
accuracy set by that forcing. No closedness requirement. -/
lemma On.approach {c : ℝ} (h : B.On B a b T) (q : b < a)
    (hx : B.Bd a x) (he : B.Negl (T x - x))
    {P : (ℋ E) → Prop} (hy : B.Bd a y) (hP : P y)
    {w : ℋ E} (hw : B.Bd a w) (hc : B.Bd c w)
    (next : ∀ z : ℋ E, B.Bd a z → P z → P (T z + w)) :
    ∃ z : ℋ E, B.Bd a z ∧ P z ∧ B.Bd c (z - x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-c)/(a-b))
  rw [div_lt_iff₀ (sub_pos.mpr q)] at hn
  let g (z : ℋ E) : ℋ E := T z + w
  have hs := h.contracts q hw
  have inv (i : ℕ) : P (g^[i] y) := by
    induction i with
    | zero => exact hP
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact next _ (hs.iter_mem hy i) ih
  have hz := hs.iter_mem hy n
  refine ⟨_, hz, inv n, hs.stable hz hx (hz.sub hx).modt ?_ ?_⟩
  · simpa only [Function.iterate_succ_apply'] using
      (hs.iter_step hy ((hs.maps _ hy).sub hy) n).mono (show _ ≤ c by linarith only [hn])
  · exact ((he c).add hc).congr (Ev.all (by intro; abel))

end PowerBall

namespace Ep.Desk
open ER Fifth

variable [Epoch]

local notation "Ω" => (workV 20)
local notation "Λ" => (workV 25)

/-! ### Power structure on the desks -/

def weak (x : ℝ) : PowerBall K Desk :=
  ((Ω).ball _ 0 x).prod (TapeOK.piBall x (fun _ => True))

variable {x c : ℝ} {d e : ℋ Desk}

lemma weak_bound : (weak x).Bd c d ↔ Bound x c d := by
  change (_ ∧ _) ↔ (Ω).Band 0 x (- -c) d.1 ∧ Cuts.OK x (-c) d.2
  rw [neg_neg]
  exact and_congr Iff.rfl ⟨fun h o => h o trivial, fun h o _ => h o⟩

lemma weak_good : (weak x).Bd (-c) d ↔ (range Ω x c).good d := by
  rw [weak_bound, Bound, neg_neg]

lemma weak_complete : (weak x).Complete := by
  apply PowerBall.IsSat.picard
  apply PowerBall.IsSat.prod
  · apply View.isSat_ball
    change Sat (fun _ => ¬Ev _)
    simp only [← Ev.not_iff]
    exact Sat.ev (fun x => x ∉ work 20)
  exact TapeOK.pi_sat (Sat.const _)

lemma weak_of_plot (hr : Rims) {f : ℋ (ℝ → Desk)}
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → (weak x).Bd c (f t)) (hp : Plots f) :
    (weak x).Arc c f := by
  refine ⟨hb, ?_⟩
  have hw := View.Plot.ball_n hp.1 0 rfl (Sat.ev _) (hr.work_reg (levEv 20))
    (fun t ht => View.Band.cap (hb t ht).1)
  exact hw.prodMk (TapeOK.pi_plot (Sat.const _) (fun t ht => (hb t ht).2) fun i _ => hp.2 i)

lemma plots_of_weak {f : ℋ (ℝ → Desk)} (h : (weak x).Plot .arc f) : Plots f :=
  ⟨View.of_ball_plot h.fst rfl, fun i => TapeOK.pi_plots h.snd i trivial⟩

lemma weak_handles : (weak x).HandlesPCoeff := by
  intro m c f h j
  constructor
  · simp only [Scale.pcoeff_fst]
    exact View.ball_handles _ _ _ (fun t ht => (h t ht).1) _
  · simp only [Scale.pcoeff_snd]
    exact TapeOK.pi_handles _ _ _ (fun t ht => (h t ht).2) _

lemma here_of_weak (h : (weak x).Negl (d - e)) : Sync .here d e := by
  constructor
  · apply RefTime.here_agrees.mpr
    intro y hy c
    exact (View.bd_bare (d := Ω)).mp (View.Band.bd (h c).1) y hy
  · intro o
    refine RefTime.TSync.here_iff.mpr (.of_pays fun c => ?_)
    have := TapeOK.pays ((h (-c)).2 o trivial)
    simpa only [neg_neg] using! this

lemma weak_of_here (hr : Rims) (hb : (weak x).Modt (d - e))
    (h : Sync .here d e) : (weak x).Negl (d - e) := by
  obtain ⟨_, h₀, h₁⟩ := hb
  intro p
  constructor
  · refine (hr.work_reg (levEv 20)).renew_bd (View.Band.cap h₀)
      ((View.bd_bare (d := Ω)).mpr ?_)
    exact fun y hy => RefTime.here_agrees.mp h.1 y hy _
  · intro o _
    exact (h₁ o trivial).renew ((RefTime.TSync.here_iff.mp (h.2 o)).pays _)

namespace Sync

variable {τ : RefTime} {d' e' : ℋ Desk}

lemma zero : Sync τ 0 0 := ⟨RefTime.Agrees.zero, Cuts.Sync.zero⟩

lemma add (hd : Sync τ d d') (he : Sync τ e e') : Sync τ (d+e) (d'+e') :=
  ⟨RefTime.Agrees.add hd.1 he.1, Cuts.Sync.add hd.2 he.2⟩

lemma sub (hd : Sync τ d d') (he : Sync τ e e') : Sync τ (d-e) (d'-e') :=
  ⟨RefTime.Agrees.sub hd.1 he.1, Cuts.Sync.sub hd.2 he.2⟩

lemma smul (hd : Sync τ d d') {c : ℋ ℝ} (hc : K.Modt c) : Sync τ (c • d) (c • d') :=
  ⟨RefTime.Agrees.smul hd.1 hc, Cuts.Sync.smul hd.2 hc⟩

lemma past (h : Sync .here d e) : Sync .test d e :=
  ⟨fun _ hy _ => h.1 _ hy (RefTime.here_has _),
    fun o i _ => h.2 o i (RefTime.here_has _)⟩

lemma test : Sync .test d d := by
  apply past
  exact here_of_weak (x := 0) (by simp only [sub_self]; exact .zero)

lemma past_trans (h : Sync .test d d') (h' : Sync .test d' e) : Sync .test d e := by
  simpa using (h.sub (test (d := d'))).add h'

end Sync

namespace Price

variable {P : (ℋ Desk) → Prop} (hp : Price x P)
include hp

lemma zmem : P 0 := by
  obtain ⟨_, h⟩ := hp.big
  exact h _ (weak_bound.mp .zero)

lemma congr (hd : P d) (h : Ev (d = e)) : P e := by
  obtain ⟨a, ha⟩ := hp.big
  have hb : (weak x).Bd a (e-d) := PowerBall.Bd.zero.congr (by evt [h]; rw [h, sub_self])
  simpa only [sub_add_cancel] using hp.add (ha _ (weak_bound.mp hb)) hd

def strong (hp : Price x P) : PowerBall K Desk where
  Bd a d := P (K.val ^ (-a) • d)
  zero := by simp only [smul_zero]; exact hp.zmem
  add hd he := by simp only [smul_add]; exact hp.add hd he
  smul {a b c d} hc hd := by
    refine hp.congr (hp.smul hd (((K.pow_mag (-a)).bd.mul hc).mono (by linarith only))) ?_
    evt []
    simp only [smul_smul]
    rw [neg_add, Real.rpow_add K.pos, mul_right_comm]
  mono {a b d} hd hab := by
    refine hp.congr (hp.smul hd ((K.pow_mag (a-b)).bd.mono (by linarith only [hab]))) ?_
    evt []
    rw [smul_smul, ← Real.rpow_add K.pos]
    rw [show a-b + -a = -b by ring]
  congr hd h := hp.congr hd (by evt [h]; rw [h])

lemma unit : hp.strong.Bd 0 d ↔ P d := by
  change P _ ↔ _
  simp

lemma to_weak : ∃ a, hp.strong.Shift (weak x) a := by
  obtain ⟨a, ha⟩ := hp.small
  refine ⟨a, ?_⟩
  intro b d hd
  simpa only [sub_neg_eq_add] using PowerBall.Bd.of_smul (K.pow_mag (-b)).lo
    (weak_bound.mpr (ha _ hd))

lemma of_weak : ∃ a, (weak x).Shift hp.strong a := by
  obtain ⟨a, ha⟩ := hp.big
  refine ⟨-a, ?_⟩
  intro b d hd
  exact ha _ (weak_bound.mp ((hd.smul (K.pow_mag _).bd).mono (by linarith only)))

lemma complete : hp.strong.Complete :=
  hp.to_weak.elim fun _ ht => hp.of_weak.elim fun _ ho =>
    weak_complete.of_shift ht ho

end Price

/-! ### Two strict gains

One is a strict contraction in the strong loop ball (giving the matched
solution); the other lets us coordinatize using the total fields, via
inverting a near-identity in a weak ball. We will test by arcs in this
second coordinate system. -/

/-- Loop package. Game notation: `W` dress; `R` roll; `U` unroll;
`miss` and `metric` in the rough coordinates (dress first);
`turn` is `step` in the strong coordinates; `gap` is identity minus
total in the rough coordinates. Both `turn` and `gap` are strictly
contractive on the respective balls. -/
structure Game where
  rims : Rims
  M : ℋ Machine
  W : ℋ (Desk → Desk)
  R : ℋ (Desk → Desk)
  U : ℋ (Desk → Desk)
  P : ℝ → (ℋ Desk) → Prop
  ok : Loop M W R U P

namespace Game

variable (G : Game)

section
variable [Cur]

def miss (d : Desk) := G.M.miss (G.W d)
def gap (d : Desk) := d - G.M.total (G.W d)
def metric (d : Desk) := G.M.metric (G.W d)
def turn (z : Desk) := z - G.miss (G.R z)

end

variable (hx : Closing x)
include hx

abbrev strong (hx : Closing x) := (G.ok.price hx).strong

lemma wave : Regular (rough x) (Machine.box x) G.W := (G.ok.wave hx).regular

lemma metric_regular : Regular (rough x) (.band Λ 0 1 0) G.metric :=
  (G.ok.works.metric hx).comp (G.wave hx)

lemma miss_regular : ∃ k, Regular (rough x) (range Ω x k) G.miss := by
  obtain ⟨k, hf, hg⟩ := G.ok.works.outputs hx
  have hw := G.wave hx
  have h₁ := hf.comp hw
  have h₂ := hg.comp hw
  refine ⟨min b (-k), ?_, ?_, ?_⟩
  · intro d hd
    exact ⟨View.Band.grow (h₁.good hd) (by linarith only [min_le_right b (-k)]),
      Cuts.OK.sub
        (Cuts.OK.mono (hw.good hd).2 le_rfl (min_le_left ..))
        (Cuts.OK.mono (h₂.good hd) le_rfl (min_le_right ..))⟩
  · intro _ _ _ hb hd he hs
    exact ⟨h₁.agrees hb hd he hs, Cuts.Sync.sub (hw.agrees hb hd he hs).2
      (h₂.agrees hb hd he hs)⟩
  · intro _ hd hp
    exact ⟨h₁.plot hd hp, Cuts.Plots.sub (hw.plot hd hp).2 (h₂.plot hd hp)⟩

lemma gap_bd (h : (weak x).Bd (-b) d) :
    (weak x).Bd (-(1.1*b)) (G.gap d) := by
  have hv := weak_good.mp h
  have h₁ := weak_bound.mpr ((G.ok.wave hx).gain hv)
  have h₂ : (weak x).Bd (-(1.1*b)) (G.M.bound (G.W d), 0) :=
    ⟨(G.ok.works.bound hx).good ((G.wave hx).good hv), fun _ _ => TapeOK.zero⟩
  refine ((h₁.add h₂).neg).congr ?_
  evt []
  have eq (p : Desk) : G.M.total p = p + (G.M.bound p, 0) :=
    Prod.ext rfl (add_zero _).symm
  rw [gap, eq]
  abel

lemma gap_on : (weak x).On (weak x) (-b) (-(1.1*b)) G.gap := by
  refine ⟨G.gap_bd hx, ?_⟩
  intro f hf
  refine (weak_of_plot G.rims (fun t ht => G.gap_bd hx (hf.bd t ht)) ?_).plot
  have h (t : ℋ ℝ) (ht : K.Bd 0 t) := weak_good.mp (hf.bd t ht)
  have hp := plots_of_weak hf.plot
  have hw := (G.wave hx).plot h hp
  have hb := ((G.ok.works.bound hx).comp (G.wave hx)).plot h hp
  have hs : (Ω).Sub (workV 55) :=
    View.of_sub (G.rims.work_mono (Ev.all (by norm_num)))
  exact ⟨View.Plot.sub hp.1 ((View.Plot.mono hw.1 fun y hy => (hs y hy).1).add hb),
    Cuts.Plots.sub hp.2 hw.2⟩

lemma roll_good (hd : G.P x d) : (rough x).good (G.R d) :=
  (G.ok.chart hx).regular.good hd

lemma turn_on : (G.strong hx).On (G.strong hx) 0 (-0.01) G.turn := by
  constructor
  · intro z hz
    change G.P x (K.val ^ (- -(0.01:ℝ)) • _)
    simp only [neg_neg]
    exact G.ok.gain hx ((G.ok.price hx).unit.mp hz)
  intro f hf
  obtain ⟨k, hk⟩ := G.miss_regular hx
  have h := hk.comp (G.ok.chart hx).regular
  have p := G.ok.price hx
  obtain ⟨_, ht⟩ := p.to_weak
  obtain ⟨_, ho⟩ := p.of_weak
  have hz (t : ℋ ℝ) (ht : K.Bd 0 t) := p.unit.mp (hf.bd t ht)
  exact hf.plot.sub (ho.plot
    (weak_of_plot G.rims (fun t ht => weak_good.mpr (h.good (hz t ht)))
      (h.plot hz (plots_of_weak (ht.plot hf.plot)))).plot)

lemma turn_sync {τ : RefTime} (ht : τ.Batch) (hd : G.P x d) (he : G.P x e) (h : Sync τ d e) :
    Sync τ (G.turn d) (G.turn e) := by
  obtain ⟨_, hk⟩ := G.miss_regular hx
  exact h.sub ((hk.comp (G.ok.chart hx).regular).agrees ht hd he h)

lemma metric_lip (hd : G.P x d) (he : G.P x e)
    (h : (G.strong hx).Bd c (d-e))
    {y : ℋ (X 4)} (hy : (Λ).has y) :
    K.Bd c (G.metric (G.R d) y - G.metric (G.R e) y) := by
  have p := G.ok.price hx
  obtain ⟨_, ht⟩ := p.to_weak
  have hw := (G.metric_regular hx).comp (G.ok.chart hx).regular
  have ho : (G.strong hx).On (K.ball _) 0 0 (fun d => G.metric (G.R d) y) := by
    constructor
    · intro _ hd
      exact (View.bd_bare (d := Λ)).mp
        (View.Band.bd (hw.good (p.unit.mp hd))) y hy
    · intro _ ha
      exact (hw.plot (fun t ht => p.unit.mp (ha.bd t ht))
        (plots_of_weak (ht.plot ha.plot)) y hy).ball
  simpa using! ho.lip (p.unit.mpr hd) (p.unit.mpr he) h

/-! ### Solution and periodicity -/

/-- Solve in the strong ball. We express vanishing in weak price
to facilitate passage to the wider testing cap (`widen`). -/
def Win (x : ℝ) (z : ℋ Desk) : Prop :=
  G.P x z ∧ (weak x).Negl (G.miss (G.R z))

lemma win : ∃ z : ℋ Desk, G.Win x z := by
  have hp := G.ok.price hx
  obtain ⟨p, h, he⟩ := (G.turn_on hx).solve (by norm_num) hp.complete (.const .zero)
  refine ⟨p 0, hp.unit.mp (h.bd 0 .zero), ?_⟩
  obtain ⟨_, ht⟩ := hp.to_weak
  refine ht.negl ((he 0 .zero).neg.congr ?_)
  evt []
  unfold turn
  abel

variable {z : ℋ Desk}

lemma fixed (h : G.Win x z) : (G.strong hx).Negl (G.turn z - z) := by
  obtain ⟨_, ht⟩ := (G.ok.price hx).of_weak
  refine (ht.negl h.2).neg.congr ?_
  evt []
  unfold turn
  abel

omit hx in
lemma solves (hx : Closing eps0) (h : G.Win eps0 z) :
    Machine.Solves G.M (G.W (G.R z)) := by
  refine ⟨(G.wave hx).good (G.roll_good hx h.1),
    View.ball_negl.mp (fun c => (h.2 c).1), ?_⟩
  intro o
  refine .of_pays fun c => ?_
  simpa only [neg_neg] using! TapeOK.pays ((h.2 (-c)).2 o trivial)

omit hx in
lemma widen (hx : eps0 ≤ 0.05) (h : G.Win eps0 z) : G.Win 0.05 z :=
  ⟨G.ok.widen h.1, fun c =>
    ⟨View.Band.widen (h.2 c).1 hx, fun o ho => ((h.2 c).2 o ho).mono hx le_rfl⟩⟩

lemma station (h : G.Win x z) {τ : RefTime} (ht : τ.Batch) :
    τ.Agrees Λ (G.metric (G.R z)) (G.metric (G.R z)) := by
  intro y hy hy' c
  have p := G.ok.price hx
  obtain ⟨w, hw, hp, hn⟩ := (G.turn_on hx).approach (c := c)
    (P := fun z => Sync τ z z)
    (by norm_num) (p.unit.mpr h.1) (G.fixed hx h) .zero .zero
    (w := 0) .zero .zero (fun w hw hp => by
      simpa only [add_zero] using G.turn_sync hx ht (p.unit.mp hw) (p.unit.mp hw) hp)
  have hr := p.unit.mp hw
  have h₀ := G.metric_lip hx h.1 hr hn.sub_symm hy
  have h₂ := G.metric_lip hx hr h.1 hn (G.rims.workV_offset (levEv 25) τ hy)
  have h₁ := ((G.metric_regular hx).comp (G.ok.chart hx).regular).agrees ht hr hr hp y hy hy' c
  simpa only [sub_add_sub_cancel] using! (h₀.add h₁).add h₂

lemma repeats (h : G.Win x z) : (Λ).Repeats T (G.metric (G.R z)) := by
  intro j
  let τ : RefTime := ⟨false, j * B⟩
  have offset : ∀ [Cur], X.cons (j * T) 0 = τ.offset :=
    fun [_] => congrArg (X.cons · 0) (mark_batch j).symm
  simp only [offset]
  have ht : τ.Batch := Ev.all (dvd_mul_left _ _)
  have hc := View.Band.cap ((G.metric_regular hx).good (G.roll_good hx h.1))
  refine (G.rims.work_reg (levEv 25)).null ((hc.translate fun y hy =>
    ⟨G.rims.workV_offset (levEv 25) τ hy, .refl⟩).sub hc) ?_
  intro p
  refine (View.bd_bare (d := Λ)).mpr fun y hy => ?_
  simpa only [neg_sub] using
    (G.station hx h ht y hy (fun h => by cases h) p).neg

/-! ### The total variation arc -/

lemma test_arc (hd : (rough x).good d) {v : ℋ Desk} (hv : (weak x).Bd (-b) v) :
    ∃ p : ℋ (ℝ → Desk), (weak x).Arc (-b) p ∧ Ev (p 0 = d) ∧
      Sync .here (K.pcoeff .arc (fun t => G.M.total (G.W (p t))) 1) v := by
  have q : -(1.1*b) < -b := by
    have hb : 0 < b := mul_pos (Epoch.tiny_pos _) (by unfold s; have := κ_pos; positivity)
    linarith only [hb]
  have hon := G.gap_on hx
  have hb := weak_good.mpr hd
  have hg := (hon.bd hb).mono q.le
  let f : ℋ (ℝ → Desk) := fun t => d - G.gap d + t • v
  have hf : (weak x).Arc (-b) f := .line (hb.sub hg) hv
  have h0 : Ev (G.gap d + f 0 = d) := by
    evt []
    simp [f]
  obtain ⟨p, hp, hz, he⟩ := hon.solve_through q weak_complete hf hb h0
  refine ⟨p, hp, hz, ?_⟩
  have ht : (weak x).Plot .arc (fun t => G.M.total (G.W (p t))) := by
    simpa only [gap, sub_sub_cancel] using hp.plot.sub (hon.plot hp)
  refine here_of_weak (x := x)
    (ht.pcoeff_one_of_linear weak_handles 0 0 (fun a ha => ?_))
  refine (he _ ((K.pow_mag a).bd.mono ha) _).neg.congr ?_
  evt [hz]
  unfold f gap
  rw [hz]
  abel

/-! ### The past kernel test -/

/-- Shadowing at past times by iterating with a small forcing `q`.
We use global Lipschitz propagation and causality; notably we need
**no** construction of a past Banach norm. -/
lemma past_stable (h : G.Win x z) (hd : (rough x).good d) (hu : G.P x (G.U d))
    {q : ℋ Desk} (hq : Sync .test q (G.miss d))
    (hc : c ≤ 0) (hb : (G.strong hx).Bd c q)
    {y : ℋ (X 4)} (hy : (Λ).has y) (ht : K.Past (y 0)) :
    K.Bd c (G.metric d y - G.metric (G.R z) y) := by
  have p := G.ok.price hx
  have chart := G.ok.chart hx
  let I (w : ℋ Desk) := Sync .test w (G.U d)
  have sync {w : ℋ Desk} (hw : G.P x w) (hi : I w) : Sync .test (G.R w) d :=
    Sync.past_trans (chart.regular.agrees RefTime.test_batch hw hu hi)
      (chart.right hd hu).past
  have step' (w : ℋ Desk) (hw : G.P x w) (hi : I w) : I (G.turn w + q) := by
    obtain ⟨_, hm⟩ := G.miss_regular hx
    have hg : Sync .test (G.miss (G.R w)) (G.miss d) :=
      hm.agrees RefTime.test_batch (G.roll_good hx hw) hd (sync hw hi)
    simpa only [sub_add_cancel] using! ((Sync.sub hi hg).add hq)
  have hon := G.turn_on hx
  obtain ⟨w, hw, hi, hdist⟩ := hon.approach (P := I) (c := c)
    (by norm_num) (p.unit.mpr h.1) (G.fixed hx h) (p.unit.mpr hu) Sync.test
    (hb.mono hc) hb (fun w hw => step' w (p.unit.mp hw))
  have hw' := p.unit.mp hw
  have he := (G.metric_regular hx).agrees RefTime.test_batch
    (G.roll_good hx hw') hd (sync hw' hi)
  simpa only [neg_sub, sub_add_sub_cancel] using
    ((RefTime.test_agrees.mp he y hy ht c).neg.add (G.metric_lip hx hw' h.1 hdist hy))

/-- Unrolling stays in the strong ball for sufficiently small argument,
for any rough arc based at the image of a strong input. -/
lemma chart_valid {f : ℋ (ℝ → Desk)} (hf : (weak x).Arc (-b) f)
    (h : G.P x z) (he : Ev (f 0 = G.R z)) :
    ∃ a : ℝ, ∀ t : ℋ ℝ, K.Bd a t → G.P x (G.U (f t)) := by
  have p := G.ok.price hx
  have chart := G.ok.chart hx
  obtain ⟨c, hc⟩ := chart.inverse
  obtain ⟨k, hk⟩ := p.of_weak
  obtain ⟨_, hk'⟩ := p.to_weak
  have hbase : (G.strong hx).Bd 0 (G.U (f 0)) := by
    have hr := weak_good.mpr (hc.good (G.roll_good hx h))
    have hu := p.unit.mpr h
    have hn := weak_of_here G.rims (hr.modt.sub (hk' hu).modt) (chart.left h)
    refine (((hk.negl hn) 0).add hu).congr ?_
    evt [he]
    rw [he, sub_add_cancel]
  have hb (t : ℋ ℝ) (ht : K.Bd 0 t) := weak_good.mp (hf.bd t ht)
  have ha := weak_of_plot G.rims (fun t ht => weak_good.mpr (hc.good (hb t ht)))
    (hc.plot hb (plots_of_weak hf.plot))
  refine ⟨min (c-k) 0, ?_⟩
  intro t ht
  have h₁ := ha.plot.lip ha.bd (ht.mono (min_le_right _ _)) Scale.Bd.zero
    (ht.sub .zero)
  have hm := (hk h₁).mono (show _ ≤ 0 by linarith only [min_le_left (c-k) 0])
  apply p.unit.mp
  simpa only [sub_add_cancel] using hm.add hbase

/-- For a rough arc at a matched input, past vanishing of the miss
first coefficient implies past vanishing of the metric first coefficient. -/
lemma metric_coeff_zero {f : ℋ (ℝ → Desk)} (hf : (weak x).Arc (-b) f)
    (h : G.Win x z) (he : Ev (f 0 = G.R z))
    (hz : Sync .test (K.pcoeff .arc (fun t => G.miss (f t)) 1) 0)
    {y : ℋ (X 4)} (hy : (Λ).has y) (ht : K.Past (y 0)) :
    K.Negl (K.pcoeff .arc (fun t => G.metric (f t)) 1 y) := by
  have hb (t : ℋ ℝ) (ht : K.Bd 0 t) := weak_good.mp (hf.bd t ht)
  have hp := plots_of_weak hf.plot
  obtain ⟨c, hc⟩ := G.miss_regular hx
  have ha := weak_of_plot G.rims (fun t ht => weak_good.mpr (hc.good (hb t ht)))
    (hc.plot hb hp)
  have ht' := (G.metric_regular hx).plot hb hp y hy
  have h0 : Sync .test (G.miss (f 0)) 0 := by
    refine Sync.past (here_of_weak (h.2.congr ?_))
    evt [he]
    rw [he, sub_zero]
  obtain ⟨a, hsmall⟩ := G.chart_valid hx hf h.1 he
  obtain ⟨k, hk⟩ := (G.ok.price hx).of_weak
  simp only [Scale.pcoeff_apply]
  suffices K.Negl (K.pcoeff .arc (fun t => G.metric (f t) y) 1 - 0) by simpa
  refine ht'.pcoeff_one_of_linear (min 0 (min a ((c-k)/2))) (k-c) ?_
  intro r hr
  obtain ⟨hr₀, hra, hrr⟩ := (show r ≤ 0 ∧ r ≤ a ∧ r ≤ (c-k)/2 by simpa using hr)
  have hm := (K.pow_mag r).bd
  -- Force by the Taylor remainder of the miss. Its cost moves from
  -- weak to strong by shift k; still quadratic. And in the past
  -- it is the same as the miss itself.
  have herr := ha.plot.linear weak_handles ha.bd hm hr₀
  have hb' := (hk herr).mono (show _ ≤ k-c + 2*r by linarith only)
  have sync := ((Sync.test (d := G.miss (f (K.val ^ r)))).sub h0).sub (hz.smul hm.modt)
  simp only [sub_zero, smul_zero] at sync
  refine (G.past_stable hx h (hb _ (hm.mono hr₀)) (hsmall _ (hm.mono hra)) sync
    (show k-c + 2*r ≤ 0 by linarith only [hrr]) hb' hy ht).congr ?_
  evt [he]
  rw [he, smul_zero, sub_zero]

omit hx in
lemma kernel (he : eps0 ≤ 0.05) (h : G.Win eps0 z) :
    OuterKernel (G.metric (G.R z)) := by
  have hx : Closing 0.05 := ⟨he, le_rfl⟩
  have h' := G.widen he h
  intro u hu hu'
  let d := workV (20 + K.val ^ (-0.0005 : ℝ))
  obtain ⟨v, C, hv, test⟩ := G.ok.works.necessity (G.solves ⟨le_rfl, he⟩ h) u hu hu'
  obtain ⟨q, hq⟩ := hv
  let s := min (-C) (q-b)
  have hs := (K.pow_mag s).bd
  have hr := G.roll_good hx h'.1
  obtain ⟨f, hf, h0, ht⟩ := G.test_arc hx hr
    (((weak_good.mpr hq).smul hs).mono (by linarith only [show s ≤ q-b from min_le_right ..]))
  have hb (t : ℋ ℝ) (ht : K.Bd 0 t) := weak_good.mp (hf.bd t ht)
  have hw := G.wave hx
  obtain ⟨hz, hg⟩ := test _ (hs.mono (min_le_left ..)) (fun t => G.W (f t))
    (h0.mono fun h => congrArg _ h) (fun t ht => hw.good (hb t ht))
    (hw.plot hb (plots_of_weak hf.plot)) ht
  have hd : (Ω).past.Sub d := View.restrict_sub.trans
    (View.of_sub (G.rims.work_mono (Ev.all (le_add_of_nonneg_right
      (Real.rpow_nonneg K.pos.le _)))))
  refine (G.rims.work_reg (levEv 20)).past.null (hu.restrict hd) ?_
  intro c
  refine (View.bd_bare (d := (Ω).past)).mpr ?_
  rintro y ⟨hy, ht⟩
  have sub : (Ω).Sub Λ := View.of_sub (G.rims.work_mono (Ev.all (by norm_num)))
  have hn := G.metric_coeff_zero hx hf h' h0 hz (sub y hy).1 ht
  have hp := RefTime.test_agrees.mp hg y hy ht
  have ha : (K.ball _).Bd (c+s) (K.val ^ s • u y) :=
    (hn.sub hp).congr (by evt []; exact sub_sub_cancel _ _) _
  simpa using! PowerBall.Bd.of_smul (K.pow_mag s).lo ha

end Game

public theorem close {M : ℋ Machine} {W roll unroll : ℋ (Desk → Desk)}
    {P : ℝ → (ℋ Desk) → Prop} (hr : Rims) (he : eps0 ≤ 0.05)
    (h : Loop M W roll unroll P) : ∃ F : ℋ TenF, OuterInput F := by
  let G : Game := ⟨hr, M, W, roll, unroll, P, h⟩
  obtain ⟨_, hz⟩ := G.win ⟨le_rfl, he⟩
  obtain ⟨hb, hs⟩ := G.ok.works.solves (G.solves ⟨le_rfl, he⟩ hz)
  exact ⟨_, hb, G.repeats ⟨le_rfl, he⟩ hz, hs, G.kernel he hz⟩

end Ep.Desk

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
