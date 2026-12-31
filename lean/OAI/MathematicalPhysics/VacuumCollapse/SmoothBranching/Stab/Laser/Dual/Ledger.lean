module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.SeamMajor
import Mathlib.Analysis.RCLike.Extend

/-!
# Seam prices

We keep a complex price in a spectral duel. Prices are internal linear,
with an external growth bound and negligible defects. The twist conventions are
* a wave increment at time t+P carries a factor z;
* an obstacle price on a state evolved by one period is multiplied by z
  (modulo negligible prices).

This file sets up accounting of such identities. In particular `Trade`
is a pair of consequences desired from the laser expansions:
* seam accounting for free as opposed to closed-loop evolution,
* negligibility of prices on smooth slow launches.
From this we can compute the price of any regular force by a retarded
propagation, reading off cost at a late slice (`Trade.work`).

This file also sets up pricing for the free flow and the `Returns` criterion
for victory in the duel. With `Trade`, we still need to prove that these
prices vanish on data missing the source (and use `EarningsAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual

set_option autoImplicit false

noncomputable section

open Ultra Set Filter
open scoped FastInstances FastInstances.Normed Weyl.Fast

variable {b : Budget}

@[expose] public section
open scoped Ultra.Grow Ultra.UPar

/-! ## Tiny prices -/

/-- A negligible balance. -/
def Evened (b : Budget) (x : Hy ℂ) : Prop :=
  ‖x‖ ≺[b] 1

namespace Evened
variable {x y : Hy ℂ}

lemma congr (h : Evened b x) (e : Ev (x = y)) : Evened b y := by
  unfold Evened at *
  ugrow [h, e.mono (congrArg norm)]

lemma zero : Evened b 0 := by
  unfold Evened; simp only [norm_zero]; ugrow []

lemma add (h : Evened b x) (k : Evened b y) : Evened b (x + y) := by
  unfold Evened at *
  ugrow [h, k, show Ev (‖x + y‖ ≤ ‖x‖ + ‖y‖) from .of_forall (norm_add_le ..)]

lemma neg (h : Evened b x) : Evened b (-x) := by simpa [Evened]

lemma sub (h : Evened b x) (k : Evened b y) : Evened b (x - y) :=
  by simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : Evened b x) (g : ‖y‖ ≲[b] 1) : Evened b (y * x) := by
  unfold Evened at *
  simp only [norm_mul]
  ugrow [h, g]

lemma cancel (h : Evened b (y * x)) (g : 1 ≲[b] ‖y‖) : Evened b x := by
  unfold Evened at *
  simp only [norm_mul] at h
  ugrow [h, g]
end Evened

def Settled (b : Budget) (x y : Hy ℂ) : Prop := Evened b (x - y)

namespace Settled

variable {x y z u v : Hy ℂ}

lemma of_ev (h : Ev (x = y)) : Settled b x y :=
  Evened.zero.congr (h.mono (fun e => (sub_eq_zero.mpr e).symm))

lemma refl : Settled b x x := .of_ev (.of_forall rfl)

lemma symm (h : Settled b x y) : Settled b y x :=
  by simpa only [Settled, neg_sub] using Evened.neg h

lemma trans (h : Settled b x y) (k : Settled b y z) : Settled b x z :=
  by simpa [Settled] using Evened.add h k

lemma even (h : Settled b x y) (k : Evened b y) : Evened b x :=
  by simpa using Evened.add h k

lemma add (h : Settled b x y) (k : Settled b u v) : Settled b (x + u) (y + v) :=
  (Evened.add h k).congr (.of_forall (add_sub_add_comm ..).symm)

lemma sub (h : Settled b x y) (k : Settled b u v) : Settled b (x - u) (y - v) :=
  (Evened.sub h k).congr (.of_forall (sub_sub_sub_comm ..))

lemma mul (h : Settled b x y) (k : ‖z‖ ≲[b] 1) : Settled b (z * x) (z * y) :=
  (Evened.mul h k).congr (.of_forall (mul_sub ..))

instance : Trans (Settled b) (Settled b) (Settled b) := ⟨trans⟩

end Settled

scoped notation:50 x:51 " ≈ᶜ[" b "] " y:51 => Settled b x y

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
variable (hp : p.Valid) {x : Hy (Cx E)}

lemma cx_test (hx : x ≲g[b, p.cx] 1) (w : Hy ℂ) (hw : ‖w‖ ≲[b] 1) :
    x w ≲g[b, p] 1 := by
  obtain ⟨r, e, hr⟩ := hx
  exact ⟨_, e.mono (fun h => Gauge.cx_apply h w), by ugrow [hr, hw]⟩

include hp

lemma cx_bound (hre : x.re ≲g[b, p] 1) (him : x.im ≲g[b, p] 1) :
    x ≲g[b, p.cx] 1 := by
  obtain ⟨r, e, hr⟩ := hre
  obtain ⟨s, g, hs⟩ := him
  refine ⟨r+s, (e.and g).mono fun ⟨a, b⟩ => ?_, by ugrow [hr, hs]⟩
  simpa using hp.cx_pair a b

lemma cx_smul (hx : x ≲g[b, p.cx] 1) {w : Hy ℂ} (hw : ‖w‖ ≲[b] 1) :
    w • x ≲g[b, p.cx] 1 := by
  obtain ⟨r, e, hr⟩ := hx
  exact ⟨_, e.mono (hp.cx_smul w), by ugrow [hw, hr]⟩
end

namespace Theater
variable [Tracks] {e : Cal.Env} (N : Theater e)

abbrev Cash (θ : Turf) := Cx (State θ) →ₗ[ℂ] ℂ

abbrev Tall (x : Hy (Cx (State e.θ))) (j : ℝ) : Prop :=
  x ≲g[N.poly, (stGauge e.θ j).cx] 1

def poster (p : Hy (Cx Page)) : Hy (Cx Drive) :=
  Drive.wind N.z (Cx.map (Page.long e.θ).toLinearMap p)

/-- Complex version of the seam price hypotheses. -/
structure Ledger (ℓ : Hy (Cash e.θ)) : Prop where
  calm {x : Hy (Cx (State e.θ))} (hx : N.Tall x e.θ.mid) : ‖ℓ x‖ ≲[N.poly] 1
  defect {x : Hy (Cx (State e.θ))} (hx : N.Tall x e.θ.high) :
    Evened N.poly (ℓ (N.z • x - Cx.map N.τ.A x))
  control (hp : ¬N.pin) {p : Hy (Cx Page)} (hw : Wide N.venue p) :
    Evened N.poly (ℓ (Cx.map N.τ.kick (N.poster p)))

lemma duel [StateAPI] (hω : N.poly = pulse.poly)
    (h : ∀ (ℓ : Hy (Cash e.θ)), N.Ledger ℓ →
      ∀ (x : Hy (Cx (State e.θ))), N.Tall x (gallery e.θ) → Evened N.poly (ℓ x)) :
    Duel N.τ N.venue N.z N.pin := by
  unfold Duel
  rw [← hω]
  intro f calm defect control
  let ℓ : Hy (Cash e.θ) := Module.Dual.extendRCLike f
  have re [UIdx] (x) : (ℓ x).re = f x := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) f x
  let I := Complex.I
  have both (x : Hy (Cx (State e.θ))) : Ev (‖ℓ x‖ ≤ |f x| + |f (I • x)|) :=
    .of_forall <| by
      intro
      have im : (ℓ x).im = -f (I • x) := Module.Dual.im_extendRCLike_apply (𝕜 := ℂ) f x
      simpa only [re, im, abs_neg] using Complex.norm_le_abs_re_add_abs_im (ℓ x)
  have ledger : N.Ledger ℓ := by
    constructor
    · intro x hx
      have h' := calm _ (cx_smul st_valid hx (.const ‖I‖))
      ugrow [both x, h', calm x hx]
    · intro x hx
      have h' := both (N.z • x - Cx.map N.τ.A x)
      conv at h' => rhs; intro; rw [smul_sub, smul_comm I N.z, ← map_smul]
      unfold Evened
      ugrow [h', defect x hx, defect _ (cx_smul st_valid hx (.const ‖I‖))]

    · intro hp p hw
      have g : Wide N.venue (I • p) :=
        ⟨hw.box.mono fun b _ => b _, fun k => cx_smul (Page.gauge_valid k) (hw.page k) (.const _)⟩
      unfold poster Evened
      have t := control hp (I • p) g
      simp only [map_smul] at t
      ugrow [t, control hp p hw, both (Cx.map N.τ.kick
        (Drive.wind N.z (Cx.map (Page.long e.θ).toLinearMap p)))]
  intro x hx
  have hz := h ℓ ledger x hx
  have e : Ev (|f x| ≤ ‖ℓ x‖) := .of_forall (by intro; rw [← re]; exact Complex.abs_re_le_norm _)
  unfold Evened at hz
  ugrow [hz, e]

def coin {θ : Turf} (ℓ : Cash θ) : Fee θ :=
  (ℓ.restrictScalars ℝ).comp Cx.single

omit [Tracks] in
lemma coin_apply {θ : Turf} (ℓ : Cash θ) (x) : coin ℓ x = ℓ (Cx.single x) := rfl

omit [Tracks] in
lemma weigh {ℓ : Hy (Cash e.θ)} {x : Hy (Cx (State e.θ))}
    (h : Evened N.poly (coin ℓ x.re)) (k : Evened N.poly (coin ℓ x.im)) :
    Evened N.poly (ℓ x) :=
  (h.add (k.mul (.const ‖Complex.I‖))).congr (.of_forall <| by
    intro
    rw [coin_apply, coin_apply, ← smul_eq_mul, ← map_smul, ← map_add, ← x.split])

omit [Tracks] in
lemma map_single {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (x : E) :
    Cx.map f (Cx.single x) = Cx.single (f x) :=
  Cx.ext fun w => by simp

variable {N} [StateAPI] {x : Hy (Cx (State e.θ))} {y : Hy (State e.θ)} {j k : ℝ}

namespace Tall

omit [StateAPI] in
lemma re (h : N.Tall x j) : N.High x.re j :=
  cx_test h 1 (.const _)

omit [StateAPI] in
lemma im (h : N.Tall x j) : N.High x.im j :=
  cx_test h (-Complex.I) (.const _)

lemma down (h : N.Tall x j) (le : k ≤ j) : N.Tall x k :=
  cx_bound st_valid (h.re.down le) (h.im.down le)

end Tall

lemma High.single (h : N.High y j) : N.Tall (Cx.single y) j :=
  h.map (.of_forall fun _ e => st_valid.cx_single.mpr e)

namespace Ledger
variable {ℓ : Hy (Cash e.θ)} (h : N.Ledger ℓ)
include h

omit [StateAPI] in
lemma shift (hx : N.Tall x e.θ.high) :
    ℓ (Cx.map N.τ.A x) ≈ᶜ[N.poly] N.z * ℓ x := by
  apply Settled.symm
  unfold Settled
  simpa only [map_sub, map_smul, smul_eq_mul] using h.defect hx

lemma coin_shift (hy : N.High y e.θ.high) :
    coin ℓ (N.τ.A y) ≈ᶜ[N.poly] N.z * coin ℓ y := by
  simp only [coin_apply]
  simpa only [map_single] using h.shift hy.single

lemma coin_bound (hy : N.High y e.θ.mid) : ‖coin ℓ y‖ ≲[N.poly] 1 :=
  h.calm hy.single

lemma coin_light (hy : y ≺₀g[N.poly, stGauge e.θ e.θ.mid] 1) :
    Evened N.poly (coin ℓ y) := by
  have ht : coin ℓ ≲g[N.poly, (stGauge e.θ e.θ.mid).op Gauge.ofNorm] 1 :=
    st_valid.evValid.op_of_unit Gauge.ofNorm_valid.evValid
      (.of_forall fun _ _ _ => map_smul ..)
      (fun _ hy => gbound_ofNorm_iff.mpr (h.coin_bound (.of_ball hy)))
  have hp := gbound_ofNorm_iff.mp (ht.apply_right hy)
  unfold Evened
  ugrow [hp]

lemma coin_killed [Cusp.Engine] (s : N.Stage) (n : ℕ)
    (hy : N.High y e.θ.high) (hz : Ev ((N.τ.A ^ n) y = 0)) :
    Evened N.poly (coin ℓ y) := by
  induction n generalizing y with
  | zero =>
    simp only [pow_zero, Module.End.one_apply] at hz
    exact Evened.zero.congr (hz.mono fun e => by rw [e, map_zero])
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply] at hz
    exact Evened.cancel ((h.coin_shift hy).symm.even <| ih
      (s.A (by unfold Turf.Level Turf.high; upar at s.valid.tower) hy) hz) (N.poly.of_bound s.z_ge)

end Ledger

/-! ## Fees on the free flow -/

section Fee

variable (N) (ℓ : Hy (Cash e.θ))

def exit (t : ℝ) : Hy (Module.End ℝ (State e.θ)) :=
  if t < N.P then (N.τ.slice N.P).comp <|
    (N.τ.perform false t N.P).comp (LinearMap.inl ..)
  else LinearMap.id

def charge (t : ℝ) : Hy (Fee e.θ) :=
  (coin ℓ).comp (N.exit t)

abbrev Solo (T : Set ℝ) (j : ℝ) (s : Hy (Song e.θ)) : Prop :=
  N.Funded false T j s ∧ Ev (s.drive = 0)

structure Returns : Prop where
  solo {s : Hy (Song e.θ)} (f : N.Solo N.interval (till e.θ) s) :
    coin ℓ (N.τ.slice N.P s) ≈ᶜ[N.poly] N.z * coin ℓ (N.τ.slice 0 s)
  source {t : ℝ} (ht : t ∈ Ico 0 N.P) {y : Hy (State e.θ)} (hy : N.High y)
    {U} (hu : U ∈ nhds (N.src t))
    (h : Ev (Blank y (N.wedge ∩ U) t)) :
    Evened N.poly (N.charge ℓ t y)

omit [StateAPI] in
lemma charge_at : Ev (N.charge ℓ N.P = coin ℓ) :=
  .of_forall (by intro; simp [charge, exit])

variable {N ℓ}
namespace Stage
variable [Cusp.Engine] (g : N.Stage)
include g

lemma solo_exit {t : ℝ} (ht : t < N.P) (hj : e.θ.Level e.θ.roof j) (hy : N.High y j) :
    ∃ s : Hy (Song e.θ), N.Solo (Icc t N.P) j s ∧
      Ev (N.τ.slice t s = y) ∧ Ev (N.exit t y = N.τ.slice N.P s) := by
  obtain ⟨f, d, a⟩ := g.priced.perform ht (.of_forall .free) hj .zero hy
  refine ⟨_, ⟨f, d⟩, a, .of_forall ?_⟩
  intro; rw [exit, ite_eq_left ht]; rfl

lemma agree_slice {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {s u : Hy (Song e.θ)}
    (hs : Ev (N.τ.FlowOn false (Icc a b) s))
    (hu : Ev (N.τ.FlowOn false (Icc a b) u))
    (hd : Ev (s.drive = u.drive)) (hx : Ev (N.τ.slice a s = N.τ.slice a u)) :
    Ev (N.τ.slice t s = N.τ.slice t u) := by
  obtain ⟨_, _, d⟩ := g.priced.desk hab (.of_forall .free) g.till_level zero_lt_one
  filter_upwards [d, hs, hu, hd, hx] with i d hs hu hd hx
  exact (d.agree hs hu hd hx).2 t ht

lemma solo_charge {a : ℝ} (ha : a < N.P) (hj : e.θ.Level e.θ.roof j)
    {s : Hy (Song e.θ)} (hs : N.Solo (Icc a N.P) j s)
    (hx : Ev (N.τ.slice a s = y)) :
    Ev (N.charge ℓ a y = coin ℓ (N.τ.slice N.P s)) := by
  obtain ⟨u, hu, hz, e⟩ := g.solo_exit ha hj
    ((hs.1.slice_std (left_mem_Icc.mpr ha.le)).congr hx)
  have he := g.agree_slice ha (right_mem_Icc.mpr ha.le) hu.1.flow hs.1.flow
    ((hu.2.and hs.2).mono (fun h => h.1.trans h.2.symm))
    ((hz.and hx).mono (fun h => h.1.trans h.2.symm))
  filter_upwards [e, he] with i e he using congrArg (coin ℓ) (e.trans he)

lemma free_charge {a b : ℝ} (hab : a < b) (hb : b ≤ N.P)
    {s : Hy (Song e.θ)} (hs : Ev (N.τ.FlowOn false (Icc a b) s))
    (hd : Ev (s.drive = 0)) (hx : N.High (N.τ.slice a s)) :
    Ev (N.charge ℓ b (N.τ.slice b s) = N.charge ℓ a (N.τ.slice a s)) := by
  obtain ⟨u, hu, hiz, hz⟩ := g.solo_exit (hab.trans_le hb) g.till_level hx
  have he := g.agree_slice hab (right_mem_Icc.mpr hab.le)
    (hu.1.restrict g.ready (Icc_subset_Icc_right hb) (.of_forall .free)).flow hs
    ((hu.2.and hd).mono (fun h => h.1.trans h.2.symm)) hiz
  have hes : Ev (N.charge ℓ b (N.τ.slice b s) = coin ℓ (N.τ.slice N.P u)) := by
    rcases hb.eq_or_lt with rfl|lt
    · filter_upwards [he, N.charge_at ℓ] with i e c
      rw [e, c]
    exact g.solo_charge lt g.till_level
      ⟨hu.1.restrict g.ready (Icc_subset_Icc_left hab.le) (.of_forall .free), hu.2⟩ he
  filter_upwards [hz, hes] with i hz e
  exact e.trans (congrArg (coin ℓ) hz.symm)

end Stage

namespace Returns
variable [Cusp.Engine] (r : N.Returns ℓ) (g : N.Stage)
include r g

lemma twist (hy : N.High y) :
    N.charge ℓ 0 y ≈ᶜ[N.poly] N.z * coin ℓ y := by
  obtain ⟨s, f, a, b⟩ := g.solo_exit g.pos g.till_level hy
  exact (Settled.of_ev
    (b.mono fun e => congrArg (coin ℓ) e)).trans <|
    (r.solo f).trans <| Settled.of_ev (a.mono fun e => by rw [e])

lemma at_end (hy : N.High y) {U} (hu : U ∈ nhds (N.src N.P))
    (h : Ev (Blank y (N.wedge ∩ U) N.P)) :
    Evened N.poly (N.charge ℓ N.P y) := by
  have hz : {x | x + tx N.P 0 ∈ U} ∈ nhds (N.src 0) := by
    have hs : N.src N.P = N.src 0 + tx N.P 0 := by
      unfold src Frame.Slot.pt
      rw [← tx_add, zero_add, add_zero,
        show N.R.s N.P = N.R.s 0 from by simpa using g.ok.aligned.periodic 0]
    rw [hs] at hu
    exact (continuousAt_id.add continuousAt_const) hu
  have f : Evened N.poly (N.charge ℓ 0 y) := by
    refine r.source (left_mem_Ico.mpr g.pos) hy hz ?_
    filter_upwards [h, g.wedge_plus] with i h e
    refine ⟨h.1, fun x hx => h.2 x ?_⟩
    rw [show tx N.P x = tx 0 x + tx N.P 0 by rw [← tx_add, zero_add, add_zero]]
    exact ⟨(e _).mpr hx.1, hx.2⟩
  exact (Evened.cancel ((r.twist g hy).symm.even f) (N.poly.of_bound g.z_ge)).congr
    ((N.charge_at ℓ).mono fun e => by rw [e])

lemma earnings (h : N.Ledger ℓ) : Earnings N (N.charge ℓ) where
  tame {t} ht x hx := by
    apply h.coin_bound
    show N.High (N.exit t x) _
    refine High.down (j := till e.θ) ?_ (by unfold Turf.mid till; linarith only)
    rcases ht.2.eq_or_lt with rfl|lt
    · simpa [exit]
    obtain ⟨_, f, _, e⟩ := g.solo_exit lt g.till_level hx
    exact (f.1.slice_std (right_mem_Icc.mpr lt.le)).congr (e.mono Eq.symm)
  twist hx := (r.twist g hx).trans (Settled.of_ev <| (N.charge_at ℓ).mono fun e => by rw [e])
  free _ hab hb _ hs hd hx := Settled.of_ev (g.free_charge hab hb hs hd hx)
  source ht _ hx _ hu hz :=
    if e : _ then r.source ⟨ht.1, e⟩ hx hu hz
    else by
      rcases ht.2.eq_or_lt with rfl|e'
      · exact r.at_end g hx hu hz
      · contradiction

lemma zero [Booking] [EarningsAPI] (h : N.Ledger ℓ) (hb : booked N)
    (hx : N.Tall x (gallery e.θ)) :
    Evened N.poly (ℓ x) := by
  have endgame {y : Hy (State e.θ)} (hy : N.High y (gallery e.θ)) :
      Evened N.poly (coin ℓ y) :=
    Evened.cancel ((r.twist g
      (hy.down (by unfold till gallery; linarith only))).symm.even
        (EarningsAPI.zero hb (r.earnings g h) hy)) (N.poly.of_bound g.z_ge)
  exact N.weigh (endgame hx.re) (endgame hx.im)

end Returns
end Fee

end Theater

/-! ## Winding a compactly fed signal
We will test prices on time-wound signals. Make the summation linear
everywhere to avoid restricting the domain; values matter only on
signals compact in time.
-/

namespace Reel
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem sum_extension :
    ∃ S : (ℤ → E) →ₗ[ℝ] E, ∀ (f : ℤ → E) (d : Finset ℤ), (∀ i ∉ d, f i = 0) →
      S f = ∑ i ∈ d, f i := by
  let L : (ℤ →₀ E) →ₗ[ℝ] ℤ → E := Finsupp.lcoeFun
  obtain ⟨M, h⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  refine ⟨(Finsupp.lsum ℝ (fun _ => LinearMap.id)).comp M, fun f d g => ?_⟩
  have hp i := not_imp_comm.mp (g i)
  let a := Finsupp.onFinset d f hp
  have ha : M f = a := LinearMap.congr_fun h a
  rw [LinearMap.comp_apply, ha, Finsupp.lsum_apply]
  exact a.sum_of_support_subset (fun _ hi => hp _ (Finsupp.mem_support_iff.mp hi)) _
    (fun _ _ => rfl)

def wind (P : ℝ) (z : ℂ) : Cx (ℝ → E) →ₗ[ℂ] Cx (ℝ → E) where
  toFun f := Cx.ofLinear (LinearMap.pi fun t =>
    sum_extension.choose.comp (LinearMap.pi fun i =>
      (LinearMap.proj (t + i * P)).comp (z ^ (-i) • f).toLinear))
  map_add' x y := Cx.ext fun w => funext fun t => sum_extension.choose.map_add _ _
  map_smul' z x := Cx.ext fun w => funext fun t => by
    change sum_extension.choose (fun i => x (w * _ * z) _) = sum_extension.choose _
    exact congrArg _ (funext fun i => by rw [mul_right_comm]; rfl)

variable {P : ℝ} {z : ℂ} {f : Cx (ℝ → E)}

lemma read {t : ℝ} {d : Finset ℤ} (h : ∀ i ∉ d, ∀ w, f w (t + i * P) = 0) (w : ℂ) :
    wind P z f w t = ∑ i ∈ d, f (w * z ^ (-i)) (t + i * P) :=
  sum_extension.choose_spec _ _ (fun i hi => h i hi _)

def Framed (a b : ℝ) (f : Cx (ℝ → E)) : Prop :=
  ∀ t ∉ Ioo a b, ∀ w, f w t = 0

lemma slots {a b : ℝ} (hp : 0 < P) (q r : ℝ) :
    ∃ d : Finset ℤ, ∀ t ∈ Icc q r, ∀ i ∉ d, t + i * P ∉ Ioo a b := by
  obtain ⟨m, hm⟩ := exists_int_lt ((a-r)/P)
  obtain ⟨n, hn⟩ := exists_int_gt ((b-q)/P)
  refine ⟨Finset.Icc m n, fun t ht i hi hit => hi (Finset.mem_Icc.mpr ⟨?_,?_⟩)⟩
  · have l : (m:ℝ) ≤ i := hm.le.trans ((div_le_iff₀ hp).mpr
      (by linarith only [ht.2,hit.1]))
    exact_mod_cast l
  · have l : (i:ℝ) ≤ n := le_trans ((le_div_iff₀ hp).mpr (by linarith only [ht.1, hit.2])) hn.le
    exact_mod_cast l

lemma commute {g : Cx (ℝ → E)} {s : ℝ} (h : ∀ w t, g w t = f w (t + s)) (w : ℂ) (t : ℝ) :
    wind P z g w t = wind P z f w (t + s) := by
  apply congrArg sum_extension.choose
  funext i
  change g _ (t + _) = _
  rw [h, add_right_comm]; rfl

lemma twist {a b} (hp : 0 < P) (hz : z ≠ 0) (h : Framed a b f) (w : ℂ) (t : ℝ) :
    wind P z f w (t + P) = wind P z f (w * z) t := by
  obtain ⟨d, hd⟩ := slots (a := a) (b := b) hp (t+P) (t+P)
  have hs i hi := h _ (hd _ (mem_Icc.mpr ⟨le_rfl,le_rfl⟩) i hi)
  let l : ℤ ↪ ℤ := ⟨(· + 1), add_left_injective _⟩
  have hr i (hi : i ∉ d.map l) : ∀ w, f w (t + i * P) = 0 := by
    rw [show t + i * P = t + P + ((i-1 : ℤ) : ℝ) * P by push_cast; ring]
    exact hs _ (fun hx => hi <| Finset.mem_map.mpr ⟨_, hx, sub_add_cancel ..⟩)
  rw [read hs, read hr, Finset.sum_map]

  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show l i = i+1 from rfl,
    show t + ((i+1 : ℤ) : ℝ) * P = t + P + i * P by push_cast; ring,
    show -i = 1+ -(i+1) by omega, zpow_add₀ hz, zpow_one, ← mul_assoc]

/-- Winding through seams. -/
lemma read_seam {m n : ℤ} (hp : 0 < P) (h : Framed (m*P) (n*P) f)
    {t} (ht : t ∈ Icc 0 P) (w : ℂ) :
    wind P z f w t = ∑ i ∈ Finset.Ico m n, f (w * z ^ (-i)) (t + i * P) := by
  refine read (fun i hi => h _ (fun hit => hi (Finset.mem_Ico.mpr ⟨?_,?_⟩))) w
  · have hm : (m:ℝ) < i+1 := (mul_lt_mul_iff_left₀ hp).mp
      (by linarith only [hit.1, ht.2])
    exact Int.le_of_lt_add_one (by exact_mod_cast hm)
  · have hn : (i:ℝ) < n := (mul_lt_mul_iff_left₀ hp).mp
      (by linarith only [hit.2, ht.1])
    exact_mod_cast hn

lemma one (hp : 0 < P) (h : Framed 0 P f) {t} (ht : t ∈ Icc 0 P) (w : ℂ) :
    wind P z f w t = f w t := by
  rw [read_seam (m:=0) (n:=1) hp (by simpa using h) ht]
  rw [show Finset.Ico (0:ℤ) 1 = {0} by ext; simp; omega]; simp

end Reel

/-! ## From spectral duel to space-time price -/

open EAlg

abbrev Script := V 4 → Ten ℝ

def ink : Ten ℝ →L[ℝ] Ten ℂ :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

def tint (L : ℂ →L[ℝ] ℝ) : Ten ℂ →L[ℝ] Ten ℝ :=
  .pi fun i => L.comp (.proj i)

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : Hy (V 4 → E)} {S : Set (V 4)} {ω : Scale} {m : ℕ}

lemma Fits.tinted (h : Fits u S) (L : E →L[ℝ] F) : Fits (L ∘ u) S :=
  h.of_subset (.of_forall fun hx => tsupport_comp_subset (g := L) (map_zero L) u hx)

lemma Reg.tinted (h : Reg ω m u S) (L : E →L[ℝ] F) : Reg ω m (L ∘ u) S :=
  fun y hy => (h y hy).map L

lemma Slow.tinted (h : Slow ω u S) (L : E →L[ℝ] F) : Slow ω (L ∘ u) S :=
  fun y hy k => (h y hy k).map L
end

section
variable {ω : Scale} {v : Hy (Price SymIx)} {f : Hy (Signal SymIx)}

lemma inks (g : Signal SymIx) :
    (ink ∘ tint Complex.reCLM ∘ g) + Complex.I • (ink ∘ tint Complex.imCLM ∘ g) = g := by
  funext x i
  change ↑(g x i).re + Complex.I * ↑(g x i).im = _
  rw [mul_comm, Complex.re_add_im]

lemma Cheap.of_tint
    (h : ∀ L, Cheap ω v (ink ∘ tint L ∘ f)) :
    Cheap ω v f :=
  ((h _).add ((h _).smul (.const _))).congr (.of_forall (inks f))

lemma bound_of_tint (h : ∀ L, ‖v (ink ∘ tint L ∘ f)‖ ≲[b] 1) : ‖v f‖ ≲[b] 1 := by
  have l : Ev (‖v f‖ ≤ ‖v (ink ∘ tint Complex.reCLM ∘ f)‖ +
      ‖v (ink ∘ tint Complex.imCLM ∘ f)‖) := .of_forall <| by
    intro
    nth_rw 1 [← inks f]
    rw [map_add, map_smul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
  ugrow [l, h Complex.reCLM, h Complex.imCLM]
end

/-- Confined to a standard open time interval. -/
def Window {E : Type*} [Zero E] (u : Hy (V 4 → E)) (a z : ℝ) : Prop :=
  Fits u {x | x 0 ∈ Ioo a z}

section
variable {E : Type*} [Zero E] {u : Hy (V 4 → E)} {S : Set (V 4)} {a z : ℝ}

lemma Window.widen (h : Window u a z) {a' z' : ℝ} (ha : a' ≤ a) (hz : z ≤ z') :
    Window u a' z' :=
  h.mono fun _ hx => Ioo_subset_Ioo ha hz hx

lemma Window.actual (h : Window u a z) :
    Ev (tsupport u ⊆ {x | x 0 ∈ Ioo a z}) :=
  h.open (isOpen_Ioo.preimage (continuous_apply 0))

lemma Fits.window (h : Fits u S) :
    ∃ a z : ℝ, Window u a z := by
  have k := h.compact.image (continuous_apply 0)
  obtain ⟨a, ha⟩ := k.bddBelow
  obtain ⟨z, hz⟩ := k.bddAbove
  obtain ⟨a', ha'⟩ := exists_lt a
  obtain ⟨z', hz'⟩ := exists_gt z
  exact ⟨a', z', h.shades.mono fun _ hx =>
    ⟨ha'.trans_le (ha (mem_image_of_mem _ hx)), (hz (mem_image_of_mem _ hx)).trans_lt hz'⟩⟩

end

/-- Uncurry and view as a pair of real fields. -/
def castCrew : Signal SymIx →ₗ[ℂ] Cx (Ground (Ten ℝ)) where
  toFun f := Cx.ofLinear {
    toFun w t x i := (w * f (tx t x) i).re
    map_add' u v := by funext t x i; rw [add_mul]; rfl
    map_smul' a w := by funext t x i; rw [smul_mul_assoc, Complex.smul_re]; rfl }
  map_add' f g := Cx.ext fun w => by
    funext t x i
    change (w * (f (tx t x) i + g (tx t x) i)).re = _
    rw [mul_add]; rfl
  map_smul' z f := Cx.ext fun w => by
    funext t x i
    change (w * (z * f (tx t x) i)).re = _
    rw [← mul_assoc]; rfl

lemma castCrew_ink (f : Script) :
    castCrew (ink ∘ f) = Cx.single (fun t x => f (tx t x)) :=
  Cx.ext fun w => by
    funext t x i
    rw [Cx.single_apply]
    change (w * ↑(f (tx t x) i)).re = w.re * f (tx t x) i
    simp

lemma Window.framed {f : Hy (Signal SymIx)} {a z : ℝ} (h : Window f a z) :
    Ev (Reel.Framed a z (castCrew f)) := by
  filter_upwards [h.actual] with j hf t ht w
  funext x i
  change (w * f (tx t x) i).re = 0
  have hx : tx t x ∉ tsupport f := fun hx => ht (hf hx)
  rw [image_eq_zero_of_notMem_tsupport hx, Pi.zero_apply, mul_zero]; rfl

namespace Theater
variable {e : Cal.Env} (N : Theater e)

abbrev ReelMap : Hy (Cx (Ground (Ten ℝ)) →ₗ[ℂ] Cx (Ground (Ten ℝ))) :=
  Reel.wind N.P N.z

variable [Tracks] (ℓ : Hy (Cash e.θ))

/-- Kick price on one slab. -/
def bid : Hy (Cx (Ground (Ten ℝ)) →ₗ[ℂ] ℂ) :=
  ℓ.comp (Cx.map (N.τ.kick.comp Drive.accel))

/-- Spacetime price. -/
def price : Hy (Price SymIx) :=
  (N.bid ℓ).comp (N.ReelMap.comp castCrew)

lemma bid_single [UIdx] (f) :
    N.bid ℓ (Cx.single f) = coin ℓ (N.τ.kick (Drive.accel f)) := by
  rw [bid, LinearMap.comp_apply, map_single]; rfl

variable {N ℓ}
namespace Stage
variable [Cusp.Engine] (g : N.Stage)
include g

lemma echo : Echo (N.price ℓ) N.z (tx N.P 0) := by
  intro f hf
  obtain ⟨a, z, h⟩ := hf.window
  filter_upwards [g.z_ne, h.framed] with j hz hf
  change N.bid ℓ _ = N.z • N.bid ℓ _
  rw [← map_smul]
  refine congrArg _ (Cx.ext fun w => funext fun t =>
    (Reel.commute ?_ w t).trans (Reel.twist g.pos hz hf w t))
  intro w t
  funext x i
  change (w * f (tx t x + tx N.P 0) i).re = _
  rw [← tx_add, add_zero]; rfl

variable [StateAPI] [LawAPI] [Take.LawMajor]

lemma bid_eq {a d : Hy (Cx (Ground (Ten ℝ)))}
    (h : Ev (∀ w, ∀ t ∈ N.interval, EqOn (a w t) (d w t) Ha.ki)) :
    Ev (N.bid ℓ a = N.bid ℓ d) := by
  filter_upwards [h, g.period, g.basic, g.ready] with i h e hb hv
  apply congrArg ℓ (Cx.ext _)
  intro w
  change N.τ.kick (Drive.accel (a w)) = N.τ.kick (Drive.accel (d w))
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine Take.kick_accel_germ hb hv fun t ht _ hx => sub_eq_zero.mpr ?_
  exact h w t (by rwa [interval, ← e]) hx

end Stage

/-! ## Work -/

/-- Level to work at. -/
def wage (θ : Turf) : ℝ := θ.S + 300

abbrev Drum (N : Theater e) (T : Set ℝ) (j : ℝ) (f : Hy (Ground (Ten ℝ))) : Prop :=
  f ≲g[N.poly, DrumForce e.θ j T] 1

variable (N)

/-- Pure acceleration, free flow with estimates. -/
structure Effort (T : Set ℝ) (s : Hy (Song e.θ)) (j : ℝ := wage e.θ) : Prop where
  funded : N.Funded false T j s
  pure : Ev (s.drive = Drive.accel s.force)

/-- Producing a given force, in the chamber. -/
def Reads (T : Set ℝ) (s : Hy (Song e.θ)) (f : Hy Script) : Prop :=
  Ev (∀ t ∈ T, ∀ x ∈ Ha.ki, s.force t x = f (tx t x))

/-- Producing a given force, from zero data. -/
structure Launches (a z : ℝ) (f : Hy Script) (s : Hy (Song e.θ)) (j : ℝ := wage e.θ) : Prop where
  work : N.Effort (Icc a z) s j
  reads : Reads (Icc a z) s f
  start : Ev (N.τ.slice a s = 0)

/-- Hypotheses coming from the laser expansion (plus exterior decay). -/
structure Trade (ℓ : Hy (Cash e.θ)) : Prop where
  seam {s : Hy (Song e.θ)} (h : N.Effort N.interval s) :
    coin ℓ (N.τ.kick s.drive) ≈ᶜ[N.poly]
      coin ℓ (N.τ.slice N.P s) - N.z * coin ℓ (N.τ.slice 0 s)
  soft {f : Hy Script} (hs : Fits f N.region) (hf : Slow N.ω f N.region)
    (hc : Ev (ContDiff ℝ (↑(⊤ : ℕ∞)) f)) : Cheap N.ω (N.price ℓ) (ink ∘ f)

variable {N} {T U : Set ℝ} {j k a z : ℝ} {s : Hy (Song e.θ)} {f : Hy Script}

omit [Tracks] in
lemma Drum.shift {u : Hy (Ground (Ten ℝ))} {r : ℝ}
    (h : N.Drum T j u) (ht : MapsTo (· + r) U T) :
    N.Drum U j (fun t => u (t+r)) := by
  refine h.map (.of_forall fun _ h => ⟨Gauge.cube_translate h.1 ht, ?_⟩)
  refine Gauge.cube_congr (Gauge.cube_translate h.2 (a := tx r 0)
    (fun _ hx => ht hx)) (fun x _ => ?_)
  change u (x 0 + r) (sp _) = u _ (sp x)
  rw [sp_add, sp_tx, add_zero]

namespace Effort

lemma zero [StateAPI] : N.Effort T 0 j := by
  refine ⟨⟨.of_forall .free, .of_forall (Submodule.zero_mem _), ?_, ?_, ?_⟩,
    .of_forall (by intro; simp [Song.force])⟩
  · simp only [map_zero]; exact .zero
  · simp only [map_zero]; exact Body.volume_valid.evValid.zero
  · intro _ _; simp only [map_zero]; exact High.zero

lemma of_solo (h : N.Solo T j s) : N.Effort T s j :=
  ⟨h.1, h.2.mono fun e => by rw [Song.force, e, map_zero, map_zero]⟩

lemma rates (h : N.Effort T s j) : Ev (s.rates = 0) :=
  h.pure.mono fun e => congrArg Drive.rates e

lemma tape (h : N.Effort T s j) : Ev (s.tape = 0) :=
  h.pure.mono fun e => congrArg Drive.tape e

lemma drum (h : N.Effort T s j) : N.Drum T j s.force := h.funded.cost.force

lemma slice (h : N.Effort T s j) {t} (ht : t ∈ T) : N.High (N.τ.slice t s) j :=
  h.funded.slice_std ht

lemma down [StateAPI] (h : N.Effort T s j) (le : k ≤ j) : N.Effort T s k :=
  ⟨h.funded.down le, h.pure⟩

lemma mono [Cusp.Engine] (h : N.Effort T s j) (g : N.Stage) (hu : U ⊆ T) :
    N.Effort U s j :=
  ⟨h.funded.restrict g.ready hu (.of_forall .free), h.pure⟩

lemma smul [StateAPI] (h : N.Effort T s j) {c : Hy ℝ} (hc : c ≲[N.poly] 1) :
    N.Effort T (c • s) j :=
  ⟨h.funded.smul hc, h.pure.mono fun e => by
    unfold Song.force
    rw [map_smul, map_smul, map_smul, e]; rfl⟩

lemma accel (funded : N.Funded false T j s) {d : Hy (Ground (Ten ℝ))}
    (e : Ev (s.drive = Drive.accel d)) : N.Effort T s j :=
  ⟨funded, e.mono fun e => by rw [Song.force, e]; rfl⟩

lemma shift [Cusp.Engine] [StateAPI] [Take.LawMajor] (h : N.Effort T s j) (g : N.Stage)
    (hj : e.θ.Level e.θ.roof j) {n : ℤ} (haz : a < z)
    (ht : MapsTo (· + (n * N.P)) (Icc a z) T) :
    N.Effort (Icc a z) (Song.shift N.P n s) j ∧
      Ev (∀ t ∈ Icc a z, N.τ.slice t (Song.shift N.P n s) = N.τ.slice (t + n*N.P) s) := by
  have sub : Icc (a+n*N.P) (z+n*N.P) ⊆ T := fun t ht' =>
    sub_add_cancel t _ ▸ ht (show t - n*N.P ∈ Icc a z from
      ⟨le_sub_iff_add_le.mpr ht'.1, sub_le_iff_le_add.mpr ht'.2⟩)
  have hs : Ev (N.τ.FlowOn false (Icc a z) (Song.shift N.P n s) ∧
      ∀ t ∈ Icc a z, N.τ.slice t (Song.shift N.P n s) = N.τ.slice (t + n*N.P) s) := by
    filter_upwards [(h.mono g sub).funded.flow, h.funded.spool,
      g.period, g.basic] with i e sp p b
    rw [← p] at e ⊢
    exact ⟨Take.LawMajor.shift b haz .free e,
      fun _ => Take.LawMajor.slice_shift b haz .free e sp⟩
  have d : Ev ((Song.shift N.P n s).drive = Drive.accel (fun t => s.force (t+n*N.P))) :=
    h.pure.mono fun e => congrArg (Drive.shift N.P n) e
  have ha : a ∈ Icc a z := left_mem_Icc.mpr haz.le
  exact ⟨accel (g.priced.fund haz (.of_forall .free) hj (hs.mono And.left)
    (.congr (.accel (h.drum.shift ht)) (d.mono Eq.symm))
    ((h.slice (ht ha)).congr (hs.mono fun e => (e.2 _ ha).symm))) d, hs.mono And.right⟩

end Effort

omit [Tracks] in
lemma telescopes {m n : ℤ} (y r : Hy (ℤ → ℂ)) (hmn : m ≤ n)
    (h : ∀ i ∈ Finset.Ico m n, r i ≈ᶜ[b] y (i+1) - y i) :
    (∑ i ∈ Finset.Ico m n, r i) ≈ᶜ[b] y n - y m := by
  induction n, hmn using Int.leInduction with
  | base => exact Settled.of_ev (.of_forall (by intro; simp))
  | succ n hmn ih =>
    rw [show Finset.Ico m (n+1) = insert n (Finset.Ico m n) by ext; simp; omega]
    simp only [Finset.sum_insert (show n ∉ Finset.Ico m n from by simp)]
    have p := ih (fun i hi => h i (Finset.Ico_subset_Ico le_rfl (by omega) hi))
    simpa using (h n (Finset.mem_Ico.mpr ⟨hmn, by omega⟩)).add p

variable [Cusp.Engine] {m n i : ℤ}

abbrev mark (N : Theater e) (n : ℤ) := n * N.P

def deposit (N : Theater e) (ℓ : Hy (Cash e.θ)) (s : Hy (Song e.θ)) : Hy (ℤ → ℂ) :=
  fun i => N.z ^ (1-i) * coin ℓ (N.τ.slice (N.mark i) s)

namespace Stage
variable (g : N.Stage)
include g

lemma mark_mono : StrictMono N.mark :=
  fun _ _ hi => mul_lt_mul_of_pos_right (Int.cast_lt.mpr hi) g.pos

lemma expand (a z : ℝ) : ∃ m n, m < n ∧ N.mark m ≤ a ∧ z ≤ N.mark n := by
  obtain ⟨m, hm⟩ := exists_int_lt (min a z / N.P)
  obtain ⟨n, hn⟩ := exists_int_gt (z / N.P)
  obtain ⟨h,h'⟩ := lt_min_iff.mp ((lt_div_iff₀ g.pos).mp hm)
  have k := (div_lt_iff₀ g.pos).mp hn
  exact ⟨m,n,g.mark_mono.lt_iff_lt.mp (h'.trans k),h.le,k.le⟩

lemma window_marks {E : Type*} [Zero E] {u : Hy (V 4 → E)} {S : Set (V 4)}
    (h : Fits u S) : ∃ m n, m < n ∧ Window u (N.mark m) (N.mark n) :=
  let ⟨a,z,w⟩ := h.window
  let ⟨m,n,x,y,z⟩ := g.expand a z
  ⟨m,n,x,w.widen y z⟩

lemma at_seam (hi : i ∈ Finset.Ico m n) :
    MapsTo (· + (i*N.P)) N.interval (Icc (N.mark m) (N.mark n)) := by
  obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
  intro t ht
  have a := g.mark_mono.monotone l
  have z := g.mark_mono.monotone (show i+1 ≤ n by omega)
  unfold mark at *
  push_cast at z
  exact ⟨by linarith only [a,ht.1], by linarith only [z,ht.2]⟩

lemma wage_level : e.θ.Level e.θ.roof (wage e.θ) := by
  unfold Turf.Level wage; upar at g.valid.tower

lemma zpow_bound (i : ℤ) : ‖N.z ^ i‖ ≲ 1 := by
  simp only [norm_zpow]
  rcases i with k|k
  · exact (by simpa using g.z_upper.pow k)
  · change (‖N.z‖ ^ (k+1))⁻¹ ≲ 1
    have h := g.z_ge.pow (k+1)
    simp only [one_pow] at h
    ugrow [h]

lemma zpow_ge (i : ℤ) : 1 ≲ ‖N.z ^ i‖ := by
  have h := g.zpow_bound (-i)
  simp only [zpow_neg, norm_inv] at h
  ugrow [h, g.z_ne.mono (fun e => norm_pos_iff.mpr (zpow_ne_zero i e))]

end Stage

variable [StateAPI] [Take.LawMajor]

def due (N : Theater e) (ℓ : Hy (Cash e.θ)) (s : Hy (Song e.θ)) : Hy (ℤ → ℂ) :=
  fun i => N.z ^ (-i) * coin ℓ (N.τ.kick (Song.shift N.P i s).drive)

lemma Stage.price_reads [LawAPI] (g : N.Stage)
    (w : Window f (N.mark m) (N.mark n))
    (h : N.Effort (Icc (N.mark m) (N.mark n)) s)
    (d : Reads (Icc (N.mark m) (N.mark n)) s f) :
    Ev (N.price ℓ (ink ∘ f) = ∑ i ∈ Finset.Ico m n, N.due ℓ s i) := by
  let c : Hy (Cx (Ground (Ten ℝ))) :=
    ∑ i ∈ Finset.Ico m n, N.z ^ (-i) • Cx.single (fun t => s.force (t + i*N.P))
  have he : Ev (N.price ℓ (ink ∘ f) = N.bid ℓ c) := by
    apply g.bid_eq
    filter_upwards [Window.framed (w.tinted ink), d] with j win d u t ht x hx
    rw [LinearMap.comp_apply, ReelMap, Reel.read_seam g.pos win ht, castCrew_ink]
    unfold c
    rw [Cx.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Cx.smul_apply, Cx.single_apply, Cx.single_apply]
    exact congrArg ((u * N.z ^ (-i)).re • ·) (d _ (g.at_seam hi ht) x hx).symm
  filter_upwards [he, h.pure] with j he e
  rw [he]; unfold c due
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, bid_single, Song.drive_shift, e, Drive.shift_accel, smul_eq_mul]

namespace Trade
variable (t : N.Trade ℓ) (g : N.Stage)
include t g

lemma cycle (h : N.Effort (Icc (N.mark m) (N.mark n)) s)
    (hi : i ∈ Finset.Ico m n) :
    N.due ℓ s i ≈ᶜ[N.poly] N.deposit ℓ s (i+1) - N.deposit ℓ s i := by
  obtain ⟨hs, e⟩ := h.shift g g.wage_level g.pos (g.at_seam hi)
  refine ((t.seam hs).mul (N.poly.of_bound (g.zpow_bound (-i)))).trans (.of_ev ?_)
  filter_upwards [e, g.z_ne] with j e ne
  unfold deposit mark
  rw [e _ (left_mem_Icc.mpr g.pos.le), e _ (right_mem_Icc.mpr g.pos.le), zero_add,
    Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm N.P,
    show 1 - (i+1) = -i by omega, show 1 - i = -i + 1 by omega,
    zpow_add_one₀ ne, mul_sub, mul_assoc]

lemma balance (hmn : m ≤ n) (h : N.Effort (Icc (N.mark m) (N.mark n)) s) :
    (∑ i ∈ Finset.Ico m n, N.due ℓ s i) ≈ᶜ[N.poly] N.deposit ℓ s n - N.deposit ℓ s m :=
  telescopes _ _ hmn fun _ => t.cycle g h

variable [LawAPI]

lemma work (hmn : m ≤ n) (w : Window f (N.mark m) (N.mark n))
    (h : N.Launches (N.mark m) (N.mark n) f s) :
    N.price ℓ (ink ∘ f) ≈ᶜ[N.poly] N.deposit ℓ s n := by
  refine (Settled.of_ev (g.price_reads w h.work h.reads)).trans <|
    (t.balance g hmn h.work).trans (.of_ev (h.start.mono fun e => ?_))
  rw [deposit, deposit, e, map_zero, mul_zero, sub_zero]

lemma cheap_iff (hmn : m ≤ n) (w : Window f (N.mark m) (N.mark n))
    (h : N.Launches (N.mark m) (N.mark n) f s) :
    Cheap N.ω (N.price ℓ) (ink ∘ f) ↔
      Evened N.poly (coin ℓ (N.τ.slice (N.mark n) s)) :=
  let c := t.work g hmn w h
  ⟨fun a => Evened.cancel (c.symm.even a) (N.poly.of_bound (g.zpow_ge _)),
    fun a => c.even (a.mul (N.poly.of_bound (g.zpow_bound _)))⟩

lemma first (w : Window f 0 N.P) (h : N.Launches 0 N.P f s) :
    Cheap N.ω (N.price ℓ) (ink ∘ f) ↔
      Evened N.poly (coin ℓ (N.τ.slice N.P s)) := by
  simpa [mark] using t.cheap_iff g (m := 0) (n := 1) (f := f) (s := s)
    (by decide) (by simpa [mark]) (by simpa [mark])

end Trade

/-! ## Consequences -/

omit [Cusp.Engine] [Tracks] [StateAPI] [Take.LawMajor] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.Settled.bounded {x y : Hy ℂ}
    (h : x ≈ᶜ[b] y) (k : ‖y‖ ≲[b] 1) : ‖x‖ ≲[b] 1 := by
  unfold Settled Evened at h
  ugrow [h, k, show Ev (‖x‖ ≤ ‖x - y‖ + ‖y‖) from .of_forall <|
    by intro; simpa using norm_add_le (x-y) y]

def Launchpad (N : Theater e) : Prop :=
  ∀ {f : Hy Script}, Fits f N.region → Reg N.ω N.pitch.m f N.region →
    ∀ {a z}, a < z → ∃ s : Hy (Song e.θ), N.Launches a z f s

namespace Trade
variable (t : N.Trade ℓ)
include t

omit [Cusp.Engine] [StateAPI] [Take.LawMajor] in
lemma soft_complex (f : Hy (Signal SymIx)) (hs : Fits f N.region)
    (hf : Slow N.ω f N.region) (hc : Ev (ContDiff ℝ (↑(⊤ : ℕ∞)) f)) :
    Cheap N.ω (N.price ℓ) f :=
  .of_tint fun _ => t.soft (hs.tinted _) (hf.tinted _)
    (hc.mono fun e => (tint _).contDiff.comp e)

omit [Cusp.Engine] [Take.LawMajor] in
lemma solo (h : N.Solo N.interval (till e.θ) s) :
    coin ℓ (N.τ.slice N.P s) ≈ᶜ[N.poly] N.z * coin ℓ (N.τ.slice 0 s) :=
  (t.seam ((Effort.of_solo h).down (by unfold till wage; linarith only))).symm.even
    (Evened.zero.congr (h.2.mono fun e => by rw [e, map_zero, map_zero]))

variable (g : N.Stage)
include g

lemma sound [LawAPI] (l : N.Ledger ℓ) (pad : N.Launchpad) :
    Sound N.ω (N.price ℓ) N.pitch.m N.region := by
  intro f hs hf
  apply bound_of_tint
  intro L
  obtain ⟨m,n,lt,w⟩ := g.window_marks (hs.tinted (tint L))
  obtain ⟨s,h⟩ := pad (hs.tinted (tint L)) (hf.tinted _) (g.mark_mono lt)
  apply (t.work g lt.le w h).bounded
  unfold deposit
  simp only [norm_mul]
  have u := l.coin_bound ((h.work.slice (right_mem_Icc.mpr (g.mark_mono lt).le)).down
    (by unfold Turf.mid wage; linarith only))
  ugrow [u, N.poly.of_bound (g.zpow_bound (1-n))]

lemma carried (hmn : m ≤ n) (h : N.Solo (Icc (N.mark m) (N.mark n)) (wage e.θ) s) :
    N.deposit ℓ s m ≈ᶜ[N.poly] N.deposit ℓ s n :=
  Settled.symm <| (t.balance g hmn (.of_solo h)).symm.even <|
    Evened.zero.congr (h.2.mono fun e => by simp [due, e])

lemma collect (ha : a < N.P) (hn : 1 ≤ n)
    (h : N.Solo (Icc a (N.mark n)) (wage e.θ) s)
    {x : Hy (State e.θ)} (hx : Ev (N.τ.slice a s = x))
    (hz : Evened N.poly (coin ℓ (N.τ.slice (N.mark n) s))) :
    Evened N.poly (N.charge ℓ a x) := by
  have one : N.mark 1 = N.P := by simp [mark]
  apply Evened.congr _ ((g.solo_charge ha g.wage_level ⟨h.1.restrict g.ready
    (Icc_subset_Icc_right (one ▸ g.mark_mono.monotone hn)) (.of_forall .free), h.2⟩ hx).mono
    Eq.symm)
  have c := t.carried g hn ⟨h.1.restrict g.ready
    (Icc_subset_Icc_left (one.symm ▸ ha.le)) (.of_forall .free), h.2⟩
  simpa [deposit, one] using c.even (hz.mul (N.poly.of_bound (g.zpow_bound _)))

end Trade

/-! ## The endgame -/

abbrev Drowned (N : Theater e) (ℓ : Hy (Cash e.θ)) :=
  Safe N.ω (N.price ℓ) (N.pitch.m+200) N.region

omit [Cusp.Engine] [StateAPI] [Take.LawMajor] in
lemma Drowned.test (h : N.Drowned ℓ) (hs : Fits f N.region)
    (hf : Reg N.ω (N.pitch.m+200) f N.region) : Cheap N.ω (N.price ℓ) (ink ∘ f) :=
  h _ (hs.tinted _) (hf.tinted _)

end Theater
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual
