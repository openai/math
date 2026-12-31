module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDetection
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open scoped SmoothBranching.FilterAll SmoothBranching.RealArith

/-!
# Duality and seam resolution

The seam equation has a small loss. To solve it we use an auxiliary
system with **no** loss; cf. Hm3.1 and Hm4.1–2. If `A = H + J` is the
seam operator, `H` the fast-decaying part and `J` smoothing, we first
invert `z - H`. Write `G` for this inverse; it is where we take the small
loss. Then it suffices to get surjectivity with controls for `1 - J G`
(just as one might use `1 - G J`).

* For this no-loss system we reduce polynomial-cost control to testing
  approximate dual annihilators (`Gauge.lifts_of_dual`).
* The hypothesis is a weaker such test on the original seam, at a
  possibly different (negligibly close) station. It suffices; in
  particular, smoothing to the gallery is enough.
* Controls may be page-based, column-based, or absent. In all cases
  we use a linear map from a Banach space of knobs to drives (a route).
  It is enough to approximate the controls by this route.

We keep the required resolvent properties separate as `ThawAPI`.

This file also supplies estimates on the songs obtained
after solving. These include a principal field comparison and, in the
forced setting, the upgrade `Loaded` to `Powered`. Those are slab
estimates + globalization, independent of duality.

Finally, we deduce the transfer and detuning results.
See `solved`, `power` and the implementation of `SolverAPI`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace Branching.Stab.Laser.Solving
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

section Resolution

variable {θ : Turf}

lemma long_cost (θ : Turf) (p : Page) :
    Weyl.size (θ.S ^ 4) (Page.long θ p) ≤ Weyl.size (fret θ) p := by
  have one (p : Page) (j : ℕ) :
      Weyl.size j (Weyl.D1 0 p) ≤ Weyl.size (j+1) p := by
    refine Weyl.size_le (Weyl.size_nonneg ..) fun i hi n hn x => ?_
    have hs : ContDiff ℝ n (fderiv ℝ p) := (p.smooth (n+1)).fderiv_right (by simp)
    rw [funext (Weyl.D1_apply 0 p)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_clm_apply_const hs.contDiffAt le_rfl) (by positivity)) ?_
    rw [Pi.norm_single, norm_one, one_mul, norm_iteratedFDeriv_fderiv]
    exact Weyl.le_size (by omega) (by omega) p x
  have all (p : Page) (n : ℕ) :
      Weyl.size (θ.S ^ 4) (Weyl.Dv n p) ≤ Weyl.size (θ.S ^ 4 + n) p := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      rw [Weyl.Dv_add, Weyl.Dv_one]
      exact (ih _).trans (one p _)
  have h : θ.S ^ 4 ≤ θ.S ^ 200 := by
    rcases Nat.eq_zero_or_pos θ.S with h|h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by decide)
  exact (all p _).trans (Weyl.size_mono (by unfold fret; omega) _)

/-! ## Sending controls -/

abbrev key : Gauge Codec.X := .ofNorm
abbrev harp : Gauge (Cx U) := Gauge.ofNorm.cx
abbrev screen (θ : Turf) (R : ℝ) := Page.ink (fret θ) R

lemma keyV : EvValid key := Gauge.ofNorm_valid.evValid

lemma harpV : EvValid (harp (U := U)) := Gauge.ofNorm_valid.evValid.cx

variable {P R : ℝ} {k : Hy Cord}

lemma screenV : EvValid (screen θ R) := (Page.ink_valid ..).evValid

def send (θ : Turf) (z : ℂ) : Cx Page →ₗ[ℂ] Cx Drive :=
  (Drive.wind z).comp (Cx.map (Page.long θ).toLinearMap)

lemma long_ball {p : Page} {M : ℝ} (hp : screen θ R p M) :
    Page.ink (θ.S ^ 4) R (Page.long θ p) M :=
  ⟨hp.1.long _, (long_cost ..).trans hp.2⟩

lemma send_ball {p : Cx Page} {M : ℝ} {z : ℂ} {j : ℝ} {T : Set ℝ}
    (hz : ‖z‖ = 1) (hp : (screen θ R).cx p M) :
    (volume θ P j T R θ.gain).cx (send θ z p) M := by
  refine volume_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [send, LinearMap.comp_apply, Drive.wind_apply]
  refine volume_signal (fun n => (Page.ink_valid ..).mono
    (long_ball (Gauge.cx_apply hp (w * z ^ n))) ?_)
  rw [norm_mul, norm_zpow, hz, one_zpow, mul_one]
  apply mul_le_mul_of_nonneg_left _ ((Page.ink_valid ..).cx.nonneg hp)
  exact hw.trans (Real.one_le_exp_iff.mpr (mul_nonneg θ.gain_nonneg (abs_nonneg _)))

local notation "pp" => pulse.poly
variable {p : Hy (Cx Page)}

lemma wide_bound (hp : Wide R p) (hR : 0 < R) :
    p ≲g[pp, (screen θ (R+1)).cx] 1 := by
  refine (hp.page (fret θ)).map ?_
  filter_upwards [hp.box] with i h
  intro M hM
  rw [(Page.gauge_valid _).cx_unit_iff] at hM
  refine (Page.ink_valid ..).cx_unit_iff.mpr fun w hw => ⟨?_, hM w hw⟩
  exact Page.In.mono ((h w).trans inter_subset_left) hR (le_add_of_nonneg_right zero_le_one)

lemma chord_cost (hk : Chord θ R k) :
    (fun x => k x) ≲g[pp, key.op (screen θ (R+1))] 1 := by
  refine keyV.op_poly screenV k fun x hx => ?_
  exact (hk.cost x (gbound_ofNorm_iff.mp hx)).map
    (filter_all _ => fun _ h => ⟨((¡(hk.box)) x).trans inter_subset_left, h⟩)

lemma chord_approx (hk : Chord θ R k) (hp : Wide R p) (hR : 0 < R) :
    ∃ u : Hy (Cx Codec.X), u ≲g[pp, harp] 1 ∧
      p - Cx.map k u ≺₀g[pp, (screen θ (R+1)).cx] 1 := by
  have pageV (n) := (Page.gauge_valid n).evValid
  obtain ⟨x, hx, ex⟩ := hk.approx p.re (hp.box.mono fun h => h _)
    (fun n => (pageV n).cx_re (hp.page n))
  obtain ⟨y, hy, ey⟩ := hk.approx p.im (hp.box.mono fun h => h _)
    (fun n => (pageV n).cx_im (hp.page n))
  refine ⟨Cx.pair x y, keyV.cx_pair (gbound_ofNorm_iff.mpr hx) (gbound_ofNorm_iff.mpr hy), ?_⟩
  have h : p - Cx.map k (Cx.pair x y) ≺₀g[pp, (Page.gauge (fret θ)).cx] 1 := by
    apply (pageV _).cx_iff.mpr
    simpa [Cx.re, Cx.im, Cx.pair_apply] using And.intro ex ey
  refine h.map ?_
  filter_upwards [hp.box, hk.box] with i hp hk
  intro M hM
  rw [(Page.gauge_valid _).cx_unit_iff] at hM
  refine (Page.ink_valid ..).cx_unit_iff.mpr fun w hw => ⟨?_, hM w hw⟩
  apply Page.In.sub
  · exact Page.In.mono ((hp w).trans inter_subset_left) hR (le_add_of_nonneg_right zero_le_one)
  · exact (hk _).trans inter_subset_left

/-! ## Lifting estimates to the complexification -/

abbrev Booth (θ : Turf) := Cx (State θ)
abbrev stall [Tracks] (θ : Turf) (j : ℝ) := (stGauge θ j).cx

variable {j j' : ℝ} {z : Hy ℂ}
variable {Q : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}

lemma send_cost {P : Hy ℝ} {T : Hy (Set ℝ)}
    (hz : Ev (‖z‖ = 1)) (hp : GBound Q (screen θ R).cx p r) :
    GBound Q (volume θ P j T R θ.gain).cx (send θ z p) r :=
  hp.map (hz.mono fun hz _ => send_ball hz)

lemma chord_cx [GRel Q pp] (hk : Chord θ R k) {u : Hy (Cx Codec.X)}
    (hu : GBound Q harp u r) :
    GBound Q (screen θ (R+1)).cx (Cx.map k u) r := by
  simpa only [one_mul] using
    (keyV.cx_op screenV k (chord_cost hk)).apply_right hu

variable {s t : Hy (Take θ)}

abbrev hall (θ : Turf) (P j R : ℝ) := volume θ P j (wide P) (R+1) θ.gain

variable {d : Hy (Cx Drive)}

lemma hallV : EvValid (hall θ P j R) := volume_valid.evValid

lemma hall_down (hd : GBound Q (hall θ P j R).cx d r) (h : j' ≤ j) :
    GBound Q (hall θ P j' R).cx d r :=
  hd.map (.of_forall fun _ hb => ⟨hb.1, fun _ _ hw => volume_down (hb.2 hw) h⟩)

lemma volV {T : Hy (Set ℝ)} : EvValid (t.vol j T R) := Ev.of_forall volume_valid

lemma hall_sub (ht : Ev (t.P = P)) (pos : 0 < P)
    (hd : GBound Q (hall θ P j R).cx d r) :
    GBound Q (t.vol j t.slab (R+1)).cx d r := by
  refine hd.map ?_
  filter_upwards [ht] with i h
  intro M hb
  unfold Take.vol Take.slab
  rw [h]
  have sub : Icc 0 P ⊆ wide P := Icc_subset_Icc (by rarith [pos]) (by rarith [pos])
  exact ⟨hb.1, fun _ _ hw => volume_restrict (hb.2 hw) sub⟩

def Pitch (P : ℝ) (z : ℂ) (d : Cx Drive) : Prop :=
  ∀ n : ℤ, Cx.map (Drive.shift P n) d = z^n • d

lemma Pitch.add {z : ℂ} {d d' : Cx Drive} (h : Pitch P z d) (h' : Pitch P z d') :
    Pitch P z (d+d') := fun n => by rw [map_add, h n, h' n, smul_add]

lemma pitch_send {z : ℂ} (hz : ‖z‖ = 1) (p : Cx Page) :
    Pitch P z (send θ z p) := by
  rw [send, LinearMap.comp_apply]
  exact fun n => Drive.shift_wind (norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)) P n _

variable [Tracks] {x : Hy (Booth θ)}

section

variable [StateAPI]

lemma stV : EvValid (stGauge θ j) := st_valid.evValid

lemma stallV : EvValid (stall θ j) := stV.cx

lemma stall_down (hx : GBound Q (stall θ j) x r) (h : j' ≤ j) :
    GBound Q (stall θ j') x r :=
  hx.map (.of_forall fun _ hb => ⟨hb.1, fun _ _ hw => st_down (hb.2 hw) h⟩)

lemma A_cost [GRel Q pp] (ht : Take.Priced pp P t θ.roof) (hj : θ.Level θ.roof j)
    (hx : GBound Q (stall θ j) x r) :
    GBound Q (stall θ j) (Cx.map t.A x) r := by
  simpa only [one_mul] using
    (stV.cx_op stV t.A (ht.A_bound hj)).apply_right hx

lemma kick_cost [GRel Q pp] (ht : Take.Priced pp P t θ.roof)
    (hR : 0 < R) (hj : θ.Level θ.roof j) (hd : GBound Q (hall θ P j R).cx d r) :
    GBound Q (stall θ j) (Cx.map t.kick d) r := by
  have hk := volV.cx_op stV t.kick (ht.kick_bound hj (add_pos hR zero_lt_one))
  simpa only [one_mul] using hk.apply_right (hall_sub ht.period ht.pos hd)

lemma A_close (h : Matinee P R s t) (hj : θ.Level θ.roof j)
    (hx : x ≲g[pp, stall θ j] 1) :
    Cx.map t.A x - Cx.map s.A x ≺₀g[pp, stall θ (j-10)] 1 := by
  have g := stV.cx_op stV (t.A - s.A) (h.close.A_bound h.old h.new hj)
  simpa only [one_mul] using! g.apply hx

lemma kick_close (h : Matinee P R s t) (hj : θ.Level θ.roof j)
    (hd : d ≲g[pp, (hall θ P j R).cx] 1) :
    Cx.map t.kick d - Cx.map s.kick d ≺₀g[pp, stall θ (j-10)] 1 := by
  have g := volV.cx_op stV (t.kick - s.kick)
    (h.close.kick_bound h.old h.new hj (add_pos h.pos zero_lt_one))
  simpa only [one_mul] using! g.apply (hall_sub h.old.period h.old.pos hd)

end

/-! ## The handed-off test -/

abbrev Route (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] :=
  Cx U →ₗ[ℂ] Cx Drive

def NearRoute (θ : Turf) (P R : ℝ) (K : Hy (Route U)) (d : Hy (Cx Drive)) : Prop :=
  ∃ u : Hy (Cx U), u ≲g[pp, harp] 1 ∧ d - K u ≺₀g[pp, (hall θ P θ.high R).cx] 1

/-- A handoff: a suitable dual test at the old venue and a knob
route covering the controls up to negligible error. -/
structure Deal (P R : ℝ) (s t : Hy (Take θ)) (z : Hy ℂ) (K : Hy (Route U)) : Prop where
  mat : Matinee P R s t
  outside : ∃ D : ℝ, θ.frost < D ∧ Ev (Real.exp (D*P) ≤ ‖z‖)
  cost : ‖z‖ ≲[pp] 1
  pitch : Ev (∀ u, Pitch P z (K u))
  carry : (fun u => K u) ≲g[pp, harp.op (hall θ P θ.roof R).cx] 1
  defy : Defy s z (NearRoute θ P R K)

def pageRoute (θ : Turf) (z : ℂ) (k : Cord) : Route Codec.X :=
  (send θ z).comp (Cx.map k)

lemma deal (h : Matinee P R s t) (hz : Ev (‖z‖ = 1)) (hd : Duel s R z False)
    (hk : Chord θ R k) : Deal P R s t z (pageRoute θ z k) := by
  refine ⟨h, ⟨0, ?_, hz.mono (fun e => by rw [e, zero_mul, Real.exp_zero])⟩,
    ?_, ?_, ?_, ?_⟩
  · apply ev_const.mp
    filter_upwards [h.old.venue] with i v
    exact v.frost_gamma.trans (neg_lt_zero.mpr v.gamma)
  · apply pulse.poly.of_at (pulse.poly.const 1)
    filter_upwards [hz] with i h
    rw [h, one_mul]
  · exact hz.mono fun hz _ => pitch_send hz _
  · exact harpV.op_poly hallV.cx ((pageRoute θ z k).restrictScalars ℝ)
      (fun _ hu => send_cost hz (chord_cx hk hu))
  · refine Defy.mono hd ?_
    rintro d ⟨_, p, hp, he⟩
    obtain ⟨u, hu, hpu⟩ := chord_approx hk hp h.pos
    refine ⟨u, hu, (send_cost (P := P) (T := wide P) (j := θ.high) hz hpu).congr ?_⟩
    filter_upwards [he] with i he
    rw [he, map_sub]
    rfl

omit [Tracks] in
lemma small_split {u v w : Hy ℝ} (hu : u ≺₀[pp] 1) (hv : v ≺₀[pp] 1) (e : Ev (w = u + v)) :
    w ≺₀[pp] 1 := by
  refine GRel.pre ?_ (GRel.add hu hv)
  apply pulse.poly.of_at (pulse.poly.const 1)
  filter_upwards [e] with i h
  rw [h, one_mul]

omit [Tracks] in
lemma small_congr {u v : Hy ℝ} (hu : u ≺₀[pp] 1) (e : Ev (u = v)) :
    v ≺₀[pp] 1 := small_split hu GRel.zero (e.mono fun h => by rw [h, add_zero])

omit [Tracks] in
lemma strict {u : Hy ℝ} (h : u ≺₀[pp] 1) : u ≺[pp] 1 := by
  rcases h with h | h
  · intro g
    exact ev_const.mp ((h.and (g.nz (.of_forall one_ne_zero))).mono fun h => h.2 h.1)
  · exact h

def col (t : Take θ) (K : Route U) : Cx U →ₗ[ℝ] Booth θ :=
  ((Cx.map t.kick).comp K).restrictScalars ℝ

variable {K : Hy (Route U)}

variable {m : Hy (Booth θ →ₗ[ℝ] ℝ)}

def Tests (m : Hy (Booth θ →ₗ[ℝ] ℝ)) : Prop :=
  Ev (∀ y c, stall θ θ.mid y c → |m y| ≤ c)

lemma Tests.cost [GRel Q pp] (hm : Tests m)
    (hx : GBound Q (stall θ θ.mid) x 1) : Q (m x) 1 := by
  obtain ⟨r, hx, hr⟩ := hx
  refine GRel.pre ?_ hr
  apply pulse.poly.of_at (pulse.poly.const 1)
  filter_upwards [hm, hx] with i hm hx
  rw [one_mul]
  exact (hm _ _ hx).trans (le_abs_self _)

lemma Deal.route [GRel Q pp] (h : Deal P R s t z K) (hj : j ≤ θ.roof)
    {u : Hy (Cx U)} (hu : GBound Q harp u r) :
    GBound Q (hall θ P j R).cx (K u) r := by
  simpa only [one_mul] using hall_down (h.carry.apply_right hu) hj

section

variable [StateAPI]

lemma Deal.test (h : Deal P R s t z K) (hm : Tests m)
    (ha : ∀ x : Hy (Booth θ), x ≲g[pp, stall θ θ.high] 1 →
      m (z • x - Cx.map t.A x) ≺₀[pp] 1)
    (hc : ∀ u : Hy (Cx U), u ≲g[pp, harp] 1 → m (col t K u) ≺₀[pp] 1)
    (hx : x ≲g[pp, stall θ (gallery θ)] 1) : m x ≺₀[pp] 1 := by
  have hi := ev_const.mp (h.mat.old.venue.mono fun h => h.high)
  have hi' : θ.mid ≤ θ.high - 10 := by unfold Turf.high Turf.mid; rarith
  have hma (y : Hy (Booth θ)) (hy : y ≲g[pp, stall θ θ.high] 1) :
      m (z • y - Cx.map s.A y) ≺[pp] 1 :=
    strict (small_split (ha y hy) (hm.cost (stall_down (A_close h.mat hi hy) hi'))
      (.of_forall (by intro; rw [← map_add, sub_add_sub_cancel])))
  refine (h.defy m (fun _ => hm.cost) hma ?_ x hx).little
  intro d hd w
  obtain ⟨u, hu, he⟩ : NearRoute θ P R K (w • d) := by
    obtain ⟨u, hu, he⟩ := hd
    refine ⟨w • u, ?_, ?_⟩
    · simpa only [one_mul] using Gauge.ofNorm_valid.evValid.cx_smul (.const ‖w‖) hu
    · simpa only [one_mul, smul_sub, map_smul] using hallV.cx_smul (.const ‖w‖) he
  have h1 := kick_cost h.mat.old h.mat.pos hi he
  have h2 := kick_close h.mat hi (h.route hi.2 hu)
  have herr := stallV.sub
    (stall_down h1 (hi'.trans (sub_le_self _ (by norm_num)))) (stall_down h2 hi')
  refine strict (small_split (hc u hu) (hm.cost herr) (.of_forall ?_))
  intro
  change _ = m (Cx.map t.kick (K u)) + _
  rw [← map_add, map_sub (Cx.map ..), sub_sub_sub_cancel_right, add_sub_cancel]

lemma Deal.col_cost [GRel Q pp] (h : Deal P R s t z K) (hj : θ.Level θ.roof j)
    {u : Hy (Cx U)} (hu : GBound Q harp u r) :
    GBound Q (stall θ j) (col t K u) r :=
  kick_cost h.mat.new h.mat.pos hj (h.route hj.2 hu)

end

/-! ## The no-loss system -/

structure Range (θ : Turf) : Prop where
  mid : θ.Level θ.roof θ.mid
  high : θ.Level θ.roof θ.high
  gallery_ok : θ.mid ≤ gallery θ
  sep : θ.mid ≤ θ.high - 1
  top : gallery θ ≤ θ.roof
  bottom : θ.bottom ≤ θ.mid - 1
  banach : 20 ≤ θ.mid

omit [Tracks] in
lemma range (h : θ.Valid) : Range θ := by
  constructor
  all_goals
    try unfold Turf.Level
    try unfold gallery
    try unfold Turf.mid
    try unfold Turf.high
    upar at h.tower

abbrev Splitter (θ : Turf) := Module.End ℝ (Booth θ)

def rough (t : Take θ) (z : ℂ) (J : Splitter θ) (x : Booth θ) :=
  z • x - Cx.map t.A x + J x

/-- Used levels: mid and higher, and (near the desired pole) also
the low level needed for passive packets. -/
structure Melts (θ : Turf) (P : ℝ) (z : Hy ℂ) (j : ℝ) : Prop where
  ok : θ.Level θ.roof j
  below : θ.Level θ.roof (j-1)
  cases :
    (θ.mid ≤ j ∧ ∃ n : ℕ, (n : ℝ) = j) ∨
    (j = θ.tropical ∧ Ev (Real.exp (1.5*P) ≤ ‖z‖))

section
omit [Tracks]

lemma Range.midMelts (v : Range θ) : Melts θ P z θ.mid :=
  ⟨v.mid, ⟨v.bottom, (sub_le_self _ zero_le_one).trans v.mid.2⟩,
   .inl ⟨le_rfl, θ.S + 50, by simp [Turf.mid]⟩⟩

lemma Range.highMelts (v : Range θ) : Melts θ P z θ.high :=
  ⟨v.high, ⟨v.mid.1.trans v.sep, (sub_le_self _ zero_le_one).trans v.high.2⟩,
   .inl ⟨v.sep.trans (sub_le_self _ zero_le_one), θ.S + 80, by simp [Turf.high]⟩⟩

end

/-- Resolvent properties used here. -/
structure Thaw (P : ℝ) (t : Hy (Take θ)) (z : Hy ℂ) (J G : Hy (Splitter θ)) : Prop where
  smooth : (fun x => J x) ≲g[pp, (stall θ θ.bottom).op (stall θ θ.roof)] 1
  inverse {j : ℝ} (hj : Melts θ P z j) :
    (fun x => G x) ≲g[pp, (stall θ j).op (stall θ (j-1))] 1 ∧
    Ev (∀ x, (stall θ j).mem x →
      G (rough t z J x) = x ∧ rough t z J (G x) = x)

def sys (t : Take θ) (K : Route U) (J G : Splitter θ) :
    Booth θ × Cx U →ₗ[ℝ] Booth θ :=
  (LinearMap.id - J.comp G).coprod (-col t K)

lemma sys_eq (t : Take θ) (K : Route U) (J G : Splitter θ) (p : Booth θ × Cx U) :
    sys t K J G p = p.1 - J (G p.1) - col t K p.2 := rfl

variable {J G : Hy (Splitter θ)} [StateAPI]

lemma Deal.rough_cost (h : Deal P R s t z K) (g : Thaw P t z J G)
    (hx : x ≲g[pp, stall θ θ.high] 1) :
    rough t z J x ≲g[pp, stall θ θ.mid] 1 := by
  have v := range h.mat.new.valid
  have hm : θ.mid ≤ θ.high := v.sep.trans (sub_le_self _ zero_le_one)
  have hx' := stall_down hx hm
  refine stallV.add (stallV.sub ?_ (A_cost h.mat.new v.mid hx')) ?_
  · simpa only [one_mul] using stV.cx_smul h.cost hx'
  · refine stall_down ?_ v.mid.2
    simpa only [one_mul] using g.smooth.apply (stall_down hx v.high.1)

lemma Thaw.compose [GRel Q pp] (g : Thaw P t z J G) (hj : Melts θ P z j)
    (hx : GBound Q (stall θ j) x r) :
    GBound Q (stall θ θ.roof) (J (G x)) r := by
  simpa only [one_mul] using g.smooth.apply_right
    (stall_down ((g.inverse hj).1.apply_right hx) hj.below.1)

abbrev cradle (θ : Turf) := (stall θ θ.mid).prod (harp (U := U))

lemma cradleV : EvValid (cradle (U := U) θ) :=
  (st_valid.cx.prod Gauge.ofNorm_valid.cx).evValid

lemma Deal.sys_bound (h : Deal P R s t z K) (g : Thaw P t z J G) :
    (fun p => sys t K J G p) ≲g[pp, (cradle θ).op (stall θ θ.mid)] 1 := by
  have v := range h.mat.new.valid
  refine cradleV.op_poly stallV (sys t K J G) fun p hp => ?_
  obtain ⟨hx, hu⟩ := (stallV.prod_iff harpV).mp hp
  exact stallV.sub (stallV.sub hx (stall_down (g.compose v.midMelts hx) v.mid.2)) (h.col_cost v.mid hu)

/-- Polynomial-cost solution of the auxiliary system.

Indeed a putative dual witness also approximately annihilates the
seam system. By hypothesis it is negligible on high data. But for
any budgeted input the smoothing part produces such data; thus the
witness detects nothing. -/
lemma Deal.sys_lifts [CompleteSpace U] (h : Deal P R s t z K) (g : Thaw P t z J G) :
    Gauge.Lifts pp (cradle θ) (stall θ θ.mid) (sys t K J G) := by
  have v := range h.mat.new.valid
  refine Gauge.lifts_of_dual cradleV stallV ?_
    (.of_forall (fun hx => st_valid.cx_separated st_sep hx)) (h.sys_bound g).mem ?_
  · exact .of_forall (st_valid.cx.complete_prod Gauge.ofNorm_valid.cx
      (st_valid.cx_complete (st_complete v.banach))
      (Gauge.ofNorm_valid.cx_complete Gauge.complete_ofNorm_banach))
  intro m hm kill y hy
  refine small_split (kill (y, 0) ((stallV.prod_iff harpV).mpr ⟨hy, harpV.zero⟩))
    (h.test hm ?_ ?_ (stall_down (g.compose v.midMelts hy) v.top)) ?_
  · intro x hx
    refine small_congr (kill (rough t z J x, 0)
      ((stallV.prod_iff harpV).mpr ⟨h.rough_cost g hx, harpV.zero⟩)) ?_
    filter_upwards [(g.inverse v.highMelts).2, hx.mem] with i le hm
    rw [sys_eq, (le _ hm).1, map_zero, sub_zero, rough, add_sub_cancel_right]
  · intro u hu
    refine small_congr (kill (0, -u)
      ((stallV.prod_iff harpV).mpr ⟨stallV.zero, harpV.neg hu⟩)) (.of_forall ?_)
    intro
    rw [sys_eq, map_zero, map_zero, map_neg, sub_self, zero_sub, neg_neg]
  · refine .of_forall ?_
    intro
    rw [sys_eq, map_zero, sub_zero, ← map_add, sub_add_cancel]

/-! ## Return to the seam -/

class ThawAPI : Prop where
  supply {θ : Turf} {P : ℝ} {t : Hy (Take θ)} {z : Hy ℂ}
    (ht : Take.Priced pp P t θ.roof)
    (ho : ∃ D : ℝ, θ.frost < D ∧ Ev (Real.exp (D*P) ≤ ‖z‖)) :
    ∃ J G, Thaw P t z J G

variable [ThawAPI]

/-- Solve on any of the used levels. First use G, so the residual
to correct by `sys_lifts` is smooth even in the low case. -/
lemma Deal.solve [CompleteSpace U] [GRel Q pp] (h : Deal P R s t z K)
    {y : Hy (Booth θ)} (hj : Melts θ P z j) (hy : GBound Q (stall θ j) y r) :
    ∃ (x : Hy (Booth θ)) (u : Hy (Cx U)), GBound Q (stall θ (j-1)) x r ∧
      GBound Q harp u r ∧ Ev (t.fault z x (K u) = y) := by
  have v := range h.mat.new.valid
  obtain ⟨J, G, g⟩ := ThawAPI.supply h.mat.new h.outside
  have res := g.compose hj hy
  obtain ⟨p, hp, e⟩ := (h.sys_lifts g).lift (stall_down res v.mid.2)
  obtain ⟨ha, hu⟩ := (stallV.prod_iff harpV).mp hp
  have ha' : GBound Q (stall θ j) p.1 r := by
    refine (stallV.add (stallV.add (stall_down res hj.ok.2) (h.col_cost hj.ok hu))
      (stall_down (g.compose v.midMelts ha) hj.ok.2)).congr ?_
    filter_upwards [e] with i e
    rw [← e, sys_eq, sub_add_cancel, sub_add_cancel]
  refine ⟨G (y + p.1), p.2, ?_, hu, ?_⟩
  · simpa only [one_mul] using (g.inverse hj).1.apply_right (stallV.add hy ha')
  · filter_upwards [(stallV.add hy ha').mem, (g.inverse hj).2, e] with i hm ri e
    have he := (ri _ hm).2
    rw [rough] at he
    rw [Take.fault, ← sub_sub, eq_sub_of_add_eq he, map_add G, map_add J, ← e, sys_eq]
    change y + p.1 - (_ + _) - col t K p.2 = y
    abel

lemma Deal.any [CompleteSpace U] (h : Deal P R s t z K) :
    Ev (∀ y, (stall θ θ.high).mem y →
      ∃ x u, (stall θ θ.mid).mem x ∧ t.fault z x (K u) = y) := by
  have v := range h.mat.new.valid
  refine ev_forall.mpr fun y => ev_imp.mpr fun hm => ?_
  obtain ⟨r, hr⟩ := ev_exists.mp hm
  obtain ⟨x, u, hx, _, e⟩ := h.solve v.highMelts
    (show y ≲g[pp, stall θ θ.high] r from .of_ball hr)
  filter_upwards [(stall_down hx v.sep).mem, e] with i hx e
  exact ⟨x, u, hx, e⟩

lemma Deal.controls (h : Deal P R s t z (pageRoute θ z k)) {ok : Cx Page → Prop}
    (ho : Ev (∀ u, ok (Cx.map (Page.long θ).toLinearMap (Cx.map k u)))) :
    Ev (t.Controls z ok) := by
  filter_upwards [h.any, ho] with i g ho y hy
  obtain ⟨x, u, hx, e⟩ := g y hy
  exact ⟨x, _, hx, ho u, e⟩

lemma conquer (h : Matinee P R s t) (hz : Ev (‖z‖ = 1)) (hd : Duel s R z False)
    (hk : Chord θ R k) :
    Ev (t.Controls z (fun p => ∀ w, Page.Built θ (p w))) :=
  (deal h hz hd hk).controls
    (hk.box.mono fun hb u w => ⟨_, add_pos h.pos zero_lt_one, _, hb (u w), rfl⟩)

lemma pin (h : Matinee P R s t) {D : ℝ} (hD : θ.frost < D)
    (hl : Ev (Real.exp (D*P) ≤ ‖z‖)) (hz : ‖z‖ ≲[pp] 1) (hd : Duel s R z True) :
    Ev (t.Controls z (· = 0)) := by
  have g : Deal (U := Codec.X) P R s t z 0 := {
    mat := h
    outside := ⟨_, hD, hl⟩
    cost := hz
    pitch := .of_forall (fun _ _ => by simp)
    carry := harpV.op_poly hallV.cx 0 (fun _ _ => hallV.cx.zero)
    defy := Defy.mono hd fun _ d =>
      ⟨0, harpV.zero, hallV.cx.zero.congr ((d.1 trivial).mono fun e => by beta_reduce; rw [e]; simp)⟩
  }
  filter_upwards [g.any] with i a y hy
  obtain ⟨x, u, hx, e⟩ := a y hy
  exact ⟨x, 0, hx, rfl, by rw [map_zero]; exact e⟩

end Resolution

/-! ## Estimates on finite slabs

For unit twists we also globalize isotropic bounds from slab bounds.
First a subdivision lemma. -/

section Global

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {M P : ℝ}

lemma cube_of_local {f : E → F} (hP : 0 < P)
    (h : ∀ x, Gauge.ofNorm.cube k (Metric.closedBall x P) f M) :
    Gauge.ofNorm.cube k univ f M := by
  obtain ⟨η, hη, he⟩ := exists_pos_mul_lt hP k
  have a : AxBound k univ 1 η (fun _ => M) f := by
    intro b bd bm x hx _
    obtain ⟨z, v, hv, g⟩ := hx
    refine (h z).2 b bd x ⟨z, v, hv, g⟩ ?_
    intro s hs
    change x ∈ Metric.closedBall z P
    rw [show x = affCu z v from g hs, Metric.mem_closedBall, affCu, dist_eq_norm, add_sub_cancel_left]
    refine (norm_sum_le ..).trans
      ((Finset.sum_le_card_nsmul _ _ η fun i hi => ?_).trans ?_)
    · exact (hv i (hs hi)).trans ((one_mul _).trans_le ((b.len_le_mesh (hs hi)).trans bm))
    · rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_card hs).trans bd)) hη.le).trans he.le
  exact ⟨(h 0).1, fun b bd => a.all_mesh (convex_univ) hη b bd b.mesh_le_one⟩

variable {z : ℂ}

/-- Globalize isotropic control for a unit twist. -/
lemma iso_global {u : Cx (Ground E)} (hP : 0 < P) (hz : ‖z‖ = 1)
    (he : ∀ w t (n : ℤ), u w (t+n*P) = u (w*z^n) t)
    (hb : (Ground.Iso k (Icc 0 (2*P))).cx u M) : (Ground.Iso k univ).cx u M := by
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  refine Ground.Iso_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [← Ground.IsoOn_univ, Ground.IsoOn_iff, univ_prod_univ]
  apply cube_of_local (half_pos hP)
  rintro ⟨t, x⟩
  obtain ⟨n, ⟨a, b⟩, _⟩ := existsUnique_add_zsmul_mem_Ico hP t (P/2)
  rw [zsmul_eq_mul] at a b
  have hw' := Ground.Iso_valid.cx_unit_iff.mp hb (w / z^n) (by simpa [hz])
  rw [← Ground.IsoOn_univ, Ground.IsoOn_iff] at hw'
  refine Gauge.cube_congr (Gauge.cube_translate (a := (n*P, 0)) hw' ?_) ?_
  · rintro ⟨s, y⟩ hy
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hy
    exact ⟨show 0 ≤ s+n*P ∧ s+n*P ≤ 2*P by constructor <;> rarith [a, b, hy.1.1, hy.1.2], trivial⟩
  · rintro ⟨s, y⟩ _
    change u _ (s + n*P) (y+0) = _
    rw [add_zero, he, div_mul_cancel₀ _ (zpow_ne_zero _ hz')]
    rfl

end Global

variable {θ : Turf} {P R j : ℝ}

local notation "pp" => pulse.poly

abbrev mainLine : Song θ →ₗ[ℝ] Ground (Ten ℝ) := Body.u.comp Song.body

abbrev clarity (θ : Turf) (T : Set ℝ := univ) :=
  Ground.Iso (E := Ten ℝ) (θ.S * 97 / 100) T

lemma clarityV : EvValid (clarity θ) := Ground.Iso_valid.evValid

lemma song_global {k : ℕ} {z : ℂ} {v : Cx (Song θ)} {M : ℝ} (hP : 0 < P) (hz : ‖z‖ = 1)
    (e : Cx.map (Song.shift P 1) v = z • v)
    (hb : (Ground.Iso k (Icc 0 (2*P))).cx (Cx.map mainLine v) M) :
    (Ground.Iso k univ).cx (Cx.map mainLine v) M := by
  refine iso_global hP hz ?_ hb
  intro w t n
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hn := Song.shift_echo ne e n
  exact congrArg (fun s : Cx (Song θ) => (s w).u t) hn

variable [Tracks]

def Rhythm (t : Take θ) (z : ℂ) (v : Cx (Song θ)) : Prop :=
  (∀ w, t.Plays (v w)) ∧ Cx.map (Song.shift t.P 1) v = z • v

lemma pair_rub {s t : Take θ} (ht : t.Ready)
    (es : s.P = P) (et : t.P = P)
    {T : ℝ} (pos : 0 < T) (le : T ≤ 2*P)
    {M ε : ℝ} (hM : t.Desk true 0 T j (R+1) M) (hε : s.Rub t true 0 T j (R+1) ε)
    (hj : θ.Level θ.roof j) (hR : 0 < R) {u v : Song θ}
    (hu : s.FlowOn true (Icc 0 T) u) (hv : t.FlowOn true (Icc 0 T) v) {a b : ℝ}
    (hd : hall θ P j R u.drive a) (hx : stGauge θ j (s.slice 0 u) a)
    (hd' : hall θ P j R (v.drive - u.drive) b)
    (hx' : stGauge θ j (t.slice 0 v - s.slice 0 u) b) :
    Body.volume θ (Icc 0 T) (Song.body v - Song.body u) (M*b + ε*a) := by
  have sub : Icc 0 T ⊆ wide P := Icc_subset_Icc (by rarith [pos, le]) le
  have b₁ : t.vol j (Icc 0 T) (R+1) u.drive a := by
    unfold Take.vol
    rw [et]
    exact volume_restrict hd sub
  have b₂ : s.vol j (Icc 0 T) (R+1) u.drive a := by
    unfold Take.vol
    rw [es.trans et.symm]
    exact b₁
  obtain ⟨w, hw, wd, wx⟩ := ht.ivp (fb := true) pos .zero hj (add_pos hR zero_lt_one)
    ⟨_, b₁⟩ ⟨_, hx⟩
  have k := (hε.bound hu hw wd wx b₂ hx).1
  rw [← sub_add_sub_cancel (Song.body v) (Song.body w) (Song.body u)]
  refine Body.volume_valid.add ?_ k
  have hw' : t.FlowOn true (Icc 0 T) (v - w) :=
    (t.flowSpace ..).sub_mem hv hw
  rw [← map_sub]
  refine (hM.bound hw' ?_ ?_).1
  · unfold Take.vol
    rw [map_sub, wd, et]
    exact volume_restrict hd' sub
  · rwa [map_sub, wx]

variable [StateAPI] {s t : Hy (Take θ)} {z : Hy ℂ}

omit [Tracks] [StateAPI] in
lemma common {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Hy (Gauge E)} {q : Hy (Gauge F)} {Q} [GRel Q pp]
    {x : Hy E} {y : Hy F}
    (hp : EvValid p) (hq : EvValid q) (hx : GBound Q p x 1) (hy : GBound Q q y 1) :
    ∃ a : Hy ℝ, Ev (p x a ∧ q y a) ∧ Q a 1 :=
  (hp.prod_iff hq (z := (x, y))).mpr ⟨hx, hy⟩

/-- Quantitative comparison of the principal fields at an old and new venue. -/
lemma compare (h : Matinee P R s t) (hz : Ev (‖z‖ = 1))
    (hj : θ.Level θ.roof j)
    {u v : Hy (Cx (Song θ))} (hu : Ev (Rhythm s z u)) (hv : Ev (Rhythm t z v))
    (hd : Cx.map Song.drive u ≲g[pp, (hall θ P j R).cx] 1)
    (hx : Cx.map (s.slice 0) u ≲g[pp, stall θ j] 1)
    (hd' : Cx.map Song.drive v - Cx.map Song.drive u ≺₀g[pp, (hall θ P j R).cx] 1)
    (hx' : Cx.map (t.slice 0) v - Cx.map (s.slice 0) u ≺₀g[pp, stall θ j] 1) :
    Cx.map mainLine v - Cx.map mainLine u ≺₀g[pp, (clarity θ).cx] 1 := by
  have hp := mul_pos zero_lt_two h.new.pos
  have hr := add_pos h.pos zero_lt_one
  obtain ⟨M, hM, hm⟩ := h.new.desk (fb := true) hp (.of_forall .zero) hj hr
  obtain ⟨ε, hε, he⟩ := h.close.rub (fb := true) hp (.of_forall .zero) (.of_forall .zero) hj hr
  obtain ⟨a, ha, ca⟩ := common hallV.cx stallV hd hx
  obtain ⟨b, hb, cb⟩ := common hallV.cx stallV hd' hx'
  refine ⟨M*b + ε*a, ?_, ?_⟩
  · filter_upwards [h.old.venue, h.new.venue, h.old.period, h.new.period, hz, hm, he, hu, hv, ha, hb]
      with i hs ht es et hz hm he hu hv ha hb
    have eu := hu.2
    have ev := hv.2
    rw [es] at eu
    rw [et] at ev
    rw [← map_sub]
    refine song_global h.new.pos hz (by rw [map_sub, eu, ev, smul_sub]) ?_
    rw [map_sub]
    refine Ground.Iso_valid.cx_unit_iff.mpr fun w hw => ?_
    exact (pair_rub ht es et hp le_rfl hm he hj h.pos
      (hs.restrict (hu.1 w).1 (subset_univ _) .univ .zero)
      (ht.restrict (hv.1 w).1 (subset_univ _) .univ .zero)
      (volume_valid.cx_unit_iff.mp ha.1 w hw) (st_valid.cx_unit_iff.mp ha.2 w hw)
      (volume_valid.cx_unit_iff.mp hb.1 w hw) (st_valid.cx_unit_iff.mp hb.2 w hw)).1
  · simpa only [one_mul] using GRel.add (GRel.mul_right hM cb) (GRel.mul_left hε.little ca)

omit [Tracks] [StateAPI] in
lemma map_single {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (x : E) : Cx.map L (Cx.single x) = Cx.single (L x) := by
  apply DFunLike.ext
  intro
  simp

def Cycle (t : Take θ) (u : Song θ) : Prop := t.Plays u ∧ Song.shift t.P 1 u = u

structure Shown (t : Take θ) (j : ℝ) (u : Song θ) (m : ℝ) : Prop where
  spool : t.Spool u.tape
  field : clarity θ univ u.u m
  slice (r : ℝ) : stGauge θ j (t.slice r u) m

omit [StateAPI] in
private lemma cycle_shown {t : Take θ} (ht : t.Ready)
    (hR : 0 < R) {m a : ℝ} (hm : t.Desk true 0 (2*t.P) j (R+1) m)
    {u : Song θ} (hu : Cycle t u) (hd : hall θ t.P j R u.drive a)
    (hx : stGauge θ j (t.slice 0 u) a) : Shown t j u (m*a) := by
  have hp : t.Spool u.tape := ⟨_, add_pos hR zero_lt_one, _, hd.2.1⟩
  obtain ⟨body, slices⟩ := hm.bound
    (ht.restrict hu.1.1 (subset_univ _) .univ .zero)
    (volume_restrict hd (Icc_subset_Icc (neg_nonpos.mpr ht.pos.le) le_rfl)) hx
  refine ⟨hp, ?_, ?_⟩
  · have shift : Cx.map (Song.shift t.P 1) (Cx.single u) = (1:ℂ) • Cx.single u := by
      rw [map_single, hu.2, one_smul]
    have g := song_global (k := θ.S*97/100) (M := m*a) ht.pos norm_one shift
    rw [map_single] at g
    exact Ground.Iso_valid.cx_single.mp (g (Ground.Iso_valid.cx_single.mpr body.1))
  · intro r
    obtain ⟨n, ⟨lo, hi⟩, _⟩ := existsUnique_add_zsmul_mem_Ico ht.pos r 0
    rw [zsmul_eq_mul] at lo hi
    have eq := ht.slice_shift hu.1.1 hp n r
    rw [Song.shift_fixed hu.2] at eq
    rw [eq]
    exact slices _ ⟨lo, by rarith [hi, ht.pos]⟩

lemma show_cost (ht : Take.Priced pp P t θ.roof) (hj : θ.Level θ.roof j)
    (hR : 0 < R) {u : Hy (Song θ)} (hu : Ev (Cycle t u))
    (hd : u.drive ≲g[pp, hall θ P j R] 1) (hx : t.slice 0 u ≲g[pp, stGauge θ j] 1) :
    ∃ m : Hy ℝ, Ev (Shown t j u m) ∧ m ≲[pp] 1 := by
  obtain ⟨m, c, dm⟩ := ht.desk (fb := true) (mul_pos zero_lt_two ht.pos)
    (.of_forall .zero) hj (add_pos hR zero_lt_one)
  obtain ⟨a, h, e⟩ := common hallV stV hd hx
  refine ⟨_, ?_, (c.mul e).trans ?_⟩
  · filter_upwards [ht.venue, ht.period, dm, hu, h] with i v p dm hu h
    rw [← p] at dm h
    exact cycle_shown v hR dm hu h.1 h.2
  · rw [one_mul]

/-! ## Upgrade for forced solutions -/

abbrev gate (θ : Turf) : ℝ := θ.S + 500
abbrev foyer (θ : Turf) : ℝ := θ.S + 499
abbrev halltop (θ : Turf) : ℝ := θ.S + 600

def Stairs (θ : Turf) : Prop :=
  θ.Level θ.roof (foyer θ) ∧ θ.Level θ.roof (gate θ) ∧ θ.Level θ.roof (halltop θ) ∧
    θ.mid ≤ foyer θ

omit [Tracks] [StateAPI] in
lemma stairs (h : θ.Valid) : Stairs θ := by
  unfold Stairs gate foyer halltop Turf.mid Turf.Level
  upar at h.tower

section
omit [Tracks] [StateAPI]

lemma foyer_gate : foyer θ ≤ gate θ := by unfold foyer gate; rarith

def force (f : Ground (Ten ℝ)) (a : Frame.Rates) : Drive :=
  Drive.accel f + Drive.rate a

def keyDrive (θ : Turf) (k : Cord) : Codec.X →ₗ[ℝ] Drive :=
  Drive.loop.comp ((Page.long θ).toLinearMap.comp k)

lemma force_key (k : Cord) (x : Codec.X) (f : Ground (Ten ℝ)) (a : Frame.Rates) :
    force f a + keyDrive θ k x = Drive.mk f (fun _ => Page.long θ (k x)) a := by
  apply Drive.ext <;> simp [force, keyDrive]

lemma force_cost {f : Hy (Ground (Ten ℝ))} {a : Hy Frame.Rates}
    (hf : f ≲g[pp, Ground.WS (θ.S + 499) 0 univ] 1)
    (hi : f ≲g[pp, Ground.Iso (θ.S * 98 / 100) univ] 1)
    (ha : ‖a‖ ≲[pp] 1) :
    force f a ≲g[pp, hall θ P (gate θ) R] 1 := by
  refine hallV.add ?_ ⟨_, .of_forall (volume_rate le_rfl), ha⟩
  have hg : f ≲g[pp, DrumForce θ (gate θ) univ] 1 := by
    refine (Ground.WS_valid.evValid.both_iff Ground.Iso_valid.evValid).mpr ⟨?_, hi⟩
    rwa [show gate θ - 1 = foyer θ by unfold gate foyer; rarith]
  exact hg.map (.of_forall fun _ h => volume_restrict (volume_accel h) (subset_univ _))

lemma send_key (k : Cord) (x : Cx Codec.X) :
    send θ 1 (Cx.map k x) = Cx.map (keyDrive θ k) x := by
  apply DFunLike.ext
  intro w
  rw [send, LinearMap.comp_apply, Drive.wind_apply]
  simp only [one_zpow, mul_one]
  rfl

lemma key_cost {k : Hy Cord} (hk : Chord θ R k) {x : Hy Codec.X} (hx : ‖x‖ ≲[pp] 1) :
    keyDrive θ k x ≲g[pp, hall θ P j R] 1 := by
  have g : send θ 1 (Cx.map k (Cx.single x)) ≲g[pp, (hall θ P j R).cx] 1 :=
    send_cost (.of_forall norm_one)
      (chord_cx hk (keyV.cx_single (gbound_ofNorm_iff.mpr hx)))
  simpa only [↓send_key, map_single, Cx.single_re] using hallV.cx_re g

lemma gate_down {d : Hy Drive} (hd : d ≲g[pp, hall θ P (gate θ) R] 1) :
    d ≲g[pp, hall θ P (foyer θ) R] 1 :=
  hd.map (.of_forall fun _ h => volume_down h foyer_gate)

end

lemma power [Cusp.Engine] [LawAPI] {k : Hy Cord} {r : Gear.Rack}
    (hl : Loaded t r k) (ht : Take.Priced pp P t θ.roof)
    (hb : Ev t.Basic) (hR : 0 < R) (hk : Chord θ R k) : Powered t r k := by
  intro f a hp hf hi ha
  obtain ⟨x, u, hx, hu, he⟩ := hl f a hp hf hi ha
  refine ⟨x, u, hx, hu, he, ?_⟩
  have hc : Ev (Cycle t u) := he.mono fun h => ⟨h.1, h.2.1⟩
  have hd : u.drive ≲g[pp, hall θ P (foyer θ) R] 1 := by
    refine (hallV.add (gate_down (force_cost hf hi ha)) (key_cost hk hx)).congr ?_
    filter_upwards [he] with i he
    rw [he.2.2.1, force_key]
  have v := stairs ht.valid
  obtain ⟨m, s, cm⟩ := show_cost ht v.1 hR hc hd hu
  have g : Ev (Ground.Wave θ.mid univ (t.drem u) m ∧ ‖u.slots 0‖ ≤ m) := by
    filter_upwards [s, hb, hc] with i s hb hc
    have tune := Take.FlowOn.tune hc.1.1 hb .univ
    have w := (tune.slices_iff hb s.spool .univ).mp
      (fun r _ => st_down (s.slice r) v.2.2.2)
    exact ⟨w.1, w.2 _ trivial⟩
  refine ⟨⟨_, ?_, cm⟩, gbound_ofNorm_iff.mp ⟨_, (ev_and.mp g).2, cm⟩, g.mono fun h => ⟨_, h.1⟩⟩
  exact s.mono fun s => Ground.Iso_of_le s.field
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by decide)))

omit [StateAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.CueWind.ink {v : Hy (Cx (Band θ))}
    (h : CueWind t R z v) :
    Cx.map Band.tape v ≲g[pp, (Page.ink (θ.S^4) (R+1)).cx] 1 := by
  refine h.page.map ?_
  filter_upwards [h.box] with i box
  intro m hm
  exact ⟨hm.1, fun w _ hw => long_ball ⟨(box w).trans inter_subset_left, hm.2 hw⟩⟩

end Branching.Stab.Laser.Solving
end
end

/-!
## Transferring solutions and loading the detuning rows

* The seam solver corrects an approximate twisted variation to a
  genuine one after an ignorable change of station, with ignorable
  effect on the field (the page is allowed to change). This also
  works when the station stays put.
* Apply to approximate columns for the detuning rows. The transferred
  columns still have near-identity output matrix; combine to prescribe
  detuning, at polynomial cost for targets within budget.
* Thus, for forced periodic problems too, one can solve and then add
  such a correction to solve with detuning output prescribed.
-/

public section
noncomputable section
namespace Branching.Stab.Laser.Solving
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "pp" => pulse.poly

variable {θ : Turf} {P R : ℝ}

@[expose] def Beat [Tracks] (t : Take θ) (z : ℂ) (v : Cx (Song θ)) : Prop :=
  (∀ w, t.Flows (v w)) ∧ Cx.map (Song.shift t.P 1) v = z • v

lemma Beat.rhythm [Tracks] {t : Take θ} {z : ℂ} {v}
    (hv : Beat t z v) (hm : (stall θ θ.mid).mem (Cx.map (t.slice 0) v)) :
    Rhythm t z v := by
  obtain ⟨_, hm⟩ := hm
  exact ⟨fun w => ⟨hv.1 w, ⟨_, Gauge.cx_apply hm w⟩⟩, hv.2⟩

/-- WP consequence we also need: any twisted drive + datum with zero
fault produces a twisted song. -/
class EmitAPI [Tracks] : Prop where
  emit {θ : Turf} {t : Take θ} {z : ℂ} {d : Cx Drive} {x : Booth θ}
    (ht : t.Ready) {j : ℝ} (hj : θ.Level θ.roof j) (hz : z ≠ 0)
    (pitch : ∀ n : ℤ, Cx.map (Drive.shift t.P n) d = z^n • d)
    (admit : ∀ w, t.Admit j (d w))
    (hx : (stall θ j).mem x)
    (fault : t.fault z x d = 0) :
    ∃ v, Beat t z v ∧ Cx.map Song.drive v = d ∧ Cx.map (t.slice 0) v = x

lemma Pitch.admit {j : ℝ} {t : Take θ} {z : ℂ} {d : Cx Drive}
    (h : Pitch P z d) (e : t.P = P) (hR : 0 < R)
    (hd : (hall θ P j R).cx.mem d) (w) : t.Admit j (d w) := by
  subst P
  obtain ⟨c, hd⟩ := hd
  refine ⟨_, add_pos hR zero_lt_one, fun n => ?_⟩
  rw [← Cx.map_apply, h, Cx.smul_apply]
  exact ⟨_, Gauge.cx_apply hd _⟩

/-! ## Correcting the data -/

section Correct

variable [Tracks]

lemma fault_add (t : Take θ) (z : ℂ) (x y : Booth θ) (d e : Cx Drive) :
    t.fault z (x+y) (d+e) = t.fault z x d + t.fault z y e := by
  rw [Take.fault, smul_add, map_add, map_add, add_add_add_comm (Cx.map _ x), add_sub_add_comm]
  rfl

lemma Rhythm.fault [StateAPI] {t : Take θ} {z : ℂ} {v : Cx (Song θ)} {j : ℝ}
    (h : Rhythm t z v) (ht : t.Ready) (e : t.P = P) (hR : 0 < R)
    (hd : (hall θ P j R).cx.mem (Cx.map Song.drive v)) :
    t.fault z (Cx.map (t.slice 0) v) (Cx.map Song.drive v) = 0 := by
  subst P
  rw [Take.fault, sub_eq_zero, ← map_smul, ← h.2]
  apply DFunLike.ext
  intro w
  obtain ⟨_, hd⟩ := hd
  have sp : t.Spool (v w).tape := ⟨_, add_pos hR zero_lt_one, _, (Gauge.cx_apply hd w).2.1⟩
  have play := (h.1 w).1
  rw [Cx.map_apply, Cx.map_apply, ht.slice_shift play sp, Int.cast_one, one_mul, zero_add]
  exact ht.step (ht.short play)

structure Link (P R : ℝ) (s t : Hy (Take θ)) (z : Hy ℂ) (k : Hy Cord) : Prop where
  mat : Matinee P R s t
  unit : Ev (‖z‖ = 1)
  duel : Duel s R z False
  chord : Chord θ R k

variable [StateAPI] [ThawAPI] [EmitAPI]
variable {s t : Hy (Take θ)} {z : Hy ℂ} {k : Hy Cord}

omit [ThawAPI] [EmitAPI] in
lemma moved_fault (l : Matinee P R s t)
    {x : Hy (Booth θ)} {d d' : Hy (Cx Drive)} {j k : ℝ}
    (hj : θ.Level θ.roof j) (hk : θ.Level θ.roof k) (hjk : j ≤ k-10)
    (hx : x ≲g[pp, stall θ k] 1)
    (hd : d ≲g[pp, (hall θ P k R).cx] 1)
    (hd' : d' - d ≺₀g[pp, (hall θ P j R).cx] 1)
    (old : s.fault z x d ≺₀g[pp, stall θ j] 1) :
    t.fault z x d' ≺₀g[pp, stall θ j] 1 := by
  have a := stall_down (A_close l hk hx) hjk
  have c := stall_down (kick_close l hk hd) hjk
  have b := kick_cost l.new l.pos hj hd'
  refine (stallV.sub old (stallV.add a (stallV.add b c))).congr (.of_forall ?_)
  intro
  rw [Take.fault, Take.fault, map_sub, sub_add_sub_cancel, sub_add_sub_comm, sub_sub_sub_cancel_right]

lemma Deal.strike {Q} [GRel Q pp] {U : Type} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [CompleteSpace U] {K : Hy (Route U)}
    (l : Deal P R s t z K) {j} (hj : Melts θ P z j)
    {x : Hy (Booth θ)} {d : Hy (Cx Drive)} (pitch : Ev (Pitch P z d))
    (hx : x ≲g[pp, stall θ (j-1)] 1)
    (hd : d ≲g[pp, (hall θ P j R).cx] 1)
    (hf : GBound Q (stall θ j) (t.fault z x d) 1) :
    ∃ (u : Hy (Cx U)) (v : Hy (Cx (Song θ))),
      Ev (Beat t z v) ∧
      (θ.mid ≤ j-1 → Ev (Rhythm t z v)) ∧
      Ev (Cx.map Song.drive v = d + K u) ∧
      GBound Q harp u 1 ∧ GBound Q (stall θ (j-1)) (Cx.map (t.slice 0) v - x) 1 := by
  obtain ⟨y, u, hy, hu, e⟩ := l.solve hj (stallV.neg hf)
  have hm := (stallV.add hx hy.bound).mem
  have ha := (hall_down (hallV.cx.add hd (l.route hj.ok.2 hu.bound))
    (sub_le_self _ zero_le_one)).mem
  obtain ⟨_, _, hz⟩ := l.outside
  have play : Ev (∃ v, Beat t z v ∧
      Cx.map Song.drive v = d + K u ∧ Cx.map (t.slice 0) v = x+y) := by
    filter_upwards [l.mat.new.venue, l.mat.new.period, hz, pitch, l.pitch, hm, ha, e]
      with i ht ep hz pitch route hm ha e
    have ph := pitch.add (route u)
    exact EmitAPI.emit ht hj.below (norm_ne_zero_iff.mp ((Real.exp_pos _).trans_le hz).ne')
      (by rw [ep]; exact ph) (ph.admit ep l.mat.pos ha) hm (by rw [fault_add, e, add_neg_cancel])
  obtain ⟨v, hv⟩ := ev_exists.mp play
  refine ⟨u, v, hv.mono fun h => h.1, ?_, hv.mono fun h => h.2.1, hu, hy.congr ?_⟩
  · intro lo
    filter_upwards [hv, (stall_down (stallV.add hx hy.bound) lo).mem] with i hv hm
    exact hv.1.rhythm (by rwa [hv.2.2])
  filter_upwards [hv] with i hv
  rw [hv.2.2, add_sub_cancel_left]

lemma Link.strike {Q} [GRel Q pp] (l : Link P R s t z k)
    {x : Hy (Booth θ)} {d : Hy (Cx Drive)} (pitch : Ev (Pitch P z d))
    (hx : x ≲g[pp, stall θ (foyer θ)] 1)
    (hd : d ≲g[pp, (hall θ P (gate θ) R).cx] 1)
    (hf : GBound Q (stall θ (gate θ)) (t.fault z x d) 1) :
    ∃ (u : Hy (Cx Codec.X)) (v : Hy (Cx (Song θ))),
      Ev (Rhythm t z v) ∧
      Ev (Cx.map Song.drive v = d + send θ z (Cx.map k u)) ∧
      GBound Q harp u 1 ∧ GBound Q (stall θ (foyer θ)) (Cx.map (t.slice 0) v - x) 1 := by
  obtain ⟨fo, level, _, lo⟩ := stairs l.mat.new.valid
  have gap : gate θ - 1 = foyer θ := by unfold gate foyer; rarith
  have hj : Melts θ P z (gate θ) := ⟨level, gap.symm ▸ fo,
    .inl ⟨lo.trans foyer_gate, θ.S+500, by simp [gate]⟩⟩
  rw [← gap] at hx lo ⊢
  obtain ⟨u, v, _, hv, h⟩ := (deal l.mat l.unit l.duel l.chord).strike hj pitch hx hd hf
  exact ⟨u, v, hv lo, h⟩

lemma Link.change (l : Link P R s t z k)
    {w : Hy (Cx (Song θ))} (hw : Ev (Rhythm s z w))
    (hd : Cx.map Song.drive w ≲g[pp, (hall θ P (halltop θ) R).cx] 1)
    (hx : Cx.map (s.slice 0) w ≲g[pp, stall θ (halltop θ)] 1)
    {d : Hy (Cx Drive)} (pitch : Ev (Pitch P z d))
    (hd' : d - Cx.map Song.drive w ≺₀g[pp, (hall θ P (gate θ) R).cx] 1) :
    ∃ (u : Hy (Cx Codec.X)) (v : Hy (Cx (Song θ))),
      Ev (Rhythm t z v) ∧
      Ev (Cx.map Song.drive v = d + send θ z (Cx.map k u)) ∧
      u ≲g[pp, harp] 1 ∧
      Cx.map (t.slice 0) v ≲g[pp, stall θ (foyer θ)] 1 ∧
      Cx.map mainLine v - Cx.map mainLine w ≺₀g[pp, (clarity θ).cx] 1 := by
  obtain ⟨fo, ga, hi, _⟩ := stairs l.mat.new.valid
  have ghi : gate θ ≤ halltop θ - 10 := by unfold gate halltop; rarith
  have gh := ghi.trans (sub_le_self _ (by norm_num))
  have fg := foyer_gate (θ := θ)
  have hx' := stall_down hx (fg.trans gh)
  have cost : d ≲g[pp, (hall θ P (gate θ) R).cx] 1 :=
    (hallV.cx.add hd'.bound (hall_down hd gh)).congr (.of_forall (sub_add_cancel ..))
  have fault : t.fault z (Cx.map (s.slice 0) w) d ≺₀g[pp, stall θ (gate θ)] 1 := by
    refine moved_fault l.mat ga hi ghi hx hd hd' (stallV.zero.congr ?_)
    filter_upwards [hw, l.mat.old.venue, l.mat.old.period, hd.mem] with i hw hv ep hm
    exact (hw.fault hv ep l.mat.pos hm).symm
  obtain ⟨u, v, hv, e, hu, hxv⟩ := l.strike pitch hx' cost fault
  refine ⟨u, v, hv, e, hu.bound,
    (stallV.add hxv.bound hx').congr (.of_forall (sub_add_cancel ..)),
    compare l.mat l.unit fo hw hv (hall_down hd (fg.trans gh)) hx' ?_ hxv⟩
  refine (hallV.cx.add (hall_down hd' fg)
    (send_cost l.unit (chord_cx l.chord hu))).congr ?_
  filter_upwards [e] with i e
  rw [e, sub_add_eq_add_sub]

end Correct

/-! ## Transfer of approximate columns -/

section Transfer

lemma band_drive (z : ℂ) (b : Cx (Band θ)) :
    Cx.map Song.drive (Band.wind z b) =
      Cx.map Drive.accel (Cx.map Band.source b) + send θ z (Cx.map Band.page b) := by
  apply DFunLike.ext
  intro w
  apply Drive.ext <;> simp [send, Band.tape_apply]

variable [Tracks] {s t : Hy (Take θ)} {z : Hy ℂ} {k : Hy Cord}
variable [StateAPI] [ThawAPI] [EmitAPI]

lemma Link.transfer (l : Link P R s t z k) {b : Hy (Cx (Band θ))} (h : Spur s R z b) :
    ∃ (u : Hy (Cx Codec.X)) (v : Hy (Cx (Song θ))),
      Ev (Rhythm t z v) ∧
      Ev (Cx.map Song.drive v = send θ z (Cx.map k u)) ∧
      u ≲g[pp, harp] 1 ∧
      Cx.map (t.slice 0) v ≲g[pp, stall θ (foyer θ)] 1 ∧
      Cx.map mainLine v - Cx.map Band.u b ≺₀g[pp, (clarity θ).cx] 1 := by
  have a : Cx.map Drive.accel (Cx.map Band.source b)
      ≺₀g[pp, (hall θ P (halltop θ) R).cx] 1 :=
    h.source.map (.of_forall fun _ hs => ⟨hs.1, fun _ _ hx =>
      volume_restrict (volume_accel (hs.2 hx)) (subset_univ _)⟩)
  obtain ⟨x, hx, p⟩ := chord_approx l.chord h.wide l.mat.pos
  have hd : Cx.map Song.drive (Band.wind z b)
      ≲g[pp, (hall θ P (halltop θ) R).cx] 1 := by
    simp only [band_drive]
    exact hallV.cx.add a.bound (send_cost l.unit (wide_bound h.wide l.mat.pos))
  have diff : send θ z (Cx.map k x) - Cx.map Song.drive (Band.wind z b)
      ≺₀g[pp, (hall θ P (gate θ) R).cx] 1 := by
    refine hall_down ((hallV.cx.neg (hallV.cx.add a (send_cost l.unit p))).congr ?_)
      (by unfold gate halltop; rarith)
    refine .of_forall ?_
    intro
    rw [map_sub, band_drive, ← add_sub_assoc, neg_sub]
  obtain ⟨u, v, hv, e, hu, hxv, g⟩ := l.change (h.plays.and h.shift) hd h.slice
    (filter_all _ => pitch_send ¡(l.unit) _) diff
  refine ⟨x+u, v, hv, ?_, harpV.add hx hu, hxv, g⟩
  filter_upwards [e] with i e
  rw [e, map_add, map_add]

omit [Tracks] [StateAPI] [ThawAPI] [EmitAPI] in
def dub (p : Cx Page) (v : Cx (Song θ)) : Cx (Band θ) :=
  Cx.ofLinear ((0 : ℂ →ₗ[ℝ] Ground (Ten ℝ)).prod
    (p.toLinear.prod (Song.body.comp v.toLinear)))

omit [Tracks] [StateAPI] [ThawAPI] [EmitAPI] in
lemma dub_wind {z : ℂ} {p : Cx Page} {v : Cx (Song θ)}
    (e : Cx.map Song.drive v = send θ z p) : Band.wind z (dub p v) = v := by
  apply DFunLike.ext
  intro w
  exact Song.ext (DFunLike.congr_fun e.symm w) rfl

lemma Link.nil (l : Link P R s t z k) {b : Hy (Cx (Band θ))} (h : Spur s R z b) :
    ∃ d : Hy (Cx (Band θ)), CueWind t R z d ∧ Cx.map Band.u d - Cx.map Band.u b
      ≺₀g[pp, (clarity θ).cx] 1 := by
  obtain ⟨u, v, hv, e, hu, hxv, g⟩ := l.transfer h
  refine ⟨dub (Cx.map k u) v, ⟨?_, ?_, ?_, ?_⟩, g⟩
  · filter_upwards [hv, e] with i hv e
    rw [dub_wind e]
    exact ⟨e, hv.2, hv.1⟩
  · exact l.chord.box.mono fun h w => h (u w)
  · change Cx.map k u ≲g[pp, (Page.gauge (fret θ)).cx] 1
    exact (chord_cx l.chord hu).map
      (.of_forall fun _ hp => ⟨hp.1, fun _ _ hx => (hp.2 hx).2⟩)
  · refine hxv.congr ?_
    filter_upwards [e] with i e
    rw [dub_wind e]

end Transfer

/-! ## Real periodic variation with prescribed forcing -/

abbrev Row (θ : Turf) := Codec.X × Song θ
abbrev Tone (r : Gear.Rack) := r.nodes → ℝ

variable [Tracks] {s t : Hy (Take θ)} {k : Hy Cord}

/-- An admissible real row with field cost. -/
structure Act (t : Hy (Take θ)) (k : Hy Cord) (d : Hy Drive) (p : Hy (Row θ)) : Prop where
  cycle : Ev (Cycle t p.2)
  drive : Ev (p.2.drive = d + keyDrive θ k p.1)
  cost : p.1 ≲g[pp, key] 1
  slice : t.slice 0 p.2 ≲g[pp, stGauge θ (foyer θ)] 1
  field : mainLine p.2 ≲g[pp, clarity θ] 1

variable [StateAPI]

lemma Cycle.add {t : Take θ} {u v : Song θ} (hu : Cycle t u) (hv : Cycle t v) :
    Cycle t (u+v) := by
  refine ⟨⟨(t.flowSpace ..).add_mem hu.1.1 hv.1.1, ?_⟩, ?_⟩
  · rw [map_add]
    exact st_valid.dom.add_mem hu.1.2 hv.1.2
  · rw [map_add, hu.2, hv.2]

lemma plays_smul {t : Take θ} {u : Song θ} (hu : t.Plays u) (a : ℝ) :
    t.Plays (a • u) :=
  ⟨(t.flowSpace ..).smul_mem a hu.1,
    by rw [map_smul]; exact st_valid.dom.smul_mem a hu.2⟩

lemma Cycle.smul {t : Take θ} {u : Song θ} (hu : Cycle t u) (a : ℝ) :
    Cycle t (a • u) := ⟨plays_smul hu.1 _, by rw [map_smul, hu.2]⟩

lemma Link.act (l : Link P R s t 1 k)
    {u : Hy (Cx Codec.X)} {v : Hy (Cx (Song θ))}
    (hu : u ≲g[pp, harp] 1) (hv : Ev (Rhythm t 1 v))
    {d : Hy Drive} (hd : d ≲g[pp, hall θ P (foyer θ) R] 1)
    (e : Ev (Cx.map Song.drive v = Cx.single d + send θ 1 (Cx.map k u)))
    (hx : Cx.map (t.slice 0) v ≲g[pp, stall θ (foyer θ)] 1) :
    Act t k d (u.re, v.re) := by
  have cycle : Ev (Cycle t v.re) := by
    filter_upwards [hv] with i hv
    have g := hv.2
    rw [one_smul] at g
    exact ⟨hv.1 _, DFunLike.congr_fun g 1⟩
  have drive : Ev (v.re.drive = d + keyDrive θ k u.re) := by
    filter_upwards [e] with i e
    rw [send_key] at e
    exact (DFunLike.congr_fun e 1).trans
      (congrArg (· + keyDrive θ k u.re) (Cx.single_re _))
  have cost := keyV.cx_re hu
  have slice : t.slice 0 v.re ≲g[pp, stGauge θ (foyer θ)] 1 := stV.cx_re hx
  refine ⟨cycle, drive, cost, slice, ?_⟩
  obtain ⟨_, g, c⟩ := show_cost l.mat.new (stairs l.mat.new.valid).1 l.mat.pos cycle
    ((hallV.add hd (key_cost l.chord (gbound_ofNorm_iff.mp cost))).congr
      (drive.mono Eq.symm)) slice
  exact ⟨_, g.mono fun h => h.field, c⟩

lemma Link.forced [ThawAPI] [EmitAPI] (l : Link P R s t 1 k)
    {f : Hy (Ground (Ten ℝ))} {a : Hy Frame.Rates} (hp : Ev (Function.Periodic f t.P))
    (hd : force f a ≲g[pp, hall θ P (gate θ) R] 1) :
    ∃ p : Hy (Row θ), Act t k (force f a) p := by
  have pitch : Ev (Pitch P 1 (Cx.single (force f a))) := by
    filter_upwards [hp, l.mat.new.period] with i hp ep
    rw [ep] at hp
    intro n
    rw [map_single, force, map_add, Drive.shift_accel, Drive.shift_rate,
      funext (hp.int_mul n), one_zpow, one_smul]
  have hd' := hallV.cx_single hd
  have fault : t.fault 1 0 (Cx.single (force f a)) ≲g[pp, stall θ (gate θ)] 1 := by
    simp only [Take.fault, smul_zero, map_zero, zero_add, zero_sub]
    exact stallV.neg (kick_cost l.mat.new l.mat.pos (stairs l.mat.new.valid).2.1 hd')
  obtain ⟨u, v, hv, e, hu, hx⟩ := l.strike pitch stallV.zero hd' fault
  simp only [sub_zero] at hx
  exact ⟨_, l.act hu hv (gate_down hd) e hx⟩

lemma complex_spur {c : Hy (Band θ)} (h : SpurR s R c) :
    Spur s R 1 (Cx.single c) := by
  constructor
  · simp only [map_single]
    refine ⟨?_, fun n => (Page.gauge_valid _).evValid.cx_single (h.page n)⟩
    filter_upwards [h.box] with i box
    intro w
    rw [Cx.single_apply]
    exact (Page.supported _).smul_mem _ box
  all_goals simp only [Band.wind_one, map_single]
  · exact drum_valid.evValid.cx_single h.source
  · filter_upwards [h.plays] with i hp
    intro w
    rw [Cx.single_apply]
    exact plays_smul hp _
  · filter_upwards [h.shift] with i hs
    rw [hs, one_smul]
  · exact stV.cx_single h.slice

lemma Link.transfer_real [ThawAPI] [EmitAPI] (l : Link P R s t 1 k)
    {c : Hy (Band θ)} (h : SpurR s R c) :
    ∃ p : Hy (Row θ), Act t k 0 p ∧
      mainLine p.2 - c.u ≺₀g[pp, clarity θ] 1 := by
  obtain ⟨u, v, hv, e, hu, hx, g⟩ := l.transfer (complex_spur h)
  refine ⟨_, l.act hu hv hallV.zero ?_ hx, ?_⟩
  · simpa
  · refine (clarityV.cx_re g).congr (.of_forall ?_)
    intro
    rw [map_single]
    change mainLine v.re - (Cx.single c.u).re = _
    rw [Cx.single_re]

/-! ## Detuning rows -/

variable {r : Gear.Rack}

def Hit (t : Hy (Take θ)) (k : Hy Cord) (r : Gear.Rack) (d : Hy Drive)
    (y : Hy (Tone r)) : Prop :=
  ∃ p : Hy (Row θ), Act t k d p ∧ Ev (t.dtune r (mainLine p.2) = y)

lemma hit_zero (ha : Audition s t R r) : Hit t k r 0 0 := by
  refine ⟨(0, 0), ⟨.of_forall ?_, .of_forall ?_, keyV.zero, ?_, ?_⟩, ?_⟩
  · intro
    exact ⟨⟨(t.flowSpace ..).zero_mem, by rw [map_zero]; exact st_valid.dom.zero_mem⟩,
      map_zero _⟩
  · simp
  · simp only [map_zero]; exact stV.zero
  · simp only [map_zero]; exact clarityV.zero
  · filter_upwards [ha.smul] with i hg
    simpa using hg 0 Ground.Iso_valid.dom.zero_mem 0

lemma hit_add (ha : Audition s t R r) {d : Hy Drive} {x y : Hy (Tone r)}
    (hx : Hit t k r d x) (hy : Hit t k r 0 y) : Hit t k r d (x+y) := by
  obtain ⟨p, hp, gp⟩ := hx
  obtain ⟨q, hq, gq⟩ := hy
  refine ⟨(p.1+q.1, p.2+q.2), ⟨?_, ?_, keyV.add hp.cost hq.cost, ?_, ?_⟩, ?_⟩
  · exact (hp.cycle.and hq.cycle).mono fun h => h.1.add h.2
  · filter_upwards [hp.drive, hq.drive] with i ep eq
    simp only [map_add, ep, eq, zero_add, add_assoc]
  · simp only [map_add]
    exact stV.add hp.slice hq.slice
  · simp only [map_add]
    exact clarityV.add hp.field hq.field
  · filter_upwards [ha.add, hp.field.mem, hq.field.mem, gp, gq] with i e mp mq gp gq
    exact (congrArg (t.dtune r) (map_add mainLine _ _)).trans
      ((e _ _ mp mq).trans (congrArg₂ (· + ·) gp gq))

lemma hit_smul (ha : Audition s t R r) {x : Hy (Tone r)} {a : Hy ℝ}
    (hx : Hit t k r 0 x) (hc : a ≲[pp] 1) : Hit t k r 0 (a • x) := by
  obtain ⟨p, hp, gp⟩ := hx
  refine ⟨(a • p.1, a • p.2), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact filter_all _ => (¡(hp.cycle)).smul a
  · filter_upwards [hp.drive] with i ep
    simp only [map_smul, ep, zero_add]
  · simpa only [one_mul] using keyV.smul hc hp.cost
  · simpa only [map_smul, one_mul] using stV.smul hc hp.slice
  · simpa only [map_smul, one_mul] using clarityV.smul hc hp.field
  · filter_upwards [ha.smul, hp.field.mem, gp] with i e mp gp
    simp only [map_smul, e _ mp, gp]

omit [Tracks] [StateAPI] in
private lemma solve_small {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ι → ℝ)
    (h : ∑ i, ‖b i - Pi.single i 1‖ ≤ 1/2) (y : ι → ℝ) :
    ∃ a : ι → ℝ, (∑ i, a i • b i) = y ∧ ‖a‖ ≤ 2 * ‖y‖ := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := fun a => ∑ i, a i • b i
    map_add' := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by simp [Finset.smul_sum, mul_smul]
  }
  have cost (a) : ‖a‖ ≤ 2*‖L a‖ := by
    have g : L a - a = ∑ i, a i • (b i - Pi.single i 1) := by
      simp [smul_sub, Finset.sum_sub_distrib, ← Pi.single_smul, L, Finset.univ_sum_single]
    have g' : ‖L a - a‖ ≤ ‖a‖ * (1/2) := by
      rw [g]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (norm_nonneg a))
      rw [Finset.mul_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm ..) (norm_nonneg _)
    rarith [g', norm_sub_norm_le a (L a), norm_sub_rev a (L a)]
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun a ha => ?_
    simpa [ha] using cost a
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.mp inj y
  exact ⟨a, rfl, cost _⟩

variable [ThawAPI] [EmitAPI]

lemma Link.hit_near (l : Link P R s t 1 k) (ha : Audition s t R r) (i : r.nodes) :
    ∃ y : Hy (Tone r), Hit t k r 0 y ∧ ‖y - Pi.single i 1‖ ≺₀ 1 := by
  obtain ⟨c, hc, e⟩ := ha.spur i
  obtain ⟨p, hp, g⟩ := l.transfer_real hc
  refine ⟨_, ⟨p, hp, .of_forall rfl⟩, ?_⟩
  have a := (strict (ha.tiny _ g)).strict.little
  refine Bound.trans_little ?_ (a.add e)
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  have cm := (clarityV.sub hp.field g.bound).mem
  simp only [sub_sub_cancel] at cm
  filter_upwards [ha.add, g.mem, cm] with i e m cm
  have eq := e _ _ m cm
  rw [sub_add_cancel] at eq
  rw [eq, add_sub_assoc]
  exact norm_add_le ..

lemma Link.hit (l : Link P R s t 1 k) (ha : Audition s t R r)
    {y : Hy (Tone r)} (hy : ‖y‖ ≲[pp] 1) : Hit t k r 0 y := by
  choose b hb e using l.hit_near ha
  let B : Hy (r.nodes → Tone r) := fun i => b i
  have err : (∑ i, ‖B i - Pi.single i 1‖) ≺₀ 1 :=
    Little.sum (f := fun i => ‖B i - Pi.single i 1‖) fun i _ => e i
  have g : Ev (∃ a : Tone r, (∑ i, a i • B i) = y ∧ ‖a‖ ≤ 2 * ‖y‖) := by
    filter_upwards [err (show 0 < 1/2 by norm_num)] with i h
    rw [abs_one, mul_one] at h
    exact solve_small B ((le_abs_self _).trans h) _
  obtain ⟨a, ga⟩ := ev_exists.mp g
  have coeff (i) : a i ≲[pp] 1 := by
    refine Budget.Bound.trans ?_ hy
    apply pulse.poly.of_at (pulse.poly.const 2)
    filter_upwards [ga] with j ga
    rw [abs_norm]
    exact (norm_le_pi_norm a i).trans ga.2
  have each (S : Finset r.nodes) : Hit t k r 0 (∑ i ∈ S, a i • B i) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact hit_zero ha
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact hit_add ha (hit_smul ha (hb i) (coeff i)) ih
  obtain ⟨p, hp, e⟩ := each Finset.univ
  exact ⟨p, hp, filter_all _ => (¡e).trans (¡ga).1⟩

lemma Link.loaded (l : Link P R s t 1 k) (ha : Audition s t R r) : Loaded t r k := by
  intro f a hp hf hi hg
  obtain ⟨p, hp⟩ := l.forced hp (force_cost hf hi hg)
  have x : Hit t k r (force f a) (t.dtune r (mainLine p.2)) := ⟨p, hp, .of_forall rfl⟩
  have y : Hit t k r 0 (- t.dtune r (mainLine p.2)) :=
    l.hit ha (by simp only [norm_neg]; exact ha.cost _ hp.field)
  obtain ⟨q, hq, e⟩ := hit_add ha x y
  refine ⟨q.1, q.2, gbound_ofNorm_iff.mp hq.cost, hq.slice, ?_⟩
  filter_upwards [hq.cycle, hq.drive, e] with i cy dr de
  rw [add_neg_cancel] at de
  exact ⟨cy.1, cy.2, dr.trans (force_key ..), de⟩

lemma Link.rank (l : Link P R s t 1 k) (ha : Audition s t R r) :
    Ev (∀ y, ∃ p v, Page.Built θ p ∧ t.Loop p v ∧ t.dtune r v.u = y) := by
  refine ev_forall.mpr fun y => ?_
  have h : Hit t k r 0 ((‖y‖+1)⁻¹ • y) := by
    apply l.hit ha
    apply pulse.poly.of_bound
    refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨p, hp, e⟩ := h
  filter_upwards [hp.cycle, hp.drive, hp.field.mem, e, ha.smul, l.chord.box]
    with i cy dr mem de sm box
  let a := ‖y‖+1
  have cy' := cy.smul a
  refine ⟨Page.long θ (k (a • p.1)), a • p.2,
    ⟨_, add_pos l.mat.pos zero_lt_one, _, box _, rfl⟩, ⟨?_, cy'.2, cy'.1⟩, ?_⟩
  · change _ = keyDrive θ k (a • p.1)
    rw [map_smul, dr, zero_add, map_smul]
  · change t.dtune r (mainLine (a • p.2)) = _
    rw [map_smul, sm _ mem, de, smul_inv_smul₀ (by unfold a; positivity)]

lemma solved (h : Matinee P R s t) (hk : Chord θ R k) : Solved P R s t k where
  conquer hz hd := conquer h hz hd hk
  pin := pin h
  nil hz hd := Link.nil ⟨h, hz, hd, hk⟩
  rank hd := Link.rank (k := k) ⟨h, .of_forall norm_one, hd, hk⟩
  loaded hd := Link.loaded ⟨h, .of_forall norm_one, hd, hk⟩

end Branching.Stab.Laser.Solving

namespace SBAssembly

open Branching Branching.Stab Branching.Stab.Laser Branching.Stab.Laser.Solving

scoped instance [Tracks] [StateAPI] [ThawAPI] [EmitAPI] [SmoothBranching.Cusp.Engine] [LawAPI] :
    SolverAPI where
  solved := solved
  power := power

end SBAssembly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
