module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Coda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Sea
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph.Intake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegram
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra

/-!
# Limits and final solution

## Through convergence of both series

ADS qpre: high solutions and low leaks converge. Use halos on both:
the rectangular one for recovering a regular high solution, and the
hear tap's `thru` (in particular, its annular halo) to ensure the low
limit is admissible at the refined plan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd
open Filter
open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {T U : BandSpec} {f g : Burden} {n : ℕ} {v v' : ℝ}

section
omit [Loom] [Tidy]

lemma screen_iff {a : Dials} : Kiosk.CostK v a ↔ Price v a := by
  constructor
  · intro h
    exact price_pi_iff.mpr fun t => price_prod_iff.mpr
      ⟨price_pi_iff.mpr fun n => (h (t,n)).fst, (h (t,KSph.toSph 0)).snd⟩
  · intro h p
    have h := h.apply p.1
    exact (h.fst.apply _).pair h.snd

end

structure Tall (D : Set (KV 4)) (v : ℝ) (f : Burden) : Prop where
  bulk (θ x) : x ∈ D → Price v (f.1 θ x)
  dials : Price v f.2

/-- Uniform through convergence. -/
def Receives (D : Set (KV 4)) (u : ℕ → Burden) (f : Burden) : Prop :=
  ∀ v, ∀ᶠ n in atTop, Tall D v (u n - f)

section
omit [Tidy]

variable {D D' : Set (KV 4)} {u : ℕ → Burden}

lemma Receives.mono (h : Receives D u f) (i : D' ⊆ D) : Receives D' u f :=
  fun p => (h p).mono fun _ k => ⟨fun _ _ hx => k.bulk _ _ (i hx), k.dials⟩

lemma Receives.bulk (h : Receives D u f) (θ x) (hx : x ∈ D) :
    LimZ atTop (fun n => (u n).1 θ x) (f.1 θ x) :=
  fun p => (h p).mono fun _ k => k.bulk _ _ hx

lemma Receives.dials (h : Receives D u f) : LimZ atTop (fun n => (u n).2) f.2 :=
  fun p => (h p).mono fun _ k => k.dials

lemma Tall.weak (h : Tall field v f) : Weak v f := ⟨h.bulk, screen_iff.mpr h.dials⟩

lemma Receives.weak (h : Receives field u f) (p : ℝ) :
    ∀ᶠ n in atTop, Weak p (u n - f) :=
  (h p).mono fun _ k => k.weak

lemma receives_exists (h : ∀ p, ∀ᶠ n in atTop, Tall D p (u (n+1) - u n)) :
    ∃ f, Receives D u f := by
  classical
  let y : ℕ → Burden := fun n => ((fun θ x => if x ∈ D then (u n).1 θ x else 0), (u n).2)
  have c : PriceCauchy y := by
    refine priceCauchy_of_succ fun p => (h p).mono fun n k => price_prod_iff.mpr ⟨?_, k.dials⟩
    refine price_pi_iff.mpr fun θ => price_pi_iff.mpr fun x => ?_
    simp only [y, Prod.fst_sub, Pi.sub_apply]
    split
    · exact k.bulk _ _ ‹_›
    · exact Price.zero.sub Price.zero
  obtain ⟨f, lim⟩ := c.complete
  refine ⟨f, fun p => (lim p).mono fun n k => ⟨fun θ x hx => ?_, k.snd⟩⟩
  simpa only [y, Prod.fst_sub, Pi.sub_apply, ite_eq_left hx] using (k.fst.apply θ).apply x

end

omit [Loom] [Tidy] in
lemma budget_high (v p : ℝ) : ∀ᶠ n in atTop, p ≤ budget v n := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((p-v)/s 440)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact sub_le_iff_le_add'.mp
    ((div_le_iff₀ (by zprice [])).mp (hm.le.trans (by exact_mod_cast hn)))

section

omit [Request] [Design] [Block] [Loom] [Tidy] in
lemma same_lim {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {u v : ℕ → A} {x y} (a : LimZ atTop u x) (b : LimZ atTop v y) (e : ∀ n, u n = v n) :
    x = y := (a.congr (.of_forall e)).uniq b

omit [Loom] [Tidy]

lemma symm_lim {u : ℕ → KMat 4 4} {x}
    (a : LimZ atTop u x) (e : ∀ n, (u n).IsSymm) : x.IsSymm :=
  same_lim (a.linear (Matrix.transposeLinearEquiv ..).toLinearMap) a e

lemma hol_lim [ArcTheory] {A B : Type} [Arcs A] [Prices B] [Arcs B] [AddCommGroup B]
    [Module K B] [Cart B] {u : ℕ → A → B} {D : Set A} {f}
    (hol : ∀ n, Hol (u n) D) (h : ∀ x ∈ D, LimZ atTop (fun n => u n x) (f x)) : Hol f D :=
  fun _ ha hm => arc_of_limZ (.of_forall fun n => hol n ha hm) (fun _ hz => h _ (hm hz))

lemma pad_of {y : KV 3} {t} (hy : ktx t y ∈ field) : Pad y :=
  ksp_ktx t y ▸ (show Pad (ksp _) from hy)

end

namespace Receives

omit [Tidy]

variable {u : ℕ → Burden}

lemma neat (h : Receives field u f) (hu : ∀ n, NeatB ftn (u n))
    (reg : SmoothZ (Function.uncurry f.1) (Set.univ ×ˢ field))
    (kn : NeatK (K.pi / ftn) f.2) :
    NeatB ftn f := by
  refine ⟨⟨⟨?_, ?_⟩, reg⟩, fun _ _ hx => symm_lim (h.bulk _ _ hx) (fun n => (hu n).symm _ _ hx),
    ?_, ?_, ?_, kn, ?_⟩
  · exact fun _ hx _ _ hk =>
      same_lim (h.bulk _ _ hx) (h.bulk _ _ hx) (fun n => (hu n).smooth.phase _ hx _ _ hk)
  · exact fun _ _ _ hx _ hj =>
      same_lim (h.bulk _ _ ((pad_of hx).mem _)) (h.bulk _ _ hx)
        (fun n => (hu n).smooth.time _ _ _ hx _ hj)
  · exact fun _ _ _ hx => same_lim (h.bulk _ _ ((pad_of hx).mem _)) (h.bulk _ _ hx)
      (fun n => (hu n).deck _ _ _ hx)
  · intro _ _ x hx
    have p : Pad (-x) := by unfold Pad; rw [krad_neg]; exact pad_of hx
    exact same_lim (h.bulk _ _ (p.mem _)) (((LimZ.const _).mul (h.bulk _ _ hx)).mul (.const _))
      (fun n => (hu n).invt _ _ _ hx)
  · intro _ x hx
    have d : x ∈ field := ⟨hx.1, hx.2.trans room.le⟩
    exact same_lim (h.bulk _ _ d) (h.bulk _ _ d) (fun n => (hu n).neutral _ _ hx)
  · intro t _
    have l := (h.dials.apply t).fst
    exact same_lim (l.apply _) (l.apply _) (fun n => (hu n).evenK _ _)

lemma wideK [ArcTheory] {P w} (h : Receives field u f)
    (k : ∀ n, Kiosk.WideK P w (u n).2) : Kiosk.WideK P w f.2 := by
  refine ⟨RegularZ.limit fun p => ?_, fun _ _ hj =>
    same_lim (h.dials.apply _) (h.dials.apply _) (fun n => (k n).per _ _ hj), ?_⟩
  · obtain ⟨n, c⟩ := (h.weak p).exists
    exact ⟨_, (k n).reg, fun x _ => c.screen x⟩
  · intro T n
    refine hol_lim (fun i => (k i).scan T n) ?_
    intro t _
    have l := h.dials.apply t
    exact (l.fst.apply _).pair l.snd

end Receives

variable [Solo] [Kiosk.Feedback]

namespace Series

variable (a : Series R X v f)

def L (n) := (a.seq n).low
def H (n) := (a.seq n).high
def E (n) := (a.seq n).error

include a in
lemma setup : Setup R X := (a.seq 0).hush.setup

lemma tail [BoxTheory] : Receives field a.E 0 := by
  intro p
  filter_upwards [budget_high v (p+10*life)] with n hn
  rw [sub_zero]
  have w := (a.seq n).hash.weak.mono (le_sub_iff_add_le.mpr hn)
  exact ⟨w.bulk, screen_iff.mp w.screen⟩

end Series

/-- Take the low limit using the matched format on the refined plan. -/
lemma Series.low [HearTheory] [HearReelTheory] (a : Series R X v f) :
    ∃ l, Receives field a.L l ∧ NeatB ftn l ∧
      (desk R X).Full 14 (v - 10 * life) l.1 ∧ (desk R X).Knows (v - 10 * life) l.2 := by
  have cfg := a.setup
  have inc : ∀ p, ∀ᶠ n in atTop, Tall ((desk R X).thru ftn) p (a.L (n+1) - a.L n) := by
    intro p
    filter_upwards [budget_high v (p+10*life)] with n hn
    have k := (a.step n).2.mono (le_sub_iff_add_le.mpr hn)
    exact ⟨k.full.price_thru cfg.valid mass, k.knows.price cfg.valid⟩
  obtain ⟨l, lim⟩ := receives_exists inc
  have u : (scope R X).Full 14 (v-10*life) (fun _ => l.1) := by
    refine .approx cfg.s_valid mass fun p => ?_
    obtain ⟨n, k⟩ := (lim p).exists
    exact ⟨_, (a.seq n).hush.scope_bulk, fun _ _ => k.bulk⟩
  have b : (scope R X).Knows (v-10*life) (fun _ => l.2) := by
    refine .approx cfg.s_valid fun p => ?_
    obtain ⟨n, k⟩ := (lim p).exists
    exact ⟨_, (a.seq n).hush.scope_knobs, fun _ _ => k.dials⟩
  have s : (desk R X).Full 14 _ _ := u.eval cfg.s_valid mass () trivial
  have k := b.knows () trivial
  have lim := lim.mono (field_thru _)
  refine ⟨l, lim, lim.neat (fun n => (a.seq n).hush.neat) ?_
    (cfg.valid.knows_cabin_iff.mp k).1.neat, s, k⟩
  exact (s.regularZ cfg.valid).smoothZ.mono
    (fun _ hx => ⟨trivial, field_thru _ hx.2⟩)

/-! ### High increments

Two properties: joint rectangular width, extra maneuver room near
the station. For the latter check the three fatter profiles: temporal
(from the pitch limit), wiggle (joint width), and roll (the favored yaw).
-/

abbrev span (R : Radio) := R.q.width + life
abbrev halo (R : Radio) := kThick (span R) field

structure Broad (R : Radio) (f : Burden) : Prop where
  reg : RegularZ (span R) (Function.uncurry f.1) (Set.univ ×ˢ field)
  around : Pose.Around R.q.width R.Q (stamp R.σ.ν f.1 0)

section
omit [Solo] [Kiosk.Feedback] [Tidy]

open HearWork in
lemma turn (Q : KMat 3 3) (hQ : Qᵀ * Q = 1) (φ t y) :
    pt t (angleAt (ktx t y)) (yaw Q φ (dirAt (ktx t y))) = ktx t (Pose.roll Q φ y) := by
  have rule (n : KS2) : (yaw Q φ n).1 = yawM Q φ *ᵥ n.1 := by
    have unit : krad (yawM Q φ *ᵥ n.1) = 1 := by
      rw [krad_rot (yaw_orth hQ _), n.krad_val]
    have nz : yawM Q φ *ᵥ n.1 ≠ 0 := by intro e; rw [e, krad_zero] at unit; exact zero_ne_one unit
    exact (KSph.val_toSph nz).trans (by rw [unit, inv_one, one_smul])
  have e := congrArg ksp (pt_at (ktx t y))
  rw [pt, ksp_ktx, ksp_ktx] at e
  rw [pt, rule, ← Matrix.mulVec_smul, e, Pose.roll_eq]

omit [Loom] in
lemma short (ht : T.OK) (x) (hx : x ∈ Pose.zone) : T.short .center (angleAt x) < 1 := by
  rw [BandSpec.short, rho_angleAt, rhoAt, BandSpec.N]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) (mon_pos _).le)
  have h : T.h ≤ life - s 470 := ht.top
  zprice +sign [ht.narrow, ht.span, h]

end

section
omit [Solo] [Kiosk.Feedback]

lemma Broad.zero : Broad R 0 := ⟨RegularZ.const _, fun _ _ => Hol.const _⟩

lemma Broad.add (h : Broad R f) (k : Broad R g) : Broad R (f+g) :=
  ⟨h.reg.add k.reg, h.around.add k.around⟩

end

section
variable [ParcelTheory] [BoxTheory] [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]

lemma Courier.broad (h : Courier R T v f) : Broad R f := by
  have s := h.radio.tested.stage
  have p := h.box.parcel
  have reg := p.regular s h.ok le_rfl
  refine ⟨reg.mono (fun _ hx => ⟨trivial, gate_sub_sea hx.2⟩),
    Pose.Around.of_three s.good.w0 s.good.ortho ?_ ?_ ?_⟩
  · intro t y hz
    exact (p.band s h.ok _ t y (gate_sub_sea (Pose.zone_subset hz))).hol.mono h.ok.top t
  · intro t y hz a ha hm
    refine (stamp_regular reg s.rate 0).hol _ (gate_sub_sea (Pose.zone_subset hz))
      ((Arc.const t).ktx ha) ?_
    intro z hx
    change High _ _
    rw [← ktx_sub, sub_self]
    exact High.ktx .zero (hm hx)
  · intro t y hz
    simp_rw [← turn R.Q s.good.ortho]
    have hv := (angleAt_mem_voyage s.good.w0 (by zprice [h.ok.high])).mpr
      (gate_sub_sea (r := T.r) (Pose.zone_subset hz))
    intro a ha hm
    obtain ⟨_, _, valid⟩ := s.good.valid
    have z := p.near_yaw s h.ok 0 t _ hv (short h.ok _ hz) (dirAt (ktx t y))
      (ha.pair (.const (dirAt (ktx t y))))
      (fun _ hz => ⟨High.mono (hm hz) (by zprice [valid.tier.2]), mem_kBall⟩)
    exact z

lemma Hash.broad (h : Hash R n v f) : Broad R f := by
  induction h with
  | packet h => exact h.broad
  | zero => exact .zero
  | add _ _ ih jh => exact ih.add jh

lemma Series.broad (a : Series R X v f) (n) : Broad R (a.H n) := by
  induction n with
  | zero => rw [Series.H, a.init]; exact .zero
  | succ n ih => rw [← sub_add_cancel (a.H _) (a.H n)]; exact (a.step n).1.broad.add ih

end

section
variable [ParcelTheory] [BoxTheory] [KmanTheory]

lemma Courier.halo_price (h : Courier R T v f) : Tall (halo R) (v-10*life) f := by
  have w := h.weak
  refine ⟨?_, screen_iff.mp w.screen⟩
  rintro θ x ⟨y, hy, hx⟩
  have s := h.radio.tested.stage
  refine h.box.parcel.price s h.ok θ (w.bulk θ) _ (sea_stay s.good.w0 (by zprice [h.ok.high])
    (gate_sub_sea hy) ?_)
  rw [max_eq_left (by zprice [s.good.w0, h.ok.radius_le])]
  exact hx

lemma Hash.halo_price (h : Hash R n v f) : Tall (halo R) (v-10*life) f := by
  induction h with
  | packet h => exact h.halo_price
  | zero => exact ⟨fun _ _ _ => Price.zero, Price.zero⟩
  | add _ _ ih jh => exact ⟨fun _ _ hx => (ih.bulk _ _ hx).add (jh.bulk _ _ hx), ih.dials.add jh.dials⟩

lemma Series.exists_high (a : Series R X v f) : ∃ g, Receives (halo R) a.H g := by
  refine receives_exists fun p => ?_
  filter_upwards [budget_high v (p+10*life+10*life)] with n hn
  simpa only [add_sub_cancel_right, H] using
    ((a.step n).1.mono (le_sub_iff_add_le.mpr hn)).halo_price

end

variable [BoxTheory]

lemma Series.weak_seq (a : Series R X v f) (n) : Weak (v - 20 * life) (a.H n) := by
  induction n with
  | zero => rw [Series.H, a.init]; exact .zero
  | succ n ih =>
    rw [← sub_add_cancel (a.H _) (a.H n)]
    refine Weak.add ((a.step n).1.weak.mono ?_) ih
    have : 0 ≤ (n:ℝ) * (s 440) := mul_nonneg (Nat.cast_nonneg _) (by zprice [])
    unfold budget
    linarith

lemma Series.weak_lim {a : Series R X v f} (h : Receives field a.H g) : Weak (v - 20 * life) g :=
  let ⟨n, k⟩ := (h.weak (v-20*life)).exists
  sub_sub_cancel (a.H n) g ▸ (a.weak_seq n).sub k

lemma Receives.broad [ArcTheory] {u}
    (h : Receives (halo R) u f) (k : ∀ n, Broad R (u n)) (hr : R.OK) : Broad R f := by
  refine ⟨RegularZ.limit fun p => ?_, fun x hx => ?_⟩
  · obtain ⟨n, b⟩ := (h p).exists
    refine ⟨_, (k n).reg, ?_⟩
    rintro y ⟨z, hz, hy⟩
    exact b.bulk _ _ ⟨_, hz.2, (mem_kBall_prod.mp hy).2⟩
  · have s := hr.tested.stage.good
    refine hol_lim (fun n => (k n).around x hx) (fun _ hy => ?_)
    exact h.bulk _ _ (subset_kThick (Pose.zone_subset (Pose.pose_zone s.w0 s.ortho hx hy)))

lemma Setup.span_le (cfg : Setup R X) : span R ≤ (s 840 : ℝ) := by
  change R.stage.w + life ≤ _
  zprice [cfg.tested.stage.good.width.2]

lemma Broad.reach (h : Broad R f) (cfg : Setup R X) :
    ReachPose R.q.width R.Q R.σ.ν f.1 :=
  ⟨(stamp_regular h.reg cfg.tested.stage.rate _).weaken cfg.span_le, h.around⟩

/-! ### Arrival at the station -/

open Kiosk

omit [Tidy] [BoxTheory] [Solo] [Kiosk.Feedback] in
lemma z_halo {x y} (hx : x ∈ cabinShell ftn) (hy : High life (y-x)) :
    ExactPrice 0 (kZ y) := by
  have h : Price life (krad (ksp x)) :=
    .of_le (by zprice []) (krad_nonneg _) hx.2
  have e := hy.ksp.price
  rw [ksp_sub] at e
  have p : Price life (rhoDisk y) := by
    change Price life (2 * krad (ksp y))
    zprice [h, e.krad_sub]
  zprice [Band.z_sub (by zprice []) p]

variable [BridgeTheory]

lemma through_here (cfg : Setup R X) (h : Tall (halo R) v (f-g))
    (y) (hy : y ∈ kThick R.q.width cabin) : Price v ((here R.Q f - here R.Q g).1 y) := by
  obtain ⟨x, hx, d⟩ := hy
  change High _ _ at d
  have k := cfg.transfer.cabin_price.1
  have e : High (span R) (toLab ftn R.Q y - toLab ftn R.Q x) := by
    unfold span toLab
    rw [← smul_sub, ← Matrix.mulVec_sub]
    zprice [d, k]
  have c := (cfg.transfer.lab_mem _).mpr hx
  have z := z_halo c (e.mono (le_add_of_nonneg_left cfg.tested.stage.good.w0))
  rw [← Coda.here_sub]
  simp only [here, dome, Kin.inner]
  zprice [k, z, h.bulk 0 _ ⟨_, Coda.shell_sub c, e⟩]

variable [ArcTheory] [BraceTheory] [WidthTheory]

lemma Receives.station {u} (h : Receives (halo R) u f) (cfg : Setup R X)
    (b : Broad R f) (k : ∀ n, R.Tangent (u n)) :
    NeatB ftn f ∧ Wide cycle R.q.width (here R.Q f) ∧ R.Fits f := by
  have wk := (h.mono subset_kThick).wideK (fun n => (k n).wide.screen)
  have neat := (h.mono subset_kThick).neat (fun n => (k n).neat) b.reg.smoothZ wk.neat
  have d := (cfg.cabin.dome neat).1
  have w : Wide cycle R.q.width (here R.Q f) := by
    refine ⟨⟨RegularZ.limit fun p => ?_, d.bulk.per, ?_⟩, wk, d.sym⟩
    · obtain ⟨n, i⟩ := (h p).exists
      exact ⟨_, (k n).wide.bulk.reg, through_here cfg i⟩
    · intro t y hy
      refine hol_lim (fun n => (k n).wide.bulk.scan t y hy) ?_
      intro s _
      have e : ktx s y ∈ cabin := by
        simpa only [cabin, Set.mem_ofPred, AxK.srad, ksp_ktx] using hy
      exact fun p => (h p).mono fun _ i => through_here cfg i _ (subset_kThick e)
  refine ⟨neat, w, Coda.dfits_closed cfg.tested.quiet.worthy.toShape Coda.cycle_pos
    cfg.tested.reliable w (fun p => ?_)⟩
  obtain ⟨n, i⟩ := ((h.mono subset_kThick).weak p).exists
  have e : Weak p (f-u n) := neg_sub (u n) f ▸ i.neg
  exact ⟨_, (k n).wide, Coda.lip_here cfg.seating ⟨e.bulk, e.screen⟩, (k n).fits⟩

end

/-!
## Closing wall conditions

ADS qpre: limit passages in analytic width. On an open set derivative
convergence follows already from pointwise convergence of analytic
fields. We apply this also to the Taylor coefficients at the wall,
using the halos maintained during the iteration.
-/

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd
open Filter

section

variable [Request] [Design] [Block] [ArcTheory] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

lemma arc_lim_dif {u : ℕ → K → B} {f : K → B} (hu : ∀ n, Arc (u n))
    (h : ∀ t ∈ delta, LimZ atTop (fun n => u n t) (f t)) :
    LimZ atTop (fun n => difZ (u n) 0 1) (difZ f 0 1) := by
  have hf := arc_of_limZ (.of_forall hu) h
  obtain ⟨t, pt, test⟩ := arc_exists_test (fun n => (hu n).sub hf) zero_lt_one
  have ht := h t (pt.price.high zero_lt_one)
  intro p
  filter_upwards [ht (p+1)] with n hn
  have z := ((hu n).sub hf).price_shift_of_bound zero_lt_one (test n _ hn) 0 .zero
  rw [add_sub_cancel_right, shiftZ, slopeZ_zero] at z
  rwa [← ((hu n).atZ zero_mem_delta).difZ_sub (hf.atZ zero_mem_delta)]

structure Listening (p : ℝ) (x : A) (u : ℕ → A → B) (f : A → B) : Prop where
  hol (n : ℕ) : Hol (u n) (disc p x)
  lim (y) : y ∈ disc p x → LimZ atTop (fun n => u n y) (f y)

variable {p : ℝ} {x : A} {u : ℕ → A → B} {f : A → B}

omit [Module K A] [Cart A] in
lemma Listening.end_hol (h : Listening p x u f) : Hol f (disc p x) :=
  hol_lim h.hol h.lim

lemma Listening.deriv (h : Listening p x u f) (v : A) :
    Listening p x (fun n y => difZ (u n) y v) (fun y => difZ f y v) := by
  refine ⟨fun n => (h.hol n).hol_difZ_const (.disc ..) _, fun y hy => ?_⟩
  obtain ⟨q, k⟩ := exists_price v
  let c := mon (p-q)
  have hv : Price p (c • v) := by unfold c; zprice [k]
  have z := arc_lim_dif (fun n => ((h.hol n).center hy).line hv)
    (f := fun t => f (y + t • c • v))
    (fun _ ht => h.lim _ (disc_subset hy (mapsTo_line_disc y hv ht)))
  simp_rw [difZ_line, (h.end_hol.at_disc hy).difZ_dir_smul,
    fun n => ((h.hol n).at_disc hy).difZ_dir_smul] at z
  simpa only [inv_smul_smul₀ (show c ≠ 0 from (mon_pos _).ne')] using z.const_smul c⁻¹

lemma Listening.dot_iter {u : ℕ → K → K} {f} {t}
    (h : Listening p t u f) (n : ℕ) :
    Listening p t (fun i => Cal.dot^[n] (u i)) (Cal.dot^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply']
    have rule : Cal.dot = fun (g : K → K) y => difZ g y 1 :=
      funext fun _ => funext fun _ => Cal.dot_zoom ..
    rw [rule] at ih ⊢
    exact ih.deriv 1

lemma Listening.coeff {u : ℕ → K → K} {f} {t}
    (h : Listening p t u f) (n : ℕ) :
    LimZ atTop (fun i => Cal.coeff n (u i) t) (Cal.coeff n f t) := by
  simp only [Cal.coeff, div_eq_mul_inv]
  exact ((h.dot_iter n).lim _ mem_disc_self).mul (.const _)

end

section

variable [Request] [Design] [Block]

set_option backward.isDefEq.respectTransparency.types false in
lemma lim_entries {m n : ℕ} {u : ℕ → KMat m n} {x} :
    LimZ atTop u x ↔ ∀ i j, LimZ atTop (fun k => u k i j) (x i j) := by
  change LimZ (A := Fin m → Fin n → K) _ _ _ ↔ _
  simp only [limZ_pi_iff]

open Collar

variable {p : ℝ}

lemma denom {y : K} (h : High 0 y) : ExactPrice 0 (2 + y) := by zprice [h]

lemma ray_disc (hp : 0 ≤ p) (t : K) (w : KS2) :
    Set.MapsTo (fun y => Collar.pt y t w.1) (disc p 0) (disc p (ktx t w.1)) := by
  intro y hy
  have h : High p y := by simpa [mem_disc] using hy
  have d := denom (h.mono hp)
  have r : High p (Collar.rad y - 1) := by
    rw [Collar.rad, div_sub_one d.ne_zero, show 2-y-(2+y) = -(y+y) by ring]
    zprice [h, d]
  change High p (ktx t (Collar.rad y • w.1) - ktx t w.1)
  rw [← ktx_sub, sub_self, show Collar.rad y • w.1 - w.1 = (Collar.rad y-1) • w.1 by
    rw [sub_smul, one_smul]]
  exact High.ktx .zero (by zprice [r, show Price 0 w.1 by rw [← price_krad_iff, w.krad_val]; exact .one])

variable [ArcTheory]

lemma ray_arc (hp : 0 ≤ p) (t : K) (w : KS2) (g : KV 4 → KMat 4 4)
    (hg : Hol g (disc p (ktx t w.1))) :
    Hol (fun y => FG.pack g y t w.1) (disc p 0) := by
  intro y a hm
  have d z (hz : z ∈ delta) : ExactPrice 0 (2 + y z) :=
    denom ((show High p (y z) by simpa [mem_disc] using hm hz).mono hp)
  have ar : Arc (fun z => Collar.rad (y z)) :=
    ((Arc.const _).sub a).div ((Arc.const _).add a) (fun _ hz => (d _ hz).price)
      (d _ zero_mem_delta).low
  have d₂ z (hz : z ∈ delta) : ExactPrice 0 ((2 + y z)^2) := by zprice [d z hz]
  have sl : Arc (fun z => Collar.slope (y z)) :=
    (Arc.const _).div (((Arc.const _).add a).pow _) (fun _ hz => (d₂ _ hz).price)
      (d₂ _ zero_mem_delta).low
  have c : Arc (fun z => Collar.co (y z)) := by
    simp only [Collar.co, div_eq_mul_inv]
    exact (Arc.const _).add ((a.pow _).mul (.const _))
  have b : Arc (fun z => Collar.frame (y z) w.1) := by
    refine arc_matrix_iff.mpr (Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_)))
    · exact fun j => .const _
    · exact sl.mul (.const (w.1 i))
    · exact ar.mul (.const (Collar.proj w.1 i j))
  have b' : Arc (fun z => (Collar.frame (y z) w.1)ᵀ) :=
    arc_matrix_iff.mpr fun _ _ => b.entry _ _
  have ray : Arc (fun z => g (Collar.pt (y z) t w.1)) :=
    hg ((Arc.const t).ktx (ar.smul (.const w.1))) ((ray_disc hp t w).comp hm)
  exact (c.pow _).smul ((b'.mul ray).mul b)

lemma ray_lim (hp : 0 ≤ p) (t : K) (w : KS2) {u : ℕ → KV 4 → KMat 4 4} {g}
    (h : Listening p (ktx t w.1) u g) (n : ℕ) :
    LimZ atTop (fun i => FG.coef n (u i) t w.1) (FG.coef n g t w.1) := by
  refine lim_entries.mpr (fun i j => Listening.coeff (p := p) (u :=
    fun k y => FG.pack (u k) y t w.1 i.succ j.succ)
    (f := fun y => FG.pack g y t w.1 i.succ j.succ) ⟨?_, ?_⟩ n)
  · exact fun k _ a hm => (ray_arc hp t w _ (h.hol k) a hm).entry _ _
  · intro y hy
    have e : LimZ atTop (fun k => FG.pack (u k) y t w.1) (FG.pack g y t w.1) :=
      (((LimZ.const _).mul (h.lim _ (ray_disc hp t w hy))).mul (.const _)).const_smul _
    exact lim_entries.mp e _ _

end

section

variable [Request] [Design] [Block] {A : ℕ → KMat 3 3} {B : KMat 3 3}

lemma lim_pair (h : LimZ atTop A B) (u) :
    LimZ atTop (fun n => Ext.EE.pair u (A n)) (Ext.EE.pair u B) :=
  LimZ.sum fun _ _ => LimZ.sum fun _ _ => (LimZ.const _).mul (lim_entries.mp h _ _)

/-- With prescribed (e.g., zero) drive the momentum depends
continuously on the third coefficients. -/
lemma lim_density (h : LimZ atTop A B) (γ b c) :
    LimZ atTop (fun n => dWallDensity γ b c (A n)) (dWallDensity γ b c B) := by
  have u : LimZ atTop (fun n => wallDensity γ (A n)) (wallDensity γ B) :=
    ((((LimZ.const _).mul h).mul (.const _)).sub ((lim_pair h _).smul (.const _))).const_smul _
  exact (u.add (.const _)).add (.const _)

lemma lim_atf (h : LimZ atTop A B) (w : KV 3) :
    LimZ atTop (fun n => atf w (A n)) (atf w B) := by
  have step (P : KMat 3 3) := ((LimZ.const P).mul ((h.add
    (h.linear (Matrix.transposeLinearEquiv ..).toLinearMap)).const_smul (2⁻¹ : K))).mul (.const P)
  simp only [atf, div_eq_mul_inv]
  exact (step _).sub ((((step _).linear (Matrix.traceLinearMap _ K K)).mul (.const _)).smul (.const _))

lemma lim_vec {u : ℕ → KMat 4 4} {x} (h : LimZ atTop u x) (w : KV 4) :
    LimZ atTop (fun n => u n *ᵥ w) (x *ᵥ w) := by
  unfold Matrix.mulVec dotProduct
  exact limZ_pi_iff.mpr fun _ => LimZ.sum fun _ _ => (lim_entries.mp h _ _).mul (.const _)

lemma threshold : 1 - mon (s 840) ∈ Set.Ioo gate 1 :=
  ⟨by zprice +sign [], sub_lt_self _ (mon_pos _)⟩

end

open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {T U : BandSpec} {f g : Burden} {n : ℕ} {v v' : ℝ}
variable [Solo]

/-- A sequence of high approximate solutions. -/
structure Transmission (R : Radio) (X : Plan) (u : ℕ → Burden) (g : Burden) : Prop where
  cfg : Setup R X
  fixed (n : ℕ) : R.Fixed (u n)
  clear (n : ℕ) : Broad R (u n)
  lim : Receives (halo R) u g

namespace Transmission

variable {u : ℕ → Burden} (a : Transmission R X u g)
include a

lemma onField : Receives field u g := a.lim.mono subset_kThick

lemma radial : radialVar g.1 (1 - mon (s 840)) :=
  fun θ x hx => same_lim
    (lim_vec (a.onField.bulk θ x ⟨threshold.1.le.trans hx.1, hx.2⟩) _) (.const _)
    (fun n => (a.fixed n).radial θ x hx)

lemma lab (θ x) (hx : x ∈ field) :
    Listening (span R) x (fun n => (u n).1 θ) (g.1 θ) := by
  refine ⟨fun n => ?_, fun _ hy => a.lim.bulk θ _ ⟨_, hx, hy⟩⟩
  exact ((a.clear n).reg.right (a := θ) (fun _ h => ⟨trivial, h⟩)).hol x hx

variable [Kiosk.Feedback] [BoxTheory]

lemma stamped_at (θ x) (hx : x ∈ field) :
    Listening (span R) x (fun n => stamp R.σ.ν (u n).1 θ) (stamp R.σ.ν g.1 θ) :=
  ⟨fun n => (stamp_regular (a.clear n).reg a.cfg.tested.stage.rate θ).hol x hx,
    fun _ hy => a.lim.bulk _ _ ⟨_, hx, hy⟩⟩

variable [ArcTheory]

lemma coeff (m θ x) :
    LimZ atTop (fun n => coef m (u n).1 θ x) (coef m g.1 θ x) := by
  have hp : 0 ≤ span R := add_nonneg a.cfg.tested.stage.good.w0 (by zprice [])
  refine ray_lim hp _ _ (a.lab θ _ ?_) m
  have hx : Pad x.2.1 := by unfold Pad; rw [x.2.krad_val]; exact ⟨pad_gate.2.le, le_rfl⟩
  exact hx.mem _

lemma fixed_frame (m θ x) :
    LimZ atTop (fun n => inert R.σ (coef m (u n).1) θ x) (inert R.σ (coef m g.1) θ x) :=
  ((LimZ.const _).mul (a.coeff m θ x)).mul (.const _)

lemma drive : dDrive R.σ g.1 = 0 := by
  funext θ x
  exact same_lim (a.fixed_frame 0 θ x) (.const _) (fun n => congrFun (congrFun (a.fixed n).drive θ) x)

lemma vanishes {m} (h : ∀ n, coef m (u n).1 = 0) : coef m g.1 = 0 := by
  funext θ x
  exact same_lim (a.coeff m θ x) (.const _) (fun n => congrFun (congrFun (h n) θ) x)

lemma clean : CleanVar R.σ.ν R.g g.1 := by
  have c n := (a.cfg.tested.clean_iff (a.fixed n).drive).mp (a.fixed n).tangent.cleanH
  refine (a.cfg.tested.clean_iff a.drive).mpr ⟨a.vanishes (fun n => (c n).1),
    a.vanishes (fun n => (c n).2.1), fun θ x =>
      same_lim (lim_pair (a.coeff 3 θ x) _) (.const _) (fun n => (c n).2.2 θ x)⟩

lemma mom : dmom R.σ R.g g.1 = 0 := by
  funext θ x
  suffices l : LimZ atTop (fun n => dmom R.σ R.g (u n).1 θ x) (dmom R.σ R.g g.1 θ x) from
    same_lim l (.const _) (fun n => congrFun (congrFun (a.fixed n).mom θ) x)
  simp only [dmom, a.drive, fun n => (a.fixed n).drive]
  exact ((lim_atf (lim_density (a.fixed_frame 3 θ x) _ _ _) _).sub
    (lim_atf (lim_density (a.fixed_frame 3 θ _) _ _ _) _)).const_smul _

lemma broad : Broad R g := a.lim.broad a.clear a.cfg.radio

variable [BridgeTheory] [BraceTheory] [WidthTheory]

lemma arrives : R.Fixed g := by
  obtain ⟨ng, w, s⟩ := a.lim.station a.cfg a.broad (fun n => (a.fixed n).tangent)
  have p := (a.fixed 0).tangent.fit
  refine ⟨⟨⟨ng.smooth, p.radii, p.pos, ng.symm, ng.deck, ng.invt, ⟨_, threshold, a.radial⟩,
    ((a.cfg.tested.clean_iff a.drive).mp a.clean).1, ?_, ?_⟩, a.clean, ng, s, w⟩,
    a.radial, a.mom, a.drive⟩
  · rw [a.drive, ← (a.fixed 0).drive]; exact p.atf
  · rw [a.drive, ← (a.fixed 0).drive]; exact p.odd

end Transmission

end

/-!
## Equation through the high limit

ADS qpre: pass to the limit in the residual relation. In the field
equation we can work off-wall, by smoothness.
-/

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd
open Filter

section
open WAction
variable [Request] [Design] [Block]

variable [ArcTheory] {u : ℕ → KV 4 → KMat 4 4} {g : KV 4 → KMat 4 4} {x} {p : ℝ}

lemma jet_lim (h : Listening p x u g) :
    LimZ atTop (fun n => jet (u n) x) (jet g x) := by
  have e i j : Listening p x (fun n y => u n y i j) (fun y => g y i j) :=
    ⟨fun n _ a hm => (h.hol n a hm).entry _ _,
      fun _ hy => lim_entries.mp (h.lim _ hy) _ _⟩
  refine (h.lim _ mem_disc_self).pair (LimZ.pair ?_ ?_)
  · refine limZ_pi_iff.mpr fun a => lim_entries.mpr fun i j => ?_
    simp only [Ext.EE.Spot.dm, Matrix.of_apply, Cal.D_zoom]
    exact ((e i j).deriv _).lim _ mem_disc_self
  · refine limZ_pi_iff.mpr fun a => limZ_pi_iff.mpr fun b => lim_entries.mpr fun i j => ?_
    simp only [Ext.EE.Spot.ddm, Ext.EE.Spot.dm, Matrix.of_apply, Cal.D_zoom]
    exact (((e i j).deriv _).deriv _).lim _ mem_disc_self

lemma numerator_lim (h : Listening p x u g) (o z μ b) :
    LimZ atTop (fun n => dT o z μ b (u n) x) (dT o z μ b g x) := by
  have w : LimZ atTop (fun n => wjet z (u n) x) (wjet z g x) :=
    (jet_lim h).linear (IsLinearMap.mk' _ (Raw.weight_linear ..))
  exact w.linear (IsLinearMap.mk' _ (Raw.dT_linear ..))

lemma interior_lim (h : Listening p x u g) (hx : Collar.z x ≠ 0) (μ b) :
    LimZ atTop (fun n => FG.dres μ b (u n) x) (FG.dres μ b g x) := by
  refine lim_entries.mpr fun i j => ?_
  simp only [FG.dres, FG.stripM, Matrix.of_apply, FG.strip, ite_eq_right hx]
  exact (lim_entries.mp (numerator_lim h _ _ μ b) i j).const_smul _

end

open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {T U : BandSpec} {f g : Burden} {n : ℕ} {v v' : ℝ}

section
omit [Tidy] [Loom]

lemma interior_near {x} (hx : x ∈ field) (p : ℝ) :
    ∃ y ∈ field, kZ y ≠ 0 ∧ y ∈ disc p x := by
  by_cases wall : kZ x = 0
  swap; · exact ⟨_, hx, wall, mem_disc_self⟩
  have r : krad (ksp x) = 1 :=
    let e := (wall_iff x).mpr wall
    le_antisymm e.2 e.1
  obtain ⟨q, qp, qp'⟩ : ∃ q, p < q ∧ 0 < q :=
    let ⟨_, k⟩ := exists_gt (max p 0)
    ⟨_, (max_lt_iff.mp k).1, (max_lt_iff.mp k).2⟩
  have i : gate < 1-mon q := by zprice +sign [qp']
  let y := ktx (x 0) ((1-mon q) • ksp x)
  have ry : krad (ksp y) = 1-mon q := by
    rw [show y = _ from rfl, ksp_ktx, krad_smul, r, mul_one,
      abs_of_pos (pad_gate.1.trans i)]
  have e : krad (ksp y) < 1 := ry.trans_lt (sub_lt_self _ (mon_pos _))
  refine ⟨y, ⟨ry.symm ▸ i.le, e.le⟩, fun z => e.not_ge ((wall_iff y).mpr z).1, ?_⟩
  have k : Price 0 (ksp x) := by rw [← price_krad_iff, r]; exact .one
  change High p (y-x)
  conv => arg 2; rhs; rw [← ktx_ksp x]
  unfold y
  rw [← ktx_sub, sub_self, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub]
  exact High.ktx .zero (by zprice [qp, k])

end

omit [Tidy] in
lemma same_off_wall [ArcTheory] (hf : NeatB ftn f) (hg : NeatB ftn g)
    (e : ∀ θ x, x ∈ field → kZ x ≠ 0 → f.1 θ x = g.1 θ x) (k : f.2 = g.2) : SameB ftn f g := by
  refine ⟨fun θ x hx => eq_of_price fun p => ?_, k⟩
  have hol {u} (h : NeatB ftn u) : HolAt (u.1 θ) x :=
    let ⟨_, r⟩ := h.smooth.smooth
    ⟨_, (r.right (a := θ) (fun _ hy => ⟨trivial, hy⟩)).hol _ hx⟩
  obtain ⟨q, m⟩ := ((hol hf).sub (hol hg)).contAtZ p
  obtain ⟨y, hy, z, d⟩ := interior_near hx q
  have w := (mem_disc.mp (m d)).price.sub_symm
  simpa only [e θ _ hy z, sub_self, sub_zero] using w

variable [Solo] [Kiosk.Feedback] [BoxTheory]

abbrev barePart (R : Radio) (f : Burden) : Burden := (linRes R.σ.ν R.g f.1, 0)
def addon (R : Radio) (f : Burden) := R.op f - barePart R f

lemma Setup.coda (cfg : Setup R X) :
    Coda.Setup R.panel R.σ R.Q R.state R.χ PierceCost := by
  have q := cfg.tested.quiet
  refine ⟨⟨q.worthy, q.wide, q.cal⟩, cfg.tested.reliable, ?_, cfg.seating, q.tone,
    (cfg.enable.present _ rfl).2.2⟩
  exact cfg.enable.speed.1.mono (by zprice [])

variable [BridgeTheory] [BraceTheory] [RelayTheory] [WidthTheory] [ArcTheory]

namespace Transmission

variable {u} (a : Transmission R X u g)
include a

lemma extra : Receives field (fun n => addon R (u n)) (addon R g) := by
  intro p
  filter_upwards [a.onField.weak (p - Coda.move R.panel PierceCost)] with n c
  have h := a.cfg.coda.lip_dLoad (a.fixed n).tangent.wide a.arrives.tangent.wide
    (Coda.lip_here a.cfg.seating ⟨c.bulk, c.screen⟩)
  rw [sub_add_cancel] at h
  unfold addon barePart
  rw [sub_sub_sub_comm]
  simp only [Prod.mk_sub_mk, sub_zero]
  exact ⟨h.bulk, screen_iff.mp h.screen⟩

lemma op_dials : LimZ atTop (fun n => (R.op (u n)).2) (R.op g).2 := by
  simpa only [addon, barePart, Prod.snd_sub, sub_zero] using a.extra.dials

lemma op_bulk (θ x) (hx : x ∈ field) (hz : kZ x ≠ 0) :
    LimZ atTop (fun n => (R.op (u n)).1 θ x) ((R.op g).1 θ x) := by
  have i : LimZ atTop (fun n => (barePart R (u n)).1 θ x) ((barePart R g).1 θ x) :=
    interior_lim (a.stamped_at _ x hx) hz _ _
  simpa only [addon, Prod.fst_sub, Pi.sub_apply, sub_add_cancel]
    using (a.extra.bulk θ x hx).add i

end Transmission

namespace Series

variable [CollarTheory]

lemma eqn (a : Series R X v f) {l}
    (k : Transmission R X a.H g) (lim : Receives field a.L l) (hl : NeatB ftn l)
    (hf : NeatB ftn f) :
    SameB ftn (R.op g + l) f := by
  refine same_off_wall (ops.neat_add (a.setup.residual.dLoad_neat k.arrives.tangent) hl) hf ?_ ?_
  · intro θ x hx hz
    rw [← add_zero l]
    exact same_lim ((k.op_bulk θ x hx hz).add ((lim.bulk θ x hx).add (a.tail.bulk θ x hx)))
      (.const _) (fun n => (a.seq n).eqn.1 θ x hx)
  · rw [← add_zero l]
    exact same_lim (k.op_dials.add (lim.dials.add a.tail.dials)) (.const _)
      (fun n => (a.seq n).eqn.2)

variable [HearTheory] [HearReelTheory] [ParcelTheory] [KmanTheory] [ElemTheory]
  [Neck.ExpansionTheory] [Neck.NeckTheory]

theorem limit (a : Series R X v f) (hf : Warrant R f) :
    ∃ h l, R.Fixed h ∧ Weak (v - 20*life) h ∧ ReachPose R.q.width R.Q R.σ.ν h.1 ∧
      Warrant R l ∧ (desk R X).Full 14 (v - 10*life) l.1 ∧ (desk R X).Knows (v - 10*life) l.2 ∧
      SameB ftn (R.op h + l) f := by
  obtain ⟨l, ll, nl, full, knobs⟩ := a.low
  obtain ⟨h, lh⟩ := a.exists_high
  have k : Transmission R X a.H h := ⟨a.setup, fun n => (a.seq n).fixed, a.broad, lh⟩
  have e := a.eqn k ll nl hf.neat
  exact ⟨h, l, k.arrives, weak_lim k.onField, k.broad.reach a.setup,
    a.setup.remainder hf k.arrives.tangent e nl, full, knobs, e⟩

end Series

end

/-!
## Acceptance

ADS qpre: an exact solution, using the ordinary solver on the final
low error after the high iteration.
-/

section

open ZoomCalc Wave Wave.Lab Kin
open scoped Matrix FastAdd
open Echo

variable [Request] [Design] [Block] [Loom] [Tidy]
variable {R : Radio} {X : Plan} {f : LabTen} {v : ℝ}

lemma relax {q P σ p M χ} (h : Enabled q (c 114) P σ p M χ) :
    Enabled q (s 486) P σ p M χ := by
  have e : (c 114 : ℝ) ≤ s 486 := by zprice []
  exact { h with
    valid := h.valid.mono e
    face := h.face.mono e
    ceiling := by zprice []
    axled := { h.axled with axial_inv := h.axled.axial_inv.mono (by zprice []) } }

omit [Loom] [Tidy] in
lemma wall : shell 1 1 ⊆ shell gate 1 :=
  fun _ h => ⟨pad_gate.2.le.trans h.1, h.2⟩

omit [Loom] [Tidy] in
lemma sea_room (w : ℝ) :
    gate ≤ buffer w 6 ∧ buffer w 1 ≤ buffer w 6 := by
  change (3/2)*mon life ≤ mon life * _ /2 ∧ mon life * _ /2 ≤ mon life * _ /2
  constructor <;> linarith only [mul_pos (mon_pos life) (mon_pos w)]

variable [Solo] [Kiosk.Feedback] [BoxTheory]

lemma desk_valid (hr : R.OK) (hx : X.Valid (s 486)) (hc : X.heat = none) :
    (desk R X).Valid 14 := by
  have h := hr.tested.valid
  refine ⟨hx, hc, ?_, h.axes, h.upright, h.width_lo, h.width_hi, ?_, ?_, by norm_num [Hear.Heat]⟩
  · change (s 486 : ℝ) ≤ _; zprice []
  · change 1 ≤ mon _
    rw [← mon_zero]
    exact mon_strictAnti.antitone (by zprice [])
  · change Price _ (mon _); zprice []

variable [Portal] [SoloTheory]

def radio (q P σ p μ χ G) := Radio.mk q (c 114) P σ p μ χ G

lemma setup_post {q P σ p μ χ} (h : Post q P X σ p μ χ v f) :
    ∃ G, Setup (radio q P σ p μ χ G) X ∧ RequestForm (radio q P σ p μ χ G) v f := by
  obtain ⟨G, era, k⟩ := h.force
  rw [SoloTheory.grow_eq] at k
  have r : (radio q P σ p μ χ G).OK :=
    ⟨h.enabled, show (c 114 : ℝ) ≤ _ by zprice [], h.primary, h.center, era⟩
  exact ⟨G, ⟨r, relax h.enabled, desk_valid r h.valid h.cold, h.refines, h.deep⟩, k⟩

lemma Setup.servo (cfg : Setup R X) {l} (w : Warrant R l)
    (full : (desk R X).Full 14 (v - 10*life) l.1) (k : (desk R X).Knows (v - 10*life) l.2) :
    ∃ j, Servo R.q (some R.marks) (desk R X) (v - 20*life) R.σ R.χ R.state l j := by
  have h := SoloTheory.servo (T := burner) (f := l) (v := v - 10*life) cfg.enable cfg.refines
    (j := 14) (by norm_num) (by norm_num)
  have e : (lead R.q R.P.s R.σ R.p).Q = _ := cfg.tested.axes
  rw [e, show v - 10*life - 10*life = v - 20*life by ring] at h
  exact h cfg.valid w.neat w.aligned full k

structure Solution (R : Radio) (X : Plan) (v : ℝ) (F h : Burden) : Prop where
  tangent : R.Tangent h
  load : SameB ftn (R.op h) F
  mom : dmom R.σ R.g h.1 = 0
  face : X.Face (s 486) (dDrive R.σ h.1)
  reach : ReachPose R.q.width R.Q R.σ.ν h.1
  value : Value v h.1

variable [CollarTheory] [LinearTheory]

section
variable [BridgeTheory] [BraceTheory] [RelayTheory] [WidthTheory] [ArcTheory] [HearTheory]
  [HearReelTheory] [ParcelTheory] [KmanTheory] [ElemTheory]
  [Neck.ExpansionTheory] [Neck.NeckTheory]

theorem Series.solve {F u} (a : Series R X v F) (w : Warrant R F) (e : u ≤ v - 20*life) :
    ∃ h, Solution R X u F h := by
  obtain ⟨h, l, fixed, val, reach, wl, f, k, eqn⟩ := a.limit w
  have cfg := a.setup
  obtain ⟨j, s⟩ := cfg.servo wl f k
  refine ⟨h+j, cfg.ledger.tangent_add fixed.tangent s.tangent, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cfg.op_add fixed.tangent s.tangent).trans (((SameB.refl ..).add s.load).trans eqn)
  · have zero : dmom R.σ R.g j.1 = 0 := s.mom
    rw [Prod.fst_add, (dmom_linear _ _).add (fixed.tangent.fit.toSmoothT.mono wall)
      (s.tangent.fit.toSmoothT.mono wall), fixed.mom, zero, add_zero]
  · rw [Prod.fst_add, dDrive_add, fixed.drive, zero_add]
    exact s.face
  · have valid := { cfg.valid with heat := show Hear.Heat 15 by norm_num [Hear.Heat] }
    exact reach.add (s.full.reach valid cfg.tested.stage.rate)
  · exact fun θ x hx =>
      ((val.bulk θ x hx).add (s.full.price θ x (by rwa [Hear.fieldSet_ftn]))).mono e

end

variable [PortalTheory] [ForceTheory] [DetuneTheory] [TorusTheory] [Cal.ZoomTheory]
  [Collar.Theory] [FG.Theory]

lemma Solution.receipt (cfg : Setup R X) (hf : RequestForm R v f) (m : mandate R f)
    {h} (a : Solution R X (v-s 841) (-route R (toRes R.g f)) h) :
    Receipt R.q R.P X R.σ R.p R.marks R.χ v f (dDrive R.σ h.1) := by
  have q := cfg.tested.quiet
  have p := Kiosk.prepaid m
  refine ⟨a.face, DetuneTheory.dDrive_signal a.tangent.fit, cfg.tested.price_drive ?_, ?_, ?_⟩
  · exact fun θ x hx => a.value θ x (wall hx)
  · have e : Lab.mom R.σ R.state.1 = R.p := by
      have k := (PortalTheory.grown cfg.enable).fill.mom
      rw [SoloTheory.grow_eq] at k
      exact k
    have b := p.balance q a.tangent a.load a.mom
    rw [e] at b
    exact ⟨fun φ => (pairW_comm ..).trans (b.phase φ), (pairW_comm ..).trans b.time,
      fun c hc => (pairW_comm ..).trans (b.axle c hc)⟩
  · rw [SoloTheory.grow_eq]; intro g
    refine ⟨h.1, a.tangent.fit, a.reach, a.value, ?_, a.mom, rfl⟩
    intro θ x hx
    have hy : x ∈ field := ⟨(sea_room _).1.trans hx.1, hx.2⟩
    have hz : x ∈ shell (Kiosk.rim R.panel 1) 1 := ⟨(sea_room _).2.trans hx.1, hx.2⟩
    refine sea_res q.fit q.cleanG a.tangent.fit a.tangent.cleanH hy ?_ ?_ (hf.wall θ x)
    · exact (cfg.residual.outer θ x hz).symm.trans (q.van.1 θ x hy)
    · apply eq_neg_iff_add_eq_zero.mp
      exact (cfg.residual.dLoad_outer a.tangent θ x hz).symm.trans ((a.load.1 θ x hy).trans
        (congrArg Neg.neg (p.outer θ x hx)))

variable [BridgeTheory] [BraceTheory] [RelayTheory] [WidthTheory] [ArcTheory] [HearTheory]
  [HearReelTheory] [ParcelTheory] [KmanTheory] [ElemTheory]
  [Neck.ExpansionTheory] [Neck.NeckTheory]
variable [IntegrationTheory] [GenericTheory] [KBridgeTheory] [KShellTheory]
  [TimeTheory] [TimeTestTheory] [XferTheory] [PayloadTheory] [Shuttle]

theorem telegram : Telegram where
  reply {q P X σ p μ χ v f} post := by
    obtain ⟨G, cfg, hf⟩ := setup_post post
    let R := radio q P σ p μ χ G
    have axes : (lead q P.s σ p).Q = R.Q := cfg.tested.axes
    rw [axes]
    obtain ⟨m, c, w, ⟨seq⟩⟩ := cfg.dispatch hf
    obtain ⟨h, a⟩ := seq.solve w (show v - s 841 ≤ _ by zprice [])
    exact ⟨m, c, _, a.receipt cfg hf m, h, a.tangent, a.load, a.mom, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Telegraph.telegram

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Telegraph
