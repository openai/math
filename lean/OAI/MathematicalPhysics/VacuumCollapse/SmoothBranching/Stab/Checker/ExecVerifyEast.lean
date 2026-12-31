module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyReplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabRegRelay

/-!
# Expansion and verification

Final estimates for verification (Vq); completes `TemplateAPI`.
At a station and its nearby keys (Chassis/Lap):

* The E and overlap tests. Control guards, Lipschitz test
  heights and robustness; in particular E clipping with smooth
  estimates (`beam_row`) and the smooth switch near a compact range.
* The expansion variation for a `Trace` (horizontal test,
  I limit and control limit already extracted). Use E residual and
  rim accuracy to get strong control of secants (`Trace.dv`).
  Pass to the limit (`Trace.expand`, `variation`).
* The homogeneous linearized problem with meters has trivial kernel,
  using the stabilization square test and matched controls,
  expansion uniqueness, and no pins needed (`Chassis.kernel`).
* Thus verification modulo finite readings (`Lap.fade`, `Lap.verify`):
  need only meter robustness and their horizontal variations. In particular,
  trivial kernel controls the horizontal secants; mixed
  slopes then vanish by the west argument.
* The readings themselves. A small tilt change induces small error on
  the actual trial by cube bounds. Use meter secants with tilt already
  changed but fixed across the comparison. Get robustness at the cost
  scale; on the bigger horizontal-error scale, get exact linearized
  equations at the limit (`Lap.readings`).
* Thus `Chassis.verified` at ordinary reference; applies at the press.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.UPar

open Ultra Ground Set Filter Gauge EAlg
open scoped FastInstances Weyl.Fast Topology ContDiff

/-! ## The switch overlap -/

namespace Switch
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Ha World
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

abbrev rim := ke 0.133
abbrev Data := V 3 × Ten ℝ
abbrev tensor (a : Data) := switchMat (tx 0 a.1) a.2
abbrev entry (a : Data) := tensor a 1 1
abbrev value (a : Data) := Reduced.encode (tensor a)
abbrev flip (z : Point4) : Point4 := (radClock z.2 - z.1, z.2)
abbrev read (u : Field) (z : Point4) := u z.1 z.2
abbrev point (u : Field) (z : Point4) : Data := (z.2, read u (flip z))

lemma fixed (z : V 4) (q : Ten ℝ) :
    switchMat z q = tensor (sp z, q) := by
  simp only [tensor, switchMat, sp_tx, jacmat, pd, fderiv_switch_eq (q := z) (sp_tx 0 _)]

lemma across_eq (u : Field) (t) (x) :
    across u t x = value (point u (t, x)) := by
  rw [across, pass, fixed, sp_tx, switch_tx, uncurry_tx]

lemma switched_eq (u : Field) (z) :
    switched u z = tensor (point u (z 0, sp z)) := by
  rw [switched, fixed, switch, uncurry_tx]

lemma cd (a : Data) : ContDiffAt ℝ 1 tensor a := by
  have t : ContDiffAt ℝ 1 (fun b : Data => tx 0 b.1) a :=
    (txCLE 3).contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_fst)
  have j := (contDiff_switch.contDiffAt.jacmat
    (show (1:ℕ∞ω)+1 ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)).fun_comp _ t
  unfold tensor switchMat; simp only [sp_tx]
  exact (contDiffAt_const.mul (((contDiff_radClock.of_le (by simp)).contDiffAt.comp
    _ contDiffAt_fst))).exp.smul ((j.matrix_transpose.matrix_mul
      (Reduced.decode_cd contDiffAt_snd)).matrix_mul j)

lemma entry_cont : Continuous entry :=
  (continuous_iff_continuousAt.mpr fun a => (cd a).continuousAt).matrix_elem _ _

lemma smooth {a : Data} (ha : 0 < entry a) : ContDiffAt ℝ 1 value a :=
  Reduced.encode_cd (cd a) ha.ne'

lemma positive {u : Field} (g : Tunnel u) (t : ℝ) {x} (hx : x ∈ rim) :
    0 < entry (point u (t, x)) := by
  have h := Reduced.sliced_entry (g.sliced (tx t x) (by rwa [sp_tx]))
  rw [switched_eq, sp_tx] at h
  exact h

lemma pass_cd {u : Field} (g : Tunnel u) {z} (hz : sp z ∈ rim) :
    ContDiffAt ℝ 1 (pass z) (u.uncurry (switch z)) := by
  unfold pass; simp only [fixed z, switch, uncurry_tx]
  exact ContDiffAt.comp (f := fun q => (sp z, q)) _ (smooth (positive g (z 0) hz))
    (contDiffAt_const.prodMk contDiffAt_id)

lemma read_lip {A : ℝ} {u : Field} (h : Iso 1 univ u A) :
    LipschitzWith A.toNNReal (read u) :=
  .of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (iso_lip le_rfl h x y).trans (mul_le_mul_of_nonneg_right
      (le_max_left A 0) (norm_nonneg _))

lemma compact_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (hs : IsCompact s) (h : ∀ a ∈ s, ContDiffAt ℝ 1 f a) :
    ∃ K, LipschitzOnWith K f s := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs fun x hx => ?_
  obtain ⟨K, t, st, g⟩ := (h x hx).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds st, g⟩

abbrev tube : Set Point4 := Prod.snd ⁻¹' rim

lemma flip_lip : ∃ K, LipschitzOnWith K flip tube :=
  let ⟨_, h⟩ := compact_lip (isCompact_ke _) fun _ _ =>
    ((contDiff_radClock.of_le (by simp)).contDiffAt)
  ⟨_, ((h.comp (LipschitzWith.lipschitzOnWith .prod_snd) (fun _ hx => hx)).sub
    (LipschitzWith.lipschitzOnWith .prod_fst)).prodMk (LipschitzWith.lipschitzOnWith .prod_snd)⟩

variable {P : ℝ} {u : Field}

lemma point_periodic (h : Function.Periodic u P) (t) (x) :
    point u (t+P, x) = point u (t, x) := by
  simp only [point, read, sub_add_eq_sub_sub, h.sub_eq]

lemma periodic (h : Function.Periodic u P) :
    Function.Periodic (across u) P := by
  intro t
  funext x
  rw [across_eq, across_eq, point_periodic h]

lemma point_dist {u v : Field} {k : ℕ} {A} (h : Iso k univ (u-v) A) (z) :
    dist (point u z) (point v z) ≤ A := by
  rw [point, point, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
  exact Iso_eval h trivial _

lemma pack (g : Tunnel u) (hp : 0 < P) (h : Function.Periodic u P)
    (hu : (Iso 1 univ).mem u) :
    ∃ Q : Set Data, (∃ K, LipschitzOnWith K value Q) ∧
      (∃ r > 0, ∀ a ∈ Q, r ≤ entry a) ∧
      ∀ v : Hy Field, v - u ≺₀g[Iso 1 univ] 1 → Ev (MapsTo (point v) tube Q) := by
  let S := point u '' (Icc 0 P ×ˢ rim)
  have cpt : IsCompact S :=
    (isCompact_Icc.prod (isCompact_ke _)).image
      (continuous_snd.prodMk ((read_lip hu.choose_spec).continuous.comp
        (((continuous_radClock.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)))
  obtain ⟨d, hd, cover⟩ := cpt.exists_cthickening_subset_open
    (isOpen_lt continuous_const entry_cont) (by rintro _ ⟨z, hz, rfl⟩; exact positive g z.1 hz.2)
  refine ⟨_, compact_lip cpt.cthickening (fun _ ha => smooth (cover ha)),
    cpt.cthickening.exists_forall_le' entry_cont.continuousOn (fun _ h => cover h), ?_⟩
  rintro v ⟨a, hva, t⟩
  filter_upwards [hva, Budget.little_base.mp t hd] with _ e t z hz
  rw [abs_one, mul_one] at t
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ ?_
    ((point_dist e z).trans ((le_abs_self _).trans t))
  obtain ⟨n, hw, _⟩ := existsUnique_add_zsmul_mem_Ico hp z.1 0
  rw [zero_add, zsmul_eq_mul] at hw
  exact ⟨(_, z.2), ⟨Ico_subset_Icc_self hw, hz⟩, point_periodic (h.int_mul n) z.1 z.2⟩

end Switch

/-! ## Setup -/

variable {θ : Turf} {p : Press θ} [Cusp.Engine] [Tracks] [Gear.Climate]

open Ha.Extension

abbrev Trial.u (x : Trial p) := x.base.u
abbrev fieldPair (run : Run θ) : Pair := ⟨⟨run.east, run.xi, run.u⟩, run.v⟩
abbrev reference (p : Press θ) := fieldPair p.base.toRun

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma reduce {k j : ℕ} {x : Field} (h : (Iso k univ).mem x) (hj : j ≤ k) :
    (Iso j univ).mem x :=
  ⟨_, Iso_of_le h.choose_spec hj⟩

namespace Chassis
open scoped ENat
variable (c : Chassis p)
include c

lemma pairing : Ha.Pairing p.base.east p.base.xi p.base.cap p.base.u p.base.v :=
  c.air.union.pairing

lemma periodic : Function.Periodic p.base.u p.base.P := c.air.on.periodic.u

lemma u {j} (h : j ≤ θ.S-100) : (Iso j univ).mem p.base.u :=
  reduce c.air.high h

lemma v {j} (h : j ≤ θ.pitch) : (Iso j univ).mem p.base.v :=
  reduce c.air.union.iso h

lemma continuous : Continuous p.base.v.uncurry :=
  have h := c.v (j := 1) (by unfold Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower)
  (Switch.read_lip h.choose_spec).continuous.comp
    (txCLE 3).symm.continuous

lemma xi : p.base.xi ≲g[slotGauge] 1 :=
  (c.gauge_g.mp c.fixed_base).2.1

lemma xi_mem : slotGauge.mem p.base.xi :=
  c.xi.mem.exists.choose_spec

lemma studio (j : ℕ∞) : Ha.StudioE p.base.east p.base.xi p.base.cap p.base.v j p.base.P :=
  let t := c.air.union.studio
  { t with setup := t.setup.of_le le_top }

lemma range : Range θ (bar θ 600) := by
  constructor <;> upar at c.valid.tower

lemma base [Coupling] : Base θ p.base.cap p.base.P (bar θ 600) (reference p) :=
  ⟨⟨c.studio _, c.equip.guard,
      c.v (by unfold Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower),
    c.air.union.per, c.air.union.period⟩,
    Coupling.transfer (c.studio _) (c.u (by upar at c.valid.tower))
      (c.v (by unfold Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower)) c.pairing,
    c.air.union.canon, c.u (by upar at c.valid.tower), c.periodic⟩

end Chassis

namespace Lap

variable (b : Lap p) {x : Hy (Trial p)} {C : Hy ℝ}

abbrev pair [UIdx] (x : Trial p) := fieldPair (x.run b.w)

lemma valid_xi [UIdx] (x : Trial p) :
    p.base.east.Valid p.base.P (x.xi b.w) :=
  ((b.c.routed _).blend _).valid

lemma staged : Ev (b.c.Staged b.w) := b.c.staged b.test.near

lemma pairing : Ev (Ha.Pairing p.base.east (b.A.xi b.w) p.base.cap b.A.u b.A.v) := by
  filter_upwards [b.staged] with _ s
  have key : ∀ r : Run θ, r = (shot p b.w).toRun →
      Ha.Pairing r.east r.xi r.cap r.u r.v :=
    fun _ h => h.symm ▸ s.air.union.pairing
  exact key _ (s.run b.l)

section
variable (hx : b.hears x)
include hx

lemma close_u : x.u - p.base.u ≺₀g[Iso (bar θ 790) univ] 1 :=
  (strings_g.mp (distance_g.mp (b.close hx)).2.2.1).1

lemma u : x.u ≲g[Iso (bar θ 790) univ] 1 :=
  (strings_g.mp (distance_g.mp hx.bound).2.2.1).1

lemma v : x.v ≲g[Iso (bar θ 790) univ] 1 :=
  (distance_g.mp hx.bound).2.1

lemma per : Ev (x.v.Per univ) := hx.charts.mono fun h => h.tiled.v

lemma xi_bound : x.xi b.w ≲g[slotGauge] 1 :=
  Bank.enlarge slotGauge_valid.evValid (b.xi hx) b.c.xi

set_option synthInstance.maxSize 2048 in
lemma tested {e : Hy ℝ} (he : Ev (Errors p.base.cap (b.pair x) e)) :
    Ha.Extension.Test p.base.cap p.base.P (bar θ 600) (reference p) (b.pair x) e := by
  have le : bar θ 600 ≤ bar θ 790 := by upar at b.valid.tower
  refine ⟨⟨.of_forall (.refl _), .of_forall (b.c.studio _).setup, .of_forall (b.valid_xi _),
    hx.charts.mono (fun h => h.looped.u), ?_, b.xi hx, (b.close_u hx).iso_of_le le⟩,
    b.per hx, hx.clean.mono (fun h => h.v), (b.close_v hx).iso_of_le le, he⟩
  exact Ha.Wiring.iso_ev.zero.congr (.of_forall (sub_self _).symm)

end

/-! ## Switch tests -/

section
open Switch

lemma pack :
    ∃ Q : Set Data, (∃ K, LipschitzOnWith K value Q) ∧
      (∃ r > 0, ∀ a ∈ Q, r ≤ entry a) ∧
      ∀ x : Hy (Trial p), b.hears x → Ev (MapsTo (point x.u) tube Q) :=
  let ⟨Q, l, r, h⟩ := Switch.pack b.c.pairing.tunnel b.c.P b.c.periodic
    (b.c.u (by upar at b.valid.tower))
  ⟨Q, l, r, fun x hx => h x.u ((b.close_u hx).iso_of_le (by upar at b.valid.tower))⟩

lemma switched (big : Near atTop C) (hx : b.hears x) :
    Ev (∀ z, sp z ∈ rim → C⁻¹ ≤ Ha.switched x.u z 1 1) := by
  obtain ⟨Q, _, ⟨r, hr, g⟩, m⟩ := b.pack
  filter_upwards [m x hx, big.ev (eventually_ge_atTop r⁻¹)] with _ y c z hz
  rw [switched_eq]
  exact (inv_le_of_inv_le₀ hr c).trans (g _ (y (x := (z 0, sp z)) hz))

lemma lips_rim (big : Near atTop C) (hx : b.hears x) :
    Ev (b.Lips x .rim C) := by
  obtain ⟨Q, ⟨L, l⟩, _, m⟩ := b.pack
  have le : 1 ≤ bar θ 790 := by upar at b.valid.tower
  obtain ⟨U, _, u⟩ := Iso_evValid.bound_one.mp ((b.u hx).iso_of_le le)
  obtain ⟨V, _, v⟩ := Iso_evValid.bound_one.mp ((b.v hx).iso_of_le le)
  obtain ⟨F, f⟩ := flip_lip
  let D := V.toNNReal + L * max 1 (U.toNNReal * F)
  filter_upwards [m x hx, u, v, big.ev (eventually_ge_atTop (D:ℝ))] with _ s u v c z w hz hw
  have readL : LipschitzOnWith D (fun a => read x.v a - value (point x.u a)) tube :=
    (read_lip v).lipschitzOnWith.sub (l.comp
      ((LipschitzWith.prod_snd.lipschitzOnWith).prodMk
        ((read_lip u).lipschitzOnWith.comp f (mapsTo_univ ..))) s)
  simp only [Trial.height, across_eq]
  exact (dist_norm_norm_le _ _).trans
    ((readL.dist_le_mul z hz w hw).trans (mul_le_mul_of_nonneg_right c dist_nonneg))

lemma spread : b.d.fee 400 ≲ b.d.fee 200 :=
  (b.test.toLate.lower (by norm_num)).bound

lemma low_rim (hx : b.hears x) (sun : b.Sunset x) : b.Low x .rim := by
  obtain ⟨Q, ⟨L, l⟩, _, m⟩ := b.pack
  obtain ⟨v, fv, hv⟩ := (distance_g.mp sun).2.1
  obtain ⟨u, fu, hu⟩ := (strings_g.mp (distance_g.mp sun).2.2.1).1
  intro z hz
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (((Budget.bound_base.mp hv).add ((Budget.bound_base.mp hu).const_mul (L:ℝ))).trans b.spread)
  filter_upwards [hz, m x hx, m _ b.heard, b.pairing, fv, fu] with _ hz mx ma g fv fu
  simp only [height, Trial.height, ← dist_eq_norm]
  refine (dist_triangle _ (b.A.v z.1 z.2) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm]
    exact Iso_eval fv trivial _
  rw [g.rim _ _ hz, across_eq, across_eq, dist_comm]
  exact (l.dist_le_mul (point _ z) (mx hz) (point _ z) (ma hz)).trans
    (mul_le_mul_of_nonneg_left (point_dist fu z) L.coe_nonneg)

end

/-! ## E tests -/

open _root_.Cross Ultra.Cross

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma row {E : Type*} [AddCommGroup E] [Module ℝ E] {g : Gauge E} (hg : g.Valid)
    {r : Hy ℝ} (hr : Step r) {x y : Hy E} (hx : x ≲g[g] 1) (d : y - x ≲g[g] r) :
    quad x y x y ≲g[g.box (two r 1)] 1 :=
  hg.evValid.from_quad hr Step.one hx ((normalize hg hr).mpr d)
    (by simp only [sub_self, smul_zero]; exact hg.evValid.zero)
    (by simp only [sub_self, smul_zero]; exact hg.evValid.zero)

abbrev F [UIdx] (x : Trial p) := (p.base.east.expand (x.xi b.w)).F x.v
abbrev beam [UIdx] (γ : ℕ) (x : Trial p) :=
  Light.beam γ p.base.damp 1 p.base.east 0 (x.xi b.w) x.v

section
include b
lemma fed : Light.Fed (Ha.ke p.base.cap) p.base.east :=
  Light.fed_e (b.c.studio 0).setup ((show (0.184:ℝ) ≤ 0.193 by norm_num).trans b.c.cap.1)

lemma equipped (j) : Light.Equipped j 1 p.base.east :=
  Light.equipped_e (b.c.studio _).setup
end

section
open Ha
variable [ClipAPI]
local notation "K" => ke p.base.cap

include b in
lemma filter : ∃ γ, Ready γ K p.base.v :=
  (ClipAPI.eventually_ready (isCompact_ke _) b.c.continuous b.c.P
    b.c.air.union.period (b.c.studio ⊤).good).exists

variable {γ : ℕ}

lemma ready (r : Ready γ K p.base.v) (hx : b.hears x) :
    Ev (Ready γ K x.v) :=
  Light.ready_near (isCompact_ke _) b.c.continuous b.c.air.union.period b.c.P r (b.close_v hx)

lemma margin_v (big : Near atTop C) (hx : b.hears x) :
    Ev (∀ t y, y ∈ K → x.v t y ∈ margin Reduced.Good C) :=
  margin_ready big (b.ready b.filter.choose_spec hx) (b.v hx)

lemma F_eq (r : Ready γ K p.base.v) (hx : b.hears x) :
    Ev (∀ t y, y ∈ K → b.F x t y = b.beam γ x t y) := by
  filter_upwards [b.ready r hx] with _ g t y hy
  rw [beam, b.fed.beam g hy, He.Damp.op_off, Pi.zero_apply, Pi.zero_apply, add_zero]
  rfl

variable [RegAPI] [Micro.MoserAPI] [Ha.Wiring.API] [He.DampAPI]

lemma beam_row (γ : ℕ) {y : Hy (Trial p)} {d : Hy ℝ} (hd : Step d)
    (hx : b.hears x) (hy : b.hears y) (e : y - x ≲g[listenGauge] d) :
    b.beam γ x ≲g[Iso 1 univ] 1 ∧ b.beam γ y - b.beam γ x ≲g[Iso 1 univ] d := by
  have u : 1+7 ≤ bar θ 790 := by upar at b.valid.tower
  have xi := row slotGauge_valid hd (b.xi_bound hx)
    (y := y.xi b.w) (b.c.gauge_g.mp (b.c.input_sub b.test.near
      (gbound_ofNorm_iff.mp (distance_g.mp e).1))).2.1
  have v := row Iso_valid hd ((b.v hx).iso_of_le u)
    (y := y.v) ((distance_g.mp e).2.1.iso_of_le u)
  have g := ((b.equipped _).box_beam γ b.c.air.on.studio.damp b.c.P (.of_forall rfl)
    (k := 0) (by simp; exact Bound.zero) xi v
    (ev_all (b.per hx) (b.per hy) (b.per hx) (b.per hy))).1
  have t := (Iso_evValid.two_iff hd Step.one).mp g
  exact ⟨t.1, (normalize Iso_valid hd).mp t.2.1⟩

lemma lips_east (big : Near atTop C) (hx : b.hears x) :
    Ev (b.Lips x .east C) := by
  obtain ⟨γ, r⟩ := b.filter
  have g := (b.beam_row γ Step.one hx hx (by
    simp only [sub_self]; exact distance_valid.evValid.zero)).1
  filter_upwards [b.F_eq r hx, huge_g Iso_valid big g] with _ f u z w hz hw
  change dist ‖b.F x z.1 z.2‖ ‖b.F x w.1 w.2‖ ≤ _
  rw [f _ _ hz, f _ _ hw, dist_eq_norm z]
  exact (dist_norm_norm_le _ _).trans (iso_lip le_rfl u z w)

lemma low_east (hx : b.hears x) (sun : b.Sunset x) : b.Low x .east := by
  obtain ⟨γ, r⟩ := b.filter
  obtain ⟨u, hu, e⟩ := (b.beam_row γ (fee_step b.d (by norm_num)) b.heard hx sun).2
  intro z hz
  refine (.of_le (.of_forall (norm_nonneg _)) ?_ : _ ≲ u).trans
    ((Budget.bound_base.mp e).trans b.spread)
  filter_upwards [hz, b.F_eq r hx, b.F_eq r b.heard, b.pairing, hu] with _ hz m f p y
  have zero := (f z.1 _ hz).symm.trans (p.solves _ _ hz)
  change ‖b.F x z.1 z.2‖ ≤ _
  rw [m _ _ hz, ← sub_zero (b.beam _ x _ _), ← zero]
  exact Iso_eval y trivial _

end

/-! ## Window and secant tests -/

lemma errors (hx : b.hears x) (q : b.QuietWindow x)
    {d : Hy ℝ} (h : Ev (b.d.fee 170 ≤ d)) :
    Ev (Errors p.base.cap (b.pair x) d) := by
  filter_upwards [q, h, hx.charts, b.window] with _ q h m s
  have v := m.looped.v
  have per : Function.Periodic (b.F x) p.base.P :=
    ((b.c.studio 0).setup.periodic.expand (b.valid_xi x)).eval _ v
  have time (t : ℝ) : ∃ j : ℤ, t + j*p.base.P ∈ b.d.window :=
    let ⟨j, w⟩ := (existsUnique_add_zsmul_mem_Ico b.c.P t 0).exists
    ⟨j, s (Ico_subset_Icc_self (by rwa [zsmul_eq_mul, zero_add] at w))⟩
  refine ⟨fun t y hy => ?_, fun t y hy => ?_⟩
  · obtain ⟨j, hj⟩ := time t
    change ‖x.v t y - Ha.across x.u t y‖ ≤ _
    rw [← v.int_mul j t, ← (Switch.periodic (show Function.Periodic x.u p.base.P
      from m.looped.u)).int_mul j t]
    exact (q .rim (_, y) ⟨hj, hy⟩).trans h
  · obtain ⟨j, hj⟩ := time t
    change ‖b.F x t y‖ ≤ _
    rw [← per.int_mul j t]
    exact (q .east (_, y) ⟨hj, hy⟩).trans h

variable {h : Hy ℝ}

lemma power (f : b.Flare x h) :
    Ev (b.d.fee 170 ≤ h^200) := by
  filter_upwards [f.step, (b.floor_bound.trans_strict f.dim).lt] with _ g e
  rw [abs_of_pos (b.d.pos _), abs_of_pos g.1] at e
  refine le_trans ?_ (pow_le_pow_left₀ (b.d.pos _).le e.le _)
  have : b.d.floorCost ^ 200 = b.d.fee (tail θ * ((200:ℕ):ℝ)) := by
    unfold Dial.floorCost Dial.fee
    rw [Real.rpow_mul b.d.tick_pos.le, Real.rpow_natCast]
  rw [this]
  exact b.d.anti (by push_cast; linarith only [tail_lt b.valid])

lemma zero_errors {d : Hy ℝ} (hn : Ev (0 ≤ d)) :
    Ev (Errors p.base.cap (b.pair b.A) d) := by
  filter_upwards [b.pairing, hn] with _ g h
  exact ⟨fun t y hy => (norm_eq_zero.mpr (sub_eq_zero.mpr (g.rim t y hy))).trans_le h,
    fun t y hy => (norm_eq_zero.mpr (g.solves t y hy)).trans_le h⟩

variable {a : Ctrl p} {o : Orbit θ}

structure Expanded (x : Hy (Trial p)) (h : Hy ℝ) (w : Field) : Prop where
  iso : (Iso (bar θ 140) univ).mem w
  per : w.Per univ
  canon : Canon p.base.cap w
  near : b.dv x h - w ≺₀g[Iso (bar θ 140) univ] 1

namespace Trace
variable {b} (t : b.Trace x h a o)
include t

lemma iso : (Iso (bar θ 650) univ).mem o.u :=
  ⟨_, t.level.choose_spec.2.1.1⟩

lemma xi_mem : slotGauge.mem (cable p a).2.1 :=
  ⟨_, t.mem.choose_spec.2.1⟩

lemma slope_u : h⁻¹ • (x.u - b.A.u) - o.u ≺₀g[Iso (bar θ 650) univ] 1 :=
  (strings_g.mp (level_g.mp t.slope).2).1.congr (.of_forall rfl)

lemma slope_xi :
    h⁻¹ • (x.xi b.w - b.A.xi b.w) - (cable p a).2.1 ≺₀g[slotGauge] 1 :=
  (b.c.gauge_g.mp t.wires).2.1

set_option synthInstance.maxSize 2048 in
lemma dv [Coupling] [Accuracy] : b.dv x h ≲g[Iso (bar θ 600/4) univ] 1 := by
  have u := Bank.enlarge Iso_evValid t.slope_u (Bank.fixed_bound t.iso)
  have v := Bank.enlarge slotGauge_valid.evValid t.slope_xi (Bank.fixed_bound t.xi_mem)
  refine (normalize Iso_valid t.step).mpr ?_
  have S := b.tested t.hears (b.errors t.hears t.quiet (b.power t.toFlare))
  have T := b.tested b.heard (b.zero_errors (d := h^200) (t.step.mono fun e => pow_nonneg e.1.le _))
  have diff := (normalize Iso_valid t.step).mp
    (u.iso_of_le (show bar θ 600 ≤ _ by upar at b.valid.tower))
  have dxi := (normalize slotGauge_valid t.step).mp v
  refine (Accuracy.approx (by upar at b.valid.tower) b.c.range b.c.base t.tiny
    S T ?_ diff dxi).congr (.of_forall rfl)
  exact Ha.Wiring.iso_ev.zero.congr (.of_forall (sub_self _).symm)

lemma expand [Coupling] [Accuracy] [RegAPI] [Micro.ParaPhysAPI] :
    ∃ w, b.Expanded x h w := by
  have cn : Ev (Canon p.base.cap (b.dv x h)) := by
    filter_upwards [t.hears.clean, b.heard.clean] with _ g m s
    simp only [Lap.dv, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub, g.v, m.v]
  have per : Ev (Per (b.dv x h) univ) :=
    ((b.per t.hears).and (b.per b.heard)).mono fun e => per_smul _ (per_sub e.1 e.2)
  have tiled : Ev (Function.Periodic (b.dv x h) p.base.P) :=
    (t.hears.charts.and b.heard.charts).mono fun e s =>
      congrArg (h⁻¹ • ·) (e.1.looped.v.sub e.2.looped.v _)
  have g := t.dv
  obtain ⟨w, n, m⟩ := g.relay_field
  have le : bar θ 140 < bar θ 600 / 4 := by upar at b.valid.tower
  exact ⟨w, reduce m le.le, relay_per n per,
    closes_stencil n g (by upar at b.valid.tower) per _ (Ha.tor_band _).isOpen cn,
    g.relay_spacetime n le per b.c.P tiled⟩

end Trace

section
omit [Cusp.Engine] [Tracks] [Gear.Climate]

lemma secant {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : Hy E} {u v : E} {f : E → G} (hf : ContDiffAt ℝ 1 f u)
    (hx : Near (𝓝 u) x) (hy : Near (𝓝 u) y)
    (hv : Near (𝓝 v) (h • (x-y))) :
    Near (𝓝 (fderiv ℝ f u v)) (h • (f x - f y)) := by
  let D := fderiv ℝ f u
  obtain ⟨k, hk, r⟩ := hv.bounded
  have err : Near (𝓝 0) (h • (f x - f y) - D (h • (x-y))) := by
    rw [Bank.near_little]
    intro ε he
    filter_upwards [r, (hx.prodMk hy).ev
      ((hasStrictFDerivAt_iff_isLittleO.mp (hf.hasStrictFDerivAt one_ne_zero)).bound
        (div_pos he hk))] with _ hr s
    rw [map_smul, ← smul_sub, sub_zero, abs_norm, norm_smul, abs_one, mul_one]
    refine (mul_le_mul_of_nonneg_left s (norm_nonneg _)).trans ?_
    rw [mul_left_comm, ← norm_smul]
    exact (mul_le_mul_of_nonneg_left hr.le (div_pos he hk).le).trans_eq
      (div_mul_cancel₀ _ hk.ne')
  simpa only [zero_add, sub_add_cancel] using err.add (hv.map_nhds D.continuous.continuousAt)

lemma thin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} (s : Step h) (e : ‖x‖ ≺₀ h) :
    Near (𝓝 0) (h⁻¹ • x) := by
  rw [Bank.near_little]
  intro ε he
  filter_upwards [s, e he] with _ s f
  rw [abs_norm] at f
  rw [abs_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr s.1.ne'), abs_one, mul_one, mul_comm]
  exact f

end

lemma faint {z : Hy (Ten ℝ)} (f : b.Flare x h)
    (hz : Ev (‖z‖ ≤ b.d.fee 170)) : Near (𝓝 0) (h⁻¹ • z) :=
  thin f.step ((Bound.of_le (.of_forall (norm_nonneg _)) hz).trans_strict
    ((b.fee_cost (by norm_num)).trans f.dim)).little

/-! ## Taking the horizontal variation -/

variable {w : Field}

lemma rim (r : b.Trace x h a o) (e : b.Expanded x h w) (t) (y)
    (hy : y ∈ Switch.rim) :
    w t y = Ha.dAcross p.base.u o.u t y := by
  let z := tx t y
  have n : Near (𝓝 (Ha.dAcross p.base.u o.u t y))
      (h⁻¹ • (Ha.across x.u t y - Ha.across b.A.u t y)) :=
    secant (Switch.pass_cd b.c.pairing.tunnel (z := z) (by rwa [sp_tx]))
      ((b.close_u r.hears).dial_near trivial _)
      ((b.close_u b.heard).dial_near trivial _)
      (r.slope_u.dial_near trivial _)
  have v : Near (𝓝 (w t y)) (h⁻¹ • (x.v t y - b.A.v t y)) :=
    e.near.dial_near trivial _
  refine sub_eq_zero.mp ((v.sub n).unique ?_)
  simp only [← smul_sub]
  refine b.faint r.toFlare ?_
  filter_upwards [b.pairing, b.errors r.hears r.quiet (.of_forall le_rfl)] with _ g m
  rw [sub_sub_sub_comm, g.rim t y hy, sub_self, sub_zero]
  exact m.rim t y hy

section
variable [Ha.ClipAPI] [Ha.Wiring.API] [RegAPI] [Micro.MoserAPI] [He.DampAPI]

lemma variation (r : b.Trace x h a o) (e : b.Expanded x h w) :
    Ha.Variation p.base.east p.base.xi p.base.cap p.base.u p.base.v o.u w
      (cable p a).2.1 := by
  refine ⟨b.rim r e, fun t y hy => ?_⟩
  obtain ⟨γ, g⟩ := b.filter
  have l : 7 ≤ bar θ 140 := by upar at b.valid.tower
  have j : 7 ≤ bar θ 790 := by upar at b.valid.tower
  have s := Bank.near_little.mpr
    ((b.equipped 6).secant γ b.c.air.on.studio.damp b.c.P b.c.xi_mem r.xi_mem
      (b.c.v (by unfold Turf.pitch Turf.sound Turf.cash; upar at b.valid.tower))
      (reduce e.iso l) b.c.air.union.per e.per r.step r.tiny
      (.of_forall (b.equipped 6)) .refl
      (K := 0) (k := 0) (by simp only [sub_self]; exact .zero)
      (b.xi b.heard) r.slope_xi ((b.per b.heard).and (b.per r.hears))
      ((b.close_v b.heard).iso_of_le j) ((b.close_v r.hears).iso_of_le j)
      (fun _ _ _ => (e.near.iso_of_le l).iso_mono (.of_forall (fun _ => trivial))) t y)
  rw [b.fed.ray g hy, He.Damp.op_off, Pi.zero_apply, Pi.zero_apply, add_zero] at s
  refine s.unique (b.faint r.toFlare ?_)
  filter_upwards [b.F_eq g r.hears, b.F_eq g b.heard, b.pairing,
    b.errors r.hears r.quiet (.of_forall le_rfl)] with _ fx fa P m
  have zero : b.beam γ b.A t y = 0 := (fa _ _ hy).symm.trans (P.solves _ _ hy)
  change ‖b.beam γ x t y - b.beam γ b.A t y‖ ≤ _
  rw [zero, sub_zero, ← fx _ _ hy]
  exact m.equation t y hy

end

end Lap

/-! ## Rank at linearized solutions

The control cables are chosen for outer readings. We must compare
our horizontal variation with such a matched one, and rule out
a correction using inner cables.
-/

namespace Chassis

open Lap
variable (c : Chassis p)

/-- Homogeneous equations for a linearization. -/
structure Null (p : Press θ) (a : Ctrl p) (g : Song θ) (w : Field) : Prop where
  loop : p.base.Loop (cable p a).1 g
  tune : p.base.dtune p.base.cmd.rack g.u = 0
  var : Ha.Variation p.base.east p.base.xi p.base.cap p.base.u p.base.v g.u w
    (cable p a).2.1
  meter (i : p.desk.B) :
    p.base.doutputs g.u w (cable p a).2.1 (cable p a).2.2 i = 0
  u : (Iso (bar θ 600) univ).mem g.u
  xi : slotGauge.mem (cable p a).2.1
  per : w.Per univ
  iso : (Iso 100 univ).mem w
  canon : Canon p.base.cap w

include c

section
variable [Coupling] [Ha.Extension.API]

lemma east_unique {du w : Field} {dξ}
    (u : (Iso (bar θ 600) univ).mem du) (xi : slotGauge.mem dξ)
    (per : w.Per univ) (iso : (Iso 100 univ).mem w) (canon : Canon p.base.cap w)
    (v : Ha.Variation p.base.east p.base.xi p.base.cap p.base.u p.base.v du w dξ) :
    w = Ha.Extension.tangent p.base.cap (reference p) (du, dξ) := by
  refine (Ha.Extension.API.tangent_unique c.range c.base ?_
    ⟨?_, canon, per, iso⟩).symm
  · exact ⟨max u.choose xi.choose, Iso_valid.mono u.choose_spec (le_max_left ..),
      slotGauge_valid.mono xi.choose_spec (le_max_right ..)⟩
  · have le : 100 ≤ bar θ 600 := by upar at c.valid.tower
    exact Coupling.tangent (c.studio _) (reduce c.base.iso le)
      (reduce c.base.safe.iso le) (reduce u le) iso c.pairing v

end

lemma pure_square {a : V p.desk.n} {g : Song θ}
    (l : p.base.Loop (p.desk.recipe.wind _ a) g)
    (t : p.base.dtune p.base.cmd.rack g.u = 0) : a = 0 ∧ g = 0 := by
  obtain ⟨q, s, _⟩ := c.equip.control
  exact s.inj _ _ (by rwa [Recipe.wind_spool]) t
    (funext fun i => Fin.elim0 (Fin.cast c.pins i))

variable [WiringAPI]

lemma arms : ∃ U W, MR.Arms U W p.base.toRun p.base.cmd :=
  let ⟨U, W, g⟩ := c.equip.wired
  ⟨U, W, WiringAPI.arms g c.air.on c.air.union⟩

lemma licensed : MR.Licensed p.base.cmd.rack p.base.u :=
  let ⟨_, _, g⟩ := c.arms
  g.licensed

variable [LawAPI]

omit [WiringAPI] in
lemma loop_clean {a} {g : Song θ} (l : p.base.Loop a g) (U) :
    MR.Clean 100 U g.u :=
  (MR.clean_univ.mpr ((Take.Flows.tune l.2.2.1 c.air.on.toBasic).smooth.of_le
    (by unfold Turf.xt; upar at c.valid.tower))).mono (subset_univ _)

lemma dtune_sub {a b} {g k : Song θ} (l : p.base.Loop a g) (m : p.base.Loop b k) :
    p.base.dtune p.base.cmd.rack (g-k).u =
      p.base.dtune p.base.cmd.rack g.u - p.base.dtune p.base.cmd.rack k.u := by
  have e := c.licensed.linear (c.loop_clean l _) (c.loop_clean m _) 1 (-1)
  rw [one_smul, neg_smul, one_smul, one_smul, neg_smul, one_smul, ← sub_eq_add_neg,
    ← sub_eq_add_neg] at e
  exact e

variable [StateAPI] [Coupling] [Ha.Extension.API]

theorem kernel {a g w} (h : Null p a g w) : a = 0 ∧ g = 0 ∧ w = 0 := by
  rcases a with ⟨δ, z⟩
  obtain ⟨_, _, matchings⟩ := c.equip.control
  obtain ⟨k, v, hit, detune, _, out⟩ := matchings z
  have eq : cable p (δ, z) =
      inject (p.desk.recipe.wind _ δ) + p.desk.recipe.blade _ z := wiring_apply ..
  have e : δ = 0 ∧ g = k := by
    rw [← sub_eq_zero (a := g)]
    refine c.pure_square ?_ ?_
    · have q := h.loop.sub hit.loop
      rw [eq, Prod.fst_add, add_sub_cancel_right] at q
      exact q
    · rw [c.dtune_sub h.loop hit.loop, h.tune, detune, sub_self]
  obtain ⟨rfl, rfl⟩ := e
  rw [map_zero, map_zero, zero_add] at eq
  have ew := c.east_unique h.u h.xi h.per h.iso h.canon h.var
  have ev := c.east_unique h.u h.xi hit.east.per
    (reduce hit.east.smooth (by unfold Turf.xt; upar at c.valid.tower)) hit.east.canon
    (by rw [eq]; exact hit.east.variation)
  have zero : z = 0 := by
    funext i
    have m := h.meter i
    rw [ew, ← ev, eq] at m
    exact (out i).symm.trans m
  subst z
  have nul : g = 0 :=
    (c.pure_square (a := 0) (by
      have m : p.base.Loop (cable p 0).1 g := h.loop
      rw [map_zero]; rwa [map_zero] at m) h.tune).2
  refine ⟨rfl, nul, ?_⟩
  rw [ew, nul, show (0, 0) = (0 : Ctrl p) by rfl, map_zero]
  exact map_zero _

end Chassis

/-! ## Verification modulo finite readings -/

namespace Lap

variable (b : Lap p) {x : Hy (Trial p)}

/-- The finite meters (detuning and board): score robustness and limiting variation. -/
structure Readings : Prop where
  low {x : Hy (Trial p)} :
    b.hears x → b.Sunset x → ‖x.errors b.w b.η‖ ≲ b.cost
  variation {x : Hy (Trial p)} {h : Hy ℝ} {a : Ctrl p} {o : Orbit θ} {w : Field} :
    b.Trace x h a o → b.Expanded x h w →
    p.base.dtune p.base.cmd.rack o.u = 0 ∧
      ∀ i : p.desk.B, p.base.doutputs o.u w (cable p a).2.1 (cable p a).2.2 i = 0

lemma upper {c} (g : b.Low x c) :
    Ev (x.peak b.w b.l b.d c ≤ b.d.fee 190) := by
  have all : Ev (∀ z, z.2 ∈ c.region p → b.height x c z ≤ b.d.fee 190) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have s := (g z hz).trans_strict (b.test.toLate.lower (show (190:ℝ) < 200 by norm_num))
    exact s.lt.mono fun e => (le_abs_self _).trans (e.le.trans_eq (abs_of_pos (b.d.pos _)))
  filter_upwards [all] with _ h
  refine Real.sSup_le ?_ (b.d.pos _).le
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz.2

variable [Ha.ClipAPI] [Ha.Wiring.API] [RegAPI] [Micro.MoserAPI] [He.DampAPI]

lemma robustness (w : b.West) (m : b.Readings) (hx : b.hears x)
    (sun : b.Sunset x) : b.score x ≲ b.cost := by
  refine Bound.trans (.of_le (.of_forall (x.score_nonneg ..)) ?_)
    (max_bound (m.low hx sun) (b.fee_cost (show (1:ℝ) ≤ 20 by norm_num)).bound)
  filter_upwards [b.upper (w.low hx sun), b.upper (b.low_east hx sun), b.upper (b.low_rim hx sun)]
    with _ i e r
  have le : ⨆ c, x.peak b.w b.l b.d c ≤ b.d.fee 190 :=
    ciSup_le fun | .both => i | .east => e | .rim => r
  refine max_le_max le_rfl ((mul_le_mul_of_nonneg_left le (b.d.pos _).le).trans_eq ?_)
  rw [b.d.mul]
  norm_num

section
variable [WiringAPI] [LawAPI] [StateAPI] [Micro.ParaPhysAPI]
  [Accuracy] [Coupling] [Ha.Extension.API]

lemma fade (m : b.Readings) : b.Fade := by
  intro x h a o t
  obtain ⟨w, e⟩ := t.expand
  obtain ⟨u, j⟩ := m.variation t e
  have n : Chassis.Null p a o.song w :=
    ⟨t.loop, u, b.variation t e, j, reduce t.iso (by upar at b.valid.tower),
      t.xi_mem, e.per, reduce e.iso (by upar at b.valid.tower), e.canon⟩
  obtain ⟨r, _, rfl⟩ := b.c.kernel n
  refine ⟨r, ?_⟩
  simpa only [sub_zero] using! e.near.iso_of_le (show bar θ 100 ≤ _ by upar at b.valid.tower)

end

variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.EmitAPI] [Ha.PanelAPI]

lemma guards (hx : b.hears x) {C r : Hy ℝ} (big : Near atTop C)
    (hr : Ev (0 < r)) (wider : b.ρ ≺ r) :
    Ev (x.Safe b.w b.l b.d C r ∧ x.Smooth b.w b.l b.d C) := by
  filter_upwards [big.ev (eventually_gt_atTop 0), b.guard big (b.O_halo hx),
    b.guard big (b.Y_halo hx), b.margin_v big hx, b.switched big hx,
    narrower_g dialGauge_valid hr wider (b.knobs hx),
    narrower_g dialGauge_valid hr wider b.test.slip,
    b.lips_both big hx, b.lips_east big hx, b.lips_rim big hx] with _ c g j a s k z i e m
  refine ⟨⟨c, g, j, a, s, fun n => k.2 n, fun n => z.2 n, b.c.mom _ _⟩, ?_⟩
  exact fun | .both => i | .east => e | .rim => m

variable [WiringAPI] [LawAPI] [StateAPI] [Micro.ParaPhysAPI]
  [Accuracy] [Coupling] [Ha.Extension.API]

theorem verify (w : b.West) (ex : b.Extraction) (m : b.Readings)
    (hx : b.hears x) (cr : Ev (x.kick.Cropped b.d)) :
    Pass b.w b.l b.d b.η b.Δ b.ρ x := by
  refine ⟨b.guards hx, b.robustness w m hx, b.stability w ex (b.fade m) hx cr ?_⟩
  obtain ⟨C, big⟩ := exists_near (atTop (α := ℝ))
  filter_upwards [b.guards hx big (.of_forall zero_lt_one) b.test.tight]
    with _ h using ⟨_, h.1.pos.le, h.2⟩

end Lap

/-! ## Finite readings -/

namespace Lap

section
omit [Cusp.Engine] [Tracks] [Gear.Climate]

lemma bounded {E : Type*} [NormedAddCommGroup E] {x : Hy E} {a : E}
    (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 :=
  let ⟨k, hk, g⟩ := h.bounded
  ⟨k, hk, g.mono fun e => by simpa using e.le⟩

lemma near_dials {ι : Type} {x : Hy (ι → ℝ)} {a : ι → ℝ}
    (h : x - a ≺₀g[dialGauge] 1) :
    Near (𝓝 a) x :=
  near_pi.mpr fun i => Bank.near_little.mpr (Budget.little_base.mp
    (gbound_ofNorm_iff.mp (h.map (.of_forall fun _ e => e.2 i))))

lemma near_slots {x : Hy (Ha.Slots ℝ)} {a : Ha.Slots ℝ}
    (h : x - a ≺₀g[slotGauge] 1) :
    Near (𝓝 a) x :=
  near_pi.mpr fun i => near_dials (h.map (.of_forall fun _ e => e.2 i))

end

variable (b : Lap p)
abbrev trueTilt [UIdx] := b.w.2.tilt

lemma slip : Near (𝓝 0) b.w.2.slip :=
  near_dials (by simp only [sub_zero]; exact (b.c.flow b.test.near).variant.slip)

lemma true_near : Near (𝓝 0) b.trueTilt :=
  near_dials (by simp only [sub_zero]; exact (b.c.flow b.test.near).variant.tilt)

lemma offset {η : Hy Tilt} {i} (di : Ev (|η i - b.trueTilt i| ≤ b.Δ)) :
    η i - b.trueTilt i ≲ b.cost :=
  Bound.trans (.of_abs_le (di.mono fun e => e.trans (le_abs_self _))) b.delta_bound

variable {x : Hy (Trial p)}

lemma dials (hx : b.hears x) :
    Near (𝓝 p.base.cmd.knobs) (x.knobs b.w) :=
  near_dials (b.c.gauge_g.mp (b.input hx)).2.2

include b in
lemma depth_le : MR.depth p.base.cmd + 2 ≤ bar θ 90 :=
  (Nat.add_le_add_right b.c.depth _).trans (by upar at b.valid.tower)

section
variable [WiringAPI] [MR.IsoAPI]

lemma follows (hx : b.hears x) {η : Hy Tilt}
    (e : Ev (Surrogate p b.w η b.Δ)) :
    MR.Following p.base.toRun p.base.cmd (x.run b.w) (x.cmd b.w η) := by
  obtain ⟨_, _, w⟩ := b.c.equip.wired
  obtain ⟨_, _, g⟩ := b.c.arms
  have l : MR.depth p.base.cmd + 2 ≤ bar θ 790 :=
    b.depth_le.trans (by upar at b.valid.tower)
  refine ⟨.of_forall rfl, .of_forall rfl, .of_forall rfl, .of_forall rfl, .of_forall rfl,
    ?_, MR.IsoAPI.small_approach l g.u (b.close_u hx),
    MR.IsoAPI.small_approach l g.v (b.close_v hx), g.following.recvA,
    near_slots (b.xi hx), (fun i _ => (b.dials hx).apply i), ?_, ?_⟩
  · rw [w.period]
    exact hx.charts.mono fun h => h.looped.u
  · rw [b.c.equip.cold.2.1]
    intro i _
    refine ⟨b.slip.apply i, ?_⟩
    exact (b.c.flow b.test.near).variant.range.mono fun h =>
      h.elim (fun y => ge_of_eq (congrFun y.2 i)) (fun y => (y.2 i).1)
  · rw [b.c.equip.cold.2.2]
    intro i hi
    have n := (b.offset (e.mono (fun g => g.2 i hi))).trans_strict b.cost_tiny
    have d : Near (𝓝 0) (η i - b.trueTilt i) :=
      Bank.near_little.mpr (by
        simp only [sub_zero]
        exact fun _ h => (n.little h).mono (fun e => by rw [abs_norm]; exact e))
    change Near (𝓝 0) (η i)
    simpa only [Pi.zero_apply, zero_add, sub_add_cancel] using d.add (b.true_near.apply i)

end

/-! ### Tilt perturbation at actual trial

Use the meter cube estimate with a single tilt difference.
-/

open _root_.Cross Ultra.Cross

abbrev lineBox [UIdx] := two b.cost 1

lemma N {z : HC ℝ} :
    b.lineBox.N z ≲ 1 ↔ z ≲g[ofNorm.box b.lineBox] 1 :=
  Budget.bound_base.symm.trans
    (gbound_box_ofNorm_iff (show Budget.base.PowClosed 2 from .const _)).symm

lemma N_const {z : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) z) :
    b.lineBox.N z ≲ 1 := by
  simp only [Box.N_const]
  exact bounded h

abbrev pairTilt [UIdx] : Cu Tilt :=
  fun i => quad (b.trueTilt i) (b.η i) (b.trueTilt i) (b.η i)

lemma sur_pair (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ b.lineBox.axes)) :
    Ev (Surrogate p b.w (vertex s b.pairTilt) b.Δ) := by
  have t : Ev (Surrogate p b.w b.trueTilt b.Δ) :=
    b.delta_nn.mono fun d => ⟨d, fun i _ => by rw [trueTilt, sub_self, abs_zero]; exact d⟩
  have g : Ev (b.lineBox.At (Surrogate p b.w b.pairTilt b.Δ)) :=
    ev_all t b.test.surrogate t b.test.surrogate
  exact (g.and hs).mono fun h => h.1 h.2

lemma tilt_price (i) (hi : i ∈ p.base.cmd.job.tilts) :
    b.lineBox.N (b.pairTilt i) ≲ 1 :=
  b.N.mpr (row ofNorm_valid b.cost_step
    (gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (bounded (b.true_near.apply i))))
    (gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (b.offset
      (b.test.surrogate.mono (fun h => h.2 i hi))).abs)))

abbrev err [UIdx] (x : Trial p) := x.errors b.w b.η

section
variable [WiringAPI] [MR.IsoAPI] [MR.MeterAPI]

lemma tilt_output (i : p.desk.B) :
    ‖(b.err b.A).2 i‖ ≲ b.cost := by
  obtain ⟨_, _, g⟩ := b.c.arms
  have xi := near_slots (b.xi b.heard)
  have m : MR.CubeTest p.base.toRun p.base.cmd b.lineBox (bar θ 790)
      (b.A.run b.w) (b.A.cmd b.w b.pairTilt) :=
    ⟨.of_forall (show 2 ≤ 6 by decide),
      (fun s hs => b.follows b.heard (b.sur_pair s hs)),
      (fun _ _ => .of_forall rfl), (fun _ _ => .of_forall rfl),
      b.depth_le.trans (by upar at b.valid.tower),
      (b.u b.heard).const_box Iso_evValid _, (b.v b.heard).const_box Iso_evValid _,
      (fun j k => b.N_const ((xi.apply j).apply k)),
      (fun j _ => b.N_const ((b.dials b.heard).apply j)), b.tilt_price⟩
  have h := (normalize ofNorm_valid b.cost_step).mp
    ((b.N.mp (g.box m i.2)).horizontal b.cost_step)
  refine Budget.bound_base.mp (gbound_ofNorm_iff.mp (h.congr ?_))
  filter_upwards [b.staged] with _ s
  have e : (b.A.errors b.w b.trueTilt).2 i = 0 :=
    congrArg (fun x => x.2 i) (s.errors b.l)
  exact congrArg (_ - ·) (sub_eq_zero.mp e)

lemma tilt_bound : ‖b.err b.A‖ ≲ b.cost := by
  have sum : ∑ i, ‖(b.err b.A).2 i‖ ≲ b.cost :=
    Bound.sum fun i _ => b.tilt_output i
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) sum
  filter_upwards [b.staged] with _ s
  have e : (b.err b.A).1 = 0 := congrArg Prod.fst (s.errors b.l)
  rw [Prod.norm_def, e, norm_zero]
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => norm_nonneg ((b.err b.A).2 i)
  exact max_le h ((pi_norm_le_iff_of_nonneg h).mpr fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i))

end

/-! ### Meter secants (incl. automatic openings) -/

variable {h : Hy ℝ}
abbrev unfoldGap [UIdx] (x : Trial p) (i : Code.Node) :=
  Hb.opening (x.knobs b.w) b.w.2.slip i

lemma opening {k} (hx : b.hears x)
    (hk : Near (𝓝 k) (h • (x.knobs b.w - b.A.knobs b.w))) (i) :
    Near (𝓝 0) (h • (b.unfoldGap x i ^ 2 - b.unfoldGap b.A i ^ 2)) := by
  let e := Hb.Knob.offset i .unstable
  let f := Hb.Knob.offset i .stable
  let u : Hy ℝ := b.w.2.slip i
  have z : Near (𝓝 0) u := b.slip.apply i
  let d [UIdx] (y : Trial p) := 1 - u * (y.knobs b.w e - y.knobs b.w f)
  have dn {y : Hy (Trial p)} (hy : b.hears y) : Near (𝓝 1) (d y) := by
    have n := b.dials hy
    simpa only [zero_mul, sub_zero] using
      (Near.const 1).sub (z.mul ((n.apply e).sub (n.apply f)))
  have slope : Near (𝓝 0) (h * (d b.A - d x)) := by
    have n := z.mul ((hk.apply e).sub (hk.apply f))
    rw [zero_mul] at n
    exact n.congr (.of_forall (by
      intro; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, d]; ring))
  have top := (Near.const Real.pi).mul z
  rw [mul_zero] at top
  have q := ((top.div (dn hx) one_ne_zero).add (top.div (dn b.heard) one_ne_zero)).mul
    (((top.mul slope).div (dn hx) one_ne_zero).div (dn b.heard) one_ne_zero)
  rw [zero_div, zero_mul, zero_div, zero_div, mul_zero] at q
  have id (p h : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (p/x + p/y) * (p * (h * (y-x)) / x / y) = h * ((p/x)^2 - (p/y)^2) := by
    field_simp
    ring
  exact q.congr ((((dn hx).ev_pos one_pos).and ((dn b.heard).ev_pos one_pos)).mono
    (fun m => id _ _ m.1 m.2))

open MR
variable [WiringAPI] [IsoAPI] [MeterAPI]

lemma by_meter {du dv : Field} {wire : Entry}
    (hx : b.hears x)
    (u : (Iso (bar θ 90) univ).mem du) (v : (Iso (bar θ 90) univ).mem dv)
    (su : h⁻¹ • (x.u-b.A.u) - du ≺₀g[Iso (bar θ 90) univ] 1)
    (sv : h⁻¹ • (x.v-b.A.v) - dv ≺₀g[Iso (bar θ 90) univ] 1)
    (sw : b.inputSlope x h - wire ≺₀g[b.c.gauge] 1) :
    Near (𝓝 (p.base.dtune p.base.cmd.rack du, fun i : p.desk.B =>
      p.base.doutputs du dv wire.2.1 wire.2.2 i)) (h⁻¹ • (b.err x - b.err b.A)) := by
  have w := b.c.gauge_g.mp sw
  have xi : Near (𝓝 wire.2.1) (h⁻¹ • (x.xi b.w - b.A.xi b.w)) := near_slots w.2.1
  have k : Near (𝓝 wire.2.2) (h⁻¹ • (x.knobs b.w - b.A.knobs b.w)) := near_dials w.2.2
  obtain ⟨_, _, g⟩ := b.c.arms
  have A := b.follows b.heard b.test.surrogate
  have B := b.follows hx b.test.surrogate
  have hu := IsoAPI.small_approach b.depth_le (IsoAPI.clean b.depth_le u) su
  have hv := IsoAPI.small_approach b.depth_le (IsoAPI.clean b.depth_le v) sv
  refine (near_pi.mpr ?_).prodMk (near_pi.mpr ?_)
  · have lo := depth_ge p.base.cmd
    have d : Near (𝓝 (p.base.dtune p.base.cmd.rack du))
        (h⁻¹ • (readD p.base.cmd.rack x.u - readD p.base.cmd.rack b.A.u)) :=
      g.licensed.secant ((A.u.of_le lo).mono (subset_univ _))
        ((B.u.of_le lo).mono (subset_univ _)) ((hu.of_le lo).mono (subset_univ _))
    intro i
    have n := (d.apply i).add (b.opening hx k i)
    rw [add_zero] at n
    refine n.congr (.of_forall ?_)
    intro
    rw [Pi.smul_apply, Pi.sub_apply, ← smul_add, sub_add_sub_comm]
    rfl
  · intro i
    refine (g.secant A B (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
      hu hv xi (fun j _ => k.apply j) i.2).congr (.of_forall ?_)
    intro
    exact congrArg (h⁻¹ • ·) (sub_sub_sub_cancel_right ..).symm

lemma low_meter (hx : b.hears x) (sun : b.Sunset x) : ‖b.err x‖ ≲ b.cost := by
  have d : x - b.A ≺₀g[listenGauge] b.cost * 1 :=
    sun.trans_rel (Budget.little_base.mpr (by
      simpa only [mul_one] using (b.fee_cost (by norm_num : (1:ℝ) ≤ 400)).little))
  have w := distance_g.mp d
  have low : bar θ 90 ≤ bar θ 790 := by upar at b.valid.tower
  have m : (Iso (bar θ 90) univ).mem (0 : Field) := ⟨_, Iso_valid.zero⟩
  have s := b.by_meter (wire := 0) (h := b.cost) hx m m
    (by
      simp only [sub_zero]
      exact (Iso_evValid.unscale b.cost_step.ne).mpr
        ((strings_g.mp w.2.2.1).1.iso_of_le low))
    (by
      simp only [sub_zero]
      exact (Iso_evValid.unscale b.cost_step.ne).mpr (w.2.1.iso_of_le low))
    (by
      simp only [sub_zero]
      exact (b.c.gauge_valid.evValid.unscale b.cost_step.ne).mpr
        (b.c.input_sub b.test.near (gbound_ofNorm_iff.mp w.1)))
  have r := Budget.bound_base.mp (gbound_ofNorm_iff.mp
    ((normalize ofNorm_valid b.cost_step).mp
      (gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (bounded s)))))
  exact Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add ..)))
    (r.add b.tilt_bound)

theorem readings : b.Readings := by
  refine ⟨fun hx => b.low_meter hx, ?_⟩
  intro x h a o w t e
  have l : bar θ 90 ≤ bar θ 650 := by upar at b.valid.tower
  have v : bar θ 90 ≤ bar θ 140 := by upar at b.valid.tower
  have z : Near (𝓝 0) (h⁻¹ • b.err x) :=
    thin t.step ((Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (x.errors_le ..))).trans_strict t.score).little
  have q := z.sub (thin t.step (b.tilt_bound.trans_strict t.dim).little)
  simp only [sub_zero, ← smul_sub] at q
  have g := (b.by_meter t.hears (reduce t.iso l) (reduce e.iso v)
    (t.slope_u.iso_of_le l) (e.near.iso_of_le v) t.wires).unique q
  exact ⟨congrArg Prod.fst g, congrFun (congrArg Prod.snd g)⟩

end Lap

/-! ## Verification -/

variable [Cusp.EmitAPI] [Cusp.LocatorAPI] [Ha.ClipAPI] [LawAPI] [StateAPI] [MotionAPI]
  [RegAPI] [Micro.MoserAPI] [Ha.Wiring.API] [He.DampAPI] [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]
  [Ha.PanelAPI] [Take.Loom] [Ha.ThermostatAPI] [CabinetAPI] [Ha.BoxAPI] [Micro.ParaPhysAPI]
  [Ha.RunAPI] [Micro.ParaExtraAPI] [Ha.ResponseAPI] [ResidueAPI] [Cusp.SolveBoxAPI]
  [Cusp.SecantAPI] [WiringAPI] [Accuracy] [Coupling] [Ha.Extension.API] [MR.IsoAPI] [MR.MeterAPI]

theorem Chassis.verified (c : Chassis p) : Verified p := by
  refine verified_of_certified c.broadcast ?_
  intro H w l d η Δ ρ e x
  let b : Lap p := ⟨c, H, w, l, d, η, Δ, ρ, e⟩
  exact b.verify b.west_end b.extract b.readings

open Cal

theorem makeTemplateAPI [SiteCore] [SiteData] [Stage] [StoryAPI] [DeskService] [DeskMaker]
    [CoreSeed] [Studio] [Page.Alphabet] [Ha.Recorder] [Pressing] [GleamingMaster] [MasterSimple] :
    TemplateAPI := by
  constructor
  filter_upwards [GleamingMaster.gleaming, Pressing.packed, MasterSimple.simple] with _ g h s
  exact (existsChassis g.current h s).some.verified

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Checker.makeTemplateAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
