module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.SafetyArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import Mathlib.Analysis.Normed.Module.Connected
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor

/-!
# Ray transits for the safety construction

Xk, Md6. Chamber I geometry of the fake metrics. Safe-port and
coverage construction, reduced to two local estimates (`Tuned`).
In particular, `Fielding.deployed` verifies validity of the
fixed data (`safety`); these are based on excluding thin bands
in *reference* geometry, to be reusable through moves.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped SmoothBranching.DecArith SmoothBranching.RealArith
open SmoothBranching
open Set Filter Cal SmoothBranching.Bichar SmoothBranching.Geometry
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

/-! ## Transit through the sector shell -/

/-- Position and momentum. -/
abbrev Spot := V 4 × V 3

abbrev phase (a : Spot) : Phase := (sp a.1, a.2)

def fly (g : Met) (a : Spot) (t : ℝ) : Spot :=
  let e := pRay g (a.1 0) (phase a) t
  (tx t e.1, e.2)

/-- A ray going between two spots in the sector radius;
endpoints can be interchanged. -/
structure Transit (g : Met) (a b : Spot) : Prop where
  unit : rad a.2 = 1
  through : Through g (shell 0 Sector.R) (a.1 0) (phase a) (b.1 0)
  end_phase : pRay g (a.1 0) (phase a) (b.1 0) = phase b

abbrev Cast (g : Met) (d : ℝ) (a : Spot) (y : V 4) :=
  Incidence g Sector.R d a.1 a.2 y

section
variable {g : Met} {a b c : Spot} {y : V 4} {d t : ℝ}

lemma time_fly (g a t) : (fly g a t).1 0 = t := rfl

lemma phase_fly (g a t) : phase (fly g a t) = pRay g (a.1 0) (phase a) t := by
  simp [phase, fly]

lemma transit_fly (ha : rad a.2 = 1)
    (ht : Through g (shell 0 Sector.R) (a.1 0) (phase a) t) :
    Transit g a (fly g a t) :=
  ⟨ha, ht, (phase_fly ..).symm⟩

namespace Transit

variable (h : Transit g a b)
include h

lemma fly_eq : fly g a (b.1 0) = b := by
  simp [fly, h.end_phase, phase]

lemma end_unit : rad b.2 = 1 := by
  change rad (phase b).2 = 1
  rw [← h.end_phase]
  exact h.through.lives.rad_pRay

lemma symm : Transit g b a where
  unit := h.end_unit
  through := by rw [← h.end_phase]; exact h.through.p_rev
  end_phase := by rw [← h.end_phase, h.through.lives.p_back]; exact normed_eq h.unit

lemma trans (k : Transit g b c) : Transit g a c := by
  have ht := h.through.p_iff.mp (by rw [h.end_phase]; exact k.through)
  exact ⟨h.unit, ht, by rw [← h.through.lives.p_comp ht.lives, h.end_phase, k.end_phase]⟩

lemma cast (hs : 0 ≤ d * (b.1 0 - a.1 0)) : Cast g d a b.1 :=
  ⟨h.unit, hs, h.through, congrArg Prod.fst h.end_phase⟩

lemma sub (ht : t ∈ uIcc (a.1 0) (b.1 0)) : Transit g a (fly g a t) :=
  transit_fly h.unit (h.through.sub ht)

end Transit

lemma signs (hd : |d| = 1) : d = 1 ∨ d = -1 := by
  simpa using abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hd

lemma choose_sign (r : ℝ) : ∃ d : ℝ, |d| = 1 ∧ 0 ≤ d * r := by
  rcases le_total 0 r with h|h
  · exact ⟨1, abs_one, by simpa⟩
  · exact ⟨-1, by simp, by simpa⟩

namespace Cast

variable (h : Cast g d a y)
include h

lemma transit : Transit g a (y, (fly g a (y 0)).2) :=
  ⟨h.unit, h.through, Prod.ext h.pos rfl⟩

lemma move (ht : Transit g a b) {d' : ℝ} (hs : 0 ≤ d' * (y 0 - b.1 0)) : Cast g d' b y :=
  (ht.symm.trans h.transit).cast hs

lemma slide (hd : |d| = 1) (ht : Transit g a b)
    (hs : |b.1 0 - a.1 0| ≤ |y 0 - a.1 0|) : Cast g d b y := by
  apply h.move ht
  have hg : |y 0 - a.1 0| = d * (y 0 - a.1 0) := by
    rw [← abs_of_nonneg h.sign]
    rw [abs_mul, hd, one_mul]
  have hg' := le_abs_self (d * (b.1 0 - a.1 0))
  rw [abs_mul, hd, one_mul] at hg'
  rarith [hs, hg, hg']

end Cast
end

/-! ## Chamber conventions -/

lemma ne_unit {p : V 3} (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

def height (z : V 4) := rad (sp z)

lemma mem_shell {z : V 4} {r} : z ∈ shell 0 r ↔ height z ≤ r :=
  ⟨And.right, fun h => ⟨rad_nonneg _, h⟩⟩

lemma shell_mono {r s} (h : r ≤ s) : shell 0 r ⊆ shell 0 s :=
  fun _ hz => ⟨hz.1, hz.2.trans h⟩

lemma height_tx (t x) : height (tx t x) = rad x := by simp [height]

lemma height_add (z t) : height (z + tx t 0) = height z := by
  simp [height, sp_add]

lemma rad_dist (x y : V 3) : rad (x - y) ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  exact (rad_le _).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

lemma height_lip (z w : V 4) : |height z - height w| ≤ 2 * dist z w :=
  (abs_rad_sub_rad_le ..).trans <| (rad_dist ..).trans <|
    mul_le_mul_of_nonneg_left (dist_sp_le ..) (by norm_num)

lemma continuous_height : Continuous height :=
  continuous_rad.comp continuous_sp

lemma abs_time (z w : V 4) : |z 0 - w 0| ≤ dist z w :=
  dist_le_pi_dist z w 0

lemma dist_event (z w : V 4) :
    dist z w = max |z 0 - w 0| (dist (sp z) (sp w)) := by
  simpa [Real.dist_eq] using dist_tx (z 0) (w 0) (sp z) (sp w)

lemma convex_rad (r : ℝ) : Convex ℝ {x : V 3 | rad x ≤ r} := by
  intro x hx y hy a b ha hb he
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, he, one_mul])

/-- The data used of any fake header geometry. -/
structure Chamber (φ : Farm) (s : Shell) : Prop where
  base : Sector.Base φ.rho φ.ok φ.locus
  arena : s.sheet.Arena s.fi s.P Sector.R s.κ
  band : IBand s.sheet
  wide : Sector.WideAt (10 * φ.rho) φ.rho s.fi
  rail : ∀ x, rad x ≤ φ.rho → s.sheet.Rail s.fi Sector.R x

variable {φ : Farm} {s : Shell}

lemma chamber [SiteCore] [HeaderFace] {r : ℝ} (hs : Header φ r s) : Chamber φ s :=
  ⟨hs.farm.sector, hs.arena_f, hs.front.band, fun _ h _ k =>
    hs.front.wide_f _ h _ (k.trans (by linarith only [hs.farm.rho_tiny])), hs.front.sectors.rail⟩

namespace Chamber

variable {z y : V 4} {a b : Spot} {d : ℝ} (hs : Chamber φ s)
include hs

lemma small : φ.rho < Sector.R :=
  hs.base.small.trans (by norm_num [Sector.R])

lemma regular (hz : height z ≤ Sector.R) : Regular s.fi z :=
  hs.arena.setting.setup.regular z (mem_shell.mpr hz)

lemma domain (ha : height a.1 ≤ Sector.R) (hu : rad a.2 = 1) :
    (a.1 0, phase a) ∈ domain s.fi :=
  ⟨by change Regular _ (tx _ (sp _)); rw [tx_sp]; exact hs.regular ha, ne_unit hu⟩

lemma refl (ha : height a.1 ≤ φ.rho) (hu : rad a.2 = 1) : Transit s.fi a a := by
  have h := ha.trans hs.small.le
  refine ⟨hu, through_refl (hs.domain h hu) ?_, by rw [pRay_self]; exact normed_eq hu⟩
  change tx _ (sp _) ∈ _
  rw [tx_sp]
  exact mem_shell.mpr h

variable [Sheet.ArenaAPI]

lemma sync (hd : |d| = 1)
    (ha : height a.1 ≤ φ.rho) (hb : height b.1 ≤ φ.rho)
    (hia : Cast s.fi d a y) (hib : Cast s.fi d b y) :
    |a.1 0 - b.1 0| ≤ rad (sp a.1 - sp b.1) / (10 * φ.rho) := by
  have h := signs hd
  have hy := hs.arena.recv h (hs.rail _ ha) hia
  have he := hs.arena.emit_lip (convex_rad _) hs.rail (mul_pos (by norm_num) hs.base.pos)
    (fun _ hx _ => hs.wide _ (by rwa [sp_tx])) h hy ha hb
  rw [hs.arena.emit_eq h (hs.rail _ ha) hia, hs.arena.emit_eq h (hs.rail _ hb) hib] at he
  exact he

lemma lipschitz (hd : |d| = 1)
    (ha : height a.1 ≤ φ.rho) (hb : height b.1 ≤ φ.rho)
    (hia : Cast s.fi d a y) (hib : Cast s.fi d b y) :
    ∀ {u : ℝ}, 0 ≤ u → dist (sp a.1) (sp b.1) ≤ φ.rho * u → dist a.1 b.1 ≤ u := by
  intro u hu hx
  rw [dist_event, max_le_iff]
  constructor
  · apply (hs.sync hd ha hb hia hib).trans
    rw [div_le_iff₀ (mul_pos (by norm_num) hs.base.pos)]
    rarith [hx, rad_dist (sp a.1) (sp b.1), dist_nonneg (x := sp a.1) (y := sp b.1)]
  · exact hx.trans (mul_le_of_le_one_left hu (le_trans hs.base.small.le (by norm_num)))

lemma age (ha : height a.1 ≤ φ.rho) (hb : height b.1 ≤ φ.rho) (h : Transit s.fi a b) :
    |b.1 0 - a.1 0| ≤ 0.2 := by
  obtain ⟨d, hd, hg⟩ := choose_sign (b.1 0 - a.1 0)
  have hb' := hs.refl hb h.end_unit
  refine (hs.sync hd hb ha (hb'.cast (by simp)) (h.cast hg)).trans ?_
  have hl : rad (sp b.1 - sp a.1) ≤ φ.rho + φ.rho :=
    (rad_sub_le ..).trans (add_le_add hb ha)
  rw [div_le_iff₀ (mul_pos (by norm_num) hs.base.pos)]
  darith [hl]

lemma past_height (ha : height a.1 ≤ φ.rho) (h : Transit s.fi a b) (hab : b.1 0 ≤ a.1 0) :
    height b.1 < 0.104 := by
  have hr := hs.arena.recv (.inr rfl) (hs.rail _ ha) (h.cast (by rarith [hab]))
  exact (sub_neg.mp (hr.2 rfl)).trans (hs.band _ _).2

/-- Transits between points of the tube are deep in the sector radius. -/
lemma interior_through (ha : height a.1 ≤ φ.rho) (hb : height b.1 ≤ φ.rho)
    (h : Transit s.fi a b) :
    Through s.fi (shell 0 0.104) (a.1 0) (phase a) (b.1 0) := by
  refine ⟨h.through.lives, fun t ht => mem_shell.mpr ?_⟩
  have ht' := h.sub ht
  rcases le_sup_iff.mp ht.2 with hta | htb
  · exact (hs.past_height ha ht' hta).le
  · exact (hs.past_height hb (h.symm.trans ht') htb).le

lemma corner (hd : |d| = 1) (ha : height a.1 ≤ φ.rho) (hb : height b.1 ≤ φ.rho)
    (hia : Cast s.fi d a y) (hib : Cast s.fi d b y) :
    ∃ z ∈ segment ℝ a.1 b.1, ¬ (Cone.ofSlice (s.fi z)).time (b.1 - a.1) := by
  simpa using hs.arena.not_chord (hs.rail _ ha) (hs.rail _ hb) (signs hd) hia hib

end Chamber

/-! ## Candidate disk

Spread gives a disk of candidate emitters to a receiver, with directions
in sector, all in the interior annulus and with nontrivial duration.

Around the central candidate at any small spatial radius, we can choose
another candidate at **the same time**. This is because the continuous
emission time cannot have local extrema: we may slide the emitter slightly
in either direction along the ray.
-/

def date (s : Shell) (d : ℝ) (y : V 4) (x : V 3) : ℝ :=
  emit s.fi Sector.R d x y

structure Disk (φ : Farm) (s : Shell) (δ d : ℝ) (y : V 4) (o : V 3) : Prop where
  chamber : Chamber φ s
  sign : |d| = 1
  pos : 0 < δ
  recv : y ∈ s.sheet.recvRegion Sector.R d
  annulus {x} : dist x o ≤ δ / 2 → rad x ∈ Ioo δ (φ.rho - δ)
  result {a : Spot} : dist (sp a.1) o ≤ δ / 2 → Cast s.fi d a y →
    0 < φ.ok (sp a.1) (-a.2) ∧ δ < |y 0 - a.1 0|

namespace Disk

variable {δ d : ℝ} {y : V 4} {o x : V 3} {a : Spot}

lemma obtain_disk (hs : Chamber φ s)
    (hp : Sector.Spread φ.rho φ.ok s.sheet s.fi δ)
    (hδ : 0 < δ) (hd : |d| = 1)
    (hy : y ∈ s.sheet.recvRegion Sector.R d) (hg : s.sheet.gap y ≤ 0) :
    ∃ o, Disk φ s δ d y o := by
  obtain ⟨o, ho⟩ := hp.finite d hd y hy hg
  have hr {x} (hx : dist x o ≤ δ / 2) : rad (x - o) ≤ δ := by
    rarith [rad_dist x o, hx]
  refine ⟨o, hs, hd, hδ, hy, fun hx => (ho _ (hr hx)).1, fun {a} hx hi => ?_⟩
  have h := (ho _ (hr hx)).2 (a.1 0) a.2 (by rw [tx_sp]; exact hi)
  exact ⟨hδ.trans h.1, h.2⟩

variable (h : Disk φ s δ d y o)
include h

lemma tube (hx : dist x o ≤ δ / 2) : rad x ≤ φ.rho :=
  (h.annulus hx).2.le.trans (sub_le_self _ h.pos.le)

lemma rail (hx : dist x o ≤ δ / 2) : s.sheet.Rail s.fi Sector.R x :=
  h.chamber.rail x (h.tube hx)

variable [Sheet.ArenaAPI]

lemma date_eq (ha : dist (sp a.1) o ≤ δ / 2) (hi : Cast s.fi d a y) :
    date s d y (sp a.1) = a.1 0 :=
  h.chamber.arena.emit_eq (signs h.sign) (h.rail ha) hi

lemma cast (hx : dist x o ≤ δ / 2) : ∃ a : Spot, Cast s.fi d a y ∧ sp a.1 = x :=
  ⟨(_, _), h.chamber.arena.incidence (signs h.sign) (h.rail hx) h.recv, sp_tx ..⟩

lemma date_continuous (hx : dist x o ≤ δ / 2) : ContinuousAt (date s d y) x := by
  have hf : Tendsto (fun z => (z, y)) (𝓝 x)
      (𝓝[univ ×ˢ s.sheet.recvRegion Sector.R d] (x, y)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_id.prodMk_nhds tendsto_const_nhds, .of_forall fun _ => ⟨trivial, h.recv⟩⟩
  have he := (h.chamber.arena.emit_continuous (signs h.sign) (h.rail hx) h.recv).tendsto.comp hf
  unfold date
  simpa only [ContinuousAt, Function.comp_def] using he

variable {r : ℝ}

lemma date_open (hr : r ≤ δ / 2) (hx : dist x o < r) :
    date s d y '' Metric.closedBall o r ∈ 𝓝 (date s d y x) := by
  obtain ⟨a, hi, rfl⟩ := h.cast (hx.le.trans hr)
  have ha := hx.le.trans hr
  have ht := h.chamber.refl (h.tube ha) hi.unit
  have hf : ContinuousAt (fun t => (fly s.fi a t).1) (a.1 0) :=
    ht.through.lives.base_deriv.continuousAt
  rw [ContinuousAt, ht.fly_eq] at hf
  have ho : (fly s.fi a (a.1 0)).1 ∈ interior (shell 0 Sector.R) := by
    rw [ht.fly_eq, mem_interior_iff_mem_nhds]
    have hl : height a.1 < Sector.R := (h.tube ha).trans_lt h.chamber.small
    filter_upwards [continuous_height.continuousAt.eventually (Iio_mem_nhds hl)] with z hz
    exact mem_shell.mpr hz.le
  rw [h.date_eq ha hi]
  filter_upwards [ht.through.extend ho,
    (continuous_sp.continuousAt.tendsto.comp hf).eventually (Metric.isOpen_ball.mem_nhds hx),
    Metric.closedBall_mem_nhds (a.1 0) h.pos] with t ht' hx' ha'
  have hl := hi.slide h.sign (transit_fly hi.unit ht') (ha'.trans (h.result ha hi).2.le)
  exact ⟨_, hx'.le, h.date_eq (hx'.le.trans hr) hl⟩

lemma sample (hr : r ∈ Icc 0 (δ / 2)) :
    ∃ a : Spot, Cast s.fi d a y ∧ a.1 0 = date s d y o ∧ dist (sp a.1) o = r := by
  have hc : ContinuousOn (date s d y) (Metric.closedBall o r) :=
    fun _ hx => (h.date_continuous (hx.trans hr.2)).continuousWithinAt
  have ho := Metric.mem_closedBall_self (x := o) hr.1
  obtain ⟨u, hu, hlo⟩ := (isCompact_closedBall o r).exists_isMinOn ⟨o, ho⟩ hc
  obtain ⟨v, hv, hhi⟩ := (isCompact_closedBall o r).exists_isMaxOn ⟨o, ho⟩ hc
  have hu' : dist u o = r := hu.eq_or_lt.resolve_right fun hu' => by
    apply frequently_lt_nhds (date s d y u)
    filter_upwards [h.date_open hr.2 hu'] with _ hw
    obtain ⟨_, hx, rfl⟩ := hw
    exact not_lt_of_ge (hlo hx)
  have hv' : dist v o = r := hv.eq_or_lt.resolve_right fun hv' => by
    apply frequently_gt_nhds (date s d y v)
    filter_upwards [h.date_open hr.2 hv'] with _ hw
    obtain ⟨_, hx, rfl⟩ := hw
    exact not_lt_of_ge (hhi hx)
  have hdim : 1 < Module.rank ℝ (V 3) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi]
    norm_num
  obtain ⟨x, hx, he⟩ := (isPreconnected_sphere hdim o r).intermediate_value hu' hv'
    (hc.mono Metric.sphere_subset_closedBall) ⟨hlo ho, hhi ho⟩
  obtain ⟨a, hi, rfl⟩ := h.cast (hx.trans_le hr.2)
  exact ⟨a, hi, (h.date_eq (hx.trans_le hr.2) hi).symm.trans he, hx⟩

end Disk

/-! ## The screen test

We test comparison to reference on unit segments through a smaller
central cylinder. Screen only tests going **from** reference to the
other geometry. It lets us go both ways.
-/

section
open SmoothBranching.Extensions
variable {g f : Met} {r b : ℝ} {a : Spot} {t : ℝ}

structure Track (g : Met) (r : ℝ) (a : Spot) (t : ℝ) : Prop where
  unit : rad a.2 = 1
  age : |t - a.1 0| ≤ 1
  through : Through g (shell 0 r) (a.1 0) (phase a) t

namespace Track

variable (h : Track g r a t)
include h

lemma start : height a.1 ≤ r := by
  simpa [phase] using mem_shell.mp h.through.start

lemma finish : height (fly g a t).1 ≤ r :=
  h.through.finish.2

lemma sub {u} (hu : u ∈ uIcc (a.1 0) t) : Track g r a u :=
  ⟨h.unit, (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hu)).trans h.age,
    h.through.sub hu⟩

lemma mono {r'} (hr : r ≤ r') : Track g r' a t :=
  ⟨h.unit, h.age, h.through.mono (shell_mono hr)⟩

lemma transit (hr : r ≤ Sector.R) : Transit g a (fly g a t) :=
  transit_fly h.unit (h.mono hr).through

end Track

lemma dist_fly (g f : Met) (a : Spot) (t : ℝ) :
    dist (fly f a t) (fly g a t) =
    dist (pRay f (a.1 0) (phase a) t) (pRay g (a.1 0) (phase a) t) := by
  rw [Prod.dist_eq]
  simp [fly, dist_tx, Prod.dist_eq]

lemma dist_fst (a b : Spot) : dist a.1 b.1 ≤ dist a b :=
  le_max_left ..

lemma dist_from (x : V 4) (p : V 3) (a : Spot) : dist x a.1 ≤ dist (x, p) a := by
  have h := dist_fst (x, p) a
  dsimp only at h
  exact h

lemma compact_tube {I : Set ℝ} (h : IsCompact I) (r : ℝ) :
    IsCompact (tube 0 r I) := by
  convert (h.prod (isCompact_rad_le (n := 3) r)).image (continuous_fst.tx continuous_snd) using 1
  ext z
  constructor
  · exact fun hz => ⟨(z 0, sp z), ⟨hz.1, hz.2.2⟩, tx_sp _⟩
  · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact ⟨ht, rad_nonneg _, by simpa using hx⟩

lemma screen_small (hb : b ∈ Ioo 0 0.001) : b ^ 900000 ≤ 0.001 :=
  (pow_le_of_le_one hb.1.le (hb.2.le.trans (by norm_num)) (by decide)).trans hb.2.le

lemma screen_refl (hb : 0 < b) (f : Met) : Screen f f b :=
  ⟨fun _ _ => (dist_self _).trans_lt (pow_pos hb _),
    fun _ _ _ _ _ ht => ⟨ht.lives, (dist_self _).trans_lt (pow_pos hb _)⟩⟩

namespace Screen

variable (hs : Screen g f b)
include hs

lemma gap (h : Track g 0.112 a t) : dist (fly f a t) (fly g a t) < b ^ 900000 :=
  (dist_fly ..).trans_lt (hs.ray _ _ _ h.unit h.age h.through).2

lemma height_gap (hb : b ∈ Ioo 0 0.001) (h : Track g 0.112 a t) :
    |height (fly f a t).1 - height (fly g a t).1| ≤ 0.002 := by
  have hd := (dist_fst ..).trans ((hs.gap h).le.trans (screen_small hb))
  darith [height_lip (fly f a t).1 (fly g a t).1, hd]

/-- Go to second geometry. -/
lemma send (hb : b ∈ Ioo 0 0.001) (h : Track g 0.112 a t) :
    Track f 0.114 a t := by
  refine ⟨h.unit, h.age, (hs.ray _ _ _ h.unit h.age h.through).1, ?_⟩
  intro u hu
  apply mem_shell.mpr
  change height (fly f a u).1 ≤ _
  have h' := h.sub hu
  darith [h'.finish, (abs_le.mp (hs.height_gap hb h')).2]

end Screen

/-- Come back to reference. The reference ray cannot exit. -/
lemma Screen.lift (hs : Screen s.fi f b) (hc : Chamber φ s) (hb : b ∈ Ioo 0 0.001)
    (h : Track f 0.104 a t) : Track s.fi 0.106 a t := by
  let U := {z | height z < 0.112}
  let K := tube 0 0.106 (uIcc (a.1 0) t)
  have trap (u) (hu : u ∈ uIcc (a.1 0) t)
      (ht : Through s.fi U (a.1 0) (phase a) u) : (fly s.fi a u).1 ∈ K := by
    have h' := h.sub hu
    have hg := hs.height_gap hb (a := a)
      ⟨h.unit, h'.age, ht.mono (fun _ hz => mem_shell.mpr hz.le)⟩
    refine ⟨hu, mem_shell.mpr ?_⟩
    darith [h'.finish, (abs_le.mp hg).1]
  have hm : tx (a.1 0) (phase a).1 ∈ U := by
    simpa [U, phase] using h.start.trans_lt (by norm_num : (0.104 : ℝ) < 0.112)
  have ht := trap_compact (K := K) (compact_tube isCompact_uIcc _)
    (fun _ hz => hc.regular (hz.2.2.trans (by norm_num [Sector.R])))
    (isOpen_lt continuous_height continuous_const)
    (fun _ hz => hz.2.2.trans_lt (by norm_num))
    isPreconnected_uIcc left_mem_uIcc right_mem_uIcc
    (hc.domain (h.start.trans (by norm_num [Sector.R])) h.unit) hm trap
  exact ⟨h.unit, h.age, ht.lives, fun u hu => (trap u hu (ht.sub hu)).2⟩

end

/-! ## Period shifts -/

def Period (g : Met) (P : ℝ) := shift P g = g

/-- Postpone a spot. -/
def later (a : Spot) (P : ℝ) : Spot := (a.1 + tx P 0, a.2)

lemma time_later (a P) : (later a P).1 0 = a.1 0 + P := rfl

lemma phase_later (a P) : phase (later a P) = phase a := by
  simp [later, phase, sp_add]

lemma dist_later (a b P) : dist (later a P) (later b P) = dist a b := by
  simp [later, Prod.dist_eq]

lemma shift_into {P : ℝ} (hP : 0 < P) (t : ℝ) : ∃ n : ℤ, t + n • P ∈ Icc 0 P := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hP t 0).exists
  rw [zero_add] at hn
  exact ⟨n, Ico_subset_Icc_self hn⟩

lemma Chamber.period (h : Chamber φ s) : Period s.fi s.P :=
  h.arena.setting.periodic.metric

lemma Chamber.pos (h : Chamber φ s) : 0 < s.P := h.arena.setting.periodic.pos

namespace Period

variable {g : Met} {P : ℝ} (h : Period g P)
include h

lemma eq (z) : g (z + tx P 0) = g z := congrFun h z

lemma zsmul (n : ℤ) : Period g (n • P) := by
  have hk := Function.Periodic.zsmul h.eq n
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero, ← zsmul_eq_mul] at hk
  exact funext hk

variable {r t : ℝ} {a b : Spot}

lemma ray_add (u e t) : pRay g (u + P) e (t + P) = pRay g u e t := by
  rw [← pRay_shift, h]

lemma through_add :
    Through g (shell 0 r) ((later a P).1 0) (phase (later a P)) (t + P) ↔
    Through g (shell 0 r) (a.1 0) (phase a) t := by
  rw [time_later, phase_later, ← through_shift (U := shell 0 r), h]
  simp [mem_shell, height_add]

lemma fly_later (a t) : fly g (later a P) (t + P) = later (fly g a t) P := by
  simp only [fly, time_later, phase_later, h.ray_add]
  simp [later, ← tx_add]

lemma track_later : Track g r (later a P) (t + P) ↔ Track g r a t := by
  constructor <;> rintro ⟨hu, hd, ht⟩
  · exact ⟨hu, by simpa [time_later] using hd, h.through_add.mp ht⟩
  · exact ⟨hu, by simpa [time_later], h.through_add.mpr ht⟩

lemma transit_later (ht : Transit g a b) : Transit g (later a P) (later b P) :=
  ⟨ht.unit, h.through_add.mpr ht.through, by
    rw [time_later, time_later, phase_later, phase_later, h.ray_add, ht.end_phase]⟩

end Period

lemma Period.dvd {g : Met} {s' : Shell} (h : Period g s.P) (hd : s.p ∣ s'.p) :
    Period g s'.P := by
  obtain ⟨n, he⟩ := hd
  rw [Shell.P, he, Nat.cast_mul, mul_comm, Cyl.shift_mul, ← zsmul_eq_mul]
  exact h.zsmul _

/-! ## Safety data

We can freeze the good patch by excluding a fixed band about the
incidences in reference geometry. Use a rail mesh at that scale.
-/

variable (A : Armor) (φ : Farm) (s : Shell) (X : Set (V 4))

def width := A.b ^ 800000

structure Mesh (m : Finset (V 3)) : Prop where
  tube : ∀ x ∈ m, rad x < φ.rho
  covers {x} : rad x < φ.rho → ∃ y ∈ m, dist x y < φ.rho * A.width

def mesh := Classical.epsilon (A.Mesh φ)

def safety : Safety where
  rails := A.mesh φ
  patch := {z | height z < φ.rho ∧ ∃ r > A.width,
    ∀ a b : Spot, b.1 ∈ X → Transit A.refShell.fi a b → r ≤ dist z a.1}
  tent := A.tent X

/-- Hypotheses for deployment. -/
structure Scene : Prop where
  ref : Chamber φ A.refShell
  here : Chamber φ s
  guard : A.Guard φ s
  holes : A.Holes s X
  margin : A.δ ∈ Ioo 0 φ.rho
  size : A.b ∈ Ioo 0 (A.δ / 100)
  clean : ∀ z ∈ s.dirty, height z < φ.rho

/-- A transit as would arise from encountering dirt: arrives near
the given center. -/
structure Smudge (a b : Spot) (x : V 4) : Prop where
  left : height a.1 ≤ φ.rho
  right : height b.1 ≤ φ.rho
  center : x ∈ X
  transit : Transit s.fi a b
  error : dist b.1 x ≤ A.b ^ 900000

/-- Failure of coverage would leave a whole candidate disk in
slightly enlarged bands. -/
structure Storm (d : ℝ) (y : V 4) (o : V 3) : Prop where
  disk : Disk φ s A.δ d y o
  outside : y ∉ A.tent X
  dark : ∀ a : Spot, dist (sp a.1) o ≤ A.δ / 4 → Cast s.fi d a y →
    ∃ c e : Spot, e.1 ∈ X ∧ Transit A.refShell.fi c e ∧ dist a.1 c.1 ≤ 202 * A.width

lemma open_patch : IsOpen (A.safety φ X).patch := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, r, hr, h⟩
  obtain ⟨u, hu, hur⟩ := exists_between hr
  filter_upwards [continuous_height.continuousAt (Iio_mem_nhds hz),
    Metric.ball_mem_nhds z (sub_pos.mpr hur)] with z' hz' hd
  refine ⟨hz', u, hu, fun a b hb ht => ?_⟩
  change dist z' z < _ at hd
  rarith [dist_triangle z z' a.1, dist_comm z z', hd, h a b hb ht]

variable {A φ s X}

lemma patch_pull {P} (hg : Period A.refShell.fi P) (hx : Function.Periodic (· ∈ X) (tx P 0))
    {z : V 4} (hz : z + tx P 0 ∈ (A.safety φ X).patch) :
    z ∈ (A.safety φ X).patch := by
  obtain ⟨hz, r, hr, h⟩ := hz
  refine ⟨by rwa [height_add] at hz, r, hr, fun a b hb ht => ?_⟩
  rw [← dist_add_right _ _ (tx P 0)]
  exact h (later a P) (later b P) ((hx _).mpr hb) (hg.transit_later ht)

namespace Scene

variable (h : A.Scene φ s X)
include h

lemma periodic_patch : Function.Periodic (· ∈ (A.safety φ X).patch) (tx s.P 0) := by
  have hg := h.ref.period.dvd h.guard.dvd
  intro z
  apply propext
  refine ⟨patch_pull hg h.holes.periodic, fun hz => ?_⟩
  have he : tx (n := 3) (-s.P) 0 = -tx s.P 0 := by simpa using tx_neg (n := 3) s.P 0
  apply patch_pull (P := -s.P)
  · simpa using hg.zsmul (-1)
  · rw [he]; exact h.holes.periodic.neg
  · rwa [he, add_neg_cancel_right]

lemma small : A.b ∈ Ioo 0 0.001 :=
  ⟨h.size.1, by darith [h.size.2, h.margin.2, h.ref.base.small]⟩

lemma le_one : A.b ≤ 1 :=
  h.small.2.le.trans (by norm_num)

lemma width_pos : 0 < A.width := pow_pos h.size.1 _

lemma width_lt : A.width < A.δ / 100 :=
  (pow_le_of_le_one h.size.1.le h.le_one (by decide : 800000 ≠ 0)).trans_lt h.size.2

lemma mesh_ok : A.Mesh φ (A.mesh φ) := by
  apply Classical.epsilon_spec
  have htb : TotallyBounded {x : V 3 | rad x < φ.rho} := by
    apply (isCompact_rad_le φ.rho).totallyBounded.subset
    exact fun x hx => (show rad x < φ.rho from hx).le
  obtain ⟨m, hm, hf, hc⟩ := Metric.finite_approx_of_totallyBounded htb _
    (mul_pos h.here.base.pos h.width_pos)
  refine ⟨hf.toFinset, fun _ hx => hm (hf.mem_toFinset.mp hx), fun hx => ?_⟩
  obtain ⟨y, hy, hd⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨y, hf.mem_toFinset.mpr hy, hd⟩

lemma shape : (A.safety φ X).Shape φ s A.b⁻¹ (A.b ^ 600) X where
  large := by
    rw [le_inv_comm₀ (by norm_num) h.size.1]
    exact h.small.2.le.trans (by norm_num)
  pos := pow_pos h.size.1 _
  balls := rfl
  periodic := h.holes.periodic
  sep _ hx _ hy hn := by
    apply lt_of_le_of_lt _ (h.holes.sep _ hx _ hy hn)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h.size.1 _), ← pow_add]
    exact pow_le_pow_of_le_one h.size.1.le h.le_one (by decide)
  tube x hx y hy := by
    have hd : dist y x ≤ A.b := by
      apply hy.trans
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h.size.1 _), ← pow_succ']
      exact pow_le_pow_of_le_one h.size.1.le h.le_one (by decide)
    have ht : height x < _ := h.holes.tube x hx
    change height y < _
    rarith [hd, (abs_le.mp (height_lip y x)).2, ht, h.size.2, h.margin.1, h.margin.2]
  speed y hy p hp := (h.guard.speed y hy p hp).le

lemma smudge {a : Spot} {y d} (ha : height a.1 ≤ φ.rho)
    (hi : Cast s.fi d a y) (hy : y ∈ s.dirty) :
    ∃ b x, A.Smudge φ s X a b x := by
  obtain ⟨x, hx, hd⟩ := h.holes.dirty _ hy
  exact ⟨_, x, ha, (h.clean _ hy).le, hx, hi.transit, hd⟩

lemma valid [Sheet.ArenaAPI]
    (hc : ∀ a b x, A.Smudge φ s X a b x → a.1 ∉ (A.safety φ X).patch)
    (hn : ∀ d y o, ¬ A.Storm φ s X d y o) : (A.safety φ X).Valid φ s where
  rails := h.mesh_ok.tube
  open_patch := open_patch ..
  closed_tent := h.holes.isClosed_tent h.size.1
  periodic_patch := h.periodic_patch
  periodic_tent := h.holes.periodic_tent
  tube_patch _ hz := hz.1
  dirty := h.holes.dirty_subset ⟨h.size.1.le, h.le_one⟩
  shape := ⟨_, _, _, h.shape⟩
  clean z hz _ _ p _ hi hy := by
    obtain ⟨b, x, hb⟩ := h.smudge (a := (z, p)) hz.1.le hi hy
    exact hc _ b x hb hz
  cover d hd y hy hg ht := by
    obtain ⟨o, ho⟩ := Disk.obtain_disk h.here h.guard.spread h.margin.1 hd hy hg
    by_contra hfail
    apply hn d y o
    refine ⟨ho, ht, fun a ha hi => ?_⟩
    have ha' := ha.trans (by rarith [ho.pos] : _ ≤ A.δ / 2)
    obtain ⟨x, hm, hx⟩ := h.mesh_ok.covers
      ((ho.annulus ha').2.trans (sub_lt_self _ ho.pos))
    have hxo : dist x o ≤ A.δ / 2 := by
      have hh := hx.trans_le (mul_le_of_le_one_left h.width_pos.le
        (le_trans h.here.base.small.le (by norm_num)))
      rarith [ha, hh, h.width_lt, ho.pos, dist_triangle x (sp a.1) o, dist_comm x (sp a.1)]
    obtain ⟨b, hj, rfl⟩ := ho.cast hxo
    by_contra hclear
    obtain ⟨hok, hage⟩ := ho.result hxo hj
    have hne := (sub_ne_zero.mp (abs_pos.mp (ho.pos.trans hage))).symm
    apply hfail
    refine ⟨b.1, ?_, hm, b.2, hj, hne, hok⟩
    refine ⟨h.mesh_ok.tube _ hm, 2 * A.width, by rarith [h.width_pos], fun c e hx' ht' => ?_⟩
    have hab := h.here.lipschitz hd (ho.tube ha') (ho.tube hxo) hi hj h.width_pos.le hx.le
    by_contra! he
    exact hclear ⟨c, e, hx', ht', by rarith [h.width_pos, hab, he, dist_triangle a.1 b.1 c.1]⟩

end Scene

/-! ## Pigeonhole

Sampling a line of parameters, on a fixed time window. For each parameter,
one of the centers gives a witness. Repeat a center at a relative spacing
at least b^2500.
-/

private lemma bins {w : ℝ} (hw : 0 < w) (hs : w ≤ 1 / 1000) :
    ∃ n : ℕ, 2 < n * w ∧ (n : ℝ)^4 * w^5 ≤ 1 := by
  let n := ⌊2 / w⌋₊ + 1
  refine ⟨n, (div_lt_iff₀ hw).mp (by simpa [n] using Nat.lt_floor_add_one (2 / w)), ?_⟩
  have hb : n * w ≤ 3 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    rarith [(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (show 0 ≤ (2 : ℝ) by rarith) hw.le)), hs]
  calc
    _ = ((n : ℝ) * w)^4 * w := by rarith
    _ ≤ 3^4 * (1/1000) := mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) hs hw.le (by norm_num)
    _ ≤ 1 := by rarith

private lemma bin {w x y : ℝ} {n : ℕ} (hw : 0 < w) (hn : 2 < n * w)
    (h : dist x y ≤ 1) : ∃ k : Fin n, x - y + 1 - (k.val : ℝ) * w ∈ Icc 0 w := by
  rw [Real.dist_eq, abs_le] at h
  let z := x - y + 1
  have hz : z ∈ Icc 0 2 := by dsimp [z]; constructor <;> rarith [h]
  have hz' := div_nonneg hz.1 hw.le
  refine ⟨⟨_, (Nat.floor_lt hz').mpr ((div_lt_iff₀ hw).mpr (hz.2.trans_lt hn))⟩, ?_⟩
  change z - (⌊z / w⌋₊ : ℝ) * w ∈ _
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hw).mp (Nat.floor_le hz')),
    by rarith [(div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (z / w))]⟩

private lemma repeat_bin {w : ℝ} {n : ℕ} (hw : 0 < w) (hn : 2 < n * w)
    {o : V 4} {x : Fin (n^4+1) → V 4} (hx : ∀ i, dist (x i) o ≤ 1) :
    ∃ i j, i < j ∧ dist (x i) (x j) ≤ w := by
  choose f hf using fun i k => bin hw hn ((dist_le_pi_dist _ _ k).trans (hx i))
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hd : dist (x i) (x j) ≤ w := by
    rw [dist_pi_le_iff hw.le]
    intro k
    obtain ⟨h1, h2⟩ := hf i k
    obtain ⟨h3, h4⟩ := hf j k
    rw [he] at h1 h2
    rw [Real.dist_eq, abs_le]
    exact ⟨by rarith [h1, h4], by rarith [h2, h3]⟩
  rcases hne.lt_or_gt with h|h
  · exact ⟨i, j, h, hd⟩
  · exact ⟨j, i, h, (dist_comm ..).trans_le hd⟩

namespace Scene

variable (h : A.Scene φ s X)
include h

lemma pigeonhole (m : ℕ) (t : ℝ) (P : ℝ → V 4 → Prop)
    (hp : ∀ r ∈ Icc 0 (A.b ^ m), ∃ x ∈ X, |x 0 - t| ≤ 1 ∧ P r x) :
    ∃ r s, ∃ x ∈ X, r ∈ Icc 0 (A.b ^ m) ∧ s ∈ Icc 0 (A.b ^ m) ∧
      A.b ^ (m + 2500) ≤ s - r ∧ |x 0 - t| ≤ 1 ∧ P r x ∧ P s x := by
  have hw := pow_pos h.size.1 500
  obtain ⟨n, hn, hn'⟩ := bins hw
    ((pow_le_of_le_one h.size.1.le h.le_one (by decide)).trans (by darith [h.small.2]))
  let f (i : Fin (n^4+1)) := i.val * A.b ^ (m + 2500)
  have hf i : f i ∈ Icc 0 (A.b ^ m) := by
    have hi : (i.val : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hstep := (pow_pos h.size.1 (m + 2500)).le
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep, (mul_le_mul_of_nonneg_right hi hstep).trans ?_⟩
    rw [Nat.add_comm, pow_add, ← mul_assoc, show 2500 = 500 * 5 from rfl, pow_mul]
    exact mul_le_of_le_one_left (pow_pos h.size.1 _).le hn'
  choose x hx ht hp' using fun i => hp (f i) (hf i)
  have hd (i) : dist (x i) (tx t 0) ≤ 1 := by
    rw [dist_event, max_le_iff, sp_tx, dist_zero_right]
    refine ⟨ht i, (norm_le_rad _).trans ?_⟩
    darith [h.holes.tube _ (hx i), h.margin.2, h.here.base.small]
  obtain ⟨i, j, hij, he⟩ := repeat_bin hw hn hd
  have e : x i = x j :=
    by_contra fun hne => (h.holes.sep _ (hx i) _ (hx j) hne).not_ge he
  refine ⟨_, _, _, hx i, hf i, hf j, ?_, ht i, hp' i, e.symm ▸ hp' j⟩
  dsimp [f]
  rw [← sub_mul]
  exact le_mul_of_one_le_left (pow_pos h.size.1 _).le
    (le_sub_iff_add_le'.mpr (by exact_mod_cast (show i.val + 1 ≤ j.val from hij)))

end Scene

/-! ## Reduction for ports

In the small direction patch we can sample many directions at
different distances from the target and well out of the axial caps.
-/

private lemma direction {p : V 3} (hp : rad p = 1) {r : ℝ} (hr : r ∈ Icc 0 1) :
    ∃ q, rad q = 1 ∧ dist p q = r := by
  have hdim : 1 < Module.rank ℝ (V 3) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi]
    norm_num
  have hc := (isConnected_compl_singleton_of_one_lt_rank hdim 0).isPreconnected
  have hf : ContinuousOn (fun q => dist p (dir q)) {0}ᶜ :=
    fun _ hx => ContinuousAt.continuousWithinAt
      (continuousAt_const.dist (differentiableAt_dir hx).continuousAt)
  have hp' : rad (-p) = 1 := (rad_neg p).trans hp
  have h1 : dist p (dir p) ≤ r := by simpa [dir_eq hp] using hr.1
  have h2 : r ≤ dist p (dir (-p)) := by
    rw [dir_eq hp']
    have h := rad_dist p (-p)
    rw [sub_neg_eq_add, ← two_smul ℝ, rad_smul, hp] at h
    rarith [hr.2, h, le_abs_self (2 : ℝ)]
  obtain ⟨x, hx, he⟩ := hc.intermediate_value (ne_unit hp) (ne_unit hp') hf ⟨h1, h2⟩
  exact ⟨dir x, rad_dir hx, he⟩

private lemma radial (p x y : V 3) : |dist p x - dist p y| ≤ rad (x - y) := by
  rw [dist_comm p x, dist_comm p y]
  apply (abs_dist_sub_le ..).trans
  rw [dist_eq_norm]
  exact norm_le_rad _

private lemma third (b x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ a, ∀ r ∈ Icc a (a + w), r ∈ Icc b (b + 3*w) ∧ w/2 ≤ |r - x| := by
  rcases le_total (b + 3*w/2) x with h | h
  · refine ⟨b, fun r hr => ⟨⟨hr.1, by rarith [hr.2, hw]⟩, ?_⟩⟩
    rarith [neg_le_abs (r - x), hr.2, h]
  · refine ⟨b + 2*w, fun r hr => ⟨⟨by rarith [hr.1, hw], by rarith [hr.2]⟩, ?_⟩⟩
    rarith [le_abs_self (r - x), hr.1, h]

namespace Scene

variable (h : A.Scene φ s X)
include h

lemma sample {z : V 4} (hz : height z ≤ φ.rho) {p} (hp : rad p = 1) :
    ∃ a, ∀ i ∈ Icc 0 (A.b ^ 500), ∃ q, rad q = 1 ∧ rad (q - p) < 0.001 ∧
      0 < φ.ok (sp z) (-q) ∧ dist p q = a + i := by
  obtain ⟨b, hb⟩ := third 0 (dist p Sector.axis) (w := 3 * 0.00001) (by norm_num)
  obtain ⟨a, ha⟩ := third b (dist p (-Sector.axis)) (w := 0.00001) (by norm_num)
  refine ⟨a, fun i hi => ?_⟩
  have hi' : i ≤ 0.00001 := hi.2.trans
    ((pow_le_of_le_one h.size.1.le h.le_one (by decide)).trans
      (by darith [h.size.2, h.margin.2, h.here.base.small]))
  obtain ⟨he, hn⟩ := ha (a+i) ⟨by rarith [hi.1], by rarith [hi']⟩
  obtain ⟨⟨hl, hu⟩, hp'⟩ := hb (a+i) he
  obtain ⟨q, hq, hd⟩ := direction hp ⟨hl, by darith [hu]⟩
  refine ⟨q, hq, ?_, h.here.base.safe _ hz _ ((rad_neg _).trans hq) ?_ ?_, hd⟩
  · rw [rad_sub_comm]
    darith [rad_dist p q, hd, hu]
  · rw [show -q - Sector.axis = -(q - -Sector.axis) by abel, rad_neg]
    rw [← hd] at hn
    exact le_trans (by norm_num) (hn.trans (radial ..))
  · rw [show -q + Sector.axis = -(q - Sector.axis) by abel, rad_neg]
    rw [← hd] at hp'
    exact le_trans (by norm_num) (hp'.trans (radial ..))

lemma port [Sheet.ArenaAPI] {z : V 4} (hz : height z ≤ φ.rho)
    (hc : ∀ p q b b' x, A.Smudge φ s X (z, p) b x → A.Smudge φ s X (z, q) b' x →
      dist p q < A.b ^ 3000)
    {p} (hp : rad p = 1) :
    ∃ q, rad q = 1 ∧ rad (q - p) < 0.001 ∧ Sight φ s z q := by
  by_contra hfail
  obtain ⟨a, ha⟩ := h.sample hz hp
  have hs := h.pigeonhole 500 (z 0)
    (fun i x => ∃ q b, dist p q = a + i ∧ A.Smudge φ s X (z, q) b x) (by
      intro i hi
      obtain ⟨q, hu, hr, ho, hd⟩ := ha i hi
      by_contra hn
      apply hfail
      refine ⟨q, hu, hr, hz, ne_unit hu, by rwa [dir_eq hu], ?_⟩
      intro d _ y hiy hy
      rw [dir_eq hu] at hiy
      obtain ⟨b, x, hx⟩ := h.smudge (a := (z, q)) hz hiy hy
      apply hn
      refine ⟨x, hx.center, ?_, q, b, hd, hx⟩
      have ht : |b.1 0 - z 0| ≤ _ := h.here.age hx.left hx.right hx.transit
      have he := (abs_time ..).trans (hx.error.trans (screen_small h.small))
      rw [abs_le]
      constructor <;> darith [abs_le.mp ht, abs_le.mp he])
  obtain ⟨i, j, x, _, _, _, he, _, ⟨q, b, hq, hb⟩, q', b', hq', hb'⟩ := hs
  apply (hc q q' b b' x hb hb').not_ge
  exact he.trans (by rarith [dist_triangle p q q', hq, hq'])

end Scene

/-! ## Two local estimates suffice

We finish deployment from two estimates on short transits:

* follow ray to nearby time from nearby data (and in another
  screened geometry);
* bend estimate: two D-steps forming a corner must point nearly
  the same way, if the chord isn't thoroughly timelike. Robust under
  D² position mismatches.

These estimates for sufficiently small b are proved separately.
-/

structure Screened (A : Armor) (φ : Farm) (s : Shell) : Prop where
  chamber : Chamber φ s
  screen : Screen A.refShell.fi s.fi A.b

structure Bend (g : Met) (D : ℝ) (a b c e : Spot) : Prop where
  first : Transit g a b
  second : Transit g c e
  dt : b.1 0 - a.1 0 = D
  dt' : e.1 0 - c.1 0 = D
  mismatch : dist b.1 c.1 ≤ D^2
  chord : ∃ z : V 4, dist a.1 z ≤ D^2 ∧ z 0 < e.1 0 ∧
    ∃ w ∈ segment ℝ z e.1, ¬ (Cone.ofSlice (g w)).time (e.1 - z)

structure Tuned (A : Armor) (φ : Farm) : Prop where
  follow {s s' : Shell} (hs : A.Screened φ s) (hs' : A.Screened φ s')
      (n : ℕ) (hn : n < 900000) {a b c : Spot} (ha : height a.1 ≤ φ.rho)
      (hb : height b.1 ≤ φ.rho) (hab : Transit s.fi a b)
      (hu : rad c.2 = 1) (hac : dist a c ≤ A.b ^ (n+1))
      (t : ℝ) (ht : |t - b.1 0| ≤ A.b ^ (n+1)) :
    Transit s'.fi c (fly s'.fi c t) ∧ dist b (fly s'.fi c t) ≤ A.b ^ n
  bend {s : Shell} (hs : A.Screened φ s) (n : ℕ) {D} (hl : A.b ^ 900000 ≤ D)
      (hu : D ≤ A.b ^ (2*n+1)) {a b c e} (h : Bend s.fi D a b c e)
      (hb : height b.1 ≤ φ.rho) (hc : height c.1 ≤ φ.rho) :
    dist b c ≤ A.b ^ n

structure Fielding (A : Armor) (φ : Farm) (s : Shell) (X : Set (V 4)) : Prop
    extends Scene A φ s X where
  tune : A.Tuned φ

def Signal (g : Met) (a : Spot) (y : V 4) : Prop := ∃ p, Transit g a (y, p)

lemma Signal.unit {g a y} (h : Signal g a y) : rad a.2 = 1 :=
  h.elim (fun _ ht => ht.unit)

lemma Signal.move {g a b y} (h : Signal g a y) (ht : Transit g a b) : Signal g b y :=
  h.imp fun _ he => ht.symm.trans he

lemma Signal.cast {g a y d} (h : Signal g a y) (hd : 0 ≤ d * (y 0 - a.1 0)) :
    Cast g d a y := h.elim (fun _ ht => ht.cast hd)

namespace Fielding

variable (H : A.Fielding φ s X)
include H

lemma hereOK : A.Screened φ s := ⟨H.here, H.guard.screen⟩
lemma refOK : A.Screened φ A.refShell := ⟨H.ref, screen_refl H.size.1 _⟩

lemma pp (n : ℕ) : 0 < A.b ^ n := pow_pos H.size.1 _

lemma pow {m n : ℕ} (h : n ≤ m) : A.b ^ m ≤ A.b ^ n :=
  pow_le_pow_of_le_one H.size.1.le H.le_one h

lemma gap (m n : ℕ) (h : n < m := by decide) : 1000 * A.b ^ m < A.b ^ n := by
  calc
    _ ≤ 1000 * (A.b * A.b ^ n) := by rw [← pow_succ']; rarith [H.pow h]
    _ < _ := by
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left (H.pp n) (by darith [H.small.2])

lemma tiny (n : ℕ) (h : 1 < n := by decide) : 1000 * A.b ^ n < A.b := by
  simpa using H.gap n 1 h

variable {a b c : Spot} {x y z : V 4}

lemma short (n : ℕ) (hn : n < 900000)
    (ha : height a.1 ≤ φ.rho) (hu : rad a.2 = 1) {t} (ht : |t - a.1 0| ≤ A.b ^ (n+1)) :
    Transit s.fi a (fly s.fi a t) ∧ dist a (fly s.fi a t) ≤ A.b ^ n :=
  H.tune.follow H.hereOK H.hereOK n hn ha ha (H.here.refl ha hu) hu
    ((dist_self _).trans_le (H.pp _).le) t ht

lemma aged (h : Signal s.fi c y) (hc : height c.1 ≤ φ.rho)
    (hy : A.b ^ 700 ≤ dist c.1 y) : A.b ^ 702 < |y 0 - c.1 0| := by
  by_contra! hn
  have hs := (H.short 701 (by decide) hc h.unit hn).2
  obtain ⟨p, hp⟩ := h
  rw [hp.fly_eq] at hs
  have hd := dist_fst c (y, p)
  dsimp only at hd
  rarith [hy.trans (hd.trans hs), H.gap 701 700, H.pp 701]

lemma near_central (ha : height a.1 ≤ φ.rho - A.b)
    (hd : dist a b ≤ A.b ^ 701) : height b.1 ≤ φ.rho := by
  rarith [ha, H.tiny 701, H.pp 701, (dist_fst ..).trans hd,
    (abs_le.mp (height_lip a.1 b.1)).1]

lemma inset (ha : height a.1 ≤ φ.rho - A.b) : height a.1 ≤ φ.rho :=
  ha.trans (sub_le_self _ H.size.1.le)

variable [Sheet.ArenaAPI]

/-- Two emitters u, c for y nearly a step along a ray. -/
lemma jump (n : ℕ) (hn : 400 ≤ n) {D} (hl : A.b ^ 900000 ≤ D) (hm : D ≤ A.b ^ (2*n+1))
    (ht : Transit s.fi a b) (hab : b.1 0 - a.1 0 = D)
    (hb : height b.1 ≤ φ.rho) {u : Spot} (hu : height u.1 ≤ φ.rho)
    (hc : height c.1 ≤ φ.rho - A.b)
    (hx : dist a.1 u.1 ≤ D^2) (hk : dist b.1 c.1 ≤ D^2)
    (he : c.1 0 - u.1 0 = D)
    (hs : Signal s.fi u y) (hs' : Signal s.fi c y)
    (hy : A.b ^ 700 ≤ dist c.1 y) :
    dist b c ≤ A.b ^ n := by
  have hp : 0 < D := (H.pp _).trans_le hl
  have hD : D ≤ A.b ^ 702 := hm.trans (H.pow (by omega))
  have hc' := H.inset hc
  let e := fly s.fi c (c.1 0 + D)
  have hec : e.1 0 - c.1 0 = D := add_sub_cancel_left ..
  obtain ⟨ht', hg⟩ : Transit s.fi c e ∧ dist c e ≤ A.b ^ 701 :=
    H.short 701 (by decide) hc' hs'.unit (by rwa [add_sub_cancel_left, abs_of_pos hp])
  refine H.tune.bend H.hereOK n hl hm
    ⟨ht, ht', hab, hec, hk, u.1, hx, by rarith [he, hec, hp], ?_⟩ hb hc'
  have hl' := H.aged hs' hc' hy
  rcases lt_abs.mp (hD.trans_lt hl') with hlo | hlo
  · exact H.here.corner abs_one hu (H.near_central hc hg)
      (hs.cast (by rarith [he, hp, hlo])) ((hs'.move ht').cast (by rarith [hec, hlo]))
  · exact H.here.corner (d := -1) (by simp) hu (H.near_central hc hg)
      (hs.cast (by rarith [he, hlo])) ((hs'.move ht').cast (by rarith [hec, hp, hlo]))

/-- Two very close emitters. -/
lemma align (hb : height b.1 ≤ φ.rho - A.b) (hc : height c.1 ≤ φ.rho - A.b)
    (hd : dist b.1 c.1 ≤ A.b ^ 60000)
    (he : b.1 0 = c.1 0) (hs : Signal s.fi b y) (hs' : Signal s.fi c y)
    (hy : A.b ^ 700 ≤ dist c.1 y) :
    dist b c ≤ A.b ^ 10000 := by
  let D := A.b ^ 30000
  let a := fly s.fi b (b.1 0 - D)
  have ha : b.1 0 - a.1 0 = D := sub_sub_cancel ..
  obtain ⟨ht, hd'⟩ : Transit s.fi b a ∧ dist b a ≤ A.b ^ 701 :=
    H.short 701 (by decide) (H.inset hb) hs.unit (by
      rw [abs_sub_comm, sub_sub_cancel, abs_of_pos (H.pp _)]
      exact H.pow (by decide))
  refine H.jump _ (by decide) (H.pow (by decide)) (H.pow (by decide))
    ht.symm ha (H.inset hb) (H.near_central hb hd') hc
    (by rw [dist_self]; exact sq_nonneg _) ?_ (he ▸ ha) (hs.move ht) hs' hy
  rw [← pow_mul]
  exact hd

/-! ### Ports and patch safety

Any transit hitting dirt can be re-aimed to the exact center by
following from that end, even in reference geometry.
-/

omit [Sheet.ArenaAPI] in
lemma recenter (h : A.Smudge φ s X a b x) {s' : Shell} (hs' : A.Screened φ s') :
    ∃ c : Spot, c.1 0 = a.1 0 ∧ dist a c ≤ A.b ^ 850000 ∧ Signal s'.fi c x := by
  have hd : dist b ((x, b.2) : Spot) ≤ A.b ^ (850000 + 1) := by
    rw [Prod.dist_eq]
    exact max_le (h.error.trans (H.pow (by decide)))
      ((dist_self _).trans_le (H.pp _).le)
  obtain ⟨ht, he⟩ := H.tune.follow H.hereOK hs' 850000 (by decide) h.right h.left h.transit.symm
    (c := (x, b.2)) h.transit.end_unit hd (a.1 0) (by rw [sub_self, abs_zero]; exact (H.pp _).le)
  exact ⟨_, time_fly .., he, b.2, ht.symm⟩

omit [Sheet.ArenaAPI] in
lemma miss_patch (h : A.Smudge φ s X a b x) : a.1 ∉ (A.safety φ X).patch := by
  obtain ⟨c, -, hd, p, ht⟩ := H.recenter h H.refOK
  rintro ⟨-, r, hr, hpatch⟩
  exact hr.not_ge (((hpatch c (x, p) h.center ht).trans (dist_fst ..)).trans
    (hd.trans (H.pow (by decide))))

omit [Sheet.ArenaAPI] in
lemma buffer (hx : height x ≤ A.δ / 5) (hxy : A.b ^ 600 < dist x y)
    (hd : dist x z ≤ A.b ^ 80000) :
    height z ≤ φ.rho - A.b ∧ A.b ^ 700 ≤ dist z y := by
  constructor
  · rarith [hx, H.margin.1, H.margin.2, H.size.2, H.tiny 80000, hd,
      (abs_le.mp (height_lip x z)).1]
  · rarith [dist_triangle x z y, hxy, hd, H.gap 700 600, H.gap 80000 600, H.pp 600]

/-- For a port, two rays hitting dirt at the same center would,
after re-aiming, be subject to alignment. So they would have to be
direction-close, giving port existence by the pigeonhole argument. -/
lemma sight (hz : height z < A.δ / 5) (hy : z ∉ A.tent X)
    {p} (hp : rad p = 1) :
    ∃ q, rad q = 1 ∧ rad (q - p) < 0.001 ∧ Sight φ s z q := by
  refine H.toScene.port (by rarith [hz, H.margin.1, H.margin.2]) ?_ hp
  intro p q b b' x h h'
  obtain ⟨u, hu, du, su⟩ := H.recenter h H.hereOK
  obtain ⟨v, hv, dv, sv⟩ := H.recenter h' H.hereOK
  have du' : dist z u.1 ≤ A.b ^ 80000 :=
    (dist_from ..).trans (du.trans (H.pow (by decide)))
  have dv' : dist z v.1 ≤ A.b ^ 80000 :=
    (dist_from ..).trans (dv.trans (H.pow (by decide)))
  have ht := notMem_tent.mp hy x h.center
  obtain ⟨uu, -⟩ := H.buffer hz.le ht du'
  obtain ⟨vv, ha⟩ := H.buffer hz.le ht dv'
  have hd := H.align uu vv (by
    rarith [du', dv', H.pp 80000, H.gap 80000 60000,
      dist_triangle u.1 z v.1, dist_comm z u.1]) (hu.trans hv.symm) su sv ha
  have hm : dist p q ≤ dist (z, p) (z, q) := le_max_right ..
  rarith [hm, du, dv, hd, H.gap 850000 3000, H.gap 10000 3000, H.pp 3000,
    dist_triangle4 (z, p) u v (z, q), dist_comm v (z, q)]

/-! ### Coverage

Suppose there is a storm.

1. Every candidate emitter is very close to a same-time emitter
   to some center (shadow).
2. Sample along a candidate ray. Two samples share shadow center.
   The jump bound makes the **candidate ray itself** run to near
   that center at its time.
3. Sample candidate rays at a fixed emitter time. Repeat a center
   in step 2. Thus two near emitters at center time for the storm
   receiver. Alignment estimate, compare back: impossible.
-/

end Fielding

structure Shadow (A : Armor) (φ : Farm) (s : Shell) (a c : Spot) (x : V 4) : Prop where
  central : height a.1 ≤ φ.rho
  inset : height c.1 ≤ φ.rho - A.b
  far : A.b ^ 700 ≤ dist c.1 x
  signal : Signal s.fi c x
  time : c.1 0 = a.1 0
  close : dist a.1 c.1 ≤ A.b ^ 400000

namespace Fielding

variable (H : A.Fielding φ s X) {x y : V 4} {a b : Spot}
include H

lemma tube (hx : x ∈ X) : height x ≤ A.δ / 5 :=
  (H.holes.tube x hx).le.trans (by rarith [H.margin.1])

lemma center (hx : x ∈ X) : height x ≤ φ.rho := by
  rarith [H.tube hx, H.margin.1, H.margin.2]

variable [Sheet.ArenaAPI]
variable {d : ℝ} {o : V 3} (W : A.Storm φ s X d y o)

omit [Sheet.ArenaAPI] in
include W in
lemma shadow (ha : dist (sp a.1) o ≤ A.δ / 4) (hi : Cast s.fi d a y) :
    ∃ x ∈ X, ∃ c, A.Shadow φ s a c x := by
  obtain ⟨b, e, hx, ht, hg⟩ := W.dark a ha hi
  unfold width at hg
  have hd : dist a.1 b.1 ≤ A.b ^ 500001 := by
    rarith [hg, H.gap 800000 500001, H.pp 800000]
  obtain ⟨hl, hu⟩ : height a.1 ∈ Ioo A.δ _ :=
    W.disk.annulus (ha.trans (by rarith [W.disk.pos]))
  have hb : height b.1 ≤ φ.rho := by
    rarith [hu, hd, H.tiny 500001, H.size.2, H.margin.1, (abs_le.mp (height_lip a.1 b.1)).1]
  let c := fly s.fi e (a.1 0)
  obtain ⟨ht', hd'⟩ := H.tune.follow H.refOK H.hereOK 500000 (by decide)
    (H.center hx) hb ht.symm ht.end_unit ((dist_self _).trans_le (H.pp _).le) (a.1 0)
    ((abs_time ..).trans hd)
  have hc : dist a.1 c.1 ≤ A.b ^ 400000 := by
    rarith [hd, (dist_fst b c).trans hd', dist_triangle a.1 b.1 c.1,
      H.gap 500000 400000, H.gap 500001 400000, H.pp 400000]
  obtain ⟨h₁, h₂⟩ := abs_le.mp (height_lip a.1 c.1)
  refine ⟨e.1, hx, c, by rarith [hu, H.margin.1], ?_, ?_, ⟨e.2, ht'.symm⟩, rfl, hc⟩
  · rarith [hu, h₁, hc, H.tiny 400000, H.size.2, H.margin.1]
  · rarith [hl, h₂, hc, H.tiny 400000, H.tiny 700, H.tube hx,
      (abs_le.mp (height_lip c.1 e.1)).2, H.size.2, H.margin.1]

lemma second_sample (ht : Transit s.fi a b) {D}
    (he : b.1 0 - a.1 0 = D)
    (hm : D ∈ Icc (A.b ^ 200000) (A.b ^ 197500))
    (hx : x ∈ X) {u c} (hu : A.Shadow φ s a u x) (hc : A.Shadow φ s b c x) :
    ∃ v : Spot, Transit s.fi b v ∧ v.1 0 = x 0 ∧ dist x v.1 ≤ A.b ^ 80000 := by
  have hq : A.b ^ 400000 ≤ D^2 :=
    (pow_mul A.b 200000 2).trans_le (pow_le_pow_left₀ (H.pp _).le hm.1 _)
  have hg := H.jump 80001 (by decide) ((H.pow (by decide)).trans hm.1)
    (hm.2.trans (H.pow (by decide))) ht he hc.central (H.inset hu.inset) hc.inset
    (hu.close.trans hq) (hc.close.trans hq) (by rw [hc.time, hu.time, he])
    hu.signal hc.signal hc.far
  obtain ⟨p, ht'⟩ := hc.signal
  obtain ⟨ht'', hd⟩ := H.tune.follow H.hereOK H.hereOK 80000 (by decide)
    (H.inset hc.inset) (H.center hx) ht' ht.end_unit ((dist_comm ..).trans_le hg)
    (x 0) (by simp; exact (H.pp _).le)
  exact ⟨_, ht'', rfl, (dist_from ..).trans hd⟩

include W in
lemma along (ha : dist (sp a.1) o ≤ A.b ^ 500) (hi : Cast s.fi d a y) :
    ∃ x ∈ X, |x 0 - a.1 0| ≤ 1 ∧
      ∃ v : Spot, Transit s.fi a v ∧ v.1 0 = x 0 ∧ dist x v.1 ≤ A.b ^ 80000 := by
  have ha' : dist (sp a.1) o ≤ A.δ / 2 := by
    rarith [ha, H.tiny 500, H.size.2, H.margin.1]
  have hp (i) (hii : i ∈ Icc 0 (A.b ^ 197500)) :
      ∃ x ∈ X, |x 0 - a.1 0| ≤ 1 ∧
        ∃ b c, Transit s.fi a b ∧ b.1 0 - a.1 0 = i ∧ A.Shadow φ s b c x := by
    let b := fly s.fi a (a.1 0 + i)
    have he : b.1 0 - a.1 0 = i := add_sub_cancel_left ..
    obtain ⟨ht, hd⟩ : Transit s.fi a b ∧ dist a b ≤ A.b ^ 500 :=
      H.short 500 (by decide) (W.disk.tube ha') hi.unit (by
        rw [add_sub_cancel_left, abs_of_nonneg hii.1]; exact hii.2.trans (H.pow (by decide)))
    have hi' : Cast s.fi d b y :=
      hi.slide W.disk.sign ht (by
        rw [he, abs_of_nonneg hii.1]
        rarith [(W.disk.result ha' hi).2, hii.2, H.tiny 197500, H.margin.1, H.size.2])
    have hb : dist (sp b.1) o ≤ A.δ / 4 := by
      rarith [dist_triangle (sp b.1) (sp a.1) o, dist_comm (sp a.1) (sp b.1),
        ha, dist_sp_le a.1 b.1, dist_fst a b, hd, H.tiny 500, H.margin.1, H.size.2]
    obtain ⟨x, hx, c, hc⟩ := H.shadow W hb hi'
    refine ⟨x, hx, ?_, b, c, ht, he, hc⟩
    obtain ⟨p, hp⟩ := hc.signal
    have hl : |x 0 - c.1 0| ≤ _ := H.here.age (H.inset hc.inset) (H.center hx) hp
    rw [hc.time, abs_le] at hl
    rw [abs_le]
    constructor <;> darith [he, hl, hii.1, hii.2, H.tiny 197500, H.small.2]
  obtain ⟨i, j, x, hx, hi, hj, hij, hd, ⟨u, _, hu, eu, su⟩, v, _, hv, ev, sv⟩ :=
    H.pigeonhole 197500 (a.1 0)
      (fun i x => ∃ b c, Transit s.fi a b ∧ b.1 0 - a.1 0 = i ∧ A.Shadow φ s b c x) hp
  have e : v.1 0 - u.1 0 = j - i := by rarith [eu, ev]
  obtain ⟨w, hw, ew, dw⟩ := H.second_sample (hu.symm.trans hv) e
    ⟨hij, by rarith [hj.2, hi.1]⟩ hx su sv
  exact ⟨x, hx, hd, w, hv.trans hw, ew, dw⟩

lemma back (hy : y ∉ A.tent X) (hx : x ∈ X)
    (he : a.1 0 = b.1 0) (ha : height a.1 ≤ φ.rho)
    (sa : Signal s.fi a y) (sb : Signal s.fi b y)
    {u v} (hu : Transit s.fi a u) (hv : Transit s.fi b v)
    (ht : u.1 0 = v.1 0) (du : dist x u.1 ≤ A.b ^ 80000) (dv : dist x v.1 ≤ A.b ^ 80000) :
    dist a b ≤ A.b ^ 5000 := by
  have hl : A.b ^ 600 < dist x y := by rw [dist_comm]; exact notMem_tent.mp hy x hx
  obtain ⟨uu, -⟩ := H.buffer (H.tube hx) hl du
  obtain ⟨vv, hm⟩ := H.buffer (H.tube hx) hl dv
  have hgap := H.align uu vv (by
    rarith [du, dv, H.pp 80000, H.gap 80000 60000, dist_triangle u.1 x v.1, dist_comm x u.1])
    ht (sa.move hu) (sb.move hv) hm
  have hr := (H.tune.follow H.hereOK H.hereOK 5000 (by decide)
    (H.inset uu) ha hu.symm hv.end_unit (hgap.trans (H.pow (by decide)))
    (b.1 0) (by rw [he, sub_self, abs_zero]; exact (H.pp _).le)).2
  rwa [hv.symm.fly_eq] at hr

include W in
lemma impossible : False := by
  let t := date s d y o
  have hs := H.pigeonhole 500 t (fun i x => ∃ a v : Spot,
    dist (sp a.1) o = i ∧ height a.1 ≤ φ.rho ∧ a.1 0 = t ∧ Signal s.fi a y ∧
    Transit s.fi a v ∧ v.1 0 = x 0 ∧ dist x v.1 ≤ A.b ^ 80000) (by
      intro i hi
      have hi' : i ≤ A.δ / 2 := by rarith [hi.2, H.tiny 500, H.size.2, H.margin.1]
      obtain ⟨a, ha, ea, da⟩ := W.disk.sample ⟨hi.1, hi'⟩
      obtain ⟨x, hx, dx, v, hv⟩ := H.along W (da.trans_le hi.2) ha
      exact ⟨x, hx, by rwa [ea] at dx, a, v, da, W.disk.tube (da.trans_le hi'), ea,
        ⟨_, ha.transit⟩, hv⟩)
  obtain ⟨i, j, x, hx, _, _, hij, _, ⟨a, u, da, ha, ea, sa, hu, eu, du⟩,
    b, v, db, _, eb, sb, hv, ev, dv⟩ := hs
  have hd := H.back W.outside hx (ea.trans eb.symm) ha sa sb hu hv (eu.trans ev.symm) du dv
  have hab := (dist_sp_le ..).trans ((dist_fst ..).trans hd)
  rw [dist_comm] at hab
  rarith [show A.b ^ 3000 ≤ j-i from hij, da, db, dist_triangle (sp b.1) (sp a.1) o, hab,
    H.pp 5000, H.gap 5000 3000]

lemma deployed : (A.safety φ X).Valid φ s :=
  H.toScene.valid (fun _ _ _ => H.miss_patch) (fun _ _ _ => H.impossible)

end Fielding

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor
