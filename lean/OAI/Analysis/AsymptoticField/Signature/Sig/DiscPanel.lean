module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic

/-!
# Raw fixed point calculus

Gauge estimates on a "box"; no norm or topology required on the
ambient state space. Instead we specify a panel of linear measurements
to test limits, analytic discs and equality. E.g., we can take raw
functions and test by evaluations on some domain.

* `Panel.Box`: closed bounded disk in this sense; `Rig`: preserves plots
  (discs).
* `Within`: a box-gauge bound.
* `Rig.lip`: sharp Lipschitz estimate in box gauges.
* `Panel.Strict`: rig endomap of a box with range gauge diameter
  strictly below 1; has unique fixed point `fp` (mod panel, within box).
* `Panel.single`: one complete ultrametric space with identity measurement.

See `Sig.Panel` for more operations and the connection to raw field boxes.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Signature.Sig

open Filter Set
open scoped Topology

universe u

variable [Scale]
variable {E F : Type u} [AddCommGroup E] [Module 𝓡 E] [AddCommGroup F] [Module 𝓡 F]

structure Panel.Screen (E : Type u) [AddCommGroup E] [Module 𝓡 E] where
  Y : Type u
  [group : NormedAddCommGroup Y]
  [normed : NormedSpace 𝓡 Y]
  [ultra : IsUltrametricDist Y]
  [complete : CompleteSpace Y]
  read : E →ₗ[𝓡] Y

namespace Panel.Screen

attribute [instance] group normed ultra complete

def comp (s : Panel.Screen F) (L : E →ₗ[𝓡] F) : Panel.Screen E where
  Y := s.Y
  read := s.read.comp L

end Panel.Screen

/-- Measurement panel. Probes of a sequence can be reassembled
from their limits; we ask this even with junk-value convention.
Application: independent point evaluations. -/
structure Panel (E : Type u) [AddCommGroup E] [Module 𝓡 E] where
  index : Type u
  screen : index → Panel.Screen E
  limit : (ℕ → E) → E
  spec : ∀ i (u : ℕ → E), (screen i).read (limit u) =
    limUnder atTop (fun n => (screen i).read (u n))

/-- Gauge estimate for a box, not requiring its boundary to be attained.
`Within B 1 x` is a bit weaker than `B x`. -/
structure Within (B : E → Prop) (c : ℝ) (x : E) : Prop where
  nonneg : 0 ≤ c
  scale : ∀ ⦃a : 𝓡⦄, c < ‖a‖ → B (a⁻¹ • x)

namespace Panel

variable (P : Panel E)

abbrev read (i : P.index) : E →ₗ[𝓡] (P.screen i).Y := (P.screen i).read

def same (x y : E) : Prop := ∀ i, P.read i x = P.read i y

def plot (f : 𝓡 → E) : Prop := ∀ i, Disc (fun z => P.read i (f z))

def small (r : ℝ) (x : E) : Prop := ∀ i, ‖P.read i x‖ ≤ r

def unif (u : ℕ → E) (x : E) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, P.small ε (u n - x)

def Bound (B : E → Prop) (C : ℝ) : Prop := ∀ ⦃x⦄, B x → P.small C x

/-- Box: closed, bounded disk. -/
structure Box (B : E → Prop) : Prop where
  zero : B 0
  add : ∀ ⦃x y⦄, B x → B y → B (x + y)
  smul : ∀ ⦃a : 𝓡⦄ ⦃x⦄, ‖a‖ ≤ 1 → B x → B (a • x)
  bound : ∃ C, P.Bound B C
  closed : ∀ ⦃u : ℕ → E⦄ ⦃x⦄, (∀ n, B (u n)) → P.unif u x → B x

def Rig (Q : Panel F) (B : E → Prop) (f : E → F) : Prop :=
  ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B (u z)) → P.plot u → Q.plot (fun z => f (u z))

/-- A self-map of a box preserving plots, with range of diameter less than 1. -/
structure Strict (B : E → Prop) (c : ℝ) (f : E → E) : Prop where
  box : P.Box B
  maps : ∀ ⦃x⦄, B x → B (f x)
  rig : P.Rig P B f
  lt : c < 1
  small : ∀ ⦃x⦄, B x → Within B c (f x - f 0)

/-- Fixed point by iteration from zero. -/
def fp (f : E → E) : E := P.limit (fun n => f^[n] 0)

variable {P} {B : E → Prop} {x y z : E} {u : ℕ → E} {f g : 𝓡 → E} {r s : ℝ}

theorem same.refl (x : E) : P.same x x := fun _ => rfl

theorem same.symm (h : P.same x y) : P.same y x := fun i => (h i).symm

theorem same.trans (h : P.same x y) (h' : P.same y z) : P.same x z :=
  fun i => (h i).trans (h' i)

theorem plot_const (P : Panel E) (x : E) : P.plot (fun _ => x) := fun _ => Disc.const _

theorem plot.congr (h : P.plot f) (e : ∀ z, ‖z‖ < 1 → P.same (f z) (g z)) : P.plot g :=
  fun i => (h i).congr (fun _ hz => e _ hz i)

theorem plot.add (h : P.plot f) (h' : P.plot g) : P.plot (fun z => f z + g z) := by
  intro i
  simp only [map_add]
  exact (h i).add (h' i)

theorem plot.sub (h : P.plot f) (h' : P.plot g) : P.plot (fun z => f z - g z) := by
  intro i
  simp only [map_sub]
  exact (h i).sub (h' i)

theorem plot.smul (h : P.plot f) {a} (ha : Disc a) : P.plot (fun z => (a z : 𝓡) • f z) := by
  intro i
  simp only [map_smul]
  exact ha.smul (h i)

theorem small.mono (h : P.small r x) (le : r ≤ s) : P.small s x :=
  fun i => (h i).trans le

theorem Bound.mono (h : P.Bound B r) (le : r ≤ s) : P.Bound B s :=
  fun _ hx => (h hx).mono le

theorem same.unif (h : P.same x y) : P.unif (fun _ => x) y := fun _ he =>
  Eventually.of_forall fun _ i => by rw [map_sub, h i, sub_self, norm_zero]; exact he.le

theorem unif.tendsto (h : P.unif u x) (i : P.index) :
    Tendsto (fun n => P.read i (u n)) atTop (𝓝 (P.read i x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => (h _ (half_pos he)).mono fun n hn => ?_
  rw [dist_eq_norm, ← map_sub]
  exact (hn i).trans_lt (half_lt_self he)

theorem Box.congr (h : P.Box B) (hx : B x) (e : P.same x y) : B y :=
  h.closed (fun _ => hx) e.unif

theorem Box.neg (h : P.Box B) (hx : B x) : B (-x) := by
  simpa using h.smul (a := -1) (by simp) hx

theorem Box.sub (h : P.Box B) (hx : B x) (hy : B y) : B (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add hx (h.neg hy)

theorem Box.sum (h : P.Box B) {ι : Type*} {f : ι → E} {t : Finset ι}
    (hf : ∀ i ∈ t, B (f i)) : B (∑ i ∈ t, f i) :=
  Finset.sum_induction f B (fun _ _ hx => h.add hx) h.zero hf

/-! ## A single space -/

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [IsUltrametricDist Y] [CompleteSpace Y]

variable (Y) in
def single : Panel Y where
  index := PUnit
  screen _ := { Y := Y, read := .id }
  limit := limUnder atTop
  spec _ _ := rfl

@[simp] theorem single_same {x y : Y} :
    (single Y).same x y ↔ x = y := ⟨fun h => h ⟨⟩, fun h _ => h⟩

@[simp] theorem single_small {x : Y} :
    (single Y).small r x ↔ ‖x‖ ≤ r := ⟨fun h => h ⟨⟩, fun h _ => h⟩

@[simp] theorem single_plot {f : 𝓡 → Y} :
    (single Y).plot f ↔ Disc f := ⟨fun h => h ⟨⟩, fun h _ => h⟩

@[simp] theorem single_unif {u : ℕ → Y} {x} :
    (single Y).unif u x ↔ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun h => h.tendsto ⟨⟩, fun h ε he => ?_⟩
  simp only [single_small, ← dist_eq_norm]
  exact (Metric.tendsto_nhds.mp h ε he).mono fun _ hn => hn.le

theorem box_single {B : Y → Prop} (h : IsBox {x | B x}) :
    (single Y).Box B where
  zero := h.zero
  add := h.add
  smul := h.smul
  bound := by
    obtain ⟨r, b⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h.isBounded
    exact ⟨r, fun _ hx => single_small.mpr (by simpa using b hx)⟩
  closed _ _ hu l := h.isClosed.mem_of_tendsto (single_unif.mp l) (Eventually.of_forall hu)

end Panel

/-! ## Gauge bounds -/

variable {P : Panel E} {Q : Panel F} {B : E → Prop} {D : F → Prop}
variable {r s c : ℝ} {x y : E}

omit [Scale] in
private lemma right_limit (r : ℝ) : Tendsto (fun t => t) (𝓝[>] r) (𝓝 r) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

namespace Within

theorem mono (h : Within B r x) (le : r ≤ s) : Within B s x :=
  ⟨h.nonneg.trans le, fun _ ha => h.scale (le.trans_lt ha)⟩

theorem mem (h : Within B r x) (hr : r < 1) : B x := by
  simpa using h.scale (a := 1) (by simpa)

theorem congr (h : Within B r x) (b : P.Box B) (e : P.same x y) : Within B r y :=
  ⟨h.nonneg, fun _ ha => b.congr (h.scale ha) (fun i => by rw [map_smul, map_smul, e i])⟩

theorem add (h : Within B r x) (b : P.Box B) (g : Within B r y) :
    Within B r (x + y) :=
  ⟨h.nonneg, fun _ ha => by rw [smul_add]; exact b.add (h.scale ha) (g.scale ha)⟩

theorem neg (h : Within B r x) (b : P.Box B) : Within B r (-x) :=
  ⟨h.nonneg, fun _ ha => by rw [smul_neg]; exact b.neg (h.scale ha)⟩

theorem sub (h : Within B r x) (b : P.Box B) (g : Within B r y) :
    Within B r (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add b (g.neg b)

theorem symm (h : Within B r (x - y)) (b : P.Box B) : Within B r (y - x) := by
  rw [← neg_sub]
  exact h.neg b

theorem trans (h : Within B r (x - y)) (b : P.Box B) {z} (g : Within B r (y - z)) :
    Within B r (x - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact h.add b g

theorem of_limit {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → ℝ}
    (hl : Tendsto f l (𝓝 r)) (h : ∀ᶠ i in l, Within B (f i) x) : Within B r x := by
  refine ⟨ge_of_tendsto hl (h.mono fun _ hi => hi.nonneg), fun a ha => ?_⟩
  obtain ⟨i, hi, ha⟩ := (h.and (hl.eventually (gt_mem_nhds ha))).exists
  exact hi.scale ha

theorem small (h : Within B r x) {C} (b : P.Bound B C) : P.small (r * C) x := by
  intro i
  refine ge_of_tendsto ((right_limit r).mul_const C) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp := h.nonneg.trans_lt ht
  obtain ⟨a, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hp
  have est := b (h.scale (a := a) ht) i
  rwa [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀ hp] at est

theorem same (h : Within B 0 (x - y)) (b : P.Box B) : P.same x y := by
  obtain ⟨C, bound⟩ := b.bound
  intro i
  simpa only [map_sub, zero_mul, norm_le_zero_iff, sub_eq_zero] using h.small bound i

end Within

namespace Panel.Box

theorem within_zero (b : P.Box B) (hr : 0 ≤ r) : Within B r 0 :=
  ⟨hr, fun _ _ => by rw [smul_zero]; exact b.zero⟩

theorem within_of_scale (b : P.Box B) {d : 𝓡} (hd : d ≠ 0) (h : B (d⁻¹ • x)) :
    Within B ‖d‖ x := by
  refine ⟨norm_nonneg _, fun a ha => ?_⟩
  have hp := (norm_nonneg _).trans_lt ha
  have hle : ‖a⁻¹ * d‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
    exact ha.le
  simpa only [mul_smul, smul_inv_smul₀ hd] using b.smul hle h

theorem within (b : P.Box B) (h : B x) : Within B 1 x := by
  simpa using b.within_of_scale one_ne_zero (x := x) (by simpa)

theorem within_of_same (b : P.Box B) (h : P.same x y) :
    Within B 0 (x - y) :=
  (b.within_zero le_rfl).congr b (fun i => by rw [map_zero, map_sub, h i, sub_self])

theorem within_sum (b : P.Box B) (hr : 0 ≤ r) {ι : Type*} {f : ι → E} {t : Finset ι}
    (h : ∀ i ∈ t, Within B r (f i)) : Within B r (∑ i ∈ t, f i) :=
  ⟨hr, fun _ ha => by rw [Finset.smul_sum]; exact b.sum (fun i hi => (h i hi).scale ha)⟩

end Panel.Box

theorem Within.smul (h : Within B r x) (b : P.Box B) (a : 𝓡) :
    Within B (r * ‖a‖) (a • x) := by
  have hr := mul_nonneg h.nonneg (norm_nonneg a)
  rcases eq_or_ne a 0 with rfl|ne
  · rw [zero_smul]
    exact b.within_zero hr
  refine ⟨hr, fun c hc => ?_⟩
  have hle : r < ‖c / a‖ := by
    rwa [norm_div, lt_div_iff₀ (norm_pos_iff.mpr ne)]
  rw [smul_smul, mul_comm, ← div_eq_mul_inv, ← inv_div]
  exact h.scale hle

namespace Panel

theorem unif.sub {u v : ℕ → E} (h : P.unif u x) (g : P.unif v y) :
    P.unif (fun n => u n - v n) (x - y) := by
  intro ε he
  refine ((h ε he).and (g ε he)).mono fun n hn i => ?_
  rw [sub_sub_sub_comm, map_sub]
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (hn.1 i) (by rw [norm_neg]; exact hn.2 i))

theorem unif.smul {u : ℕ → E} (h : P.unif u x) (a : 𝓡) :
    P.unif (fun n => a • u n) (a • x) := by
  intro ε he
  rcases eq_or_ne a 0 with rfl|ne
  · exact Eventually.of_forall fun _ _ => by simpa using he.le
  have hp := norm_pos_iff.mpr ne
  refine (h _ (div_pos he hp)).mono fun n hn i => ?_
  rw [← smul_sub, map_smul, norm_smul]
  exact (le_div_iff₀' hp).mp (hn i)

theorem Box.within_closed (b : P.Box B) {u : ℕ → E} (h : ∀ n, Within B r (u n))
    (l : P.unif u x) : Within B r x :=
  ⟨(h 0).nonneg, fun _ ha => b.closed (fun n => (h n).scale ha) (l.smul _)⟩

/-! ## Gauge Schwarz lemma

Suppose a plot on the open unit disc is gauge bounded by `c`. By interpolation
on a strict subdisc, differences are uniform limits of differences of
interpolants. These have the desired box gauge bound, by the corresponding
Lipschitz estimate for cardinal polynomials (and ultrametric summation).
Finally enlarge the subdisc at will.
-/

variable {f : 𝓡 → E}

-- Interpolation at a strict subradius converges uniformly in the channel.
private theorem interp_limit (hf : P.plot f) (hb : ∀ z, ‖z‖ < 1 → P.small c (f z))
    (u : ∀ n, Fin n → 𝓡) (hu : ∀ n, UnitNodes (u n))
    {a w : 𝓡} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    P.unif (fun n => ∑ i, Tate.cardinal (u n) i w • f (a * u n i)) (f (a * w)) := by
  have lim : Tendsto (fun n : ℕ => ‖a‖ ^ n * c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).mul_const c
  intro ε he
  refine (lim.eventually (gt_mem_nhds he)).mono fun n hn i => ?_
  have d : BDisc (fun z => P.read i (f z)) c :=
    ⟨hf i _, fun hz => hb _ hz i⟩
  rw [map_sub, norm_sub_rev, map_sum]
  simp only [map_smul]
  exact ((d.approx_rescale ha n).interpolate (hu n) hw).trans hn.le

private theorem schwarz_scaled (b : P.Box B) (hf : P.plot f)
    (h : ∀ z, ‖z‖ < 1 → Within B c (f z))
    {a w : 𝓡} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    Within B (c * ‖w‖) (f (a * w) - f (a * 0)) := by
  have hc := (h a ha).nonneg
  obtain ⟨C, bound⟩ := b.bound
  obtain ⟨v, hv⟩ := InfResidue.nodes (K := 𝓡)
  let u n := fun i : Fin n => v i
  have hu n : UnitNodes (u n) := hv.comp Fin.val_injective
  have lim := fun {z} (hz : ‖z‖ ≤ 1) =>
    interp_limit hf (fun t ht => (h t ht).small bound) u hu ha hz
  have h0 : ‖(0 : 𝓡)‖ ≤ 1 := by simp
  refine b.within_closed (fun n => ?_) ((lim hw).sub (lim h0))
  rw [← Finset.sum_sub_distrib]
  refine b.within_sum (mul_nonneg hc (norm_nonneg _)) (fun i _ => ?_)
  rw [← sub_smul]
  refine ((h _ (BDisc.norm_rescale ha ((hu n).norm_le i))).smul b _).mono ?_
  apply mul_le_mul_of_nonneg_left _ hc
  simpa only [sub_zero, mul_one] using (Tate.poly_cardinal (u n) i).isTate.norm_sub_le
    (fun _ hz => (hu n).norm_cardinal_le i hz) hw h0

/-- Schwarz lemma for a raw-field box. -/
theorem plot.schwarz (hf : P.plot f) (b : P.Box B)
    (h : ∀ z, ‖z‖ < 1 → Within B c (f z))
    {z} (hz : ‖z‖ < 1) :
    Within B (c * ‖z‖) (f z - f 0) := by
  have ht : Tendsto (fun t => t) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [← div_one ‖z‖]
  refine Within.of_limit (tendsto_const_nhds.mul (tendsto_const_nhds.div ht one_ne_zero)) ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds hz)] with t ht hz
  have hp := (norm_nonneg _).trans_lt hz
  obtain ⟨a, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hp
  have hw : ‖z / a‖ ≤ 1 := by rw [norm_div, div_le_one hp]; exact hz.le
  simpa only [mul_div_cancel₀ _ (norm_pos_iff.mp hp), mul_zero, norm_div, Pi.div_apply] using
    schwarz_scaled b hf h (a := a) ht hw

/-- A range estimate implies a sharp Lipschitz estimate in the box gauges. -/
theorem Rig.lip {f : E → F} (hf : P.Rig Q B f) (b : P.Box B) (d : Q.Box D)
    (h : ∀ ⦃x⦄, B x → Within D c (f x))
    (hx : B x) (hy : B y) (w : Within B r (x - y)) :
    Within D (c * r) (f x - f y) := by
  rcases le_or_gt 1 r with hr|hr
  · exact ((h hx).sub d (h hy)).mono (le_mul_of_one_le_right (h hx).nonneg hr)
  refine Within.of_limit ((right_limit r).const_mul c) ?_
  filter_upwards [self_mem_nhdsWithin, (right_limit r).eventually (gt_mem_nhds hr)]
    with t ht ht'
  have hp := w.nonneg.trans_lt ht
  obtain ⟨a, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hp
  let u (z : 𝓡) := z • (a⁻¹ • (x - y)) + y
  have pu : P.plot u := ((P.plot_const _).smul Disc.id).add (P.plot_const y)
  have hu : ∀ z, ‖z‖ < 1 → B (u z) :=
    fun _ hz => b.add (b.smul hz.le (w.scale ht)) hy
  simpa only [u, smul_inv_smul₀ (norm_pos_iff.mp hp), sub_add_cancel, zero_smul, zero_add] using
    (hf hu pu).schwarz d (fun z hz => h (hu z hz)) (z := a) ht'

theorem Rig.congr {f : E → F} (hf : P.Rig Q B f) (b : P.Box B) (d : Q.Box D)
    (h : ∀ ⦃x⦄, B x → D (f x))
    (hx : B x) (e : P.same x y) : Q.same (f x) (f y) := by
  refine Within.same ?_ d
  simpa only [mul_zero] using hf.lip b d (fun _ hz => d.within (h hz))
    hx (b.congr hx e) (b.within_of_same e)

end Panel

/-! ## Fixed points with convergence rate -/

namespace Panel

variable {f : E → E}

theorem Box.strict (b : P.Box B) (h : P.Rig P B f) (hc : c < 1)
    (hx : B x) (small : ∀ ⦃y⦄, B y → Within B c (f y - x)) :
    P.Strict B c f where
  box := b
  maps y hy := by simpa using b.add ((small hy).mem hc) hx
  rig := h
  lt := hc
  small _ hy := (small hy).trans b ((small b.zero).symm b)

namespace Strict

variable (h : P.Strict B c f)
include h

theorem nonneg : 0 ≤ c := (h.small h.box.zero).nonneg

theorem tendsto_pow : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt

theorem tendsto_rate (C : ℝ) : Tendsto (fun n : ℕ => c ^ n * C) atTop (𝓝 0) := by
  simpa using h.tendsto_pow.mul_const C

theorem contract (hx : B x) (hy : B y) (w : Within B r (x - y)) :
    Within B (c * r) (f x - f y) := by
  have p : P.Rig P B (fun x => f x - f 0) :=
    fun _ hu pu => (h.rig hu pu).sub (P.plot_const _)
  simpa only [sub_sub_sub_cancel_right] using p.lip h.box h.box h.small hx hy w

theorem iterate_mem (hx : B x) (n : ℕ) : B (f^[n] x) :=
  MapsTo.iterate (s := {x | B x}) h.maps n hx

theorem iterate_bound (hx : B x) (hy : B y) (n : ℕ) :
    Within B (c ^ n) (f^[n] x - f^[n] y) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact h.box.within (h.box.sub hx hy)
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.contract (h.iterate_mem hx n) (h.iterate_mem hy n) ih

theorem tail (hx : B x) {n m : ℕ} (hm : n ≤ m) :
    Within B (c ^ n) (f^[m] 0 - f^[n] x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Function.iterate_add_apply]
  exact h.iterate_bound (h.iterate_mem h.box.zero _) hx _

end Strict

theorem unif_of_tail {u : ℕ → E} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ ⦃n m : ℕ⦄, n ≤ m → P.small (a n) (u m - u n)) :
    P.unif u (P.limit u) := by
  intro ε he
  refine (ha.eventually (gt_mem_nhds he)).mono fun n hn i => ?_
  have est (k l) (g : k ≤ l) : dist (P.read i (u k)) (P.read i (u l)) ≤ a k := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact h g i
  obtain ⟨_, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' a est ha)
  rw [map_sub, P.spec, hb.limUnder_eq, ← dist_eq_norm]
  exact le_of_tendsto (tendsto_const_nhds.dist hb)
    ((eventually_ge_atTop n).mono fun _ g => (est _ _ g).trans hn.le)

theorem unif.shift {u : ℕ → E} (h : P.unif u x) (n : ℕ) :
    P.unif (fun k => u (k + n)) x :=
  fun ε he => (tendsto_add_atTop_nat n).eventually (h ε he)

namespace Strict

variable (h : P.Strict B c f)
include h

theorem unif : P.unif (fun n => f^[n] 0) (P.fp f) := by
  obtain ⟨C, b⟩ := h.box.bound
  exact unif_of_tail (h.tendsto_rate C) (fun _ _ hm => (h.tail h.box.zero hm).small b)

theorem fp_mem : B (P.fp f) :=
  h.box.closed (h.iterate_mem h.box.zero) h.unif

/-- Sharp convergence rate from any starting point. -/
theorem estimate (hx : B x) (n : ℕ) :
    Within B (c ^ n) (P.fp f - f^[n] x) :=
  h.box.within_closed (fun _ => h.tail hx (Nat.le_add_left ..))
    ((h.unif.shift n).sub (same.refl _).unif)

theorem close (hx : B x) {C} (b : P.Bound B C) {n : ℕ} (hn : c ^ n * C < r) :
    P.small r (f^[n] x - P.fp f) :=
  (((h.estimate hx n).symm h.box).small b).mono hn.le

theorem unif_of_mem (hx : B x) : P.unif (fun n => f^[n] x) (P.fp f) := by
  obtain ⟨C, b⟩ := h.box.bound
  exact fun ε he => ((h.tendsto_rate C).eventually (gt_mem_nhds he)).mono fun _ => h.close hx b

theorem fp_eq : P.same (P.fp f) (f (P.fp f)) := by
  have l : Tendsto (fun n : ℕ => c ^ (n + 1)) atTop (𝓝 0) :=
    h.tendsto_pow.comp (tendsto_add_atTop_nat 1)
  refine (Within.of_limit l (Eventually.of_forall fun n => ?_)).same h.box
  refine (h.estimate h.box.zero (n + 1)).trans h.box ?_
  rw [Function.iterate_succ_apply', pow_succ']
  exact (h.contract h.fp_mem (h.iterate_mem h.box.zero n) (h.estimate h.box.zero n)).symm h.box

theorem unique (hx : B x) (ex : P.same x (f x)) (hy : B y) (ey : P.same y (f y)) :
    P.same x y := by
  refine (Within.of_limit h.tendsto_pow (Eventually.of_forall fun n => ?_)).same h.box
  induction n with
  | zero =>
    rw [pow_zero]
    exact h.box.within (h.box.sub hx hy)
  | succ n ih =>
    rw [pow_succ']
    exact (h.contract hx hy ih).congr h.box (fun i => by rw [map_sub, map_sub, ex i, ey i])

end Strict

end Panel
/-! ## Bridge to the normed-space API -/

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [IsUltrametricDist Y] [CompleteSpace Y]
open scoped Pointwise

theorem Panel.strict_single {b : Set Y} (hb : IsBox b) {f : Y → Y} (hf : RigOn f b)
    {θ : 𝓡} (hθ : ‖θ‖ < 1)
    (hm : MapsTo f b b)
    (hc : ∀ y ∈ b, f y - f 0 ∈ θ • b) :
    (single Y).Strict b ‖θ‖ f where
  box := box_single hb
  maps := hm
  rig _ h p := single_plot.mpr (hf (single_plot.mp p) h)
  lt := hθ
  small x hx := by
    obtain ⟨y, hy, e : θ • y = _⟩ := hc x hx
    have s := box_single hb
    simpa only [one_mul, e] using (s.within hy).smul s θ

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
