module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Width
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Sharp primitives in ruling coordinates

Primitive along a ruling, and the assembly API `CoreTheory` for a
sharp width bound on probes. A tool for managing the analytic
width in the iterations of ADS breact.

A key point is what we charge for moving along a ruling. As in the
width tests of the DSL, use an especially well-conditioned replacement
parametrization of the rulings. We will pay for converting in and out
at the sharp conditioning fee `η` only (per primitive), even though
e.g. the distortion relating the original and replacement affine
parameters can cost more.

We also collect some tools for working with arcs of a given width
(`Flight` below).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc

section
variable [Zoom]

/-- Whether at a point of appreciable central chart light. -/
def On (f : K → Wing K) (p : Pos) : Prop :=
  Stave.Bright ((f p.1).chart.light p.2.2)

local notation "V" => (Unit → K)

/-- Replacement conditions for the width estimate.
The original wing depends on one variable; also view this variable
as a unit-indexed tuple to formulate quality hypotheses. -/
structure Sharp (f : K → Wing K) (b η : ℝ) : Prop where
  pos : 0 < b
  fee : 0 ≤ η
  extent {v a} : Stave.Bright ((f v).chart.light a) → Price (-b) a.2
  slope {v a} : Stave.Bright ((f v).chart.light a) →
    (f v).warp.slope a ∈ Set.Icc (-1) 1
  warp : ∃ c, 0 ≤ c ∧ Warp.Quality b c
    (fun z : V => (f (z ())).chart) (fun z => (f (z ())).warp)
  replace : ∃ (d : V → Chart K) (w : V → Warp K),
    Chart.Quality b η d ∧ Warp.Quality b b d w ∧
    (∀ z a, (f (z ())).chart.pos ((f (z ())).warp.unbend a) =
      (d z).pos ((w z).unbend a)) ∧
    (∀ z a, (f (z ())).chart.light ((f (z ())).warp.unbend a) =
      (d z).light ((w z).unbend a))

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Endpoint far beyond all the bright rulings' extent. -/
def far (b : ℝ) : K := mon (-2 * b)

/-- Primitive from any chosen endpoint. -/
def prim (y : K) (F : Pos → A) (p : Pos) : A :=
  ∫ᶻ t in y..p.2.2.2, F (p.1, p.2.1, p.2.2.1, t)

/-- Primitive from below. -/
def lower (b : ℝ) : (Pos → A) → Pos → A := prim (-far b)

/-- Primitive from above. -/
def upper (b : ℝ) : (Pos → A) → Pos → A := prim (far b)

/-- Width only required on probes seeing appreciable light. -/
abbrev BrightWoven {A' : Type} [Reps A A'] (f : K → Wing K) (R u : ℝ)
    (F : Pos → A) : Prop :=
  Threads (fun γ => Probe f R u γ ∧ ∃ t ∈ delta, On f (γ t)) F

end

class CoreTheory : Prop where
  /-- Sharp primitive lemma. -/
  bounds : ∀ [Zoom]
    {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {f b η R u} {F : Pos → A},
    Sharp f b η → 8 * b ≤ R → Woven f R u F → (∀ p, F p ≠ 0 → On f p) →
    BrightWoven f (R + 3 * η) u (lower b F) ∧ BrightWoven f (R + 3 * η) u (upper b F)

namespace Sharp
export CoreTheory (bounds)
end Sharp

/-! ## Flights: arcs with a width -/

variable [Zoom] {p q : ℝ}

section

variable {A B : Type} [Sub A] [Prices A] [Arcs A] [Sub B] [Prices B] [Arcs B]

/-- Analytic arc of small variation. -/
structure Flight (p : ℝ) (f : K → A) : Prop where
  arc : Arc f
  high : ∀ ⦃t⦄, t ∈ delta → High p (f t - f 0)

namespace Flight

theorem mono {f : K → A} (h : Flight p f) (hle : q ≤ p) : Flight q f :=
  ⟨h.arc, fun _ ht => (h.high ht).mono hle⟩

theorem mapsTo {f : K → A} (h : Flight p f) : Set.MapsTo f delta (disc p (f 0)) :=
  h.high

omit [Sub B] [Prices B] in
theorem arc_comp {f : K → A} (h : Flight p f)
    {U V : Type} [Reps A U] [Reps B V]
    {g : A → B} (hg : UniformZ p g) : Arc (fun t => g (f t)) :=
  hg.hol _ h.arc h.mapsTo

theorem pair {f : K → A} {g : K → B} (h : Flight p f) (k : Flight p g) :
    Flight p (fun t => (f t, g t)) :=
  ⟨h.arc.pair k.arc, fun _ ht => (h.high ht).pair (k.high ht)⟩

theorem fst {f : K → A × B} (h : Flight p f) : Flight p (fun t => (f t).1) :=
  ⟨h.arc.fst, fun _ ht => (h.high ht).fst⟩

theorem snd {f : K → A × B} (h : Flight p f) : Flight p (fun t => (f t).2) :=
  ⟨h.arc.snd, fun _ ht => (h.high ht).snd⟩

theorem pi {ι : Type} [Finite ι] {C : ι → Type} [∀ i, Sub (C i)] [∀ i, Prices (C i)]
    [∀ i, Arcs (C i)] {f : K → ∀ i, C i} (h : ∀ i, Flight p (fun t => f t i)) :
    Flight p f :=
  ⟨fun i => (h i).arc, fun _ ht => high_pi_iff.mpr fun i => (h i).high ht⟩

end Flight
end

namespace Flight

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {f g : K → A}

theorem high_sub (h : Flight p f) {t s} (ht : t ∈ delta) (hs : s ∈ delta) :
    High p (f t - f s) :=
  (h.high ht).sub_trans (h.high hs).sub_symm

theorem const (a : A) : Flight p (fun _ => a) :=
  ⟨.const _, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem add (h : Flight p f) (k : Flight p g) : Flight p (fun t => f t + g t) :=
  ⟨h.arc.add k.arc, fun _ ht => by rw [add_sub_add_comm]; exact (h.high ht).add (k.high ht)⟩

theorem sub (h : Flight p f) (k : Flight p g) : Flight p (fun t => f t - g t) :=
  ⟨h.arc.sub k.arc, fun _ ht => by rw [sub_sub_sub_comm]; exact (h.high ht).sub (k.high ht)⟩

/-- Composition test for width: use maps-to-disc at any time in
the arc. -/
theorem via {k : A → B} (h : Flight p f)
    {t} (ht : t ∈ delta) (hk : Hol k (disc p (f t)))
    (hm : Set.MapsTo k (disc p (f t)) (disc q (k (f t)))) :
    Flight q (fun u => k (f u)) := by
  have hv : Set.MapsTo f delta (disc p (f t)) := fun _ hu => h.high_sub hu ht
  exact ⟨hk h.arc hv, fun u hu =>
    (mem_disc.mp (hm (hv hu))).sub_trans (mem_disc.mp (hm (hv zero_mem_delta))).sub_symm⟩

variable [ArcTheory]

theorem comp_price {U V : Type} [Reps A U] [Reps B V] {w : ℝ}
    (h : Flight q f) (hle : w ≤ q) {k : A → B}
    (hk : UniformZ w k) (hp : Price p k) :
    Flight (p + q - w) (fun t => k (f t)) :=
  ⟨(h.mono hle).arc_comp hk, fun _ ht => hk.high_sub hp (h.high ht)⟩

theorem dif (h : Flight p f) {t} (ht : t ∈ delta) :
    Price p (difZ f t 1) := by
  have h' := (h.arc.sub (.const (f 0))).price_difZ
    (fun _ hu => (h.high hu).price) ht .one
  rwa [(h.arc.atZ ht).difZ_sub (.const _), difZ_const, sub_zero, add_zero] at h'

theorem of_dif (h : Arc f) (hp : ∀ t ∈ delta, Price p (difZ f t 1)) :
    Flight p f := by
  refine ⟨h, fun t ht => ?_⟩
  obtain ⟨q, hq, hqt⟩ := mem_delta.mp ht
  exact (h.price_sub_of_difZ hp ht hqt).high (lt_add_of_pos_right p hq)

theorem price_dif {k : A → B} {a : A} (hk : HolAt k a)
    (hp : ∀ v, Price 0 v → Price p (difZ k a v))
    {v} (hv : Price q v) : Price (p + q) (difZ k a v) := by
  rw [add_comm, ← smul_inv_smul₀ (mon_pos q).ne' (difZ _ _ _), ← hk.difZ_dir_smul, ← mon_neg]
  exact (Price.mon q).smul (hp _ (neg_add_cancel q ▸ (Price.mon (-q)).smul hv))

/-- Implicit motion estimate. If the linearization in the second
variable can be inverted with a fee, pay one forward fee and one
backward fee. Here `p` is desired width. -/
theorem implicitMotion
    {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {k : A × B → C} {a : K → A} {b : K → B} {η : ℝ}
    (ha : Flight (p + η + η) a) (hb : Arc b)
    (hc : Flight (p + η) (fun t => k (a t, b t)))
    (hk : ∀ t ∈ delta, HolAt k (a t, b t))
    (hf : ∀ t ∈ delta, ∀ v, Price 0 v → Price (-η) (difZ k (a t, b t) v))
    (hi : ∀ t ∈ delta, ∀ h, Price (p + η) (difZ (fun y => k (a t, y)) (b t) h) → Price p h) :
    Flight p b := by
  refine of_dif hb fun t ht => hi t ht _ ?_
  have h := hc.dif ht
  rw [HolAt.difZ_comp (f := fun t => (a t, b t)) (hk t ht) ((ha.arc.pair hb).atZ ht),
    (ha.arc.atZ ht).difZ_pair (hb.atZ ht)] at h
  have h' := price_dif (hk t ht) (hf t ht) ((ha.dif ht).pair .zero)
  rw [add_comm (-η), add_neg_cancel_right] at h'
  have e : HolAt (fun y => (a t, y)) (b t) := .pair (.const _) .id
  rw [(hk t ht).difZ_comp e, (HolAt.const _).difZ_pair .id, difZ_const, difZ_id]
  have h'' := h.sub h'
  rwa [← (hk t ht).difZ_dir_sub, Prod.mk_sub_mk, sub_self, sub_zero] at h''

end Flight

theorem bright_of_high {x y : K} (h : High 0 (y - x)) (hb : Stave.Bright x) :
    Stave.Bright y := by
  obtain ⟨c, hc, le⟩ := hb
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  refine ⟨d, hd, ?_⟩
  have e := h.sub_symm.abs_lt (ExactPrice.real (sub_pos.mpr hd').ne').low
  rw [map_sub, abs_of_pos (sub_pos.mpr (K.real_strictMono hd'))] at e
  exact ((sub_lt_sub_iff_left x).mp ((abs_lt.mp e).2.trans_le (sub_le_sub_right le _))).le

theorem Flight.bright {f : K → K} (h : Flight 0 f)
    {t s} (ht : t ∈ delta) (hs : s ∈ delta) (hb : Stave.Bright (f s)) :
    Stave.Bright (f t) :=
  bright_of_high (h.high_sub ht hs) hb

namespace Probe

variable {f : K → Wing K} {R u : ℝ} {γ : K → Pos}

theorem flight_v (h : Probe f R u γ) : Flight R (fun t => (γ t).1) :=
  ⟨h.arc.fst, h.v⟩

theorem flight_lam (h : Probe f R u γ) : Flight u (fun t => (γ t).2.1) :=
  ⟨h.arc.snd.fst, h.lam⟩

theorem flight_a (h : Probe f R u γ) : Flight (R / 2) (fun t => (γ t).2.2) :=
  ⟨h.arc.snd.snd, h.a⟩

end Probe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon
