module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWaveDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Regularity certificates for wave machines

A machine can be used in the wave stability theory provided that its coefficients
and channels meet some regularity requirements. Here we collect assumptions and
give a verification contract, in particular for machines built from reduced wave
systems in Ha. Ordinary (non-laser) estimates. See also *Cabinet* for cube estimates
for the shrinking chamber.

* `Ha.Cake`: two-layer regularity (fixed-high spacetime, possibly higher space).
* `Ha.Machine.Established`, `.Similar`: reference machine analytic requirements and
  actual nearby-coefficient requirements, in convenient stronger form. For use with
  a compatible chamber (`.Fit`).
* `Ha.LabelAPI`: deriving these certificates. And applying to verify the finite-time
  wellposedness conditions. See separately for combining with stability.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching

open Set Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Ha
open SmoothBranching.Ha

section Cake

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both fixed-high joint regularity and spatial Sobolev regularity, at all times. -/
def Cake (r : ℝ) : Gauge (Ground E) :=
  (Iso 200010 univ).both (WS r 0 univ)

variable {r r' s : ℝ} {k j : ℕ} {u : Ground E}

theorem Cake_valid : (Cake r (E := E)).Valid := Iso_valid.both WS_valid

theorem Cake_of_le (h : Cake r u s) (hle : r' ≤ r) :
    Cake r' u s :=
  ⟨h.1, WS_of_le h.2 hle le_rfl⟩

theorem Cake_mem_of_le (h : (Cake r).mem u) (hle : r' ≤ r) :
    (Cake r').mem u :=
  h.imp fun _ g => Cake_of_le g hle

theorem Cake_mem_iso (h : (Cake r).mem u) : (Iso 200010 univ).mem u :=
  h.imp fun _ g => g.1

theorem Cake_mem_ws (h : (Cake r).mem u) : (WS r 0 univ).mem u :=
  h.imp fun _ g => g.2

theorem Cake_mem_per (h : (Cake r).mem u) : u.Per univ :=
  let ⟨_, g⟩ := Cake_mem_ws h
  WS_per g

theorem Cake_mem (hi : (Iso 200010 univ).mem u) (hw : (WS r 0 univ).mem u) :
    (Cake r).mem u :=
  let ⟨_, hi⟩ := hi
  let ⟨_, hw⟩ := hw
  ⟨_, Iso_valid.mono hi (le_max_left ..), WS_valid.mono hw (le_max_right ..)⟩

variable [FiniteDimensional ℝ E] [RegAPI]

theorem Iso_mem_cake (hi : (Iso k univ).mem u) (hp : u.Per univ)
    (hk : 200010 ≤ k) (hr : r + 1 ≤ k) :
    (Cake r).mem u := by
  cases k with
  | zero => omega
  | succ n =>
    have hr' : r ≤ n := by simpa only [Nat.cast_succ, add_le_add_iff_right] using hr
    obtain ⟨_, _, h⟩ := Iso_tri (E := E) n
    obtain ⟨_, hi⟩ := hi
    exact Cake_mem ⟨_, Iso_of_le hi hk⟩ ⟨_, WS_of_le (Tri_ws_zero (h hi hp)) hr' le_rfl⟩

theorem Tri_mem_cake (ht : (Tri s j univ).mem u)
    (hj : 200010 ≤ j) (hs : 200012 ≤ s) (hr : r ≤ s) :
    (Cake r).mem u := by
  obtain ⟨_, ht⟩ := ht
  obtain ⟨_, _, h⟩ := Tri_iso (E := E) 200010
  exact Cake_mem ⟨_, h (Tri_of_le ht (by norm_num; exact hs) hj)⟩
    ⟨_, WS_of_le (Tri_ws_zero ht) hr le_rfl⟩

end Cake
end Ha

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

open Branching.Ha SmoothBranching.Ha

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r r' s : ℝ} {k j : ℕ}
  {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {u : Hy (Ground E)} {a : Hy ℝ}

theorem cake_of_le (h : GBound R (Cake r) u a) (hle : r' ≤ r) :
    GBound R (Cake r') u a :=
  h.map (.of_forall fun _ g => Cake_of_le g hle)

theorem cake_iso (h : GBound R (Cake r) u a) :
    GBound R (Iso 200010 univ) u a :=
  h.map (.of_forall fun _ g => g.1)

theorem cake_ws (h : GBound R (Cake r) u a) : GBound R (WS r 0 univ) u a :=
  h.map (.of_forall fun _ g => g.2)

theorem cake_per (h : GBound R (Cake r) u a) : Ev (u.Per univ) :=
  h.mem.mono fun g => Cake_mem_per g

variable [hb : GRel R b]
include hb

theorem cake (hi : GBound R (Iso 200010 univ) u a) (hw : GBound R (WS r 0 univ) u a) :
    GBound R (Cake r) u a :=
  (Iso_valid.evValid.both_iff WS_valid.evValid).mpr ⟨hi, hw⟩

variable [FiniteDimensional ℝ E] [RegAPI]

theorem iso_cake (hi : GBound R (Iso k univ) u a) (hp : Ev (u.Per univ))
    (hk : 200010 ≤ k) (hr : r + 1 ≤ k) :
    GBound R (Cake r) u a := by
  refine cake (hi.map (.of_forall fun _ g => Iso_of_le g hk)) ?_
  cases k with
  | zero => omega
  | succ n =>
    have hr' : r ≤ n := by simpa only [Nat.cast_succ, add_le_add_iff_right] using hr
    obtain ⟨C, _, h⟩ := Iso_tri (E := E) n
    obtain ⟨d, hi, hd⟩ := hi
    refine ⟨C * d, filter_all _i =>
      WS_of_le (Tri_ws_zero (h ¡hi ¡hp)) hr' le_rfl, ?_⟩
    simpa only [one_mul] using GRel.mul_right (b.of_bound (.const C)) hd

theorem tri_cake (ht : GBound R (Tri s j univ) u a)
    (hj : 200010 ≤ j) (hs : 200012 ≤ s) (hr : r ≤ s) :
    GBound R (Cake r) u a := by
  refine cake ?_ (ht.map (.of_forall fun _ g => WS_of_le (Tri_ws_zero g) hr le_rfl))
  obtain ⟨d, ht, hd⟩ := ht
  obtain ⟨C, _, h⟩ := Tri_iso (E := E) 200010
  refine ⟨C * d, ht.mono fun ht => h (Tri_of_le ht (by norm_num; exact hs) hj), ?_⟩
  simpa only [one_mul] using GRel.mul_right (b.of_bound (.const C)) hd

end Ultra.GBound

namespace Ha
open SmoothBranching.Ha

/-! ### Certificates (arbitrary field index type) -/

namespace Machine

variable {I : Type}

structure Layout (l : Machine I) : Prop where
  choice : l.choice = .actual
  damp : l.damp = 0
  k : l.k = 0
  good (t x) : (l.lc t x).good
  schedule : l.delay.count ≠ 0 → 0 < l.delay.span ∧ ∃ pad > 0, l.delay.Timed pad

variable {l : Machine I} {P r r' : ℝ} {c : Shop}

theorem Layout.free (h : l.Layout) : l.free.Layout :=
  ⟨h.choice, h.damp, h.k, h.good, fun h => (h rfl).elim⟩

variable [Fintype I]

structure Fit (l : Machine I) (c : Shop) : Prop where
  shop : c.Good
  out : Shop.Past l.g univ (fun _ => c.out)
  inner : Shop.Past l.g univ c.inner
  sender (i : ℕ) : i < l.delay.count → ∀ t, c.Safe t (l.delay.sender i t)

structure Established (l : Machine I) (P r : ℝ) : Prop where
  one : 1 ≤ P
  level : threshold ≤ r
  layout : l.Layout
  period : l.Periodic P
  lc : (Cake r).mem l.lc
  sensor (i : ℕ) : i < l.delay.count → (Cake r).mem (l.delay.sensor i)
  sender (i : ℕ) : i < l.delay.count → (Cake r).mem (l.delay.sender i)

structure Similar (l : Machine I) (r : ℝ) (v : Hy (Machine I)) : Prop where
  layout : Ev v.Layout
  count : Ev (v.delay.count = l.delay.count)
  span : Ev (v.delay.span = l.delay.span)
  lc : v.lc - l.lc ≺₀g[Cake r] 1
  sensor (i : ℕ) : i < l.delay.count →
    v.delay.sensor i - l.delay.sensor i ≺₀g[Cake r] 1
  sender (i : ℕ) : i < l.delay.count →
    v.delay.sender i - l.delay.sender i ≺₀g[Cake r] 1

theorem Fit.erase (h : l.Fit c) : l.Fit c.erase :=
  ⟨h.shop.erase, h.out, Shop.past_empty, fun _ _ _ => Shop.safe_erase⟩

theorem Fit.free (h : l.Fit c) : l.free.Fit c :=
  ⟨h.shop, h.out, h.inner, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem Established.of_le (h : l.Established P r) (h₁ : threshold ≤ r') (h₂ : r' ≤ r) :
    l.Established P r' where
  one := h.one
  level := h₁
  layout := h.layout
  period := h.period
  lc := Cake_mem_of_le h.lc h₂
  sensor i hi := Cake_mem_of_le (h.sensor i hi) h₂
  sender i hi := Cake_mem_of_le (h.sender i hi) h₂

theorem Established.free (h : l.Established P r) : l.free.Established P r :=
  ⟨h.one, h.level, h.layout.free, ⟨h.period.lc, h.period.pulse, ⟨fun h => (h rfl).elim,
    fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩,
    h.lc, fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem Established.similar (h : l.Established P r) : l.Similar r l :=
  ⟨.of_forall h.layout, .of_forall rfl, .of_forall rfl,
    Cake_valid.evValid.zero.congr (.of_forall (sub_self _).symm),
    fun _ _ => Cake_valid.evValid.zero.congr (.of_forall (sub_self _).symm),
    fun _ _ => Cake_valid.evValid.zero.congr (.of_forall (sub_self _).symm)⟩

variable {v : Hy (Machine I)}

theorem Similar.of_le (h : l.Similar r v) (hle : r' ≤ r) : l.Similar r' v :=
  ⟨h.layout, h.count, h.span, h.lc.cake_of_le hle,
    fun i hi => (h.sensor i hi).cake_of_le hle,
    fun i hi => (h.sender i hi).cake_of_le hle⟩

theorem Similar.free (h : l.Similar r v) : l.free.Similar r (v.free) :=
  ⟨h.layout.mono Layout.free, .of_forall rfl, .of_forall rfl, h.lc,
    fun i hi => (Nat.not_lt_zero i hi).elim, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem Similar.lc_bound (h : l.Similar r v) (href : l.Established P r) :
    v.lc ≲g[Cake r] 1 :=
  (Cake_valid.evValid.add h.lc.bound (Cake_valid.bound_const href.lc)).congr
    (.of_forall (sub_add_cancel ..))

theorem Similar.sender_bound (h : l.Similar r v) (href : l.Established P r) (i : ℕ)
    (hi : i < l.delay.count) :
    v.delay.sender i ≲g[Cake r] 1 :=
  (Cake_valid.evValid.add (h.sender i hi).bound
    (Cake_valid.bound_const (href.sender i hi))).congr (.of_forall (sub_add_cancel ..))

theorem Similar.sensor_bound (h : l.Similar r v) (href : l.Established P r) (i : ℕ)
    (hi : i < l.delay.count) :
    v.delay.sensor i ≲g[Cake r] 1 :=
  (Cake_valid.evValid.add (h.sensor i hi).bound
    (Cake_valid.bound_const (href.sensor i hi))).congr (.of_forall (sub_add_cancel ..))

theorem Established.sender_per (h : l.Established P r) (i : ℕ) (hi : i < l.delay.count) :
    (l.delay.sender i).Per univ :=
  Cake_mem_per (h.sender i hi)

theorem Similar.sender_per (h : l.Similar r v) (href : l.Established P r) :
    Ev (∀ i < v.delay.count, (v.delay.sender i).Per univ) :=
  have hall : Ev (∀ i ∈ Iio l.delay.count, (v.delay.sender i).Per univ) :=
    (finite_Iio _).eventually_all.mpr fun i hi => (h.sender_bound href i hi).cake_per
  filter_all _i => fun i hi => (¡hall) i (show i < l.delay.count from ¡(h.count) ▸ hi)

theorem Similar.established (h : l.Similar r v) (href : l.Established P r)
    (hp : Ev (v.Periodic P)) : Ev (v.Established P r) :=
  have hn : Ev (∀ i ∈ Iio l.delay.count, (Cake r).mem (v.delay.sensor i)) :=
    (finite_Iio _).eventually_all.mpr fun i hi => (h.sensor_bound href i hi).mem
  have hs : Ev (∀ i ∈ Iio l.delay.count, (Cake r).mem (v.delay.sender i)) :=
    (finite_Iio _).eventually_all.mpr fun i hi => (h.sender_bound href i hi).mem
  filter_all _i => ⟨href.one, href.level, ¡(h.layout), ¡hp, ¡((h.lc_bound href).mem),
    (¡(h.count)).symm ▸ ¡hn, (¡(h.count)).symm ▸ ¡hs⟩

end Machine

/-! ### Label verification for a reduced system -/

local notation "G" => Ten ℝ

/-- Stationary reference hypotheses (`u` needn't solve). -/
structure Label (s : Scene) (P : ℝ) (k : ℕ) (u : Ground G) : Prop where
  level : 300000 ≤ k
  one : 1 ≤ P
  shape : Shape k s
  period : s.Periodic P
  iso : (Iso k univ).mem u
  per : u.Per univ
  periodic : Function.Periodic u P

/-- Coefficients for secants can use responses from an arbitrary duty. -/
def Duty.machine (d : Duty) (s : Scene) (l : Ground (LC SymIx ℝ)) :
    Machine SymIx where
  lc := l
  choice := .actual
  damp := 0
  k := 0
  delay := d.delay s

set_option synthInstance.maxSize 1024 in -- Sheet instance
structure Scene.Resemble (s : Scene) (k : ℕ) (s' : Hy Scene) : Prop where
  shape : Ev (Shape k s')
  keys : Ev (s.setup.Keys s'.setup)
  sheet : s'.sheet - s.sheet ≺₀g[Score k] 1

class LabelAPI : Prop where
  /-- Reference wave geometry regularity. -/
  region {I : Type} [Fintype I] {l : Machine I} {P r : ℝ} (h : l.Established P r) :
    WC.Region univ 200000 l.w

  /-- Wave-machine regularity, uniformly for nearby coefficients. -/
  regular {I : Type} [Fintype I] {l : Machine I} {P r : ℝ} {v : Hy (Machine I)}
      {c : Hy Shop} (h : l.Similar r v) (href : l.Established P r)
      (hfit : Ev (v.Fit c)) :
    ∃ C : ℝ, Ev (v.Regular c r univ C)

  /-- Clipped linearization is exactly a machine's raw operator. -/
  raw_eq (s : Scene) (γ : ℕ) (d : He.Damp) (a : ℝ) (u v : Ground G) :
    (s.realMach γ d a u).raw v = (clip γ).deval s u v + d.op a v

  /-- No sender forcing in an inner region if the actuators are quiet there. -/
  sender_safe (d : Duty) {s : Scene} {c : Shop} {i : ℕ}
      (hgood : c.Good)
      (hquiet : ∀ z ∈ s.setup.senders ∪ footprint s.paint.send, sp z ∉ c.inner (z 0))
      (hper : ((d.delay s).sender i).Per univ)
      (hi : i < (d.delay s).count) :
    ∀ t, c.Safe t ((d.delay s).sender i t)

  env {s : Scene} {P : ℝ} {k : ℕ} {u : Ground G}
      (h : Label s P k u) (γ : ℕ) :
    (Iso (k-1) univ).mem ((clip γ).env s u) ∧ ((clip γ).env s u).Per univ

  env_close {s : Scene} {P : ℝ} {k : ℕ} {u : Ground G} (h : Label s P k u) (γ : ℕ)
      {s' : Hy Scene} {v : Hy (Ground G)}
      (hs : s.Resemble k s') (hv : v - u ≺₀g[Iso k univ] 1) (hp : Ev (v.Per univ)) :
    (clip γ).env s' v - (clip γ).env s u ≺₀g[Iso (k-1) univ] 1 ∧
      Ev (((clip γ).env s' v).Per univ)

  duty {s : Scene} {P : ℝ} {k : ℕ} {u : Ground G} {r : ℝ}
      (h : Label s P k u) (γ : ℕ) (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k) :
    (Cake r).mem ((clip γ).duty s u).feed ∧ (Cake r).mem ((clip γ).duty s u).recv

  established {s : Scene} {P : ℝ} {k : ℕ} {u : Ground G} {r : ℝ}
      (h : Label s P k u) (γ : ℕ) (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k) :
    (s.realMach γ 0 0 u).Established P r

  similar {s : Scene} {P : ℝ} {k : ℕ} {u : Ground G} {r : ℝ}
      (h : Label s P k u) (γ : ℕ) (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k)
      {s' : Hy Scene} {v : Hy (Ground G)}
      (hs : s.Resemble k s') (hv : v - u ≺₀g[Iso k univ] 1) (hp : Ev (v.Per univ)) :
    (s.realMach γ 0 0 u).Similar r (s'.realMach γ 0 0 v)

  similar_of_duty {s : Scene} {P : ℝ} {k : ℕ} {u : Ground G} {r : ℝ}
      (h : Label s P k u) (γ : ℕ) (hr : Machine.threshold ≤ r) (hk : r + 20 ≤ k)
      {s' : Hy Scene} {l : Hy (Ground (LC SymIx ℝ))} {d : Hy Duty}
      (hs : s.Resemble k s') (hg : Ev (∀ t x, (l t x).good))
      (hl : l - (clip γ).lc s u ≺₀g[Cake r] 1)
      (hf : d.feed - ((clip γ).duty s u).feed ≺₀g[Cake r] 1)
      (hv : d.recv - ((clip γ).duty s u).recv ≺₀g[Cake r] 1) :
    (s.realMach γ 0 0 u).Similar r (d.machine s' l)

namespace Machine.Established

export LabelAPI (region)
end Machine.Established

namespace Machine.Similar

export LabelAPI (regular)
end Machine.Similar

namespace Duty

export LabelAPI (sender_safe)
end Duty

namespace Label

export LabelAPI (env env_close duty established similar similar_of_duty)
end Label

namespace Machine

variable {I : Type} [Fintype I] {l : Machine I} {P r : ℝ} {c : Shop}

theorem Established.w_periodic (h : l.Established P r) : Function.Periodic l.w P :=
  fun t => funext fun x => congrArg LC.toComplex (congrFun (h.period.lc t) x)

theorem Established.regular [LabelAPI] (h : l.Established P r) (hfit : l.Fit c) :
    ∃ C : ℝ, l.Regular c r univ C :=
  let ⟨C, hc⟩ := h.similar.regular h (.of_forall hfit)
  let ⟨_, hc⟩ := hc.exists
  ⟨C, hc⟩

end Machine
end Ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
