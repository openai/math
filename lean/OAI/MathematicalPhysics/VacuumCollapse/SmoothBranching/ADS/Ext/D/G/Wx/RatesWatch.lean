module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Weather watches

A family of probes by arcs. They test fields in pocket coordinates at a
collection of scopes. In particular they test more than mere lower bounds
on the widths of analytic continuation; the dependence on the spectator
variables is tested simultaneously with the spacetime dependence.

This is for the variable-width argument in ADS `dann`; compare F.C on
sheared signatures and derivative rates. All rates here use the *zoom*
unit specified by the current slip's prices — formulas involving
F-exponents need the factor `y.f`. Width in Y is constant at each scope.
In x it varies with the price of x, so in unnormalized variables it can be
thought of as the Y-width times the square root of depth, down to the δ²
scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc T.Glide
variable [Zoom]

structure Gauge where
  time : ℝ
  pass : ℝ
  ang : ℝ
  /-- No restriction on the motion in Sky-Z. -/
  axial : Prop

structure Scope extends Gauge where
  radial : K → ℝ
  zone : Set (KV 4)

def Scope.width (s : Scope) (p : KV 4) : Fin 4 → ℝ :=
  ![s.time, s.time, s.ang + s.radial (p 2), s.ang]

/-- Sky variations: indices 0,1 are time and axis shifts in native
coordinates (so test their changes in pocket units); 2 is the spectator. -/
structure Fair (b : Ann K) (g : Gauge) (a : K → KV 3) : Prop where
  arc : Arc a
  time {t} : t ∈ delta → High g.time ((a t 0 - a 0 0) / b.red / b.pocketUnit)
  axis {t} : t ∈ delta → ¬ g.axial → High g.time ((a t 1 - a 0 1) * 3 / b.pocketUnit)
  pass {t} : t ∈ delta → High g.pass (a t 2 - a 0 2)

/-- Probe using a pocket arc and a sky arc. -/
structure Probe (b : Ann K) (s : Scope) (a : K → KV 3) (p : K → KV 4) : Prop where
  fair : Fair b s.toGauge a
  arc : Arc p
  zone : p 0 ∈ s.zone
  move : Set.MapsTo p delta (box (s.width (p 0)) (p 0))

def Test (b : Ann K) (u : Set Scope) {X : Type} [Arcs X] (f : KV 3 → KV 4 → X) : Prop :=
  ∀ ⦃s⦄, s ∈ u → ∀ ⦃a p⦄, Probe b s a p → Arc (fun t => f (a t) (b.pocketChart (p t)))

section
variable [Request] [Design] [Forecast] (y : Slip)

open Classical in
/-- Depth price, clipped above at the scale δ². -/
def kappa (x : K) : ℝ :=
  let h := 2 * y.nextDialPrices.δ
  if e : x ≠ 0 then min h (exists_exact e).choose else h

def scope (g : Gauge) (Z : Set (KV 4)) : Scope :=
  ⟨g, fun x => kappa y x / 2, Z⟩

/-- Ambient radial zone, in pocket coordinates. -/
def field : Set K :=
  {x | Fuzzy |x| (2.5 * y.nextDial.Hdiam)}

/-! ### Preparation -/

def warmGauge (A : ℝ) : Gauge :=
  ⟨0.76 * y.nextDialPrices.W, y.x * c 170, A, True⟩

abbrev extra := y.f / y.page.v 242

/-- Widest preparation scope applicable at x (expressed as a rate). -/
def warmRate (x : K) :=
  max (0.78 * y.nextDialPrices.W) (kappa y x / 2 + extra y)

/-- Preparation probes further restricted in radius by S. Redundant
narrower scopes included so we can follow a chord with a *fixed* angular
width. -/
def warmScope (S : Set K) (A : ℝ) : Scope :=
  scope y (warmGauge y A)
    {p | p 2 ∈ field y ∩ S ∧ warmRate y (p 2) ≤ A}

def warmOn (S : Set K) : Set Scope :=
  warmScope y S '' Set.Icc (0.78 * y.nextDialPrices.W)
    (max (0.78 * y.nextDialPrices.W) (y.nextDialPrices.δ + extra y))

def warm : Set Scope := warmOn y Set.univ

/-! ### Activation -/

abbrev activeTime :=
  y.f * (Spice.first y.page + Spice.slack y.page / 2)

def activeGauge (i : Band y.page) : Gauge :=
  ⟨activeTime y, activeTime y, y.f * (i.scope + Spice.slack y.page), False⟩

abbrev Roof := Band y.page → K → K → Prop

/-- Zone test for band i: outside the shadow of the next smaller
chord band's roof (when there is such a band). Arguments Y and x are
pocket angle and depth. -/
def openZone (down : Roof y) (i : Band y.page) (Y x : K) : Prop :=
  ∀ j : Band y.page, j.scale = i.scope → ¬ down j Y x

def activeScope (down : Roof y) (i : Band y.page) : Scope :=
  scope y (activeGauge y i) {p | p 2 ∈ field y ∧ openZone y down i (p 3) (p 2)}

def active (down : Roof y) : Set Scope := Set.range (activeScope y down)

/-! ### Payout -/

def dayGauge (T B : ℝ) : Gauge := ⟨T, T, y.nextDialPrices.δ + B, False⟩

def dayScope (T B : ℝ) : Scope :=
  scope y (dayGauge y T B) {p | p 2 ∈ field y}

def day (T B : ℝ) : Set Scope := {dayScope y T B}

/-! ### Depth arithmetic -/

lemma kappa_zero : kappa y 0 = 2 * y.nextDialPrices.δ := dite_eq_right (not_not.mpr rfl)

lemma kappa_exact {x : K} {r} (h : ExactPrice r x) :
    kappa y x = min (2 * y.nextDialPrices.δ) r := by
  rw [kappa]
  rw [dite_eq_left h.ne_zero, (exists_exact h.ne_zero).choose_spec.uniq h]

lemma le_kappa {x : K} {r} :
    r ≤ kappa y x ↔ r ≤ 2 * y.nextDialPrices.δ ∧ Price r x := by
  by_cases z : x = 0
  · rw [z, kappa_zero]
    exact (and_iff_left Price.zero).symm
  · obtain ⟨_, e⟩ := exists_exact z
    rw [kappa_exact y e, le_min_iff, e.price_iff]

lemma kappa_le (x : K) : kappa y x ≤ 2 * y.nextDialPrices.δ := ((le_kappa y).mp le_rfl).1

lemma price_kappa (x : K) : Price (kappa y x) x := ((le_kappa y).mp le_rfl).2

lemma kappa_of_price {x : K} (h : Price (2 * y.nextDialPrices.δ) x) :
    kappa y x = 2 * y.nextDialPrices.δ :=
  (kappa_le ..).antisymm ((le_kappa y).mpr ⟨le_rfl, h⟩)

lemma low_kappa {x : K} (h : kappa y x < 2 * y.nextDialPrices.δ) :
    Low (kappa y x) x := by
  rintro ⟨p,hp,ex⟩
  exact (lt_min h hp).not_ge ((le_kappa y).mpr ⟨min_le_left .., ex.mono (min_le_right ..)⟩)

lemma kappa_congr {x z : K} (h : High (kappa y x) (z - x)) :
    kappa y z = kappa y x := by
  rcases (kappa_le y x).eq_or_lt with e|e
  · have p := h.price.add (price_kappa y x)
    rw [sub_add_cancel, e] at p
    exact (kappa_of_price y p).trans e.symm
  · have p := ExactPrice.add ⟨price_kappa y x, low_kappa y e⟩ h
    rw [add_comm, sub_add_cancel] at p
    rw [kappa_exact y p, min_eq_right e.le]

end

/-! ### Widths -/

structure Wider (u v : Gauge) : Prop where
  time : u.time ≤ v.time
  pass : u.pass ≤ v.pass
  ang : u.ang ≤ v.ang
  axial : v.axial → u.axial

variable {b : Ann K} {s s' : Scope} {a : K → KV 3} {p : K → KV 4}
  {X : Type} [Arcs X] {u v : Set Scope} {f : KV 3 → KV 4 → X}

lemma Fair.mono {g g' : Gauge} (h : Fair b g a) (w : Wider g' g) :
    Fair b g' a where
  arc := h.arc
  time ht := (h.time ht).mono w.time
  axis ht hn := (h.axis ht (mt w.axial hn)).mono w.time
  pass ht := (h.pass ht).mono w.pass

lemma Fair.const {g : Gauge} (A : KV 3) : Fair b g (fun _ => A) where
  arc := .const _
  time _ := by simp only [sub_self, zero_div]; exact .zero
  axis _ _ := by simp only [sub_self, zero_mul, zero_div]; exact .zero
  pass _ := by rw [sub_self]; exact .zero

lemma Fair.probe_const (h : Fair b s.toGauge a) {P} (hz : P ∈ s.zone) :
    Probe b s a (fun _ => P) :=
  ⟨h, .const _, hz, fun _ _ => mem_box_self⟩

lemma Probe.mono (h : Probe b s a p)
    (w : Wider s'.toGauge s.toGauge) (r : s'.radial = s.radial)
    (hz : p 0 ∈ s'.zone) : Probe b s' a p := by
  refine ⟨h.fair.mono w, h.arc, hz, ?_⟩
  have le : s'.width (p 0) ≤ s.width (p 0) := by
    unfold Scope.width
    rw [r]
    intro i; fin_cases i
    · exact w.time
    · exact w.time
    · exact add_le_add w.ang le_rfl
    · exact w.ang
  exact fun _ ht => box_anti le (h.move ht)

/-- Each probe for v covered by one for u. -/
def Covers (u v : Set Scope) : Prop :=
  ∀ s ∈ v, ∀ P ∈ s.zone, ∃ s' ∈ u, P ∈ s'.zone ∧
    Wider s'.toGauge s.toGauge ∧ s'.radial = s.radial

lemma Covers.probe (c : Covers u v) (hs : s ∈ v) (h : Probe b s a p) :
    ∃ s' ∈ u, Probe b s' a p := by
  obtain ⟨s',hs',z,w,r⟩ := c s hs _ h.zone
  exact ⟨s',hs',h.mono w r z⟩

lemma Test.mono (h : Test b u f) (c : Covers u v) : Test b v f := by
  intro s hs a p hp
  obtain ⟨_,hs',hp'⟩ := c.probe hs hp
  exact h hs' hp'

section

variable [Request] [Design] [Forecast] {y : Slip} {S : Set K}

lemma warmOn_mono {T : Set K} (st : S ⊆ T) : Covers (warmOn y T) (warmOn y S) := by
  rintro _ ⟨A,hA,rfl⟩ P z
  refine ⟨_,⟨A,hA,rfl⟩,⟨⟨z.1.1,st z.1.2⟩,z.2⟩,?_,rfl⟩
  exact ⟨le_rfl, le_rfl, le_rfl, id⟩

lemma warmRate_mem (y : Slip) (S : Set K) (x : K) :
    warmScope y S (warmRate y x) ∈ warmOn y S := by
  have e : kappa y x / 2 ≤ y.nextDialPrices.δ :=
    (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr (kappa_le ..)
  exact ⟨_,⟨le_max_left .., max_le_max le_rfl (add_le_add e le_rfl)⟩,rfl⟩

lemma warmOn_probe :
    (∃ s ∈ warmOn y S, Probe b s a p) ↔
      Probe b (warmScope y S (warmRate y (p 0 2))) a p := by
  refine ⟨?_, fun h => ⟨_, warmRate_mem .., h⟩⟩
  rintro ⟨_,⟨_,_,rfl⟩,h⟩
  exact h.mono ⟨le_rfl, le_rfl, h.zone.2, id⟩ rfl ⟨h.zone.1, le_rfl⟩

lemma warmOn_test :
    Test b (warmOn y S) f ↔
     ∀ ⦃a p⦄, Probe b (warmScope y S (warmRate y (p 0 2))) a p →
       Arc (fun t => f (a t) (b.pocketChart (p t))) :=
  ⟨fun h _ _ hp => h (warmRate_mem ..) hp,
   fun h _ hs _ _ hp => h (warmOn_probe.mp ⟨_, hs, hp⟩)⟩

end

/-! ### Axial tests

Bounded functions passing an axial test must be invariant under the
whole sky-axis. -/

section Axial

variable [ArcTheory]
  [AddCommGroup X] [Module K X] [Prices X] [Cart X]

lemma liouville {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : A → X} (hg : Hol g Set.univ) {p} (hp : ∀ z, Price p (g z))
    (z z' : A) : g z = g z' := by
  by_contra h
  obtain ⟨r, e⟩ := exists_exact (sub_ne_zero.mpr h)
  obtain ⟨q, gt⟩ := exists_gt (r - p)
  have lo : r < p + q := by rwa [add_comm, ← sub_lt_iff_lt_add]
  exact lo.not_ge (e.price_iff.mp (hg.price_sub_scaled
    (fun x _ => hp x) trivial trivial fun _ _ => trivial))

lemma Test.axis (h : Test b u f) (hs : s ∈ u) (ax : s.axial)
    {P} (hz : P ∈ s.zone) (t v : K) {q}
    (hp : ∀ z, Price q (f ![t,z,v] (b.pocketChart P)))
    (z z' : K) :
    f ![t,z,v] (b.pocketChart P) = f ![t,z',v] (b.pocketChart P) := by
  refine liouville ?_ hp z z'
  intro r hr _
  have fair : Fair b s.toGauge (fun i => ![t, r i, v]) :=
    { arc := arc_pi_iff.mpr (fun i => by
        fin_cases i
        · exact Arc.const t
        · exact hr
        · exact Arc.const v)
      time := fun _ => by
        change High _ ((t - t)/_/_)
        rw [sub_self, zero_div, zero_div]
        exact .zero
      axis := fun _ n => False.elim (n ax)
      pass := fun _ => by
        change High _ (v - v)
        rw [sub_self]
        exact .zero }
  exact h hs (fair.probe_const hz)

end Axial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
