module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# One packet at a time — geometry

For the WKB windows of ADS bchirp, we need cost and expansion proofs with
one particular set of waves. It pays to isolate the *squarefree*
experiment. It can be studied in its boosted coordinates without knowing
the larger clock problem, or even how the waves were selected.

We set up the geometry for this analysis. A `Scene` gives both the actual
background and Rosen model coefficients, and a `Slab` to work on.
Coordinates are $(U,Y_1,Y_2,s)$. The primitive for the TT equation
runs along the $s$-coordinate, on chords in the slab.

It is important that some costs are very low, including those for
differentiation in $s$ of the geometry itself. We use boxes of two
different widths, transverse and longitudinal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open SW.Rosen (Vec2 Mat2)

/-- Rates.

* `g`: inexpensive things, including any small divisors from virtual inversion.
* `p`: size allowance on waves, width of the product phase.
* `w`: longitudinal width of stripped fields.
* `h`: reserve (target error); transverse width is at least `-2*h`.
* `N`: carrier rate.
-/
structure Tariff where
  g : ℝ
  p : ℝ
  w : ℝ
  h : ℝ
  N : ℝ

/-- Good separation of the rates. -/
structure Tariff.Good (t : Tariff) : Prop where
  g_pos : 0 < t.g
  gp : 10^100 * t.g ≤ t.p
  pw : 10^100 * t.p ≤ t.w
  wh : 10^100 * t.w ≤ t.h
  hN : 10^100 * t.h ≤ t.N

/-- Width we use transversely. -/
abbrev Tariff.R (t : Tariff) : ℝ := -2 * t.h

variable [Zoom]

def rate (T S : ℝ) (i : Fin 4) : ℝ := if i = 3 then S else T

abbrev patch (T S : ℝ) (z : K4) : Set K4 :=
  box (rate T S) z

def Stable (D : Set K4) (T S : ℝ) : Prop :=
  ∀ ⦃z⦄, z ∈ D → patch T S z ⊆ D

def Width {A : Type} [Arcs A] (D : Set K4) (T S : ℝ) (f : K4 → A) : Prop :=
  ∀ ⦃z⦄, z ∈ D → Hol f (patch T S z)

/-- Replace just $s$. -/
def put (z : K4) (s : K) : K4 :=
  Function.update z 3 s

/-- A domain and chord endpoints; `hinge` is the switch used in the
primitive. -/
structure Slab where
  D : Set K4
  left : K4 → K
  right : K4 → K
  hinge : K4 → K

/-- Background, model coefficients and taper for the step. -/
structure Scene extends Tariff, Slab where
  n : KC
  Λ : KC
  bg : MF
  μ : K4 → KC
  Γ : K4 → Mat2 KC
  G : K4 → Mat2 KC
  pol : K4 → Mat2 KC
  amp : K4 → KC
  taper : K4 → KC

/-- Regularity and price on a slab/determined set of points. -/
structure Quality {A R : Type} [Arcs A] [Prices A] [Reps A R]
    (D : Set K4) (T S p : ℝ) (f : K4 → A) : Prop where
  width : Width D T S f
  lifts : LiftsOn f D
  price : ∀ ⦃z⦄, z ∈ D → Price p (f z)

namespace Slab

variable (d : Slab)

/-- Longitudinal coordinates from left and right endpoints through the
point of evaluation. -/
def chord (z : K4) : Set K :=
  Set.uIcc (d.left z) (z 3) ∪ Set.uIcc (d.right z) (z 3)

/-- Longitudinal derivative. -/
def slope (z : K4) : K :=
  difZ (fun s => d.hinge (put z s)) (z 3) 1

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def take (f : K4 → A) (z : K4) : A :=
  (∫ᶻ s in (d.left z)..(z 3), d.hinge (put z s) • f (put z s)) +
    ∫ᶻ s in (d.right z)..(z 3), (1 - d.hinge (put z s)) • f (put z s)

def average (f : K4 → A) (z : K4) : A :=
  let l := put z (d.left z)
  let r := put z (d.right z)
  d.hinge l • f l + (1 - d.hinge r) • f r +
    ∫ᶻ s in (d.left z)..(d.right z), d.slope (put z s) • f (put z s)

end

structure Good (t : Tariff) : Prop where
  stable : Stable d.D t.R t.g
  hinge : Quality d.D t.R t.g (-t.g) d.hinge
  maps : ∀ ⦃z⦄, z ∈ d.D → Set.MapsTo (put z) (d.chord z) d.D
  left : ∀ ⦃z s⦄, z ∈ d.D → put z s ∈ d.D → d.left (put z s) = d.left z
  right : ∀ ⦃z s⦄, z ∈ d.D → put z s ∈ d.D → d.right (put z s) = d.right z
  left_price : ∀ ⦃z⦄, z ∈ d.D → Price (-t.g) (z 3 - d.left z)
  right_price : ∀ ⦃z⦄, z ∈ d.D → Price (-t.g) (z 3 - d.right z)

end Slab

namespace Scene

variable (c : Scene)

def m (z : K4) : KM :=
  SW.Rosen.metric (c.Γ z)

def u (z : K4) : KM :=
  SW.Rosen.metric (c.G z)

def ν (z : K4) : KC :=
  ((c.amp z) ^ 2)⁻¹

def mom (v : Vec2 KC) (l : KC) (z : K4) : SW.Vec KC :=
  SW.Rosen.mom (c.G z) v l

def pols (v : Vec2 KC) (z : K4) : Fin 2 → KM :=
  SW.pols (SW.Rosen.co (c.Γ z) (c.pol z) v)

def render (v : Vec2 KC) (z : K4) (a : SW.Lane KC) : KM :=
  c.amp z • SW.writeTT (c.pols v z) a

def label (v : Vec2 KC) (z : K4) (y : KM) : SW.Lane KC :=
  (c.amp z)⁻¹ • SW.readTT (c.u z) (c.pols v z) y

/-- Source-to-drive map, with frequency factors pulled out. -/
def omega (v : Vec2 KC) (l : KC) (z : K4) (f : KM) : SW.Lane KC :=
  fun j => (-KC.I / (4 * c.amp z * l * c.ν z)) * EE.pair (c.pols v z j) f

/-- Pointwise equations and estimates. -/
structure Ready (z : K4) : Prop where
  bg_symm : (c.bg z).IsSymm
  det : (c.bg z).det ≠ 0
  vol : c.μ z ^ 2 = - (c.bg z).det
  bg : Price (2 * c.N) (c.bg z - c.m z)
  μ : Price (2 * c.N) (c.μ z - c.ν z)
  amp_ne : c.amp z ≠ 0
  symm : (c.Γ z).IsSymm
  inv : c.Γ z * c.G z = 1
  pol : (c.pol z)ᵀ * c.Γ z * c.pol z = 1
  dpol : EE.Spot.dm c.pol z 3 =
    SW.Rosen.evolve (c.G z) (EE.Spot.dm c.Γ z 3) (c.pol z)
  damp : Cal.D 3 c.amp z =
    - SW.Rosen.slope (c.G z) (EE.Spot.dm c.Γ z 3) * c.amp z
  taper : Price (-c.g) (c.taper z)

/-- Regularity and price for geometry coefficients. -/
abbrev Gold {A R : Type} [Arcs A] [Prices A] [Reps A R] (f : K4 → A) : Prop :=
  Quality c.D c.R c.g (-c.g) f

/-- Scene assumptions. -/
structure Good : Prop where
  tariff : c.toTariff.Good
  slab : c.toSlab.Good c.toTariff
  n : ExactPrice (-c.N) c.n
  Λ : Price (2 * c.N) c.Λ
  bg : c.Gold c.bg
  bg_inv : c.Gold fun z => (c.bg z)⁻¹
  μ : c.Gold c.μ
  μ_inv : c.Gold fun z => (c.μ z)⁻¹
  Γ : c.Gold c.Γ
  G : c.Gold c.G
  pol : c.Gold c.pol
  amp : c.Gold c.amp
  amp_inv : c.Gold fun z => (c.amp z)⁻¹
  ready : ∀ ⦃z⦄, z ∈ c.D → c.Ready z

end Scene

/-! ## Width basics -/

variable {D D' : Set K4} {z : K4} {T S T' S' p q : ℝ}

@[simp] theorem put_here (z : K4) (s : K) : put z s 3 = s :=
  Function.update_self ..

theorem put_there (z : K4) (s : K) {i : Fin 4} (h : i ≠ 3) : put z s i = z i :=
  Function.update_of_ne h ..

@[simp] theorem put_self (z : K4) : put z (z 3) = z :=
  Function.update_eq_self ..

@[simp] theorem put_put (z : K4) (s t : K) : put (put z s) t = put z t :=
  Function.update_idem ..

theorem put_patch :
    Set.MapsTo (put z) (disc S (z 3)) (patch T S z) := by
  intro s hs i
  by_cases hi : i = 3
  · subst i; simpa [rate]
  rw [put_there _ _ hi]
  exact mem_disc_self

theorem put_eq (z : K4) (s : K) :
    put z s = z + (s - z 3) • Pi.single (3 : Fin 4) (1 : K) := by
  ext i
  by_cases hi : i = 3
  · subst i; simp
  simp [Pi.single_eq_of_ne hi, put_there _ _ hi]

theorem hol_put (z : K4) {U : Set K} : Hol (put z) U := by
  rw [funext (put_eq z)]
  exact (Hol.const _).add ((Hol.id.sub (.const _)).smul (.const _))

theorem lifts_put (z : K4) {U : Set K} : LiftsOn (put z) U := by
  rw [funext (put_eq z)]
  exact (LiftsOn.const _).add ((LiftsOn.id.sub (.const _)).smul (.const _))

theorem hasDifZ_put (z : K4) (s : K) :
    HasDifZ (put z) s 1 (Pi.single 3 1) := by
  rw [funext (put_eq z)]
  simpa only [sub_zero, smul_zero, add_zero, zero_add, one_smul] using
    (HasDifZ.const z).add (((HasDifZ.id (x := s) (v := 1)).sub (.const (z 3))).smul
      (.const (Pi.single (3 : Fin 4) (1 : K))))

theorem patch_anti (h : T ≤ T') (g : S ≤ S') :
    patch T' S' z ⊆ patch T S z :=
  box_anti (fun _ => by unfold rate; split <;> assumption)

theorem Stable.mono (h : Stable D T S) (t : T ≤ T') (s : S ≤ S') :
    Stable D T' S' :=
  fun _ hz => Set.Subset.trans (patch_anti t s) (h hz)

/-- Uniform disc rate. -/
theorem Stable.wide (h : Stable D T S) : WideZ D := by
  refine ⟨max T S, fun z hz _ hx => h hz (fun i => ?_)⟩
  have e : rate T S i ≤ max T S := by unfold rate; split <;> simp
  exact disc_anti e (high_pi_iff.mp hx i)

theorem Stable.near (h : Stable D T S) (hz : z ∈ D) : NearZ z D :=
  h.wide.near hz

theorem Stable.put_maps (h : Stable D T S) (hz : z ∈ D) :
    Set.MapsTo (put z) (disc S (z 3)) D :=
  fun _ hx => h hz (put_patch hx)

section

variable {A : Type} [Arcs A] {f g : K4 → A}

namespace Width

theorem mono (h : Width D T S f) (t : T ≤ T') (s : S ≤ S') :
    Width D T' S' f :=
  fun _ hz => (h hz).mono (patch_anti t s)

theorem subset (h : Width D T S f) (d : D' ⊆ D) :
    Width D' T S f :=
  fun _ hz => h (d hz)

theorem congr (h : Width D T S f) (d : Stable D T S) (e : Set.EqOn f g D) :
    Width D T S g :=
  fun _ hz => (h hz).congr (e.mono (d hz))

theorem atZ (h : Width D T S f) (hz : z ∈ D) : HolAt f z :=
  (h hz).at_box mem_box_self

theorem long (h : Width D T S f) (hz : z ∈ D) :
    Hol (fun s => f (put z s)) (disc S (z 3)) :=
  (h hz).comp (hol_put z) put_patch

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A] [ArcTheory]

theorem diff (h : Width D T S f) (i : Fin 4) : Width D T S (Cal.D i f) :=
  fun _ hz => (h hz).hol_difZ_const (.box ..) _

theorem price_D (h : Width D T S f) (d : Stable D T S)
    (hp : ∀ ⦃x⦄, x ∈ D → Price p (f x))
    (hz : z ∈ D) (i : Fin 4) : Price (p - rate T S i) (Cal.D i f z) := by
  rw [sub_eq_add_neg, Cal.D_zoom]
  refine (h hz).price_difZ_box (fun _ hx => hp (d hz hx)) mem_box_self (fun j => ?_)
  by_cases e : j = i
  · rw [e, Pi.single_eq_same, add_neg_cancel]
    exact Price.one
  rw [Pi.single_eq_of_ne e]
  exact Price.zero

end Width

theorem hasDifZ_long [AddCommGroup A] [Module K A] [Prices A] [Cart A] [ArcTheory]
    {s : K} (h : HolAt f (put z s)) :
    HasDifZ (fun t => f (put z t)) s 1 (Cal.D 3 f (put z s)) :=
  (hasDifZ_put z s).comp h

end

namespace Quality

variable {A R : Type} [Arcs A] [Prices A] [Reps A R] {f g : K4 → A}

theorem subset (h : Quality D T S p f) (d : D' ⊆ D) : Quality D' T S p f :=
  ⟨h.width.subset d, h.lifts.mono d, fun _ hz => h.price (d hz)⟩

theorem narrow (h : Quality D T S p f) (t : T ≤ T') (s : S ≤ S') : Quality D T' S' p f :=
  ⟨h.width.mono t s, h.lifts, h.price⟩

theorem mono (h : Quality D T S p f) (l : q ≤ p) : Quality D T S q f :=
  ⟨h.width, h.lifts, fun _ hz => (h.price hz).mono l⟩

theorem congr (h : Quality D T S p f) (d : Stable D T S) (e : Set.EqOn f g D) :
    Quality D T S p g :=
  ⟨h.width.congr d e, h.lifts.congr e, fun _ hz => e hz ▸ h.price hz⟩

end Quality

/-! ## Tariff basics -/

namespace Tariff.Good

omit [Zoom]

variable {t : Tariff}

private theorem gap {x y : ℝ} (pos : 0 < x) (h : 10^100 * x ≤ y) : x < y :=
  lt_of_lt_of_le ((lt_mul_iff_one_lt_left pos).2 (one_lt_pow₀ (by norm_num) (by decide))) h

theorem g_lt_p (h : t.Good) : t.g < t.p :=
  gap h.g_pos h.gp

theorem p_pos (h : t.Good) : 0 < t.p :=
  h.g_pos.trans h.g_lt_p

theorem p_lt_w (h : t.Good) : t.p < t.w :=
  gap h.p_pos h.pw

theorem w_pos (h : t.Good) : 0 < t.w :=
  h.p_pos.trans h.p_lt_w

theorem w_lt_h (h : t.Good) : t.w < t.h :=
  gap h.w_pos h.wh

theorem h_pos (h : t.Good) : 0 < t.h :=
  h.w_pos.trans h.w_lt_h

theorem h_lt_N (h : t.Good) : t.h < t.N :=
  gap h.h_pos h.hN

theorem N_pos (h : t.Good) : 0 < t.N :=
  h.h_pos.trans h.h_lt_N

theorem g_lt_w (h : t.Good) : t.g < t.w :=
  h.g_lt_p.trans h.p_lt_w

theorem R_neg (h : t.Good) : t.R < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) h.h_pos

end Tariff.Good

namespace Scene.Good

variable {c : Scene}

theorem stable_p (h : c.Good) : Stable c.D c.R c.p :=
  h.slab.stable.mono le_rfl h.tariff.g_lt_p.le

theorem stable_w (h : c.Good) : Stable c.D c.R c.w :=
  h.slab.stable.mono le_rfl h.tariff.g_lt_w.le

theorem wide (h : c.Good) : WideZ c.D :=
  h.slab.stable.wide

end Scene.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
