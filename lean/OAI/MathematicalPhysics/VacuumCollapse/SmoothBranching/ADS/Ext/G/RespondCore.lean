module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellUI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain

/-!
# Response to profile inputs

We consider a stage and its fixed background data, assembled as a day.
Commands specify

* a wall potential profile;
* a soft (angle-independent) metric variation;
* soft variations of the optical generating function and loft.

The response includes the collar Yang–Mills and associated metric fields;
the metric, Einstein residual, and a residual-slice field; the optical
generating function and optical residual. Its defining property is to give
**exact** solutions in the nonsoft sectors:

* all the collar Yang–Mills equations;
* a slice condition on Einstein error off angle-average;
* optical residual soft.

Here “exact” is over the zoom field, for each value of the profile angles;
we're not working modulo a lower-campaign error tolerance or with an
approximately reduced operator.

This file gives the specification and defines the response by choice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
namespace Respond

open ZoomCalc Profile Bell
open scoped FastAdd

variable [Zoom] {F : Type}
variable {I I₀ : Type} [Reps I I₀]

/-- Commands in order μ β a q. The fields give variations (not
the total field). Complexified for use in variation calculus. -/
abbrev Cmd (F : Type) :=
  (Ang → KV 4 → Potential F) ×
  (KV 4 → Sq 4 F) ×
  (TS K → F) ×
  (TS K → F)

/-- Fields in order y m / g E ξ / a O, grouped by aperture. -/
abbrev Report (F : Type) :=
  (Ang → KV 4 → Paint F × Sq 4 F) ×
  (Ang → KV 4 → Sq 4 F × Sq 4 F × Col 4 F) ×
  (Ang → TS K → F × F)

namespace Cmd

variable (W : Cmd F)

abbrev μ := W.1
abbrev β := W.2.1
abbrev a := W.2.2.1
abbrev q := W.2.2.2

def shift (h : Ang) (W : Cmd F) : Cmd F :=
  (fun θ => W.1 (θ + h), W.2)

end Cmd

namespace Report

variable (R : Report F)

abbrev y (θ x) := (R.1 θ x).1
abbrev m (θ x) := (R.1 θ x).2
abbrev g (θ x) := (R.2.1 θ x).1
abbrev E (θ x) := (R.2.1 θ x).2.1
abbrev ξ (θ x) := (R.2.1 θ x).2.2
abbrev a (θ z) := (R.2.2 θ z).1
abbrev O (θ z) := (R.2.2 θ z).2

def shift (h : Ang) (R : Report F) : Report F :=
  (fun θ => R.1 (θ + h), fun θ => R.2.1 (θ + h), fun θ => R.2.2 (θ + h))

end Report

-- Preserve dot notation, e.g. `(Tint.re W).μ`.

@[reducible] scoped instance : Tint (Cmd KC) (Cmd K) := inferInstance
@[reducible] scoped instance : Tint (Report KC) (Report K) := inferInstance
scoped instance : Hue (Cmd K) (Cmd KC) := inferInstance
scoped instance : Hue (Report K) (Report KC) := inferInstance

-- Instance shortcuts for the leaves to keep even the report product
-- relatively inexpensive.

@[reducible] scoped instance : Zero K := inferInstance
@[reducible] scoped instance : Add K := inferInstance
@[reducible] scoped instance : Sub K := inferInstance
@[reducible] scoped instance : Neg K := inferInstance
@[reducible] scoped instance : AddCommGroup K := inferInstance
@[reducible] scoped instance : AddCommMonoid K := inferInstance
@[reducible] scoped instance : AddGroup K := inferInstance
@[reducible] scoped instance : AddMonoid K := inferInstance
@[reducible] scoped instance : Zero KC := inferInstance
@[reducible] scoped instance : Add KC := inferInstance
@[reducible] scoped instance : Sub KC := inferInstance
@[reducible] scoped instance : Neg KC := inferInstance
@[reducible] scoped instance : AddCommGroup KC := inferInstance
@[reducible] scoped instance : AddCommMonoid KC := inferInstance
@[reducible] scoped instance : AddGroup KC := inferInstance
@[reducible] scoped instance : AddMonoid KC := inferInstance

/-! ## Apertures and regularity -/

variable (d : Day) (c : Concert)

abbrev yardM := Mesh.wall c.rate Yard
abbrev iceM := Mesh.wall c.rate (d.booth.Ice d.ret)
abbrev reelM := Mesh.disc c.rate (d.booth.Reel d.ret)
abbrev loftM := Mesh.disc c.rate (Set.univ : Set (TS K))

section

variable {F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Reps F F₀]

/-- Joint profile and price conditions on a command. -/
structure Order (P : Pad I) (l : I → Label K) (p : ℝ) (W : I → Cmd F) : Prop where
  μ : Stitch P (yardM c) (fun i => d.wallPrism c (l i)) p (fun i => (W i).μ)
  β : Fringe (P.prod (iceM d c).pad) p (fun t => (W t.1).β t.2)
  a : Fringe (P.prod (reelM d c).pad) p (fun t => (W t.1).a t.2)
  q : Fringe (P.prod (loftM c).pad) p (fun t => (W t.1).q t.2)
  symm : ∀ i ∈ P.s, ∀ x ∈ d.booth.Ice d.ret, ((W i).β x).IsSymm
  foam : ∀ i ∈ P.s, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam (1/4) → (W i).β x = 0

structure Hemline (P : Pad I) (l : I → Label K) (p : ℝ) (f : I → Report F) : Prop where
  yard : Stitch P (yardM c) (fun i => d.stagePrism c (l i)) p (fun i => (f i).1)
  ice : Stitch P (iceM d c) (fun i => d.stagePrism c (l i)) p (fun i => (f i).2.1)
  reel : Stitch P (reelM d c) (fun i => d.optPrism c (l i)) p (fun i => (f i).2.2)

abbrev Allowed (l : Label K) (p : ℝ) (W : Cmd F) :=
  Order d c soloPad (fun _ => l) p (fun _ => W)

abbrev Hemmed (l : Label K) (p : ℝ) (R : Report F) :=
  Hemline d c soloPad (fun _ => l) p (fun _ => R)

abbrev Ordered (l : Label K) (W : Cmd F) :=
  Allowed d c l d.tickCost W

end

namespace Cmd

/-- Equality restricted to the apertures. -/
structure Same (W V : Cmd F) : Prop where
  μ (θ) : Set.EqOn (W.μ θ) (V.μ θ) Yard
  β : Set.EqOn W.β V.β (d.booth.Ice d.ret)
  a : Set.EqOn W.a V.a (d.booth.Reel d.ret)
  q : W.q = V.q

structure Tiled (W : Cmd F) : Prop where
  μ (θ) : TilesOn d.booth.trueSpace Yard (W.μ θ)
  β : TilesOn d.booth.trueSpace (d.booth.Ice d.ret) W.β
  a : TilesOn d.booth.trueOpt (d.booth.Reel d.ret) W.a
  q : Tiles d.booth.trueOpt W.q

abbrev Lofty [SMul K F] (W : Cmd F) :=
  Lofted (d.booth.Reel d.ret) W.a

end Cmd

namespace Report

structure Same (R S : Report F) : Prop where
  yard (θ) : Set.EqOn (R.1 θ) (S.1 θ) Yard
  ice (θ) : Set.EqOn (R.2.1 θ) (S.2.1 θ) (d.booth.Ice d.ret)
  reel (θ) : Set.EqOn (R.2.2 θ) (S.2.2 θ) (d.booth.Reel d.ret)

/-- Zero off the apertures. -/
structure Neutral [Zero F] (R : Report F) : Prop where
  yard (θ x) : x ∉ Yard → R.1 θ x = 0
  ice (θ x) : x ∉ d.booth.Ice d.ret → R.2.1 θ x = 0
  reel (θ z) : z ∉ d.booth.Reel d.ret → R.2.2 θ z = 0

structure Tiled (R : Report F) : Prop where
  yard (θ) : Tiles d.booth.trueSpace (R.1 θ)
  ice (θ) : Tiles d.booth.trueSpace (R.2.1 θ)
  reel (θ) : Tiles d.booth.trueOpt (R.2.2 θ)

def Lofty [SMul K F] (R : Report F) : Prop :=
  ∀ θ, Lofted (d.booth.Reel d.ret) (R.2.2 θ)

end Report

/-! ## Equations -/

structure LawY (μ : Ang → KV 4 → Potential K) (y : Ang → KV 4 → Paint K) : Prop where
  skew (θ x) : x ∈ Yard → Drum.skew (y θ x) = y θ x
  wave (θ x) : x ∈ Yard → d.seed.drum.wave d.seed.ink (y θ) x = 0
  wall (θ x) : z x = 0 →
    d.seed.drum.CauchyAt d.seed.charge (d.seed.pot + μ θ) (y (double θ)) x

/-- The metric accompanying the collar field, spliced to the background. -/
def stencil (m : Ang → KV 4 → Sq 4 K) (θ : Ang) (x : KV 4) :=
  d.g x + yardCurtain x • (m θ x - d.g x)

open scoped Matrix

/-- Off the mean, constrain the metric error (relative to stencil). -/
def Gauge (U : Set (KV 4)) (v : Ang → KV 4 → Sq 4 K) : Prop :=
  ∀ s : Signal, s ≠ .low → ∀ θ, ∀ x ∈ U,
    sectionOf s v θ x *ᵥ d.stem s x = 0

/-- Off the mean, constrain the Einstein error. Keep ξ with mean zero.
The symmetrization is the sum (not normalized). -/
structure Sliced (U : Set (KV 4))
    (E : Ang → KV 4 → Sq 4 K) (ξ : Ang → KV 4 → KV 4) : Prop where
  zero : ∀ x ∈ U, average ξ x = 0
  jump : ∀ s : Signal, s ≠ .low → ∀ θ, ∀ x ∈ U,
    sectionOf s E θ x + EE.sym (d.g x *ᵥ d.stem s x) (sectionOf s ξ θ x) = 0

/-- Exact through a foam of width h. -/
structure Through (h : K) (R : Report K) : Prop where
  g : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam h → R.g θ x = R.m θ x
  E : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam h → R.E θ x = 0
  ξ : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam h → R.ξ θ x = 0

structure Laws (W : Cmd K) (R : Report K) : Prop where
  collar : LawY d W.μ R.y
  fabric : ∀ θ, ∀ x ∈ Yard, R.m θ x = d.seed.drum.fabric (R.y θ) x
  symm : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, (R.g θ x).IsSymm
  ein : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, R.E θ x = WAction.B omega (R.g θ) x
  avg_g : ∀ x ∈ d.booth.Ice d.ret, average (R.g - stencil d R.m) x = W.β x
  gauge : Gauge d (d.booth.Ice d.ret) (R.g - stencil d R.m)
  sliced : Sliced d (d.booth.Ice d.ret) R.E R.ξ
  through : Through d (1/4) R
  avg_a : ∀ z ∈ d.booth.Reel d.ret, average R.a z = d.seed.a z + W.a z
  opt : ∀ θ, ∀ z ∈ d.booth.Reel d.ret,
    R.O θ z = d.booth.kl (R.g θ) (R.a θ) (clean (d.seed.loft + W.q)) z
  soft : ∀ θ, ∀ z ∈ d.booth.Reel d.ret, R.O θ z = average R.O z

structure Small (R : Report K) : Prop where
  y : ∀ θ, ∀ x ∈ Yard, Price (d.tickCost/2) (R.y θ x - d.y x)
  g : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, Price (d.tickCost/2) (R.g θ x - d.g x)
  a : ∀ θ, ∀ z ∈ d.booth.Reel d.ret, Price (d.tickCost/2) (R.a θ z - d.seed.a z)

structure Receipt (l : Label K) (W : Cmd K) (R : Report K) : Prop extends Laws d W R where
  small : Small d R
  hem : Hemmed d c l 0 R

end Respond
end

section
namespace Day

open ZoomCalc Bell Respond
variable [Zoom]

open Classical in
omit [Zoom] in
irreducible_def act (d : Day) (c : Concert) (l : Label K) (W : Cmd K) : Report K :=
  if h : ∃ R, Receipt d c l W R ∧ R.Neutral d then h.choose else 0

theorem act_neutral (d : Day) (c : Concert) (l : Label K) (W : Cmd K) :
    (d.act c l W).Neutral d := by
  rw [act]
  split
  · rename_i h
    exact h.choose_spec.2
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Day
end

namespace Respond

open ZoomCalc Profile Bell
open scoped FastAdd

variable [Zoom] {F : Type}
variable {I I₀ : Type} [Reps I I₀]

/-! ## Claims on the response -/

variable (d : Day) (c : Concert) (l : Label K)

structure Returns (W : Cmd K) (R : Report K) : Prop extends Receipt d c l W R where
  ein_symm : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, (R.E θ x).IsSymm
  bianchi : ∀ θ, ∀ x ∈ d.booth.Sea d.ret, resDiv omega (R.g θ) (R.E θ) x = 0
  deeper {h} : h ∈ Set.Icc (1/4) 1 →
    (∀ x ∈ d.booth.Ice d.ret, x ∈ Foam h → W.β x = 0) → Through d h R
  tiled : W.Tiled d → R.Tiled d
  lofty : W.Lofty d → R.Lofty d

/-- At the zero command. Other fields are determined by the laws. -/
structure Nominal (R : Report K) : Prop where
  y : ∀ θ, ∀ x ∈ Yard, R.y θ x = d.y x
  m : ∀ θ, ∀ x ∈ Yard, R.m θ x = d.g x
  g : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, R.g θ x = d.g x
  ξ : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, R.ξ θ x = 0
  a : ∀ θ, ∀ z ∈ d.booth.Reel d.ret, R.a θ z = d.seed.a z

def Cmd.Soft (W : Cmd F) :=
  ∀ θ, ∀ x ∈ Yard, W.μ θ x = W.μ 0 x

/-- At a soft command. -/
structure Gentle (W : Cmd K) (R : Report K) : Prop where
  invariant (h) : R.shift h = R
  g : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, R.g θ x = stencil d R.m θ x + W.β x
  ξ (θ) : R.ξ θ = 0
  a : ∀ θ, ∀ z ∈ d.booth.Reel d.ret, R.a θ z = d.seed.a z + W.a z

structure Spin (h : Ang) : Prop where
  diag : double h = h
  clk : (∀ p, Profile.clk p h = 0) ∨ c.broad = true

structure NearMetric (U : Set (KV 4)) (g : Ang → KV 4 → Sq 4 K) : Prop where
  pat : Pat (Mesh.wall c.rate U) (d.stagePrism c l) 0 g
  symm : ∀ θ, ∀ x ∈ U, (g θ x).IsSymm
  near : ∀ θ, ∀ x ∈ U, Price (d.tickCost/2) (g θ x - d.g x)

structure MetricKernelData
    (g v : Ang → KV 4 → Sq 4 K) (ξ : Ang → KV 4 → KV 4) (p : ℝ) : Prop where
  base : NearMetric d c l (d.booth.Ice d.ret) g
  pat_v : Pat (iceM d c) (d.stagePrism c l) p v
  pat_ξ : Pat (iceM d c) (d.stagePrism c l) p ξ
  symm : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, (v θ x).IsSymm
  mean : ∀ x ∈ d.booth.Ice d.ret, average v x = 0
  foam : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam (1/4) → v θ x = 0 ∧ ξ θ x = 0
  gauge : Gauge d (d.booth.Ice d.ret) v
  sliced : Sliced d (d.booth.Ice d.ret)
    (fun θ x => difZ (fun r => WAction.B omega r x) (g θ) (v θ)) ξ

structure OptKernelData (g : Ang → KV 4 → Sq 4 K) (q : TS K → K)
    (a v : Ang → TS K → K) (p : ℝ) : Prop where
  base : NearMetric d c l (d.booth.Ice d.ret) g
  loft : Fringe (loftM c).pad d.tickCost q
  pat : Pat (reelM d c) (d.optPrism c l) 0 a
  near : ∀ θ, ∀ z ∈ d.booth.Reel d.ret, Price (d.tickCost/2) (a θ z - d.seed.a z)
  pat_v : Pat (reelM d c) (d.optPrism c l) p v
  mean : ∀ z ∈ d.booth.Reel d.ret, average v z = 0
  soft : ∃ O : TS K → K, ∀ θ, ∀ z ∈ d.booth.Reel d.ret,
    difZ (fun r => d.booth.kl (g θ) r (clean (d.seed.loft + q)) z) (a θ) (v θ) = O z

structure SliceData (U : Set (KV 4)) (g E : Ang → KV 4 → Sq 4 K)
    (ξ : Ang → KV 4 → KV 4) (p q : ℝ) : Prop where
  base : NearMetric d c l U g
  pat_E : Pat (Mesh.wall c.rate U) (d.stagePrism c l) q E
  pat_ξ : Pat (Mesh.wall c.rate U) (d.stagePrism c l) q ξ
  symm : ∀ θ, ∀ x ∈ U, (E θ x).IsSymm
  sliced : Sliced d U E ξ
  mean : ∀ x ∈ U, Price p (average E x)
  drain : ∀ θ, ∀ x ∈ U, Price p (resDiv omega (g θ) (E θ) x)

/-- Package of conclusions for one dictionary. -/
structure Works : Prop where
  reply {W} : Ordered d c l W → Returns d c l W (d.act c l W)
  unique {W R} : Ordered d c l W → Receipt d c l W R →
    R.Same d (d.act c l W)
  zero : Nominal d (d.act c l 0)
  shift {W h} : Ordered d c l W → Spin c h →
    d.act c l (W.shift h) = (d.act c l W).shift h
  congr {W V} : Ordered d c l W → W.Same d V →
    d.act c l W = d.act c l V
  auton {W V} : Ordered d c l W → Ordered d c l V →
    (∀ θ, Set.EqOn (W.μ θ) (V.μ θ) Yard) →
    (d.act c l W).1 = (d.act c l V).1 ∧
    (Set.EqOn W.β V.β (d.booth.Ice d.ret) →
      (d.act c l W).2.1 = (d.act c l V).2.1)
  soft {W} : Ordered d c l W → W.Soft → Gentle d W (d.act c l W)
  metric_kernel {g v ξ p} : MetricKernelData d c l g v ξ p →
    ∀ θ, ∀ x ∈ d.booth.Ice d.ret, v θ x = 0 ∧ ξ θ x = 0
  opt_kernel {g q a v p} : OptKernelData d c l g q a v p →
    ∀ θ, ∀ z ∈ d.booth.Reel d.ret, v θ z = 0
  slice {e g E ξ p q} : e ∈ Set.Icc d.ret 1 →
    SliceData d c l (d.booth.Sea e) g E ξ p q →
    ∀ θ, ∀ x ∈ d.booth.Sea e, Price (p - d.tickCost) (E θ x) ∧
      Price (p - d.tickCost) (ξ θ x)

class Theory : Prop where
  works : ∀ [Zoom] {d : Day} {c l},
    d.Sound → 10^200 ≤ d.k → d.Valid c l → Works d c l
  joint : ∀ [Zoom] {d : Day} {I I₀ : Type} [Reps I I₀] {P : Pad I} {c l W},
    d.Sound → 10^200 ≤ d.k → d.Visible c P l → Order d c P l d.tickCost W →
    Hemline d c P l 0 (fun i => d.act c (l i) (W i))

/-! ## Calculus of the data and report spaces -/

variable {d c l} {p q : ℝ} {P : Pad I} {L : I → Label K}
variable {J J₀ : Type} [Reps J J₀] {Q : Pad J}

namespace Report

theorem ext {R S : Report F}
    (h : R.1 = S.1) (i : R.2.1 = S.2.1) (j : R.2.2 = S.2.2) :
    R = S :=
  Prod.ext h (Prod.ext i j)

namespace Neutral

variable {R S : Report F}

theorem eq [Zero F] (h : R.Neutral d) (k : S.Neutral d) (e : R.Same d S) : R = S := by
  classical
  apply ext <;> funext θ x
  · exact if a : x ∈ Yard then e.yard θ a else by rw [h.yard θ _ a, k.yard θ _ a]
  · exact if a : x ∈ _ then e.ice θ a else by rw [h.ice θ _ a, k.ice θ _ a]
  · exact if a : x ∈ _ then e.reel θ a else by rw [h.reel θ _ a, k.reel θ _ a]

theorem zero [Zero F] : Neutral d (0 : Report F) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable [AddCommGroup F]

theorem add (h : R.Neutral d) (k : S.Neutral d) : (R + S).Neutral d :=
  let t {A : Type} [AddCommGroup A] {x y : A} (a : x = 0) (b : y = 0) : x+y = 0 := by
    rw [a,b,add_zero]
  ⟨fun θ _ a => t (h.yard θ _ a) (k.yard θ _ a),
   fun θ _ a => t (h.ice θ _ a) (k.ice θ _ a),
   fun θ _ a => t (h.reel θ _ a) (k.reel θ _ a)⟩

theorem smul (h : R.Neutral d) {S : Type} [Semiring S] [Module S F] (s : S) :
    (s • R).Neutral d :=
  ⟨fun θ _ a => smul_eq_zero_of_right s (h.yard θ _ a),
   fun θ _ a => smul_eq_zero_of_right s (h.ice θ _ a),
   fun θ _ a => smul_eq_zero_of_right s (h.reel θ _ a)⟩

def space (S : Type) [Semiring S] [Module S F] (d : Day) : Submodule S (Report F) where
  carrier := {r | Neutral d r}
  zero_mem' := zero
  add_mem' := add
  smul_mem' s _ h := smul h s

theorem neg (h : R.Neutral d) : (-R).Neutral d :=
  by simpa using h.smul (-1:ℤ)

theorem sub (h : R.Neutral d) (k : S.Neutral d) : (R - S).Neutral d :=
  by rw [sub_eq_add_neg]; exact h.add k.neg

variable {V : Report KC}

theorem re (h : V.Neutral d) : (Tint.re V).Neutral d :=
  ⟨fun θ _ a => (congrArg Tint.re (h.yard θ _ a)).trans Tint.re_zero,
   fun θ _ a => (congrArg Tint.re (h.ice θ _ a)).trans Tint.re_zero,
   fun θ _ a => (congrArg Tint.re (h.reel θ _ a)).trans Tint.re_zero⟩

theorem im (h : V.Neutral d) : (Tint.im V).Neutral d :=
  ⟨fun θ _ a => (congrArg Tint.im (h.yard θ _ a)).trans Tint.im_zero,
   fun θ _ a => (congrArg Tint.im (h.ice θ _ a)).trans Tint.im_zero,
   fun θ _ a => (congrArg Tint.im (h.reel θ _ a)).trans Tint.im_zero⟩

theorem of_parts (h : (Tint.re V).Neutral d) (k : (Tint.im V).Neutral d) :
    V.Neutral d := by
  constructor <;> intro θ x hx <;> apply Tint.ext <;> simp only [Tint.re_zero, Tint.im_zero]
  · exact h.yard θ _ hx
  · exact k.yard θ _ hx
  · exact h.ice θ _ hx
  · exact k.ice θ _ hx
  · exact h.reel θ _ hx
  · exact k.reel θ _ hx

theorem limit [Prices F] [PriceGroup F]
    (h : ∀ q, ∃ S : Report F, S.Neutral d ∧ Price q (S - R)) : R.Neutral d := by
  constructor <;> intro θ x hx <;> symm <;> apply eq_of_price <;> intro q <;>
    obtain ⟨S, t, w⟩ := h q
  · rw [← t.yard θ x hx]; exact w.1 θ x
  · rw [← t.ice θ x hx]; exact w.2.1 θ x
  · rw [← t.reel θ x hx]; exact w.2.2 θ x

end Neutral
end Report

theorem Works.eq {W R} (h : Works d c l) (w : Ordered d c l W)
    (r : Receipt d c l W R) (n : R.Neutral d) : R = d.act c l W :=
  n.eq (d.act_neutral ..) (h.unique w r)

/-- Dictionary compatibility, in a form that requires separate verification
of profile inclusion. -/
theorem Works.compat {c' l' W} (h : Works d c l) (h' : Works d c' l')
    (w : Ordered d c l W) (w' : Ordered d c' l' W)
    (m : Hemmed d c' l' 0 (d.act c l W)) :
    d.act c l W = d.act c' l' W :=
  h'.eq w' { (h.reply w).toReceipt with hem := m } (d.act_neutral ..)

variable {F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Reps F F₀]

namespace Order

variable {W V : I → Cmd F}

theorem mono (h : Order d c P L p W) (e : q ≤ p) :
    Order d c P L q W :=
  ⟨h.μ.mono e, h.β.mono e, h.a.mono e, h.q.mono e, h.symm, h.foam⟩

theorem congr (h : Order d c P L p W)
    (e : ∀ i ∈ P.s, (W i).Same d (V i)) : Order d c P L p V :=
  ⟨h.μ.congr (fun i a θ _ b => (e i a).μ θ b),
   h.β.congr (fun _ a => (e _ a.1).β a.2),
   h.a.congr (fun _ a => (e _ a.1).a a.2),
   h.q.congr (fun _ a => congrFun (e _ a.1).q _),
   fun i a _ b => (e i a).β b ▸ h.symm i a _ b,
   fun i a _ b => (e i a).β b ▸ h.foam i a _ b⟩

theorem reindex (h : Order d c P L p W) {j} (k : Q.Map P j) :
    Order d c Q (fun i => L (j i)) p (fun i => W (j i)) :=
  ⟨h.μ.reindex k,
   h.β.comp (.pair (k.comp .left) .right),
   h.a.comp (.pair (k.comp .left) .right),
   h.q.comp (.pair (k.comp .left) .right),
   fun _ a => h.symm _ (k.maps a),
   fun _ a => h.foam _ (k.maps a)⟩

theorem at_param (h : Order d c P L p W) {i} (hi : i ∈ P.s) :
    Allowed d c (L i) p (W i) :=
  h.reindex (.const hi)

theorem family {X : Cmd F} (h : Allowed d c l p X) :
    Order d c P (fun _ => l) p (fun _ => X) :=
  h.reindex (.const (b := 0) trivial)

variable [Cart F]

theorem zero : Order d c P L p (fun _ => (0:Cmd F)) :=
  ⟨.zero,.zero,.zero,.zero, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

variable [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

theorem add (h : Order d c P L p W) (k : Order d c P L p V) :
    Order d c P L p (fun i => W i + V i) :=
  ⟨h.μ.add k.μ, h.β.add k.β, h.a.add k.a, h.q.add k.q,
   fun _ t _ u => (h.symm _ t _ u).add (k.symm _ t _ u),
   fun _ t _ u v => (congrArg₂ (·+·) (h.foam _ t _ u v) (k.foam _ t _ u v)).trans (add_zero _)⟩

theorem neg (h : Order d c P L p W) : Order d c P L p (fun i => -W i) :=
  ⟨h.μ.neg, h.β.neg, h.a.neg, h.q.neg, fun _ t _ u => (h.symm _ t _ u).neg,
   fun _ t _ u v => neg_eq_zero.mpr (h.foam _ t _ u v)⟩

theorem sub (h : Order d c P L p W) (k : Order d c P L p V) :
    Order d c P L p (fun i => W i - V i) := by
  simp_rw [sub_eq_add_neg]
  exact h.add k.neg

variable [Profile.Theory] {C C₀ : Type} [Ring C] [Module K C] [Prices C] [Arcs C]
  [Cart C] [Reps C C₀] [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
  [Module C F] [IsScalarTower K C F] [SMulCommClass K C F] [PriceSMul C F]

theorem smulFam (h : Order d c P L p W) {a : I → C} (k : Fringe P q a) :
    Order d c P L (q+p) (fun i => a i • W i) :=
  ⟨(Stitch.soft (f := fun i _ => a i) (k.comp .left)).smul h.μ,
   (k.comp .left).smul h.β, (k.comp .left).smul h.a, (k.comp .left).smul h.q,
   fun i t _ u => (h.symm _ t _ u).smul (a i),
   fun i t _ u v => smul_eq_zero_of_right (a i) (h.foam _ t _ u v)⟩

include C₀ in
theorem smul (h : Order d c P L p W) {a : C} (k : Price q a) :
    Order d c P L (q+p) (fun i => a • W i) :=
  h.smulFam (.const k)

end Order

theorem Spin.can {h} (e : Spin c h) :
    (d.stagePrism c l).CanShift h := by
  intro p m t
  rcases e.clk with z|b
  · rw [z, add_zero]
  · change _ ∈ d.keyMask c l p m ↔ _ ∈ d.keyMask c l p m
    simp only [Day.keyMask, Set.mem_ofPred_eq, b, true_or, and_true]

theorem Order.shift [Profile.Theory] [Cart F] [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]
    {W : I → Cmd F} (h : Order d c P L p W)
    (s : Sound P (yardM c) (fun i => d.wallPrism c (L i))) {a} (e : Spin c a) :
    Order d c P L p (fun i => (W i).shift a) :=
  ⟨h.μ.translate s (.const trivial) (fun _ _ => e.can), h.β, h.a, h.q, h.symm, h.foam⟩

namespace Hemline

variable {W V : I → Report F}

theorem mono (h : Hemline d c P L p W) (e : q ≤ p) :
    Hemline d c P L q W :=
  ⟨h.yard.mono e, h.ice.mono e, h.reel.mono e⟩

theorem congr (h : Hemline d c P L p W)
    (e : ∀ i ∈ P.s, (W i).Same d (V i)) : Hemline d c P L p V :=
  ⟨h.yard.congr (fun i a θ _ b => (e i a).yard θ b),
   h.ice.congr (fun i a θ _ b => (e i a).ice θ b),
   h.reel.congr (fun i a θ _ b => (e i a).reel θ b)⟩

theorem reindex (h : Hemline d c P L p W) {j} (k : Q.Map P j) :
    Hemline d c Q (fun i => L (j i)) p (fun i => W (j i)) :=
  ⟨h.yard.reindex k, h.ice.reindex k, h.reel.reindex k⟩

theorem at_param (h : Hemline d c P L p W) {i} (hi : i ∈ P.s) :
    Hemmed d c (L i) p (W i) :=
  h.reindex (.const hi)

theorem family {R : Report F} (h : Hemmed d c l p R) :
    Hemline d c P (fun _ => l) p (fun _ => R) :=
  h.reindex (.const (b := 0) trivial)

theorem reprice (h : Hemline d c P L p W) (k : ∀ i ∈ P.s, Price q (W i)) :
    Hemline d c P L q W :=
  ⟨h.yard.reprice (fun i a _ _ _ => (k i a).1 _ _),
   h.ice.reprice (fun i a _ _ _ => (k i a).2.1 _ _),
   h.reel.reprice (fun i a _ _ _ => (k i a).2.2 _ _)⟩

variable [Cart F]

theorem price {R : Report F} (h : Hemmed d c l p R) (n : R.Neutral d) : Price p R := by
  refine ⟨fun θ x => ?_, fun θ x => ?_, fun θ x => ?_⟩
  · by_cases a : x ∈ Yard
    · exact h.yard.price 0 trivial _ _ a
    · rw [n.yard θ _ a]; exact .zero
  · by_cases a : x ∈ d.booth.Ice d.ret
    · exact h.ice.price 0 trivial _ _ a
    · rw [n.ice θ _ a]; exact .zero
  · by_cases a : x ∈ d.booth.Reel d.ret
    · exact h.reel.price 0 trivial _ _ a
    · rw [n.reel θ _ a]; exact .zero

theorem zero : Hemline d c P L p (fun _ => (0 : Report F)) :=
  ⟨.zero,.zero,.zero⟩

variable [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

theorem add (h : Hemline d c P L p W) (k : Hemline d c P L p V) :
    Hemline d c P L p (fun i => W i + V i) :=
  ⟨h.yard.add k.yard, h.ice.add k.ice, h.reel.add k.reel⟩

theorem neg (h : Hemline d c P L p W) : Hemline d c P L p (fun i => -W i) :=
  ⟨h.yard.neg, h.ice.neg, h.reel.neg⟩

theorem sub (h : Hemline d c P L p W) (k : Hemline d c P L p V) :
    Hemline d c P L p (fun i => W i - V i) := by
  simp_rw [sub_eq_add_neg]
  exact h.add k.neg

variable [Profile.Theory] {C C₀ : Type} [Ring C] [Module K C] [Prices C] [Arcs C]
  [Cart C] [Reps C C₀] [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
  [Module C F] [IsScalarTower K C F] [SMulCommClass K C F] [PriceSMul C F]

theorem smulFam (h : Hemline d c P L p W) {a : I → C} (k : Fringe P q a) :
    Hemline d c P L (q+p) (fun i => a i • W i) :=
  ⟨(Stitch.soft (f := fun i _ => a i) (k.comp .left)).smul h.yard,
   (Stitch.soft (f := fun i _ => a i) (k.comp .left)).smul h.ice,
   (Stitch.soft (f := fun i _ => a i) (k.comp .left)).smul h.reel⟩

include C₀ in
theorem smul (h : Hemline d c P L p W) {a : C} (k : Price q a) :
    Hemline d c P L (q+p) (fun i => a • W i) :=
  h.smulFam (.const k)

theorem limit (h : ∀ q, ∃ V, Hemline d c P L p V ∧ ∀ i ∈ P.s, Price q (V i - W i)) :
    Hemline d c P L p W := by
  constructor <;> apply Stitch.limit <;> intro q
  all_goals obtain ⟨V,t,k⟩ := h q
  · exact ⟨_, t.yard, fun i a _ _ _ => (k i a).1 _ _⟩
  · exact ⟨_, t.ice, fun i a _ _ _ => (k i a).2.1 _ _⟩
  · exact ⟨_, t.reel, fun i a _ _ _ => (k i a).2.2 _ _⟩

end Hemline

/-! ## Real and imaginary parts -/

section
variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
    [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
    {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    [Tint Z B] [Tint.Plus Z B] [Tint.Via K Z B] [Tint.Priced Z B]

theorem fringe_parts {f : I → Z} :
    Fringe P p f ↔ Fringe P p (fun i => Tint.re (f i)) ∧ Fringe P p (fun i => Tint.im (f i)) := by
  constructor
  · intro h
    have t := h.linearMap (Tint.axes K Z).toLinearMap (fun _ => Tint.price_iff.mp)
    exact ⟨t.fst, t.snd⟩
  · rintro ⟨x,y⟩
    refine ((x.pair y).linearMap (Tint.axes K Z).symm.toLinearMap ?_).congr
      (fun i _ => (Tint.axes K Z).symm_apply_apply (f i))
    intro v h
    apply (Tint.price_iff (A := B)).mpr
    change Price _ ((Tint.axes K Z) ((Tint.axes K Z).symm v))
    rwa [LinearEquiv.apply_symm_apply]

theorem stitch_parts {X X₀ : Type} [Reps X X₀] [Arcs X] {M : Mesh X}
    {a : I → Profile.Prism X} {f : I → Ang → X → Z} :
    Stitch P M a p f ↔
      Stitch P M a p (fun i θ x => Tint.re (f i θ x)) ∧
      Stitch P M a p (fun i θ x => Tint.im (f i θ x)) := by
  constructor
  · intro h
    have t := h.linearMap (Tint.axes K Z).toLinearMap (fun _ => Tint.price_iff.mp)
    exact ⟨t.fst, t.snd⟩
  · rintro ⟨x,y⟩
    refine ((x.pair y).linearMap (Tint.axes K Z).symm.toLinearMap ?_).congr
      (fun _ _ _ _ _ => (Tint.axes K Z).symm_apply_apply _)
    intro v h
    apply (Tint.price_iff (A := B)).mpr
    change Price _ ((Tint.axes K Z) ((Tint.axes K Z).symm v))
    rwa [LinearEquiv.apply_symm_apply]

end

namespace Hemline

variable {W : I → Report KC}

theorem parts : Hemline d c P L p W ↔
    Hemline d c P L p (fun i => Tint.re (W i)) ∧
    Hemline d c P L p (fun i => Tint.im (W i)) :=
  ⟨fun h =>
     ⟨⟨(stitch_parts.mp h.yard).1, (stitch_parts.mp h.ice).1, (stitch_parts.mp h.reel).1⟩,
      ⟨(stitch_parts.mp h.yard).2, (stitch_parts.mp h.ice).2, (stitch_parts.mp h.reel).2⟩⟩,
   fun ⟨r,s⟩ =>
     ⟨stitch_parts.mpr ⟨r.yard,s.yard⟩,
      stitch_parts.mpr ⟨r.ice,s.ice⟩,
      stitch_parts.mpr ⟨r.reel,s.reel⟩⟩⟩

theorem re (h : Hemline d c P L p W) :
    Hemline d c P L p (fun i => Tint.re (W i)) :=
  (parts.mp h).1

theorem im (h : Hemline d c P L p W) :
    Hemline d c P L p (fun i => Tint.im (W i)) :=
  (parts.mp h).2

theorem of_parts (r : Hemline d c P L p (fun i => Tint.re (W i)))
    (s : Hemline d c P L p (fun i => Tint.im (W i))) :
    Hemline d c P L p W :=
  parts.mpr ⟨r,s⟩

theorem pack {R S : I → Report K} (r : Hemline d c P L p R)
    (s : Hemline d c P L p S) :
    Hemline d c P L p (fun i => (Tint.pack (R i) (S i) : Report KC)) := by
  apply of_parts <;> simp only [Tint.re_pack, Tint.im_pack]
  · exact r
  · exact s

end Hemline

namespace Order

variable {W : I → Cmd KC}

theorem parts : Order d c P L p W ↔
    Order d c P L p (fun i => Tint.re (W i)) ∧
    Order d c P L p (fun i => Tint.im (W i)) :=
  ⟨fun h =>
     ⟨⟨(stitch_parts.mp h.μ).1, (fringe_parts.mp h.β).1,
       (fringe_parts.mp h.a).1, (fringe_parts.mp h.q).1,
       fun _ a _ b => congrArg Tint.re (h.symm _ a _ b),
       fun _ a _ b v => (congrArg Tint.re (h.foam _ a _ b v)).trans Tint.re_zero⟩,
      ⟨(stitch_parts.mp h.μ).2, (fringe_parts.mp h.β).2,
       (fringe_parts.mp h.a).2, (fringe_parts.mp h.q).2,
       fun _ a _ b => congrArg Tint.im (h.symm _ a _ b),
       fun _ a _ b v => (congrArg Tint.im (h.foam _ a _ b v)).trans Tint.im_zero⟩⟩,
   fun ⟨r,s⟩ =>
     ⟨stitch_parts.mpr ⟨r.μ,s.μ⟩,
      fringe_parts.mpr ⟨r.β,s.β⟩, fringe_parts.mpr ⟨r.a,s.a⟩, fringe_parts.mpr ⟨r.q,s.q⟩,
      fun _ a _ b => Tint.ext (r.symm _ a _ b) (s.symm _ a _ b),
      fun _ a _ b v =>
       Tint.ext (by rw [Tint.re_zero]; exact r.foam _ a _ b v)
         (by rw [Tint.im_zero]; exact s.foam _ a _ b v)⟩⟩

theorem re (h : Order d c P L p W) : Order d c P L p (fun i => Tint.re (W i)) :=
  (parts.mp h).1

theorem im (h : Order d c P L p W) : Order d c P L p (fun i => Tint.im (W i)) :=
  (parts.mp h).2

theorem of_parts (r : Order d c P L p (fun i => Tint.re (W i)))
    (s : Order d c P L p (fun i => Tint.im (W i))) :
    Order d c P L p W :=
  parts.mpr ⟨r,s⟩

theorem pack {R S : I → Cmd K} (r : Order d c P L p R)
    (s : Order d c P L p S) :
    Order d c P L p (fun i => (Tint.pack (R i) (S i) : Cmd KC)) := by
  apply of_parts <;> simp only [Tint.re_pack, Tint.im_pack]
  · exact r
  · exact s

end Order

end Respond

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
