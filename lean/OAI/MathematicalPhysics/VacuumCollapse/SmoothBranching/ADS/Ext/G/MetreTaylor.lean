module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.MetreDefinitions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Wired

/-!
# Taylor analysis of the response

Commands form a graded space (`Day.scale`). On it the response
admits the calculus of `Canvas` and `Scroll`. The response is neutral
off the working apertures; hence we have estimates uniformly and
can differentiate with values in the **whole** report space, without
any prior evaluation of the report.

The iterated variations are regularity-preserving even for families
of commands and directions. This follows via slopes: using the
uniform estimates along lines from canvas calculus, and closedness
of profile regularity conditions.

Usage:

* Open `ZoomCalc Respond Profile Bell Metre`. Suggested instance scopes:
  `open scoped FastAdd Metre.Quick`. If not using these, may
  need to increase `synthInstance.maxSize`.
* Use `[Profile.Theory] [Respond.Theory] [ArcTheory]` for the full
  API. Given `h : d.Sound`, `hk : 10^200 ≤ d.k`, `hl : d.Valid c l`.
* `h.act_scroll hk hl`: Scroll (hence Canvas) for the response,
  with output in `d.roll c l`.
* `h.skein` and `h.skein_v1`, `v2`, `v3` (also `d1`, `d2`, `d3`):
  response and variations on a family of inputs. To use with a fixed
  input, pass `hl.visible` and hypotheses in `Allowed`; obtain
  `Spun` (giving `.price`, `.off`, `.roll`, i.e. on a single response).
* `Metre.Switch`, in particular `Inclusion`: use `.v1`, `.v2`, `.v3`
  to transport between dictionaries.
* Likewise on `h.relay_tiled hk hl`, `h.relay_lofty`, `h.relay_muffled`:
  preservation of various constraints on inputs under variation.
* `h.v1_expand`, etc.: grid expansion under
  `[IntegrationTheory] [GenericTheory]` as well.
* In all of these, for an oriented direction with `h : Allowed ...`
  one can use `h.pigment` for membership in `d.palette c l`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section

open ZoomCalc Respond Profile Bell
open scoped FastAdd

variable [Zoom]
variable {I I₀ : Type} [Reps I I₀] {P : Pad I}
variable {d : Day} {c : Concert} {l : Label K} {L : I → Label K} {p q r : ℝ}

namespace Metre

/-! Optional typeclass shortcuts for the rather large report and command
spaces. Use when the field has its standard coherent algebraic structures;
in particular we prefer paths through `AddCommGroup` and `Module`. -/

namespace Quick
set_option synthInstance.maxSize 512

section
variable {F : Type}

@[reducible] scoped instance [Prices F] : Prices (Report F) := inferInstance
@[reducible] scoped instance [Arcs F] : Arcs (Report F) := inferInstance

variable [AddCommGroup F] {R : Type} [Semiring R]

@[reducible] scoped instance reportGroup : AddCommGroup (Report F) := inferInstance
@[reducible] scoped instance : AddCommMonoid (Report F) := reportGroup.toAddCommMonoid
@[reducible] scoped instance : Zero (Report F) := reportGroup.toZero
@[reducible] scoped instance : Add (Report F) := reportGroup.toAdd
@[reducible] scoped instance : Sub (Report F) := reportGroup.toSub
@[reducible] scoped instance : Neg (Report F) := reportGroup.toNeg
@[reducible] scoped instance reportModule [Module R F] : Module R (Report F) := inferInstance
@[reducible] scoped instance [Module R F] : SMul R (Report F) := reportModule.toSMul

variable [Prices F]

scoped instance [Module R F] [Prices R] [PriceSMul R F] : PriceSMul R (Report F) := inferInstance
scoped instance [PriceGroup F] : PriceGroup (Report F) := inferInstance
@[reducible] scoped instance [Module K F] [Batched F] : Batched (Report F) := inferInstance

scoped instance [PriceGroup F] [PriceComplete F] : PriceComplete (Report F) := inferInstance
scoped instance : Tested (Report K) := inferInstance

end

section
variable {F : Type}

@[reducible] scoped instance [Prices F] : Prices (Cmd F) := inferInstance
@[reducible] scoped instance [Arcs F] : Arcs (Cmd F) := inferInstance

variable [AddCommGroup F] {R : Type} [Semiring R]

@[reducible] scoped instance cmdGroup : AddCommGroup (Cmd F) := inferInstance
@[reducible] scoped instance : AddCommMonoid (Cmd F) := cmdGroup.toAddCommMonoid
@[reducible] scoped instance : Zero (Cmd F) := cmdGroup.toZero
@[reducible] scoped instance : Add (Cmd F) := cmdGroup.toAdd
@[reducible] scoped instance : Sub (Cmd F) := cmdGroup.toSub
@[reducible] scoped instance : Neg (Cmd F) := cmdGroup.toNeg
@[reducible] scoped instance cmdModule [Module R F] : Module R (Cmd F) := inferInstance
@[reducible] scoped instance [Module R F] : SMul R (Cmd F) := cmdModule.toSMul

variable [Prices F]

scoped instance [PriceGroup F] : PriceGroup (Cmd F) := inferInstance
@[reducible] scoped instance [Module K F] [Batched F] : Batched (Cmd F) := inferInstance

end

scoped instance : Tint.Plus (Report KC) (Report K) := inferInstance
scoped instance : Tint.Turns (Report KC) (Report K) := inferInstance
scoped instance : Tint.Priced (Report KC) (Report K) := inferInstance
scoped instance : Vivid (Report KC) (Report K) := inferInstance
scoped instance : Tint.Plus (Cmd KC) (Cmd K) := inferInstance
scoped instance : Tint.Turns (Cmd KC) (Cmd K) := inferInstance
scoped instance : Tint.Priced (Cmd KC) (Cmd K) := inferInstance

end Quick
end Metre

open Metre
open scoped Metre.Quick

/-! ## Admissible variations -/

section
variable [Profile.Theory]

namespace Day

/-- Grading for the real commands. `.space` gives the allowed variations. -/
def scale (d : Day) (c : Concert) (l : Label K) : Scale (Cmd K) where
  fits := Allowed d c l
  zero := Order.zero
  sub := Order.sub
  mono := Order.mono
  smul e h := h.smul e

/-- Allowed oriented variations. -/
abbrev palette (d : Day) (c : Concert) (l : Label K) : Submodule KC (Cmd KC) :=
  pigment (d.scale c l).space

end Day

namespace Respond.Order

theorem fits {v : Cmd K} (h : Allowed d c l p v) : (d.scale c l).fits p v := h

theorem space {v : Cmd K} (h : Allowed d c l p v) : v ∈ (d.scale c l).space := ⟨p,h⟩

theorem pigment {v : Cmd KC} (h : Allowed d c l p v) : v ∈ d.palette c l :=
  ⟨h.re.space, h.im.space⟩

theorem of_pigment {v} (h : v ∈ d.palette c l) : ∃ p, Allowed d c l p v :=
  let ⟨⟨_, x⟩, _, y⟩ := h
  ⟨_, Order.of_parts (Order.mono x (min_le_left ..)) (Order.mono y (min_le_right ..))⟩

end Respond.Order
end

/-! ## Output regularity -/

namespace Metre

section
variable {F F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Reps F F₀]

/-- Regularity plus neutral off-aperture. -/
structure Skein (d : Day) (c : Concert) (P : Pad I) (L : I → Label K) (p : ℝ)
    (W : I → Report F) : Prop extends Hemline d c P L p W where
  neutral : ∀ i ∈ P.s, (W i).Neutral d

abbrev Spun (d : Day) (c : Concert) (l : Label K) (p : ℝ) (R : Report F) :=
  Skein d c soloPad (fun _ => l) p (fun _ => R)

namespace Skein

variable {W V : I → Report F} {R : Report F}

theorem mono (h : Skein d c P L p W) (e : q ≤ p) : Skein d c P L q W :=
  ⟨h.toHemline.mono e, h.neutral⟩

theorem reprice (h : Skein d c P L p W) (e : ∀ i ∈ P.s, Price q (W i)) :
    Skein d c P L q W :=
  ⟨h.toHemline.reprice e, h.neutral⟩

theorem congr (h : Skein d c P L p W) (e : ∀ i ∈ P.s, W i = V i) :
    Skein d c P L p V :=
  ⟨h.toHemline.congr (fun i a => e i a ▸ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩),
   fun i a => e i a ▸ h.neutral _ a⟩

theorem reindex {J J₀ : Type} [Reps J J₀] {Q : Pad J} {j}
    (h : Skein d c P L p W) (k : Q.Map P j) :
    Skein d c Q (fun i => L (j i)) p (fun i => W (j i)) :=
  ⟨h.toHemline.reindex k, fun _ a => h.neutral _ (k.maps a)⟩

theorem at_param (h : Skein d c P L p W) {i} (a : i ∈ P.s) : Spun d c (L i) p (W i) :=
  h.reindex (.const a)

theorem family (h : Spun d c l p R) : Skein d c P (fun _ => l) p (fun _ => R) :=
  h.reindex (.const (b := 0) trivial)

theorem off (h : Spun d c l p R) : R.Neutral d := h.neutral 0 trivial

variable [Cart F]

theorem price (h : Spun d c l p R) : Price p R := h.toHemline.price h.off

theorem zero : Skein d c P L p (fun _ => (0 : Report F)) := ⟨.zero, fun _ _ => .zero⟩

variable [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

theorem add (h : Skein d c P L p W) (k : Skein d c P L p V) :
    Skein d c P L p (fun i => W i + V i) :=
  ⟨h.toHemline.add k.toHemline, fun _ a => (h.neutral _ a).add (k.neutral _ a)⟩

theorem neg (h : Skein d c P L p W) :
    Skein d c P L p (fun i => -W i) :=
  ⟨h.toHemline.neg, fun _ a => (h.neutral _ a).neg⟩

theorem sub (h : Skein d c P L p W) (k : Skein d c P L p V) :
    Skein d c P L p (fun i => W i - V i) :=
  ⟨h.toHemline.sub k.toHemline, fun _ a => (h.neutral _ a).sub (k.neutral _ a)⟩

variable [Profile.Theory]

theorem limit (h : ∀ q, ∃ V, Skein d c P L p V ∧ ∀ i ∈ P.s, Price q (V i - W i)) :
    Skein d c P L p W where
  toHemline := .limit fun q =>
    let ⟨_,s,a⟩ := h q
    ⟨_,s.toHemline,a⟩
  neutral _ m := .limit fun q =>
    let ⟨_,s,a⟩ := h q
    ⟨_,s.neutral _ m,a _ m⟩

/-- Use approximants with no price control, given an estimate for
the target itself. -/
theorem complete (hp : ∀ i ∈ P.s, Price p (W i))
    (h : ∀ q, ∃ V a, Skein d c P L a V ∧ ∀ i ∈ P.s, Price q (V i - W i)) :
    Skein d c P L p W := by
  refine limit fun q => ?_
  obtain ⟨V, _, s, e⟩ := h (max p q)
  refine ⟨_, s.reprice (fun i a => ?_), fun _ a => (e _ a).mono (le_max_right ..)⟩
  simpa using ((e i a).mono (le_max_left ..)).add (hp i a)

variable {C C₀ : Type} [Ring C] [Module K C] [Prices C] [Arcs C]
  [Cart C] [Reps C C₀] [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
  [Module C F] [IsScalarTower K C F] [SMulCommClass K C F] [PriceSMul C F]

theorem smulFam (h : Skein d c P L p W) {a : I → C} (k : Fringe P q a) :
    Skein d c P L (q+p) (fun i => a i • W i) :=
  ⟨h.toHemline.smulFam k, fun _ m => (h.neutral _ m).smul _⟩

include C₀ in
theorem smul (h : Skein d c P L p W) {a : C} (k : Price q a) :
    Skein d c P L (q+p) (fun i => a • W i) :=
  h.smulFam (.const k)

end Skein
end

namespace Skein
variable {W : I → Report KC}

theorem re (h : Skein d c P L p W) : Skein d c P L p (fun i => Tint.re (W i)) :=
  ⟨h.toHemline.re, fun _ a => (h.neutral _ a).re⟩

theorem im (h : Skein d c P L p W) : Skein d c P L p (fun i => Tint.im (W i)) :=
  ⟨h.toHemline.im, fun _ a => (h.neutral _ a).im⟩

theorem of_parts (r : Skein d c P L p (fun i => Tint.re (W i)))
    (s : Skein d c P L p (fun i => Tint.im (W i))) : Skein d c P L p W :=
  ⟨r.toHemline.of_parts s.toHemline, fun _ a => .of_parts (r.neutral _ a) (s.neutral _ a)⟩

theorem pack {R S : I → Report K} (r : Skein d c P L p R)
    (s : Skein d c P L p S) :
    Skein d c P L p (fun i => (Tint.pack (R i) (S i) : Report KC)) := by
  apply of_parts <;> simp only [Tint.re_pack, Tint.im_pack]
  · exact r
  · exact s

end Skein
end Metre

namespace Day

variable [Profile.Theory]

/-- Output space. In particular, spatial-jet measurements can be
taken as microphones on this subspace. -/
def roll (d : Day) (c : Concert) (l : Label K) : Submodule K (Report K) where
  carrier := {R | R.Neutral d ∧ ∃ p, Hemmed d c l p R}
  zero_mem' := ⟨.zero,0,.zero⟩
  add_mem' := by
    rintro _ _ ⟨n,p,h⟩ ⟨m,q,k⟩
    exact ⟨n.add m, _, (h.mono (min_le_left ..)).add (k.mono (min_le_right ..))⟩
  smul_mem' := by
    rintro x _ ⟨n,p,h⟩
    obtain ⟨_,k⟩ := exists_price x
    exact ⟨n.smul _, _, h.smul k⟩

end Day

namespace Metre.Skein

variable [Profile.Theory] {R : Report K}

theorem roll (h : Spun d c l p R) : R ∈ d.roll c l :=
  ⟨h.off, _, h.toHemline⟩

theorem of_roll (h : R ∈ d.roll c l) : ∃ p, Spun d c l p R :=
  let ⟨n,_,k⟩ := h
  ⟨_,k,fun _ _ => n⟩

theorem of_price (h : R ∈ d.roll c l) (e : Price p R) : Spun d c l p R :=
  let ⟨_,k⟩ := of_roll h
  k.reprice fun _ _ => e

theorem solid_roll : Solid (d.roll c l) := by
  intro R hr
  obtain ⟨S,s,e⟩ := hr 0
  obtain ⟨p,h⟩ := of_roll s
  have pr : Price (min p 0) R := by
    simpa using (h.price.mono (min_le_left ..)).sub (e.mono (min_le_right ..))
  apply roll (p := min p 0)
  refine complete (fun _ _ => pr) fun q => ?_
  obtain ⟨_,m,w⟩ := hr q
  obtain ⟨_,k⟩ := of_roll m
  exact ⟨_,_,k,fun _ _ => w⟩

end Metre.Skein

/-! ## Canvas for one dictionary -/

namespace Metre.Skein
variable {X X₀ B B₀ : Type} [Reps X X₀] [Arcs X] [AddCommGroup B]
  [Module K B] [Prices B] [Arcs B] [PriceGroup B] [Reps B B₀]

/-- With one fixed prism, reading at a point needs no tuning assumption. -/
theorem point {M : Mesh X} {a : Profile.Prism X} {f : I → Ang → X → B}
    (h : Stitch P M (fun _ => a) p f)
    (n : ∀ i ∈ P.s, ∀ θ x, x ∉ M.s → f i θ x = 0) (θ x) :
    Fringe P p (fun i => f i θ x) := by
  by_cases m : x ∈ M.s
  · refine (h.strip.comp (.pair .id (.const (b := (a.attach x θ, x)) ⟨trivial,m⟩))).congr
      (fun i _ => ?_)
    change f i (a.off x (a.attach x θ)) x = _
    rw [Profile.Prism.off_attach]
  · exact Fringe.zero.congr fun i k => (n i k θ x m).symm

variable {R : I → Report K}

theorem arc (h : Skein d c P (fun _ => l) p R) {g} (e : P.Path g) :
    Arc (fun t => R (g t)) :=
  ⟨fun θ x => (point h.yard (fun _ i => (h.neutral _ i).yard) θ x).arc e,
   fun θ x => (point h.ice (fun _ i => (h.neutral _ i).ice) θ x).arc e,
   fun θ x => (point h.reel (fun _ i => (h.neutral _ i).reel) θ x).arc e⟩

end Metre.Skein

namespace Day.Sound

variable [Respond.Theory]
variable (h : d.Sound) (hk : 10^200 ≤ d.k)
include h hk

theorem skein (hl : d.Visible c P L) {w : I → Cmd K} (hw : Order d c P L d.tickCost w) :
    Skein d c P L 0 (fun i => d.act c (L i) (w i)) :=
  ⟨Respond.Theory.joint h hk hl hw, fun _ _ => act_neutral ..⟩

theorem spun (hl : d.Valid c l) {w : Cmd K} (hw : Ordered d c l w) :
    Spun d c l 0 (d.act c l w) :=
  h.skein hk hl.visible hw

theorem act_scroll [Profile.Theory] (hl : d.Valid c l) :
    Scroll (d.scale c l) d.tickCost 0 (d.act c l) (d.roll c l) where
  price hw := (h.spun hk hl hw).price
  arc := by
    intro w v hw hv
    let P := Pad.whole delta
    have t : Fringe P 0 (fun t => t) := ⟨.id, fun i => (mem_delta.mp i).price, fun e => e.plot⟩
    have k : Order d c P (fun _ => l) d.tickCost (fun t => w + t • v) :=
      (Order.family hw).add (((Order.family hv).smulFam t).mono (by rw [zero_add]))
    exact (h.skein hk hl.visible k).arc (g := fun t => t) ⟨Arc.id, fun _ i => i⟩
  solid := Skein.solid_roll
  mem hw := (h.spun hk hl hw).roll

end Day.Sound

/-! ## Family theorem -/

section
variable [Profile.Theory]

namespace Metre

/-- Response-like regularity on a family. Derivation preserves this,
charging the directional prices minus one tick. -/
structure Choir (d : Day) (c : Concert) (P : Pad I) (L : I → Label K) (p : ℝ)
    (f : I → Cmd K → Report K) : Prop where
  canvas {i} : i ∈ P.s → Canvas (d.scale c (L i)) d.tickCost p (f i)
  reply {w} : Order d c P L d.tickCost w → Skein d c P L p (fun i => f i (w i))

namespace Choir
variable [ArcTheory]

omit [Zoom] [Profile.Theory] [ArcTheory] in
private theorem large (p q r m : ℝ) :
    ∃ t, r-q < t ∧ m ≤ p + 2*(q-r) + t := by
  refine ⟨max (r-q+1) (m - (p + 2*(q-r))), ?_, ?_⟩
  · exact lt_of_lt_of_le (lt_add_one _) (le_max_left ..)
  · exact sub_le_iff_le_add'.mp (le_max_right ..)

variable {f : I → Cmd K → Report K}

theorem step (h : Choir d c P L p f) {v} (hv : Order d c P L q v) :
    Choir d c P L (p + (q - d.tickCost)) (fun i w => difZ (f i) w (v i)) := by
  have c' := fun i a => (h.canvas a).step (hv.at_param (i := i) a)
  refine ⟨fun a => c' _ a, fun {w} hw => ?_⟩
  refine Skein.complete (fun i a => (c' i a).price (hw.at_param a)) fun m => ?_
  obtain ⟨t,k,e⟩ := large p q d.tickCost m
  let b := mon t
  have pb : Price t b := .mon _
  obtain ⟨_,bp⟩ := exists_price b⁻¹
  have d' := hw.add ((hv.smul pb).mono (sub_le_iff_le_add.mp k.le))
  exact ⟨_, _, ((h.reply d').sub (h.reply hw)).smul bp, fun i a =>
    ((h.canvas a).slope (hw.at_param a) (hv.at_param a) k pb (mon_pos t).ne').mono e⟩

end Choir
end Metre

namespace Day.Sound
open scoped RealArith

variable [Respond.Theory]
variable (h : d.Sound) (hk : 10^200 ≤ d.k) (hl : d.Visible c P L)
include h hk hl

theorem choir : Choir d c P L 0 (fun i => d.act c (L i)) :=
  ⟨fun a => (h.act_scroll hk (hl.valid _ a)).toCanvas, h.skein hk hl⟩

variable [ArcTheory] {x : I → Cmd K}

theorem skein_d1 {v}
    (hx : Order d c P L d.tickCost x) (hv : Order d c P L p v) :
    Skein d c P L (p - d.tickCost)
      (fun i => difZ (d.act c (L i)) (x i) (v i)) :=
  zero_add (p - d.tickCost) ▸ ((h.choir hk hl).step hv).reply hx

theorem skein_d2 {v w}
    (hx : Order d c P L d.tickCost x) (hv : Order d c P L p v) (hw : Order d c P L q w) :
    Skein d c P L (p + q - 2*d.tickCost)
      (fun i => difZ2 (d.act c (L i)) (x i) (v i) (w i)) :=
  ((((h.choir hk hl).step hw).step hv).reply hx).mono (by rarith)

theorem skein_d3 {u v w}
    (hx : Order d c P L d.tickCost x)
    (hu : Order d c P L p u) (hv : Order d c P L q v) (hw : Order d c P L r w) :
    Skein d c P L (p + q + r - 3*d.tickCost)
      (fun i => difZ3 (d.act c (L i)) (x i) (u i) (v i) (w i)) :=
  (((((h.choir hk hl).step hw).step hv).step hu).reply hx).mono (by rarith)

variable {u v w : I → Cmd KC}

theorem skein_v1 (hx : Order d c P L d.tickCost x) (hv : Order d c P L p v) :
    Skein d c P L (p - d.tickCost)
      (fun i => var1 (d.act c (L i)) (x i) (v i)) :=
  (h.skein_d1 hk hl hx hv.re).pack (h.skein_d1 hk hl hx hv.im)

theorem skein_v2 (hx : Order d c P L d.tickCost x)
    (hv : Order d c P L p v) (hw : Order d c P L q w) :
    Skein d c P L (p + q - 2*d.tickCost)
      (fun i => var2 (d.act c (L i)) (x i) (v i) (w i)) :=
  ((h.skein_d2 hk hl hx hv.re hw.re).sub (h.skein_d2 hk hl hx hv.im hw.im)).pack
    ((h.skein_d2 hk hl hx hv.im hw.re).add (h.skein_d2 hk hl hx hv.re hw.im))

theorem skein_v3 (hx : Order d c P L d.tickCost x)
    (hu : Order d c P L p u) (hv : Order d c P L q v) (hw : Order d c P L r w) :
    Skein d c P L (p+q+r - 3*d.tickCost)
      (fun i => var3 (d.act c (L i)) (x i) (u i) (v i) (w i)) :=
  let f := fun {a b c'} => h.skein_d3 (p := p) (q := q) (r := r)
    (u := a) (v := b) (w := c') hk hl hx
  ((((f hu.re hv.re hw.re).sub (f hu.im hv.im hw.re)).sub
    (f hu.im hv.re hw.im)).sub (f hu.re hv.im hw.im)).pack
  ((((f hu.im hv.re hw.re).add (f hu.re hv.im hw.re)).add
    (f hu.re hv.re hw.im)).sub (f hu.im hv.im hw.im))

end Day.Sound

/-! ## Covariance

For example, if commands also make sense in a larger dictionary and
give the same results (`Inclusion`), so do the variations. More
generally, absolute prices and neutral extension make it easy to
transport the oriented derivatives by angle transformations.
-/

namespace Metre

/-- Compatibility of two dictionaries under linear maps of commands and
responses. We record also their complexifications to speak of oriented
variation. -/
structure Switch (d : Day) (c : Concert) (l : Label K) (c' : Concert) (l' : Label K)
    (T : Cmd K → Cmd K) (S : Report K → Report K)
    (U : Cmd KC → Cmd KC) (V : Report KC → Report KC) : Prop where
  canvas : Canvas (d.scale c l) d.tickCost 0 (d.act c l)
  input : IsLinearMap K T
  output : IsLinearMap K S
  price {p R} : Price p R → Price p (S R)
  upstairs : U = tint T
  downstairs : V = tint S
  allows {p v} : Allowed d c l p v → Allowed d c' l' p (T v)
  forward {v} : Ordered d c l v → S (d.act c l v) = d.act c' l' (T v)

namespace Switch

variable {c' : Concert} {l' : Label K} {T S U V}
    (h : Switch d c l c' l' T S U V)
include h

theorem oriented {v} (hv : Allowed d c l p v) :
    Allowed d c' l' p (U v) := by
  rw [h.upstairs]
  exact (h.allows hv.re).pack (h.allows hv.im)

theorem color {v} (hv : v ∈ d.palette c l) : U v ∈ d.palette c' l' :=
  let ⟨_,k⟩ := Order.of_pigment hv
  (h.oriented k).pigment

theorem cover : Cover (d.scale c l) (d.scale c' l') d.tickCost (d.act c l) (d.act c' l')
    h.input.mk' h.output.mk' :=
  ⟨⟨_,h.canvas⟩, h.price, fun k _ => h.forward k⟩

private theorem color' {v} (hv : v ∈ d.palette c l) : tint T v ∈ d.palette c' l' := by
  rw [← h.upstairs]
  exact h.color hv

variable [ArcTheory] {x : Cmd K} {u v w : Cmd KC} (hx : Ordered d c l x)
include hx

theorem v1 (hv : v ∈ d.palette c l) :
    V (var1 (d.act c l) x v) = var1 (d.act c' l') (T x) (U v) := by
  rw [h.downstairs, h.upstairs]
  exact h.cover.v1 hx (h.allows hx) hv (h.color' hv)

theorem v2 (hv : v ∈ d.palette c l) (hw : w ∈ d.palette c l) :
    V (var2 (d.act c l) x v w) = var2 (d.act c' l') (T x) (U v) (U w) := by
  rw [h.downstairs, h.upstairs]
  exact h.cover.v2 hx (h.allows hx) hv hw (h.color' hv) (h.color' hw)

theorem v3 (hu : u ∈ d.palette c l) (hv : v ∈ d.palette c l) (hw : w ∈ d.palette c l) :
    V (var3 (d.act c l) x u v w) = var3 (d.act c' l') (T x) (U u) (U v) (U w) := by
  rw [h.downstairs, h.upstairs]
  exact h.cover.v3 hx (h.allows hx) hu hv hw (h.color' hu) (h.color' hv) (h.color' hw)

theorem carries_debt (hv : v ∈ d.palette c l) :
    S (debt (d.act c l) x v) = debt (d.act c' l') (T x) (U v) := by
  have e : U (Tint.bar v) = Tint.bar (U v) := by
    rw [h.upstairs]
    exact LinOn.tint_bar ⟨fun _ _ => h.input.map_add _ _, fun _ _ => h.input.map_smul _ _⟩ hv
  have r := h.v2 hx hv (bar_mem_pigment hv)
  rw [e, h.downstairs] at r
  exact (Tint.re_pack ..).symm.trans (congrArg Tint.re r)

end Switch

/-- Dictionary compatibility. -/
abbrev Inclusion (d : Day) (c : Concert) (l : Label K) (c' : Concert) (l' : Label K) :=
  Switch d c l c' l' id id id id

end Metre

namespace Day.Sound

variable [Respond.Theory]
variable (h : d.Sound) (hk : 10^200 ≤ d.k) (hl : d.Valid c l)
include h hk hl

theorem inclusion {c' l'}
    (a : ∀ ⦃p⦄ ⦃v : Cmd K⦄, Allowed d c l p v → Allowed d c' l' p v)
    (e : ∀ ⦃v⦄, Ordered d c l v → d.act c l v = d.act c' l' v) :
    Inclusion d c l c' l' where
  canvas := (h.act_scroll hk hl).toCanvas
  input := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  output := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  price k := k
  upstairs := funext fun v => (Tint.pack_both v).symm
  downstairs := funext fun v => (Tint.pack_both v).symm
  allows k := a k
  forward k := e k

theorem spin_switch (pg : (d.wallPrism c l).Good (yardM c)) {δ} (e : Spin c δ) :
    Switch d c l c l (Cmd.shift δ) (Report.shift δ) (Cmd.shift δ) (Report.shift δ) where
  canvas := (h.act_scroll hk hl).toCanvas
  input := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  output := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  price k := ⟨fun _ => k.1 _, fun _ => k.2.1 _, fun _ => k.2.2 _⟩
  upstairs := funext fun v => (Tint.pack_both (v.shift δ)).symm
  downstairs := funext fun r => (Tint.pack_both (r.shift δ)).symm
  allows a := a.shift pg e
  forward a := ((Respond.Theory.works h hk hl).shift a e).symm

end Day.Sound
end

/-! ## Pointwise constraints -/

namespace Metre

section
variable {X B : Type} [Deck X] [Add X] {t : X}
  [AddCommGroup B] [Module K B] [Prices B] [Batched B]

theorem wired_tiles : Wired (@Tiles X B _ _ t) :=
  fun _ _ _ h _ j x => batch_congr (fun _ m => h _ m j x)

theorem wired_tilesOn {s} : Wired (@TilesOn X B _ _ t s) :=
  fun _ _ _ h _ j _ x => batch_congr (fun _ m => h _ m j x)

theorem wired_lofted {s} : Wired (fun v : TS K → B => Lofted s v) := by
  intro _ μ f h z a k b e
  rw [batch_apply, batch_apply, ← batch_smul]
  exact batch_congr fun _ m => h _ m a b e

end

section
variable {X B Z : Type} [Deck X] [Add X] {t : X} [Tint Z B]

omit [Zoom] in
theorem dyed_tiles : Dyed (@Tiles X B _ _ t) (@Tiles X Z _ _ t) :=
  fun _ =>
  ⟨fun h => ⟨fun _ j x => congrArg Tint.re (h j x), fun _ j x => congrArg Tint.im (h j x)⟩,
   fun ⟨h,k⟩ _ j x => Tint.ext (h j x) (k j x)⟩

omit [Zoom] in
theorem dyed_tilesOn {s} : Dyed (@TilesOn X B _ _ t s) (@TilesOn X Z _ _ t s) :=
  fun _ =>
  ⟨fun h => ⟨fun _ j _ x => congrArg Tint.re (h j x), fun _ j _ x => congrArg Tint.im (h j x)⟩,
   fun ⟨h,k⟩ _ j _ x => Tint.ext (h j x) (k j x)⟩

theorem dyed_lofted [SMul K Z] [SMul K B] [Tint.Via K Z B] {s} :
    Dyed (fun f : TS K → B => Lofted s f) (fun f : TS K → Z => Lofted s f) :=
  fun _ =>
  ⟨fun h =>
    ⟨fun _ a _ b e => (congrArg Tint.re (h a b e)).trans (Tint.re_smul ..),
     fun _ a _ b e => (congrArg Tint.im (h a b e)).trans (Tint.im_smul ..)⟩,
   fun ⟨h,k⟩ _ a _ b e => Tint.ext
     (by rw [Tint.re_smul]; exact h a b e) (by rw [Tint.im_smul]; exact k a b e)⟩

end
end Metre

variable {F : Type} {s : K}

namespace Respond.Cmd

section
variable [AddCommGroup F] [Module K F] [Prices F] [Batched F]

theorem wired_tiled : Wired (fun v : Cmd F => v.Tiled d) := by
  intro _ G f h
  exact ⟨fun θ => wired_tilesOn G (f := fun i => (f i).μ θ) (fun _ a => (h _ a).μ _),
    wired_tilesOn G (f := fun i => (f i).β) (fun _ a => (h _ a).β),
    wired_tilesOn G (f := fun i => (f i).a) (fun _ a => (h _ a).a),
    wired_tiles G (f := fun i => (f i).q) (fun _ a => (h _ a).q)⟩

theorem wired_lofty : Wired (fun v : Cmd F => v.Lofty d) :=
  fun _ μ f h => wired_lofted μ (f := fun i => (f i).a) h

theorem wired_foamy : Wired (fun v : Cmd F => v.Foamy d s) :=
  fun _ G f h x a b => batch_vanish (μ := G) (f := fun i => (f i).β x) (fun _ j => h _ j x a b)

theorem wired_poetic : Wired (fun v : Cmd F => v.Poetic d s) := by
  intro _ G f h
  exact ⟨wired_tiled G (fun _ a => (h _ a).tiled),
    wired_tiles G (f := fun i => (f i).q) (fun _ a => (h _ a).dummy),
    wired_lofty G (fun _ a => (h _ a).lofty),
    wired_foamy G (fun _ a => (h _ a).foamy)⟩

end

theorem dyed_tiled : Dyed (Tiled d) (Tiled (F := KC) d) := by
  intro v
  constructor
  · intro h
    exact ⟨⟨fun θ => (dyed_tilesOn.mp (h.μ θ)).1,
        (dyed_tilesOn.mp h.β).1, (dyed_tilesOn.mp h.a).1, (dyed_tiles.mp h.q).1⟩,
      ⟨fun θ => (dyed_tilesOn.mp (h.μ θ)).2,
        (dyed_tilesOn.mp h.β).2, (dyed_tilesOn.mp h.a).2, (dyed_tiles.mp h.q).2⟩⟩
  · rintro ⟨h,k⟩
    exact ⟨fun θ => dyed_tilesOn.mpr ⟨h.μ θ,k.μ θ⟩,
      dyed_tilesOn.mpr ⟨h.β,k.β⟩, dyed_tilesOn.mpr ⟨h.a,k.a⟩, dyed_tiles.mpr ⟨h.q,k.q⟩⟩

theorem dyed_lofty : Dyed (Lofty d) (Lofty (F := KC) d) :=
  fun v => dyed_lofted (z := v.a)

theorem dyed_foamy : Dyed (Foamy d s) (Foamy (F := KC) d s) :=
  fun _ =>
  ⟨fun h => ⟨fun x a b => (congrArg Tint.re (h x a b)).trans Tint.re_zero,
             fun x a b => (congrArg Tint.im (h x a b)).trans Tint.im_zero⟩,
   fun ⟨h,k⟩ x a b =>
     Tint.ext ((h x a b).trans Tint.re_zero.symm) ((k x a b).trans Tint.im_zero.symm)⟩

theorem dyed_poetic : Dyed (Poetic d s) (Poetic (F := KC) d s) :=
  fun _ =>
  ⟨fun h => ⟨⟨(dyed_tiled.mp h.tiled).1, (dyed_tiles.mp h.dummy).1,
              (dyed_lofty.mp h.lofty).1, (dyed_foamy.mp h.foamy).1⟩,
             ⟨(dyed_tiled.mp h.tiled).2, (dyed_tiles.mp h.dummy).2,
              (dyed_lofty.mp h.lofty).2, (dyed_foamy.mp h.foamy).2⟩⟩,
   fun ⟨h,k⟩ => ⟨dyed_tiled.mpr ⟨h.tiled,k.tiled⟩, dyed_tiles.mpr ⟨h.dummy,k.dummy⟩,
                 dyed_lofty.mpr ⟨h.lofty,k.lofty⟩, dyed_foamy.mpr ⟨h.foamy,k.foamy⟩⟩⟩

end Respond.Cmd

namespace Respond.Report

/-- The compact residual is symmetric and vanishes on the given foam,
and the optical residual is soft. -/
structure Muffled [Zero F] (d : Day) (s : K) (R : Report F) : Prop where
  symm : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, (R.E θ x).IsSymm
  foam : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam s → R.E θ x = 0
  soft : ∀ θ δ, ∀ z ∈ d.booth.Reel d.ret, R.O θ z = R.O δ z

section
variable [AddCommGroup F] [Module K F] [Prices F] [Batched F]

theorem wired_tiled : Wired (fun r : Report F => r.Tiled d) := by
  intro _ G f h
  exact ⟨fun θ => wired_tiles G (f := fun i => (f i).1 θ) (fun _ a => (h _ a).yard _),
    fun θ => wired_tiles G (f := fun i => (f i).2.1 θ) (fun _ a => (h _ a).ice _),
    fun θ => wired_tiles G (f := fun i => (f i).2.2 θ) (fun _ a => (h _ a).reel _)⟩

theorem wired_lofty : Wired (fun r : Report F => r.Lofty d) :=
  fun _ G f h θ => wired_lofted G (f := fun i => (f i).2.2 θ) (fun _ a => h _ a θ)

theorem wired_muffled : Wired (fun r : Report F => r.Muffled d s) := by
  intro _ G f h
  constructor
  · intro θ x b
    change (batch G (fun i => ((f i).E θ x).transpose)) = batch G (fun i => (f i).E θ x)
    exact batch_congr fun _ a => (h _ a).symm θ x b
  · intro θ x b c
    exact batch_vanish (μ := G) (f := fun i => (f i).E θ x) (fun _ a => (h _ a).foam θ x b c)
  · intro θ δ z b
    change batch G (fun i => (f i).O θ z) = batch G (fun i => (f i).O δ z)
    exact batch_congr fun _ a => (h _ a).soft θ δ z b

end

theorem dyed_tiled : Dyed (Tiled d) (Tiled (F := KC) d) :=
  fun _ =>
  ⟨fun h => ⟨⟨fun θ => (dyed_tiles.mp (h.yard θ)).1, fun θ => (dyed_tiles.mp (h.ice θ)).1,
              fun θ => (dyed_tiles.mp (h.reel θ)).1⟩,
             ⟨fun θ => (dyed_tiles.mp (h.yard θ)).2, fun θ => (dyed_tiles.mp (h.ice θ)).2,
              fun θ => (dyed_tiles.mp (h.reel θ)).2⟩⟩,
   fun ⟨h,k⟩ => ⟨fun θ => dyed_tiles.mpr ⟨h.yard θ,k.yard θ⟩,
                 fun θ => dyed_tiles.mpr ⟨h.ice θ,k.ice θ⟩,
                 fun θ => dyed_tiles.mpr ⟨h.reel θ,k.reel θ⟩⟩⟩

theorem dyed_lofty : Dyed (Lofty d) (Lofty (F := KC) d) :=
  fun _ =>
  ⟨fun h => ⟨fun θ => (dyed_lofted.mp (h θ)).1, fun θ => (dyed_lofted.mp (h θ)).2⟩,
   fun ⟨h,k⟩ θ => dyed_lofted.mpr ⟨h θ,k θ⟩⟩

theorem dyed_muffled : Dyed (Muffled d s) (Muffled (F := KC) d s) :=
  fun _ =>
  ⟨fun h => ⟨⟨fun _ _ a => congrArg Tint.re (h.symm _ _ a),
              fun _ _ a b => (congrArg Tint.re (h.foam _ _ a b)).trans Tint.re_zero,
              fun _ _ _ a => congrArg Tint.re (h.soft _ _ _ a)⟩,
             ⟨fun _ _ a => congrArg Tint.im (h.symm _ _ a),
              fun _ _ a b => (congrArg Tint.im (h.foam _ _ a b)).trans Tint.im_zero,
              fun _ _ _ a => congrArg Tint.im (h.soft _ _ _ a)⟩⟩,
   fun ⟨h,k⟩ =>
     ⟨fun _ _ a => Tint.ext (h.symm _ _ a) (k.symm _ _ a),
      fun _ _ a b => Tint.ext ((h.foam _ _ a b).trans Tint.re_zero.symm)
        ((k.foam _ _ a b).trans Tint.im_zero.symm),
      fun _ _ _ a => Tint.ext (h.soft _ _ _ a) (k.soft _ _ _ a)⟩⟩

end Respond.Report

namespace Day.Sound
variable [Profile.Theory] [Respond.Theory]
variable (h : d.Sound) (hk : 10^200 ≤ d.k) (hl : d.Valid c l)
include h hk hl

theorem relay_tiled : SignalRelay (d.scale c l) d.tickCost (d.act c l)
    (Cmd.Tiled d) (Report.Tiled d) (Cmd.Tiled (F := KC) d) (Report.Tiled (F := KC) d) :=
  ⟨⟨Cmd.wired_tiled.cord, Report.wired_tiled.shut, ⟨_, (h.act_scroll hk hl).toCanvas⟩,
    fun hx => ((Respond.Theory.works h hk hl).reply hx).tiled⟩,
   Cmd.dyed_tiled, Report.dyed_tiled⟩

theorem relay_lofty : SignalRelay (d.scale c l) d.tickCost (d.act c l)
    (Cmd.Lofty d) (Report.Lofty d) (Cmd.Lofty (F := KC) d) (Report.Lofty (F := KC) d) :=
  ⟨⟨Cmd.wired_lofty.cord, Report.wired_lofty.shut, ⟨_, (h.act_scroll hk hl).toCanvas⟩,
    fun hx => ((Respond.Theory.works h hk hl).reply hx).lofty⟩,
   Cmd.dyed_lofty, Report.dyed_lofty⟩

theorem relay_muffled (hs : s ∈ Set.Icc (1/4) 1) :
    SignalRelay (d.scale c l) d.tickCost (d.act c l)
      (Cmd.Foamy d s) (Report.Muffled d s)
      (Cmd.Foamy (F := KC) d s) (Report.Muffled (F := KC) d s) :=
  ⟨⟨Cmd.wired_foamy.cord, Report.wired_muffled.shut, ⟨_, (h.act_scroll hk hl).toCanvas⟩,
    fun hx f =>
      have r := (Respond.Theory.works h hk hl).reply hx
      ⟨r.ein_symm, (r.deeper hs f).E, fun _ _ _ a => (r.soft _ _ a).trans (r.soft _ _ a).symm⟩⟩,
   Cmd.dyed_foamy, Report.dyed_muffled⟩

end Day.Sound

end

/-! ## Integrating in an input slot

Variations expand on hyperfinite grids. We mean this literally,
as a statement that a partially applied multilinear map on the
space of directions respects those sums. For an arbitrary linear
functional of a field this would not be true.

* The input regularity permits the sum to begin with
  (`Order.collect_one`).
* `LinOn.cmd_expand`: a linear map that outputs liftable
  families has enough internality to commute with such sums.
  See `Metre.Batch`, especially `Serial.expand`, for the argument.
* `Day.Sound.v1_expand`, `v2_expand`, `v3_expand` apply this to
  a single slot, all others fixed, using the family regularity
  of the outputs proved above.
-/

open ZoomCalc Respond Profile Bell
open scoped FastAdd

variable [Zoom]

open Metre
open scoped Metre.Quick

variable {I I₀ J J₀ : Type} [Reps I I₀] [Reps J J₀] {P : Pad I}
variable {d : Day} {c : Concert} {l : Label K} {L : I → Label K}
variable {μ : MeasureZ J} {p q : ℝ}

section

variable {F F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F] [Batched F]
  [Reps F F₀] [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

theorem Profile.Stitch.collect [Profile.Theory]
    {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
    {M : Mesh X} {a : I → Profile.Prism X}
    [μ.Finite] {f : I × J → Ang → X → F}
    (h : Stitch (P.prod (.loose μ.set)) M (fun t => a t.1) p f)
    (m : Price q μ.mass) :
    Stitch P M a (q+p) (fun i θ x => ∫ᴮ j, f (i,j) θ x ∂μ) := by
  rw [add_comm]
  exact (Profile.Theory.integrate h m).congr fun _ _ _ _ _ => (batch_integral ..).symm

variable [IntegrationTheory] [GenericTheory] [μ.Finite]

theorem Fringe.collect {f : I × J → F}
    (h : Fringe (P.prod (.loose μ.set)) p f)
    (m : Price q μ.mass) :
    Fringe P (q+p) (fun i => ∫ᴮ j, f (i,j) ∂μ) :=
  (h.integral m).congr fun _ _ => (batch_integral ..).symm

theorem Fringe.collect_swap {X X₀ : Type} [Reps X X₀] {Q : Pad X} {f : (I × J) × X → F}
    (h : Fringe ((P.prod (.loose μ.set)).prod Q) p f)
    (m : Price q μ.mass) :
    Fringe (P.prod Q) (q+p) (fun t => ∫ᴮ j, f ((t.1, j), t.2) ∂μ) :=
  (h.comp (.pair (.pair (.fst .left) .right) (.snd .left))).collect m

variable [Profile.Theory]

namespace Respond.Order

theorem collect {v : I × J → Cmd F}
    (h : Order d c (P.prod (.loose μ.set)) (fun t => L t.1) p v)
    (m : Price q μ.mass) :
    Order d c P L (q+p) (fun i => ∫ᴮ j, v (i,j) ∂μ) where
  μ := (h.μ.collect (a := fun i => d.wallPrism c (L i)) m : _)
  β := (h.β.collect_swap m : _)
  a := (h.a.collect_swap m : _)
  q := (h.q.collect_swap m : _)
  symm i hi x hx := by
    rw [Matrix.IsSymm.ext_iff]
    exact fun a b => batch_congr (f := fun j => (v (i,j)).β x b a)
      fun j hj => (h.symm (i,j) ⟨hi,hj⟩ x hx).apply a b
  foam i hi x hx hx' := batch_vanish fun j hj => h.foam (i,j) ⟨hi,hj⟩ x hx hx'

theorem collect_one {v : J → Cmd F}
    (h : Order d c (.loose μ.set) (fun _ => l) p v)
    (m : Price q μ.mass) :
    Allowed d c l (q+p) (batch μ v) :=
  ((h.reindex .right).collect (P := soloPad) (L := fun _ => l) m : _)

end Respond.Order

namespace Metre.Skein
variable {R : I → Report F}

omit [IntegrationTheory] [GenericTheory] [Profile.Theory] in
theorem laced (h : Skein d c P (fun _ => l) p R) : Laced R P.s :=
  Laced.prod_iff.mpr
    ⟨Laced.pi_iff.mpr fun θ => Laced.pi_iff.mpr fun x => Laced.lifts_iff.mpr
        (point h.yard (fun _ i => (h.neutral _ i).yard) θ x).lift,
     Laced.prod_iff.mpr
       ⟨Laced.pi_iff.mpr fun θ => Laced.pi_iff.mpr fun x => Laced.lifts_iff.mpr
          (point h.ice (fun _ i => (h.neutral _ i).ice) θ x).lift,
        Laced.pi_iff.mpr fun θ => Laced.pi_iff.mpr fun x => Laced.lifts_iff.mpr
          (point h.reel (fun _ i => (h.neutral _ i).reel) θ x).lift⟩⟩

omit [IntegrationTheory] [GenericTheory] in
theorem collect {r : I × J → Report F}
    (h : Skein d c (P.prod (.loose μ.set)) (fun t => L t.1) p r)
    (m : Price q μ.mass) :
    Skein d c P L (q+p) (fun i => ∫ᴮ j, r (i,j) ∂μ) where
  yard := (h.yard.collect (a := fun i => d.stagePrism c (L i)) m : _)
  ice := (h.ice.collect (a := fun i => d.stagePrism c (L i)) m : _)
  reel := (h.reel.collect (a := fun i => d.optPrism c (L i)) m : _)
  neutral _ hi := {
    yard := fun θ x e => batch_vanish fun _ hj => (h.neutral _ ⟨hi,hj⟩).yard θ x e
    ice := fun θ x e => batch_vanish fun _ hj => (h.neutral _ ⟨hi,hj⟩).ice θ x e
    reel := fun θ x e => batch_vanish fun _ hj => (h.neutral _ ⟨hi,hj⟩).reel θ x e
  }

omit [IntegrationTheory] [GenericTheory] in
theorem collect_one {r : J → Report F}
    (h : Skein d c (.loose μ.set) (fun _ => l) p r)
    (m : Price q μ.mass) :
    Spun d c l (q+p) (batch μ r) :=
  ((h.reindex .right).collect (P := soloPad) (L := fun _ => l) m : _)

end Metre.Skein

end

variable [Profile.Theory] [IntegrationTheory] [GenericTheory]

theorem LinOn.cmd_expand {A : Type} [AddCommGroup A] [Module KC A] [Module K A] [Prices A]
    [Batched A] {g : Cmd KC → A} [μ.Finite] {f : J → Cmd KC}
    (lin : LinOn (d.palette c l) g)
    (lac : ∀ {I I₀ : Type} [Reps I I₀] {s : Set I} {a : ℝ} {v : I → Cmd KC},
      Order d c (.loose s) (fun _ => l) a v → Laced (fun i => g (v i)) s)
    (σ : Serial μ)
    (hf : Order d c (.loose μ.set) (fun _ => l) p f) :
    g (batch μ f) = ∫ᴮ j, g (f j) ∂μ := by
  refine σ.expand (· ∈ d.palette c l) lin.zero
    (fun _ a _ i => lin.add a (hf.at_param i).pigment) (lac hf) ?_
  intro w hw pw
  have k : Fringe (soloPad.prod (.loose μ.set)) 0 (Function.uncurry w) :=
    (Fringe.loose hw (fun _ _ => pw ..)).comp (.of_le fun _ hg =>
      ⟨fun _ t => Prod.ext (hg.fst.plot _ t) (hg.snd.plot _ t), hg.maps⟩)
  obtain ⟨_,m⟩ := exists_price μ.mass
  have e := ((hf.reindex .right).smulFam k).collect (L := fun _ => l) m
  exact ⟨fun _ => (e.at_param (Set.mem_univ _)).pigment, lac e⟩

namespace Day.Sound

variable [Respond.Theory] [ArcTheory]
variable (h : d.Sound) (hk : 10^200 ≤ d.k) (hl : d.Valid c l) {x : Cmd K}
include h hk hl

omit [IntegrationTheory] [GenericTheory] in
theorem triad (hx : Ordered d c l x) :
    Triadic (d.act c l) x (d.scale c l).space :=
  (h.act_scroll hk hl).triadic hx.fits

variable [μ.Finite] {u v : Cmd KC} {f : J → Cmd KC}

theorem v1_expand (σ : Serial μ) (hx : Ordered d c l x)
    (hf : Order d c (.loose μ.set) (fun _ => l) p f) :
    var1 (d.act c l) x (batch μ f) = ∫ᴮ j, var1 (d.act c l) x (f j) ∂μ :=
  (h.triad hk hl hx).v1.cmd_expand
    (fun k => (h.skein_v1 hk hl.visible hx.family k).laced) σ hf

theorem v2_expand (σ : Serial μ) (hx : Ordered d c l x)
    (hv : v ∈ d.palette c l)
    (hf : Order d c (.loose μ.set) (fun _ => l) p f) :
    var2 (d.act c l) x v (batch μ f) = ∫ᴮ j, var2 (d.act c l) x v (f j) ∂μ := by
  obtain ⟨_,k⟩ := Order.of_pigment hv
  exact ((h.triad hk hl hx).v2.right hv).cmd_expand
    (fun e => (h.skein_v2 hk hl.visible hx.family k.family e).laced) σ hf

theorem v3_expand (σ : Serial μ) (hx : Ordered d c l x)
    (hu : u ∈ d.palette c l) (hv : v ∈ d.palette c l)
    (hf : Order d c (.loose μ.set) (fun _ => l) p f) :
    var3 (d.act c l) x u v (batch μ f) = ∫ᴮ j, var3 (d.act c l) x u v (f j) ∂μ := by
  obtain ⟨_,k⟩ := Order.of_pigment hu
  obtain ⟨_,k'⟩ := Order.of_pigment hv
  exact ((h.triad hk hl hx).v3.right hu hv).cmd_expand
    (fun e => (h.skein_v3 hk hl.visible hx.family k.family k'.family e).laced) σ hf

end Day.Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
