module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSlotBadge

/-!
# Terrain for a pen dictionary

In the physical dictionary of ADS bchirp and its use on optical
patches in breact one wants to manufacture pressure to high order,
using transaction stamps, two-leaf power responses, and soft metric
increments. But only on part of the ruling-length variable, and
with preservation of special function classes. Moreover the
wave strokes have to satisfy aperture conditions. Each use of a stamp
can also involve width charges, say for the analytic meaning of a
tapered extension. This file sets up hypotheses; no assumptions that
we have a dictionary here, nor that any particular pen can be built.

We work on a family of rays, including arbitrary cases (these can
include spectators, but we don't ask for a joint analytic width with
them). Use patch coordinates (strip offset, ruling label, ruling time)
on each wing. We ask for ruling-level shade, the propagation aperture
from the wing, and further ratings Gloss and Waste with which to cut out
the region where we target high accuracy or divergence control.

The external condition on strokes, modeled by a predicate on scalars,
need only be considered through the working part of the aperture. Use
it to preserve e.g. compatibility with deck transformations and
spectator analyticity. The predicate can also depend on a natural
number, to allow a width fee at each iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open DSL SlotAperture

variable [Zoom]

/-- Ray address. -/
structure Ray (ι : Type) where
  i : ι
  z : K
  l : Launch K

abbrev View (ι : Type) (A : Type := KC) := Ray ι → K → A

/-- A sleeve of wing coordinates. -/
structure Sleeve (s : Pen.Staff) (ι : Type) where
  gear : ι → Stave.Gear
  snap : ι → Pen.Snap s K
  e : ι → Bool
  shade : Ray ι → Prop
  gloss : View ι K
  waste : View ι K

variable {s : Pen.Staff} {ι : Type}

/-- The spatial field at a particular case. -/
def slice {A : Type} (f : View ι A) (i : ι) (p : K × Coord K) : A :=
  f ⟨i, p.1, p.2.1⟩ p.2.2

namespace Sleeve
variable (u : Sleeve s ι)

def wing (i : ι) : Wing K := (u.snap i).stave.wing (u.e i)

/-- Central position: ignores the offset. -/
def pos (r : Ray ι) (t : K) : K4 := (u.wing r.i).chart.pos (r.l,t)

/-- Tile shift corresponding to this ray. -/
def clock (r : Ray ι) : K :=
  Wing.sign (u.e r.i) * (r.z - (u.wing r.i).theta r.l)

/-- Spacetime point for this patch at this ruling time. -/
def hit (r : Ray ι) (t : K) : K4 := (u.wing r.i).hit r.z (r.l,t)

/-- Evaluate a spacetime field (depending also on case and tile shift). -/
def here {A : Type} (F : ι → K → K4 → A) : View ι A :=
  fun r t => F r.i (u.clock r) (u.hit r t)

def canvas (r : Ray ι) (t : K) : K := (u.wing r.i).canvas (r.l,t)

def hinge (r : Ray ι) (t : K) : K := (u.wing r.i).hinge (r.l,t)

/-- Working area. Here we accept canvas values right up to 0.17,
including values differing by an infinitesimal. -/
def V (r : Ray ι) (t : K) : Prop := u.shade r ∧ ShadeLE 0.17 (u.canvas r t)

/-- Working area, in the patch coordinates of a given case. -/
def patch (i : ι) : Set (K × Coord K) :=
  {p | u.V ⟨i, p.1, p.2.1⟩ p.2.2}

/-- Apron at a given level (exact bounds). -/
def Apron (c : K) (r : Ray ι) (t : K) : Prop :=
  u.shade r ∧ c ≤ u.canvas r t ∧ c ≤ u.gloss r t

/-- Width guarantee on the working area (width cost `b`). -/
structure Wide {A R : Type} [Arcs A] [Reps A R] (b : ℝ) (f : View ι A) : Prop where
  lifts (i : ι) : LiftsOn (slice f i) (u.patch i)
  hol {i p} : p ∈ u.patch i → Hol (slice f i) (disc b p)

/-- Prices on the working area. -/
def Paid {A : Type} [Prices A] (p : ℝ) (f : View ι A) : Prop :=
  ∀ ⦃r t⦄, u.V r t → Price p (f r t)

/-- Shade conditions. -/
structure ShadeSound (b : ℝ) : Prop where
  shine {r} : u.shade r → 0.91 ≤ (u.wing r.i).shine r.l
  band {r} : u.shade r → r.z ∈ (u.gear r.i).band 0.41 0.59
  near {r z l} : u.shade r → High b (z - r.z) → High b (l - r.l) → u.shade ⟨r.i,z,l⟩
  deck {r t a} : u.shade r → (u.wing r.i).Mate (r.l,t) a → u.shade ⟨r.i,r.z,a.1⟩
  shift {r z} : u.shade r → IntK (z - r.z) → u.shade ⟨r.i,z,r.l⟩

/-- Rating conditions. -/
structure Decor (b : ℝ) : Prop where
  gloss {r t} : u.V r t → u.gloss r t ∈ Set.Icc 0 1
  waste {r t} : u.V r t → u.waste r t ∈ Set.Icc 0 1
  gloss_wide : u.Wide b u.gloss
  waste_wide : u.Wide b u.waste
  trail {c r t t'} : 0.4 ≤ c → u.Apron c r t →
    Rotate.Trail (u.wing r.i) (r.l,t) t' → c ≤ u.gloss r t'

/-! ## Terrain fields -/

def γ (r : Ray ι) (t : K) : Wing.M2 :=
  (u.wing r.i).screen (u.snap r.i).nom 0 r.z (r.l,t)

def G (r : Ray ι) (t : K) : Wing.M2 := (u.γ r t)⁻¹

def area (r : Ray ι) (t : K) : K := Wing.quarter (u.γ r t)

def pol (r : Ray ι) (t : K) : Wing.M2 :=
  (u.wing r.i).pol r.z (r.l,t)

def w (r : Ray ι) (t : K) : Wing.M2 :=
  (u.wing r.i).w r.z (r.l,t)

def stretch (r : Ray ι) (t : K) : K :=
  let p := (u.wing r.i).warp
  difZ p.aff (p.bend (r.l,t)) (0,1)

def g' (r : Ray ι) (t : K) : K :=
  let p := (u.wing r.i).warp
  difZ p.g (p.bend (r.l,t)) (0,1)

/-- Hinge derivative, here specified by a directional derivative. -/
def hinge' (r : Ray ι) (t : K) : K :=
  difZ (u.wing r.i).hinge (r.l,t) (0,1)

/-! ## Primitives -/

/-- Switch interval on a ray. -/
structure Switch (r : Ray ι) (a c : K) : Prop where
  left : u.canvas r a = 1
  right : u.canvas r c = 1
  zero : u.hinge r a = 0
  one : u.hinge r c = 1

/-- A two-sided ruling integral, switching according to hinge. -/
def primitive (f : View ι) (r : Ray ι) (a c t : K) : KC :=
  (∫ᶻ v in a..t, (u.hinge r v : KC) * f r v) +
  (∫ᶻ v in c..t, (1 - (u.hinge r v : KC)) * f r v)

/-- Hinge mean. -/
def avg (f : View ι) (r : Ray ι) (a c : K) : KC :=
  ∫ᶻ v in a..c, (u.hinge' r v : KC) * f r v

end Sleeve

/-- Derivative along a ray. -/
def dot (f : View ι) (r : Ray ι) (t : K) : KC := difZ (f r) t 1

/-- Multiplication preserving membership. -/
def Acts (P : View ι → Prop) (a : View ι) : Prop :=
  ∀ ⦃f⦄, P f → P (a * f)

/-- Cutoffs preserving membership. -/
def Cuts (P : View ι → Prop) (a : View ι K) : Prop :=
  ∀ ⦃lo hi : ℝ⦄, 0 < lo → lo < hi → hi < 1 →
    Acts P (fun r t => ramp (K.real lo) (K.real hi) (a r t))

namespace Sleeve

variable (u : Sleeve s ι)

/-- Terrain conditions: allowed operations on strokes, width guarantee.
No smoothness, liftability, period, deck agreement etc. is required of
the arbitrary extension outside the working area. -/
structure Terrain (b : ℝ) (P : View ι → Prop) : Prop where
  wide {f} : P f → u.Wide b f
  congr {f g} : P f → (∀ ⦃r t⦄, u.V r t → f r t = g r t) → P g
  zero : P 0
  add {f g} : P f → P g → P (f + g)
  smul {f} (z : KC) : P f → P (z • f)
  dot {f} : P f → P (dot f)
  γ (i j) : Acts P (fun r t => u.γ r t i j)
  G (i j) : Acts P (fun r t => u.G r t i j)
  area : Acts P (fun r t => u.area r t)
  area_inv : Acts P (fun r t => ↑((u.area r t)⁻¹))
  pol (i j) : Acts P (fun r t => u.pol r t i j)
  w (i j) : Acts P (fun r t => u.w r t i j)
  quad : Acts P (fun r t => ↑((u.G r t 0 0)⁻¹))
  stretch : Acts P (fun r t => u.stretch r t)
  g' : Acts P (fun r t => u.g' r t)
  inv_sqrt : Acts P (fun r t => ↑((K.sqrt (u.g' r t))⁻¹))
  canvas : Cuts P u.canvas
  gloss : Cuts P u.gloss
  waste : Cuts P u.waste

/-- Ledger of terrain operations through an iteration. -/
structure Ledger (b : ℝ) (n : ℕ) (P : ℕ → View ι → Prop) : Prop where
  one {k} : k ≤ n → u.Terrain b (P k)
  mono {k l f} : k ≤ l → l ≤ n → P k f → P l f
  primitive {k f} : k < n → P k f →
    ∃ g, P (k+1) g ∧ ∀ ⦃r t⦄, u.V r t →
      ∃ a c, u.Switch r a c ∧ g r t = u.primitive f r a c t

/-- Extra conditions to use the dictionary without the two-leaf
responses: no waste, no mean. -/
structure Austere (n : ℕ) (P : ℕ → View ι → Prop) : Prop where
  waste {r t} : u.V r t → u.waste r t = 0
  avg {k f} : k ≤ n → P k f → ∀ ⦃r⦄, u.shade r →
    ∃ a c, u.Switch r a c ∧ u.avg f r a c = 0

end Sleeve

/-! ## Some operations with terrain -/

theorem Acts.one (P : View ι → Prop) : Acts P 1 :=
  fun f hf => (one_mul f).symm ▸ hf

theorem Acts.mul {P : View ι → Prop} {f g} (hf : Acts P f) (hg : Acts P g) :
    Acts P (f * g) :=
  fun v hv => (mul_assoc f g v).symm ▸ hf (hg hv)

theorem Acts.pow {P : View ι → Prop} {f} (hf : Acts P f) (n : ℕ) :
    Acts P (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one P
  | succ n ih => rw [pow_succ]; exact ih.mul hf

namespace Sleeve

variable {u : Sleeve s ι} {b : ℝ}

namespace Terrain

variable {P : View ι → Prop} (hp : u.Terrain b P) {f g : View ι}
include hp

theorem neg (hf : P f) : P (-f) := by
  simpa only [neg_smul, one_smul] using hp.smul (-1) hf

theorem sub (hf : P f) (hg : P g) : P (f - g) := by
  rw [sub_eq_add_neg]; exact hp.add hf (hp.neg hg)

theorem sum {α : Type} {S : Finset α} {v : α → View ι} (hv : ∀ i ∈ S, P (v i)) :
    P (∑ i ∈ S, v i) :=
  Finset.sum_induction v P (fun _ _ => hp.add) hp.zero hv

theorem acts_congr (hf : Acts P f) (h : ∀ ⦃r t⦄, u.V r t → f r t = g r t) :
    Acts P g :=
  fun _ hv => hp.congr (hf hv) fun _ _ ht => congrArg (· * _) (h ht)

theorem acts_const (z : KC) : Acts P (fun _ _ => z) :=
  fun _ => hp.smul z

theorem acts_smul (hf : Acts P f) (z : KC) : Acts P (z • f) :=
  (hp.acts_const z).mul hf

theorem acts_zero : Acts P 0 := hp.acts_const 0

theorem acts_add (hf : Acts P f) (hg : Acts P g) : Acts P (f + g) :=
  fun v hv => by rw [add_mul]; exact hp.add (hf hv) (hg hv)

theorem acts_sub (hf : Acts P f) (hg : Acts P g) : Acts P (f - g) :=
  fun v hv => by rw [sub_mul]; exact hp.sub (hf hv) (hg hv)

theorem acts_neg (hf : Acts P f) : Acts P (-f) :=
  fun v hv => by rw [neg_mul]; exact hp.neg (hf hv)

theorem acts_sum {α : Type} {S : Finset α} {v : α → View ι} (hv : ∀ i ∈ S, Acts P (v i)) :
    Acts P (∑ i ∈ S, v i) :=
  Finset.sum_induction v (Acts P) (fun _ _ => hp.acts_add) hp.acts_zero hv

end Terrain

namespace Wide
variable {A R : Type} [Arcs A] [Reps A R] {f : View ι A}

theorem line_lifts (hf : u.Wide b f) (r : Ray ι) :
    LiftsOn (f r) {t | u.V r t} :=
  (hf.lifts r.i).comp (.pair (.const r.z) (.pair (.const r.l) .id)) fun _ => id

theorem line (hf : u.Wide b f) {r t} (ht : u.V r t) :
    Hol (f r) (disc b t) :=
  (hf.hol (i := r.i) (p := (r.z, r.l, t)) ht).comp
    (.pair (.const r.z) (.pair (.const r.l) .id))
    (by intro t' ht'; simpa [disc, high_prod_iff] using ht')

theorem lineAt (hf : u.Wide b f) {r t} (ht : u.V r t) :
    HolAt (f r) t :=
  (hf.line ht).at_disc (by simp)

end Wide

/-- A regular multiplier gives a multiplier by its ruling
derivative, without an integration or budget charge. -/
theorem Terrain.acts_dot [ArcTheory] {P : View ι → Prop}
    (hp : u.Terrain b P) {f : View ι} (hf : Acts P f)
    (reg : ∀ ⦃r t⦄, u.V r t → HolAt (f r) t) :
    Acts P (Mint.dot f) := by
  intro g hg
  refine hp.congr (hp.sub (hp.dot (hf hg)) (hf (hp.dot hg))) ?_
  intro r t ht
  change difZ (fun t => f r t * g r t) t 1 - _ = _
  rw [(reg ht).difZ_mul ((hp.wide hg).lineAt ht)]
  exact add_sub_cancel_right _ _

end Sleeve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
