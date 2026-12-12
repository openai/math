import OAI.Geometry.ExoticSphere.Sweep.AnnularSlots
import OAI.Geometry.ExoticSphere.Sweep.BackgroundTransport

/-!
Move the endpoints of a window along affine paths while controlling the swept interval.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {t : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}

open _root_.CategoryTheory

variable {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]

lemma cylinder_hasInterior (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    HasInterior U.cylinder :=
  ⟨(Classical.ofNonempty, 0)⟩

abbrev vacuumStrip (U : Manifold.Collars.OrientedManifold 2) := vac U.cylinder

lemma vacuumStrip_portless (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    Portless (vacuumStrip U) :=
  .vacuum (cylinder_hasInterior U)

def Slots.window (c : Sweep.Slots U M) (i : Interval) : Window U.cylinder M :=
  ⟨c.slot i, cylinder_hasInterior U⟩

/-- Window in an exact larger slot, valid for i≤k. -/
abbrev inside (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (k i : Interval) :=
  (base U k).window i

variable {i j k : Interval}

lemma Slots.pre_window (c : Sweep.Slots U M) (t : c.ok k) (a : i ≤ k) :
    (c.window k).pre (inside U k i) = c.window i :=
  Window.ext (c.sub t a).symm

lemma Slots.mul_window (c : Sweep.Slots U M) (t : c.ok i) (a : j ≤ 1) :
    (c.window i).pre (inside U 1 j) = c.window (i * j) := by
  apply Window.ext
  change ((base U 1).slot j).comp (c.slot i) = _
  rw [base_one]
  exact (c.mul t a).symm

namespace Slots
variable (c : Sweep.Slots U M)

lemma support_mono (t : c.ok k) (a : i ≤ k) :
    (c.window i).support ≤ (c.window k).support :=
  diagonalSupport_mono (c.sub_zone t a)

lemma separated (t : c.ok k) (a : i ≤ k) (b : j ≤ k) (s : i.Before j) :
    Separated (c.window i).support (c.window j).support :=
  Window.separate (c.disjoint t a b s)

end Slots

lemma inside_separated (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] (a : i ≤ k)
    (b : j ≤ k) (s : i.Before j) :
    Separated (inside U k i).support (inside U k j).support :=
  (base U k).separated le_rfl a b s

namespace AnnularChart
variable (c : AnnularChart U M)

lemma separated (h : i.Pair j) :
    Separated (c.slots.window i).support (c.slots.window j).support :=
  Window.separate (c.disjoint h)

lemma window_shift (i : Interval) (n : ℤ) :
    c.slots.window (Interval.shift n * i) = c.slots.window i :=
  Window.ext (c.portless ..)

lemma window_dn (i : Interval) : c.slots.window i.dn = c.slots.window i := window_shift ..

end AnnularChart

/-! Smooth family of tracks. -/

open Skein.Cylinder (plotFilter)
open Manifold.TangentOrientation Manifold.Cutting

abbrev SmoothScalars (f : P → ℝ) :=
  ∀ᶠ p in plotFilter P.s, ∀ x ∈ p.s, SmoothGermWithin p.P Manifold.Orientation.realLine
    (f ∘ p.r) p.s x

namespace SmoothScalars
variable {a b : P → ℝ}

lemma const (k : ℝ) : SmoothScalars (fun _ : P => k) :=
  .of_forall fun _ _ _ => (smoothAt_const (B := Manifold.Orientation.realLine) k).smoothGermWithin

lemma pull (h : SmoothScalars a) (j : Q ⟶ P) :
    SmoothScalars (fun q => a (j q)) :=
  (Skein.Cylinder.plotFilter_reindex (Topology.Prism.piecewiseLinear j)).eventually h

lemma edge : SmoothScalars (fun x : Topology.Prism.interval => x.val) :=
  Skein.Cylinder.plotFilter_iff.mpr (.of_forall fun _ _ h => h.smooth)

lemma add (h : SmoothScalars a) (k : SmoothScalars b) :
    SmoothScalars (fun x => a x + b x) := by
  filter_upwards [h, k] with p c d x hx
  exact (c x hx).add (d x hx)

lemma sub (h : SmoothScalars a) (k : SmoothScalars b) :
    SmoothScalars (fun x => a x - b x) := by
  filter_upwards [h, k] with p c d x hx
  exact (c x hx).sub (d x hx)

lemma mul (h : SmoothScalars a) (k : SmoothScalars b) :
    SmoothScalars (fun x => a x * b x) := by
  filter_upwards [h, k] with p c d x hx
  exact (c x hx).mul (d x hx)

end SmoothScalars

structure SmoothIntervals (i : P → Interval) : Prop where
  center : SmoothScalars (fun p => (i p).c)
  radius : SmoothScalars (fun p => (i p).r)

namespace SmoothIntervals

lemma const (i : Interval) : SmoothIntervals (fun _ : P => i) := ⟨.const _, .const _⟩

variable {a b : P → Interval}

lemma pull (h : SmoothIntervals a) (j : Q ⟶ P) :
    SmoothIntervals (fun q => a (j q)) :=
  ⟨h.center.pull j, h.radius.pull j⟩

lemma mul (h : SmoothIntervals a) (k : SmoothIntervals b) :
    SmoothIntervals (fun p => a p * b p) :=
  ⟨h.center.add (h.radius.mul k.center), h.radius.mul k.radius⟩

lemma move (h : SmoothIntervals a) (k : SmoothIntervals b) (t : P ⟶ Topology.Prism.interval) :
    SmoothIntervals (fun p => (a p).move (b p) (t p)) :=
  let r := SmoothScalars.edge.pull t
  ⟨(((SmoothScalars.const 1).sub r).mul h.center).add (r.mul k.center),
    (((SmoothScalars.const 1).sub r).mul h.radius).add (r.mul k.radius)⟩

lemma edge (i j : Interval) : SmoothIntervals (P := Topology.Prism.interval) (i.move j) :=
  (const i).move (const j) (𝟙 Topology.Prism.interval)

private lemma here (x : Band) :
    LocalDiffeoAt openBand Manifold.Orientation.realLine Subtype.val x :=
  Manifold.Orientation.positive_band_val.regular x

private lemma band {n : ℕ} {A : OpenManifold n} {f : A.X → Band}
    {s : Set A.X} {x : A.X} (hx : x ∈ s)
    (h : SmoothGermWithin A Manifold.Orientation.realLine (fun y => (f y).val) s x) :
    SmoothGermWithin A openBand f s x :=
  ((here (f x)).localDiffeoAt_inv.smoothAt.compOn h hx).congr
    (((h.continuous hx).eventually (here (f x)).right).mono fun _ => Subtype.ext)

lemma rescaleSlot (U : Manifold.Collars.OrientedManifold 2) (h : SmoothIntervals a)
    (e : ∀ p, a p ≤ 1) :
    PlacementPiecewiseSmooth (fun p => Sweep.rescaleSlot U (a p)) := by
  filter_upwards [h.center, h.radius] with p hc hr z hz
  let A := p.P.prod (U.toOpenManifold.prod openBand)
  change SmoothGermWithin A (U.toOpenManifold.prod openBand)
    (fun y => (y.2.1, (a (p.r y.1)).restrictToBand y.2.2)) (Prod.fst ⁻¹' p.s) z

  have base : SmoothGermWithin A (U.toOpenManifold.prod openBand) Prod.snd (Prod.fst ⁻¹' p.s) z :=
    smoothAt_snd.smoothGermWithin
  have mem : z ∈ Prod.fst ⁻¹' p.s := hz
  refine base.fst.pair (band mem ?_)
  have fst : SmoothGermWithin A p.P Prod.fst (Prod.fst ⁻¹' p.s) z := smoothAt_fst.smoothGermWithin
  have c := (hc _ hz).comp fst mem self_mem_nhdsWithin
  have r := (hr _ hz).comp fst mem self_mem_nhdsWithin
  exact (c.add (r.mul ((here _).smoothAt.compOn base.snd mem))).congr
    (.of_forall fun _ => (Interval.restrictToBand_val (e _) _).symm)

lemma window (c : Sweep.Slots U M) (h : SmoothIntervals a) (s : c.ok k)
    (e : ∀ p, a p ≤ k) :
    SmoothWindows (fun p => c.window (a p)) := by
  change PlacementPiecewiseSmooth (fun p => c.slot (a p))
  rw [funext fun p => c.sub s (e p)]
  exact (((const k⁻¹).mul h).rescaleSlot U (fun p => Interval.inv_le (e p))).thenP
    (PlacementPiecewiseSmooth.const _)

end SmoothIntervals

structure AdmissibleInterval (c : Sweep.Slots U M) (V : SupportPair M.inside.X) (i : Interval) :
    Prop where
  ok : c.ok i
  support : (c.window i).support ≤ V

structure Leg (c : Sweep.Slots U M) (V : SupportPair M.inside.X) (i j : Interval) : Prop where
  lo : AdmissibleInterval c V i
  hi : AdmissibleInterval c V j
  span : c.ok (i ⊔ j)

/-- Allowed field of motion. -/
def safe (c : Sweep.Slots U M) (V : SupportPair M.inside.X) (S : SupportPair U.cylinder.inside.X) :=
  ∀ i, c.ok i → supportPush (c.window i).e.f S ≤ V

variable {c : Sweep.Slots U M} {V : SupportPair M.inside.X}

lemma safe.mono {S T} (h : safe c V T) (s : S ≤ T) : safe c V S :=
  fun i e => (supportPush_mono s).trans (h i e)

lemma safe.bot : safe c V ⊥ :=
  fun _ _ => back_push.mp bot_le

lemma safe.top (S) : safe c ⊤ S := fun _ _ => le_top

lemma safe.sup {S T} (h : safe c V S) (k : safe c V T) :
    safe c V (S ⊔ T) :=
  fun i e => back_push.mp
    (sup_le (back_push.mpr (h i e)) (back_push.mpr (k i e)))

lemma safe.rescaleSlot {S} (h : safe c V S) (e : j ≤ 1) :
    safe c V (supportPush (inside U 1 j).e.f S) := by
  intro i a
  rw [supportPush_comp]
  change supportPush ((c.window i).pre _).e.f _ ≤ _
  rw [c.mul_window a e]
  exact h _ (c.mono a (i.mul_le_self e))

lemma AdmissibleInterval.mono (h : AdmissibleInterval c V k) (a : i ≤ k) :
    AdmissibleInterval c V i :=
  ⟨c.mono h.ok a, (c.support_mono h.ok a).trans h.support⟩

lemma AdmissibleInterval.leg (h : AdmissibleInterval c V k) (a : i ≤ k) (b : j ≤ k) :
    Leg c V i j :=
  ⟨h.mono a, h.mono b, c.mono h.ok (sup_le a b)⟩

lemma AdmissibleInterval.top (h : c.ok i) : AdmissibleInterval c ⊤ i := ⟨h, le_top⟩

def totalSupportSupport (c : Sweep.Slots U M) (V : SupportPair M.inside.X) (i j : Interval) :=
  V ⊓ (c.window (i ⊔ j)).support

namespace Leg

variable (L : Leg c V i j)

include L

lemma support_mono {l r} (a : l ≤ i ⊔ j) (b : r ≤ i ⊔ j) :
    totalSupportSupport c V l r ≤ totalSupportSupport c V i j :=
  inf_le_inf le_rfl (c.support_mono L.span (sup_le a b))

lemma into {k} (e : AdmissibleInterval c V k) (a : k ≤ i ⊔ j) :
    (c.window k).support ≤ totalSupportSupport c V i j :=
  le_inf e.support (c.support_mono L.span a)

lemma start : (c.window i).support ≤ totalSupportSupport c V i j :=
  L.into L.lo le_sup_left

lemma stop : (c.window j).support ≤ totalSupportSupport c V i j :=
  L.into L.hi le_sup_right

lemma mono {l r} (a : l ≤ i) (b : r ≤ j) : Leg c V l r :=
  ⟨L.lo.mono a, L.hi.mono b, c.mono L.span (sup_le_sup a b)⟩

lemma split_l (e : AdmissibleInterval c V k) (a : k ≤ i ⊔ j) :
    Leg c V i k :=
  ⟨L.lo, e, c.mono L.span (sup_le le_sup_left a)⟩

lemma split_r (e : AdmissibleInterval c V k) (a : k ≤ i ⊔ j) :
    Leg c V k j :=
  ⟨e, L.hi, c.mono L.span (sup_le a le_sup_right)⟩

end Leg

variable {c : AnnularChart U M}

lemma AdmissibleInterval.short (h : AdmissibleInterval c.slots V i) : i.Short := h.ok

lemma AdmissibleInterval.shift (h : AdmissibleInterval c.slots V i) (n : ℤ) :
    AdmissibleInterval c.slots V (Interval.shift n * i) :=
  ⟨h.short.shift _, by rw [c.window_shift]; exact h.support⟩

lemma AdmissibleInterval.dn (h : AdmissibleInterval c.slots V i) :
    AdmissibleInterval c.slots V i.dn := h.shift _

lemma Leg.short (h : Leg c.slots V i j) : (i ⊔ j).Short := h.span

lemma Leg.shift (h : Leg c.slots V i j) (n : ℤ) :
    Leg c.slots V (Interval.shift n * i) (Interval.shift n * j) :=
  ⟨h.lo.shift _, h.hi.shift _, by rw [← Interval.mul_sup]; exact h.short.shift _⟩

lemma totalSupport_shift (c : AnnularChart U M) (V i j n) :
    totalSupportSupport c.slots V (Interval.shift n * i) (Interval.shift n * j) =
      totalSupportSupport c.slots V i j := by
  rw [totalSupportSupport, ← Interval.mul_sup, c.window_shift]
  rfl

variable {c : Sweep.Slots U M}

def allowedSupport (g : Prop) (x : Term X True t s) := (framedSupport x).footprint g

lemma allowedSupport_le (g : Prop) (x : Term X True t s) : allowedSupport g x ≤ fullSupport x :=
  RawSupport.footprint_fullSupport

lemma area_allowedSupport {p q : P} (g : Prop) (x : Term X True t s) :
    Sweep.area (TermPath.const (g := g) p q x).atP ≤ allowedSupport g x := by
  let pth := TermPath.const (g := g) p q x
  exact area_const (pth.atP p)

def AdmissibleSweepTerm (c : Sweep.Slots U M) (V : SupportPair M.inside.X) (g : Prop)
    (z : Term X True t (vacuumStrip U)) :=
  safe c V (allowedSupport g z)

lemma AdmissibleSweepTerm.safe {z : Term X True t (vacuumStrip U)}
    (hz : AdmissibleSweepTerm c V g z) : safe c V (allowedSupport g z) := hz

lemma AdmissibleSweepTerm.frame {z : Term X True t (vacuumStrip U)}
    (hz : AdmissibleSweepTerm c V g z) (m : j ≤ 1) :
    AdmissibleSweepTerm c V g ((inside U 1 j).up z) :=
  (hz.safe.rescaleSlot m).mono (((inside U 1 j).up_inside z).footprint
      (inside U 1 j).e.embedding.isOpenMap
    (inside U 1 j).e.inj)

lemma AdmissibleSweepTerm.top (z : Term X True t (vacuumStrip U)) :
    AdmissibleSweepTerm c ⊤ g z := safe.top _

lemma AdmissibleSweepTerm.empty : AdmissibleSweepTerm c V g (empty X True U.cylinder) :=
  safe.bot.mono ((allowedSupport_le ..).trans_eq (fullSupport_empty ..))

lemma SmoothWindows.area_up
    {t : P → ∀ i, Skein.WeightedTangle.Site (K i)} {A : P → Window N M}
    (pp : SmoothWindows A) {x : ∀ p, Term X g (t p) (vac N)}
    (h : ∀ p, supportPush (A p).e.f (Sweep.area x) ≤ V) :
    Sweep.area (fun p => (A p).up (x p)) ≤ V := by
  apply back_push.mp
  refine (pp.path_push x).trans (back_push.mp ?_)
  have s : familyFootprint x ≤ supportBack Prod.snd (Sweep.area x) := back_push.mpr le_rfl
  exact s.trans ⟨fun z r => (back_push.mpr (h z.1)).1 r,
    fun z r => (back_push.mpr (h z.1)).2 r⟩

lemma area_slots {t : P → ∀ i, Skein.WeightedTangle.Site (K i)}
    {x : ∀ p, Term X g (t p) (vacuumStrip U)}
    (s : safe c V (Sweep.area x)) (h : c.ok k)
    {a : P → Interval} (pp : SmoothIntervals a) (e : ∀ p, a p ≤ k) :
    Sweep.area (fun p => (c.window (a p)).up (x p)) ≤ V ⊓ (c.window k).support :=
  (pp.window c h e).area_up fun p =>
    le_inf (s _ (c.mono h (e p)))
      (((c.window _).push_le _).trans (c.support_mono h (e p)))

lemma move_smoothFamily (c : Sweep.Slots U M) (s : c.ok (i ⊔ j)) :
    SmoothWindows (P := Topology.Prism.interval) (fun r => c.window (i.move j r)) :=
  (SmoothIntervals.edge i j).window c s (Interval.move_le le_sup_left le_sup_right)

/-- Straight sweep. -/
def movingWindowPath (c : Sweep.Slots U M) (g : Prop) (s : c.ok (i ⊔ j))
    (z : Term X True t (vacuumStrip U)) :
    TermPath X g (fun _ : Topology.Prism.interval => t) (fun _ => vac M) 0 1 :=
  (move_smoothFamily c s).lift (TermPath.const 0 1 z)

lemma movingWindowPath_markedWire (c : Sweep.Slots U M) (g : Prop) (s : c.ok (i ⊔ j))
    (z : Term X True t (vacuumStrip U)) (r) :
    markedWire ((movingWindowPath c g s z).atP r) =
      (markedWire z).push (c.window (i.move j r)).e :=
  (c.window (i.move j r)).markedWire_up ((TermPath.const (g := g)
    (0 : Topology.Prism.interval) 1 z).atP r)

lemma movingWindowPath_lo (c : Sweep.Slots U M) (g : Prop) (s : c.ok (i ⊔ j))
    (z : Term X True t (vacuumStrip U)) :
    (movingWindowPath c g s z).lo = (c.window i).up z := by
  change (c.window (i.move j 0)).up z = _
  rw [Interval.move_zero]

lemma movingWindowPath_hi (c : Sweep.Slots U M) (g : Prop) (s : c.ok (i ⊔ j))
    (z : Term X True t (vacuumStrip U)) :
    (movingWindowPath c g s z).hi = (c.window j).up z := by
  change (c.window (i.move j 1)).up z = _
  rw [Interval.move_one]

lemma zone_movingWindowPath (c : Sweep.Slots U M) (g : Prop) (s : c.ok (i ⊔ j))
    (z : Term X True t (vacuumStrip U)) :
    zone (movingWindowPath c g s z) ≤ (c.window (i ⊔ j)).support :=
  (move_smoothFamily c s).zone_lift _ fun r =>
    ((c.window _).push_le _).trans
      (c.support_mono s (Interval.move_le le_sup_left le_sup_right r))

lemma Leg.zone_le (L : Leg c V i j) {z : Term X True t (vacuumStrip U)}
    (hz : AdmissibleSweepTerm c V g z) :
    zone (movingWindowPath c g L.span z) ≤ totalSupportSupport c V i j := by
  refine Sweep.zone_le ?_ ?_ ?_
  · exact area_slots (hz.safe.mono (area_allowedSupport (p := (0 : Topology.Prism.interval))
          (q := 1) g z)) L.span
      (SmoothIntervals.edge i j) (Interval.move_le le_sup_left le_sup_right)
  · rw [movingWindowPath_lo]; exact ((c.window i).fullSupport_up _).trans L.start
  · rw [movingWindowPath_hi]; exact ((c.window j).fullSupport_up _).trans L.stop

lemma movingWindowPath_lift (h : c.ok k) (s : i ⊔ j ≤ k)
    (z : ClosedTerm X True (vacuumStrip U)) :
    (c.window k).lift (movingWindowPath (base U k) g s z) =
      movingWindowPath c g (c.mono h s) z := by
  refine TermPath.ext (funext fun r => ?_)
  let w := ((TermPath.const (g := g) (0 : Topology.Prism.interval) 1 z).atP r)
  change (c.window k).up ((inside U k (i.move j r)).up w) = _
  rw [Window.up_up, c.pre_window h ((Interval.move_le le_sup_left le_sup_right r).trans s)]
  rfl

namespace Leg

variable (L : Leg c V i j) (D : Transport W g) (d : Portless s)
    {z : ClosedTerm X True (vacuumStrip U)}
    (hz : AdmissibleSweepTerm c V g z)
    (b : ClosedTerm X True s) (h : Separated (fullSupport b) (totalSupportSupport c V i j))

abbrev left : Context X True (vacuumStrip U) s :=
  (c.window i).port d b (h.mono le_rfl L.start)

abbrev right : Context X True (vacuumStrip U) s :=
  (c.window j).port d b (h.mono le_rfl L.stop)

def path : ClosedPath X g (fun _ : Topology.Prism.interval => s) 0 1 :=
  under d b (movingWindowPath c g L.span z) (h.mono le_rfl (L.zone_le hz))

lemma path_markedWire (r) :
    markedWire ((L.path d hz b h).atP r) =
      markedWire b + (markedWire z).push (c.window (i.move j r)).e := by
  rw [path, markedWire_under, movingWindowPath_markedWire]

lemma path_lo :
    (L.path d hz b h).lo = (L.left d b h).fill z := by
  apply markedWire_ext; rw [markedWire_lo, path_markedWire, left, Window.markedWire_load, Window.markedWire_up, Interval.move_zero]

lemma path_hi :
    (L.path d hz b h).hi = (L.right d b h).fill z := by
  apply markedWire_ext; rw [markedWire_hi, path_markedWire, right, Window.markedWire_load, Window.markedWire_up, Interval.move_one]

def pass := D.transportId (L.path d hz b h)

lemma route :
    (L.pass D d hz b h).Route ((L.left d b h).fill z) ((L.right d b h).fill z) :=
  ⟨L.path_lo .., L.path_hi ..⟩

lemma pass_mem :
    L.pass D d hz b h ∈ transportStep D d (movingWindowPath c g L.span z) :=
  transportId_under_mem ..

lemma pass_short (a : AdmissibleInterval c V k) (s : i ⊔ j ≤ k)
    (e : Separated (fullSupport b) (c.window k).support) :
    L.pass D d hz b h =
      W.applyContext ((c.window k).port d b e) (D.transportId (movingWindowPath (base U k) g s z)) := by
  refine Step.unique _ (L.pass_mem ..) ?_ (markedWire_ext ?_)
  · have w := (c.window k).step_transportId_le D d (movingWindowPath (base U k) g s z)
    rw [movingWindowPath_lift a.ok s] at w
    exact Step.mono w ((c.window k).mem_step ..)
  · rw [(L.route D d hz b h).1, ContextAction.src_applyContext, Transport.src_transportId,
        movingWindowPath_lo,
      left, Window.markedWire_load, Window.markedWire_load, Window.up_up,
      c.pre_window a.ok (le_sup_left.trans s)]

end Leg

end Sweep

end

end OAI.Geometry.ExoticSphere
