import OAI.Geometry.Skein.CylinderDecorations
import OAI.Geometry.Skein.CylinderMovie.MovieOperations
import OAI.Geometry.Skein.PhasedTangle.OpenInclusion

/-!
Decorations concatenate along disjoint ordered intervals. A smooth family of spacings is realized by
a smooth family of cylinder operations.
-/

/-! Point and wide-family conventions for vertical operations. -/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle PhasedTangle.OpenInclusion TangleCategory EnhancedSewing

namespace Cylinder

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

def Boundary.seq (e d : Cylinder.Boundary h Y) (he : e.tgt = d.src) : Cylinder.Boundary h Y :=
  ⟨e.src, d.tgt, d.same.trans ((congrArg Boundary.phases he.symm).trans e.same)⟩

end Cylinder

namespace CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d c : Cylinder.Boundary h Y}

def constantDecoration (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    DecoratedTangle (Boundary.unit p).signature :=
  (ExtendedDecoration.through p).act

def defect (a : DecoratedTangle e.signature) : Field (infiniteCylinder Y) :=
  a.flat.field - pull (infiniteCylinder Y) Prod.fst e.src.field

lemma defect_inj {a b : DecoratedTangle e.signature} (h : defect a = defect b) : a = b := by
  have : a.flat = b.flat := ExtendedDecoration.ext (sub_left_inj.mp h)
  rw [← DecoratedTangle.flat_decoratedTangle a, ← DecoratedTangle.flat_decoratedTangle b, this]

lemma constantDecoration_flat (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    (constantDecoration p).flat = ExtendedDecoration.through p :=
  ExtendedDecoration.act_extendedDecoration _

lemma constantDecoration_defect (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    defect (constantDecoration p) = 0 := by
  rw [defect, constantDecoration_flat]
  change gaugePull _ _ 1 _ - _ = _
  rw [gaugePull_one]
  exact sub_self _

def inputs (e d : Cylinder.Boundary h Y) : Bool → Background h Y.cylinder
  | false => e.signature
  | true => d.signature

def pair (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature) :
    (i : Bool) → DecoratedTangle (inputs e d i) :=
  Bool.rec a b

abbrev RescaleOp (e : Cylinder.Boundary h Y) := Insertion (fun _ : Unit => e.signature) e.signature

abbrev JoinOp (ed : e.tgt = d.src) := Insertion (inputs e d) (e.seq d ed).signature

def Interval.bandMap (g : Interval) : Band → Band :=
  fun x => ⟨g.f x.val, by
    rw [mem_Ioo, ← abs_lt]
    exact g.fits_openBall ((g.openBall_f _).mpr (abs_lt.mpr x.property))⟩

def Interval.pushMark (g : Interval) : Field (infiniteCylinder Y) →+ Field (infiniteCylinder Y) :=
  OpenInclusion.stretch g.toHomothety

lemma Interval.pushMark_def (g : Interval) (p : Field (infiniteCylinder Y)) :
    g.pushMark p = pull (infiniteCylinder Y) (B := infiniteCylinder Y)
      (Prod.map id g.toHomothety⁻¹.f) p :=
  stretch_pull ..

lemma Interval.pushMark_pick (g : Interval) (p : Field Y.toOpenManifold) :
    g.pushMark (pull (infiniteCylinder Y) Prod.fst p) = pull (infiniteCylinder Y) Prod.fst p :=
  stretch_through ..

lemma Interval.pushMark_one (p : Field (infiniteCylinder Y)) : Interval.pushMark 1 p = p :=
  stretch_one _

lemma Interval.pushMark_mul (a b : Interval) (p : Field (infiniteCylinder Y)) :
    Interval.pushMark (a*b) p = a.pushMark (b.pushMark p) :=
  stretch_mul ..

structure RescaleSpec (g : Interval) (f : RescaleOp e) : Prop where
  place : (f.placements ()).f = Prod.map id g.bandMap
  gauge : f.gauges = 1
  charge (a : DecoratedTangle e.signature) :
    defect (f.insert (fun _ => a)) = g.pushMark (defect a)

structure JoinSpec {ed : e.tgt = d.src} (g : OrderedPair) (f : JoinOp ed) : Prop where
  placeL : (f.placements false).f = Prod.map id g.l.bandMap
  placeR : (f.placements true).f = Prod.map id g.r.bandMap
  gauge : f.gauges = 1

  charge (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature) :
    defect (f.insert (pair a b)) = g.l.pushMark (defect a) + g.r.pushMark (defect b)

/-- The vertical action, unary and binary parts with common endpoints. Binary input `false` is
first. -/
class IntervalOperations where
  rescaleOp {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (e : Cylinder.Boundary h Y) (g : Interval) : RescaleOp e
  joinOp {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y} (ed : e.tgt = d.src) (g : OrderedPair) : JoinOp ed

  rescaleSpec {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (e : Cylinder.Boundary h Y) (g : Interval) :
    RescaleSpec g (rescaleOp e g)
  joinSpec {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y} (ed : e.tgt = d.src) (g : OrderedPair) :
    JoinSpec g (joinOp ed g)

  rescaleFamily {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {k : ℕ} {P : OpenManifold k} [T2Space P.X]
    {s : Set P.X} {e : P.X → Cylinder.Boundary h Y} {g : P.X → Interval} :
    IsCompact s → Cylinder.BoundaryFamily P s e → HeightFamily P s g →
      InsertionFamilyOn P s (fun p => rescaleOp (e p) (g p))
  joinFamily {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {k : ℕ} {P : OpenManifold k} [T2Space P.X]
    {s : Set P.X} {e d : P.X → Cylinder.Boundary h Y} (ed : ∀ p, (e p).tgt = (d p).src)
    {g : P.X → OrderedPair} :
    IsCompact s → Cylinder.BoundaryFamily P s e → Cylinder.BoundaryFamily P s d → OrderedPair.Family P s g →
      InsertionFamilyOn P s (fun p => joinOp (ed p) (g p))

variable [IntervalOperations]
export IntervalOperations (rescaleOp joinOp rescaleSpec joinSpec rescaleFamily joinFamily)

def rescale (a : DecoratedTangle e.signature) (g : Interval) : DecoratedTangle e.signature :=
  (rescaleOp e g).insert fun _ => a

def concat (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature) (ed : e.tgt = d.src)
    (g : OrderedPair) :
    DecoratedTangle (e.seq d ed).signature :=
  (joinOp ed g).insert (pair a b)

lemma rescale_defect (a : DecoratedTangle e.signature) (g : Interval) :
    defect (rescale a g) = g.pushMark (defect a) :=
  (rescaleSpec e g).charge a

lemma concat_defect (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (g : OrderedPair) :
    defect (concat a b ed g) = g.l.pushMark (defect a) + g.r.pushMark (defect b) :=
  (joinSpec ed g).charge a b

lemma rescale_flat (a : DecoratedTangle e.signature) (g : Interval) :
    (rescale a g).flat.field = g.pushMark a.flat.field := by
  have h := rescale_defect a g
  rw [defect, defect, map_sub, Interval.pushMark_pick] at h
  exact sub_left_inj.mp h

lemma concat_flat (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (g : OrderedPair) :
    (concat a b ed g).flat.field =
      g.l.pushMark a.flat.field + g.r.pushMark b.flat.field
        - pull (infiniteCylinder Y) Prod.fst d.src.field := by
  have h := concat_defect a b ed g
  rw [defect, defect, defect, map_sub, map_sub, Interval.pushMark_pick, Interval.pushMark_pick] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, show (e.seq d ed).src = e.src from rfl]
  abel

lemma concat_left (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (g : OrderedPair)
    (z : (infiniteCylinder Y).X) (h : z.2 ≤ g.r.lo) :
    (concat a b ed g).flat.field z = g.l.pushMark a.flat.field z := by
  rw [concat_flat, Pi.sub_apply, Pi.add_apply]
  have hr : g.r.pushMark b.flat.field z = pull (infiniteCylinder Y) Prod.fst d.src.field z := by
    rw [← Interval.pushMark_pick g.r d.src.field]
    rw [Interval.pushMark_def, Interval.pushMark_def]
    apply pull_mono
    rw [b.flat.west _ ((g.r.low _).mpr h), gaugePull_one]
  rw [hr, add_sub_cancel_right]

lemma concat_right (a : DecoratedTangle e.signature) (b : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (g : OrderedPair)
    (z : (infiniteCylinder Y).X) (h : g.l.hi ≤ z.2) :
    (concat a b ed g).flat.field z = g.r.pushMark b.flat.field z := by
  rw [concat_flat, Pi.sub_apply, Pi.add_apply]
  have hl : g.l.pushMark a.flat.field z = pull (infiniteCylinder Y) Prod.fst d.src.field z := by
    rw [← Interval.pushMark_pick g.l d.src.field, Interval.pushMark_def, Interval.pushMark_def]
    apply pull_mono
    rw [a.flat.east _ ((g.l.high _).mpr h), gaugePull_one, ed]
  rw [hl, add_sub_cancel_left]

lemma rescale_one (a : DecoratedTangle e.signature) : rescale a 1 = a :=
  defect_inj (by rw [rescale_defect, Interval.pushMark_one])

lemma rescale_constantDecoration (p : PhasedTangle.Boundary h Y.toOpenManifold) (g : Interval) :
    rescale (constantDecoration p) g = constantDecoration p :=
  defect_inj (by rw [rescale_defect, constantDecoration_defect, map_zero])

lemma constantDecoration_concat (a : DecoratedTangle e.signature) (g : OrderedPair) :
    concat (constantDecoration e.src) a rfl g = rescale a g.r := by
  apply defect_inj
  change defect (concat (constantDecoration e.src) a rfl g) = defect (rescale a g.r)
  rw [concat_defect, rescale_defect, constantDecoration_defect, map_zero, zero_add]

lemma concat_constantDecoration (a : DecoratedTangle e.signature) (g : OrderedPair) :
    concat a (constantDecoration e.tgt) rfl g = rescale a g.l := by
  apply defect_inj
  change defect (concat a (constantDecoration e.tgt) rfl g) = defect (rescale a g.l)
  rw [concat_defect, rescale_defect, constantDecoration_defect, map_zero, add_zero]

lemma align {a b u v : OrderedPair} (l : b.l * a.l = u.l) (m : b.l * a.r = u.r * v.l)
    (r : b.r = u.r * v.r)
    (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
      (z : DecoratedTangle c.signature) (xy : e.tgt = d.src) (yz : d.tgt = c.src) :
    concat (concat x y xy a) z yz b = concat x (concat y z yz v) xy u := by
  apply defect_inj
  change defect (concat (concat x y xy a) z yz b) = defect (concat x (concat y z yz v) xy u)
  simp only [concat_defect, map_add, ← Interval.pushMark_mul]
  rw [l, m, r, add_assoc]

lemma thirds (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (z : DecoratedTangle c.signature)
    (xy : e.tgt = d.src) (yz : d.tgt = c.src) :
    concat (concat x y xy .half) z yz .late = concat x (concat y z yz .half) xy .early :=
  align OrderedPair.alignL OrderedPair.alignM OrderedPair.alignR ..

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

omit [IntervalOperations] in
lemma constantDecoration_family {p : P.X → PhasedTangle.Boundary h Y.toOpenManifold}
    (hp : BoundaryFamilyOn P s p) :
    DecoratedTangleFamilyOn P s (fun z => constantDecoration (p z)) :=
  (ExtendedDecorationFamily.through hp).act

variable [T2Space P.X]
  {e d : P.X → Cylinder.Boundary h Y} {a : (p : P.X) → DecoratedTangle (e p).signature}
  {b : (p : P.X) → DecoratedTangle (d p).signature}

lemma rescale_family (hs : IsCompact s) (ha : DecoratedTangleFamilyOn P s a)
    {g : P.X → Interval} (hg : HeightFamily P s g) :
    DecoratedTangleFamilyOn P s (fun p => rescale (a p) (g p)) :=
  (rescaleFamily hs (.of_signature ha.background) hg).insert_familyOn .refl hs _ (fun _ => ha)

lemma concat_family (hs : IsCompact s) (ha : DecoratedTangleFamilyOn P s a)
    (hb : DecoratedTangleFamilyOn P s b)
    (ed : ∀ p, (e p).tgt = (d p).src) {g : P.X → OrderedPair} (hg : OrderedPair.Family P s g) :
    DecoratedTangleFamilyOn P s (fun p => concat (a p) (b p) (ed p) (g p)) :=
  (joinFamily ed hs (.of_signature ha.background) (.of_signature hb.background) hg).insert_familyOn
    .refl hs (fun p => pair (a p) (b p)) (by rintro (_|_); exact ha; exact hb)

end CylinderReparam

end

end OAI.Geometry.Skein

/-! Vertical spacing-motion paths. -/

namespace OAI.Geometry.Skein.CylinderReparam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle TangleCategory EnhancedSewing CylinderMovie

variable [IntervalOperations] {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {e d c : Cylinder.Boundary h Y}

def rescaleIsotopy (e : Cylinder.Boundary h Y) (a b : Interval) :
    OperationPath (rescaleOp e a) (rescaleOp e b) where
  curve t := rescaleOp e (a.slide b t)
  start := by rw [Interval.slide_zero]
  finish := by rw [Interval.slide_one]
  smoothFamily := rescaleFamily (show IsCompact unitIntervalSet from isCompact_Icc) (.of_signature (.const _)) (Interval.slide_high a b)

def rescalePath (x : DecoratedTangle e.signature) (a b : Interval) :
    ObjectPath (rescale x a) (rescale x b) :=
  (rescaleIsotopy e a b).onAct x

lemma rescalePath_curve (x : DecoratedTangle e.signature) (a b : Interval) :
    (rescalePath x a b).curve = fun t => rescale x (a.slide b t) := rfl

def concatPath (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (a b : OrderedPair) :
    ObjectPath (concat x y ed a) (concat x y ed b) where
  curve t := concat x y ed (a.slide b t)
  start := by rw [OrderedPair.slide_zero]
  finish := by rw [OrderedPair.slide_one]
  smoothFamily := concat_family (show IsCompact unitIntervalSet from isCompact_Icc) (.const x) (.const y)
    (fun _ => ed) (OrderedPair.slide_family ..)

/-- The unitors, by moving the occupied slot from one half to the whole band. -/
def unitorL (x : DecoratedTangle e.signature) :
    ObjectPath (concat (constantDecoration e.src) x rfl .half) x where
  curve := (rescalePath x OrderedPair.half.r 1).curve
  start := (rescalePath x OrderedPair.half.r 1).start.trans (constantDecoration_concat _ _).symm
  finish := (rescalePath x OrderedPair.half.r 1).finish.trans (rescale_one x)
  smoothFamily := (rescalePath x OrderedPair.half.r 1).smoothFamily

def unitorR (x : DecoratedTangle e.signature) :
    ObjectPath (concat x (constantDecoration e.tgt) rfl .half) x where
  curve := (rescalePath x OrderedPair.half.l 1).curve
  start := (rescalePath x OrderedPair.half.l 1).start.trans (concat_constantDecoration _ _).symm
  finish := (rescalePath x OrderedPair.half.l 1).finish.trans (rescale_one x)
  smoothFamily := (rescalePath x OrderedPair.half.l 1).smoothFamily

def associateFirst (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (z : DecoratedTangle c.signature)
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    ObjectPath (concat (concat x y ed .half) z dc .half)
      (concat x (concat y z dc .half) ed .early) :=
  { concatPath (concat x y ed .half) z dc .half .late with
    finish := (concatPath _ _ _ _ _).finish.trans (thirds x y z ed dc) }

def associateLast (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (z : DecoratedTangle c.signature)
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    ObjectPath (concat x (concat y z dc .half) ed .early)
      (concat x (concat y z dc .half) ed .half) :=
  concatPath x (concat y z dc .half) ed .early .half

open Skein

variable [HasMovieOperations] {K : BallOperations}

abbrev concatPathClass {x x' : DecoratedTangle e.signature} {y y' : DecoratedTangle d.signature}
    (a : Movie K x x') (b : Movie K y y') (ed : e.tgt = d.src) (g : OrderedPair) :
    Movie K (concat x y ed g) (concat x' y' ed g) :=
  placeBinary (joinOp ed g) a b

end

end OAI.Geometry.Skein.CylinderReparam

namespace OAI.Geometry.Skein.CylinderReparam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle TangleCategory EnhancedSewing

abbrev Intervals := List Interval

namespace Intervals

def Spaced (t : Intervals) : Prop := t.Pairwise (fun a b => a.hi ≤ b.lo)

lemma spaced_nil : Spaced [] := .nil

lemma spaced_cons (a : Interval) (t : Intervals) :
    Spaced (a::t) ↔ (∀ b ∈ t, a.hi ≤ b.lo) ∧ Spaced t :=
  List.pairwise_cons

lemma spaced_one (a : Interval) : Spaced [a] :=
  (spaced_cons ..).mpr ⟨by simp, spaced_nil⟩

def scale (g : Interval) (t : Intervals) : Intervals := t.map (g * ·)

lemma scale_scale (g h : Interval) (t : Intervals) :
    scale g (scale h t) = scale (g*h) t := by
  simp only [scale, List.map_map, Function.comp_def, mul_assoc]

lemma scale_one (t : Intervals) : scale 1 t = t := by simp [scale]

lemma scale_length (g : Interval) (t : Intervals) : (scale g t).length = t.length :=
  List.length_map ..

lemma scale_spaced (g : Interval) (t : Intervals) : Spaced (scale g t) ↔ Spaced t := by
  simp only [scale, Spaced, List.pairwise_map, LittleDisk.hi_mul, LittleDisk.lo_mul,
      g.mono.le_iff_le]

def orderedPair (t u : Intervals) (g : OrderedPair) : Intervals := scale g.l t ++ scale g.r u

lemma orderedPair_length (t u : Intervals) (g : OrderedPair) :
    (orderedPair t u g).length = t.length + u.length := by
  rw [orderedPair, List.length_append, scale_length, scale_length]

lemma orderedPair_spaced {t u : Intervals} (ht : Spaced t) (hu : Spaced u) (g : OrderedPair) :
    Spaced (orderedPair t u g) := by
  refine List.pairwise_append.mpr ⟨(scale_spaced ..).mpr ht, (scale_spaced ..).mpr hu, ?_⟩
  intro a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact (LittleDisk.nest_hi ..).trans (g.le.trans (LittleDisk.nest_lo ..))

lemma orderedPair_thirds (t u v : Intervals) :
    orderedPair (orderedPair t u .half) v .late = orderedPair t (orderedPair u v .half) .early := by
  have sc (g : Interval) (t u : Intervals) :
      scale g (t++u) = scale g t ++ scale g u := List.map_append
  simp only [orderedPair, sc, scale_scale, List.append_assoc, OrderedPair.alignL,
      OrderedPair.alignM, OrderedPair.alignR]

lemma orderedPair_nil_left (u : Intervals) (g : OrderedPair) :
    orderedPair [] u g = scale g.r u := rfl

lemma orderedPair_nil_right (t : Intervals) (g : OrderedPair) : orderedPair t [] g = scale g.l t :=
  List.append_nil ..

def slide (t u : Intervals) (r : ℝ) : Intervals :=
  List.zipWith (fun a b => a.slide b r) t u

lemma slide_length {t u : Intervals} (h : t.length = u.length) (r : ℝ) :
    (slide t u r).length = t.length := by simp [slide,h]

lemma slide_zero {t u : Intervals} (h : t.length = u.length) : slide t u 0 = t := by
  apply List.ext_getElem (slide_length h _)
  intros; simp [slide, Interval.slide_zero]

lemma slide_one {t u : Intervals} (h : t.length = u.length) : slide t u 1 = u := by
  apply List.ext_getElem ((slide_length h _).trans h)
  intros; simp [slide, Interval.slide_one]

lemma slide_self (t : Intervals) (r : ℝ) : slide t t r = t := by
  apply List.ext_getElem (slide_length rfl _)
  intros; simp [slide, Interval.slide_self]

lemma slide_spaced {t u : Intervals} (ht : Spaced t) (hu : Spaced u) (r : ℝ) :
    Spaced (slide t u r) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [slide, List.getElem_zipWith]
  exact Interval.slide_le (List.pairwise_iff_getElem.mp ht i j _ _ hij)
    (List.pairwise_iff_getElem.mp hu i j _ _ hij) _

lemma scale_slide (t u : Intervals) (g : Interval) (r : ℝ) :
    scale g (slide t u r) = slide (scale g t) (scale g u) r := by
  simp only [slide, scale, List.map_zipWith, List.zipWith_map, Interval.mul_slide]

lemma slide_scale (a b : Interval) (t : Intervals) (r : ℝ) :
    scale (a.slide b r) t = slide (scale a t) (scale b t) r := by
  apply List.ext_getElem (by simp [slide, scale])
  intros; simp [slide, scale, Interval.slide_mul]

lemma orderedPair_slide {t t' : Intervals} (h : t.length = t'.length)
    (u u' : Intervals) (g : OrderedPair) (r : ℝ) :
    orderedPair (slide t t' r) (slide u u' r) g =
    slide (orderedPair t u g) (orderedPair t' u' g) r := by
  simp only [orderedPair, scale_slide]
  exact (List.zipWith_append (by rw [scale_length, scale_length, h])).symm

lemma slide_orderedPair (a b : OrderedPair) (t u : Intervals) (r : ℝ) :
    orderedPair t u (a.slide b r) = slide (orderedPair t u a) (orderedPair t u b) r := by
  change scale (a.l.slide b.l r) _ ++ scale (a.r.slide b.r r) _ = _
  rw [slide_scale, slide_scale]
  exact (List.zipWith_append (by rw [scale_length, scale_length])).symm

variable {k : ℕ}

inductive Family (P : OpenManifold k) (s : Set P.X) : (P.X → Intervals) → Prop
| nil : Family P s (fun _ => [])
| cons {a : P.X → Interval} {t : P.X → Intervals} :
    HeightFamily P s a → Family P s t → Family P s (fun p => a p :: t p)

variable {P : OpenManifold k} {s : Set P.X}

lemma Family.const (t : Intervals) : Family P s (fun _ => t) := by
  induction t with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.const _) ih

lemma Family.slide {t u : P.X → Intervals} (ht : Family P s t) (hu : Family P s u)
    {r : P.X → ℝ} (hr : SmoothChangeOn P R s (@Icc ℝ _ 0 1) r) :
    Family P s (fun p => slide (t p) (u p) (r p)) := by
  induction ht generalizing u with
  | nil => exact .nil
  | cons ha _ ih =>
    cases hu with
    | nil => exact .nil
    | cons hb hu =>
      exact .cons (Interval.slide_family ha hb hr.smooth hr.maps) (ih hu)

private lemma divide {a : P.X → Interval} (ha : HeightFamily P s a)
    {t : P.X → Intervals} (ht : Family P s t)
    (h : ∀ p b, b ∈ t p → b.closedBall ⊆ (a p).closedBall) :
    ∃ u, Family P s u ∧ ∀ p, t p = scale (a p) (u p) := by
  induction ht with
  | nil => exact ⟨_,.nil,fun _ => rfl⟩
  | @cons b t hb _ ih =>
    obtain ⟨u, hu, he⟩ := ih (fun p c hc => h p c (List.mem_cons_of_mem _ hc))
    choose c ec using fun p => (a p).factor (b p) (h p (b p) List.mem_cons_self)
    refine ⟨_, .cons (a := c) ?_ hu, fun p => congrArg₂ List.cons (ec p) (he p)⟩
    have e : (fun p => (c p).toHomothety) =
        fun p => (a p).toHomothety⁻¹ * (b p).toHomothety := by
      funext p
      rw [ec]
      exact (inv_mul_cancel_left ..).symm
    intro p hp
    rw [e]
    exact ((ha p hp).inv hp).mul (hb p hp)

private lemma allot {a : P.X → Interval} (ha : HeightFamily P s a)
    {t : P.X → Intervals} (ht : Family P s t)
    (h : ∀ p, Spaced (a p :: t p)) (ne : ∀ p, t p ≠ []) :
    ∃ b : P.X → Interval, ∃ u : P.X → Intervals,
      HeightFamily P s b ∧ Family P s u ∧
      (∀ p, (a p).hi ≤ (b p).lo) ∧ (∀ p, t p = scale (b p) (u p)) := by
  have high (p : P.X) : (a p).hi < 1 := by
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (ne p)
    exact (((spaced_cons ..).mp (h p)).1 g hg).trans_lt (g.lo_lt_hi.trans_le g.hi_le_one)
  let b (p) : Interval :=
    LittleDisk.interval ((a p).neg_one_le_lo.trans (a p).lo_lt_hi.le) le_rfl (high p)
  have hb : HeightFamily P s b := by
    intro p hp
    have hh : SmoothGermWithin P R (fun q => (a q).hi) s p := by
      simp only [Homothety.hi_eq]
      exact (ha p hp).c.add (ha p hp).r
    have ho : SmoothGermWithin P R (fun _ => (1 : ℝ)) s p := (smoothAt_const _).smoothGermWithin
    have half {f : P.X → ℝ} (hf : SmoothGermWithin P R f s p) :
        SmoothGermWithin P R (fun q => f q / 2) s p := by
      simp only [div_eq_mul_inv]
      exact hf.mul (smoothAt_const _).smoothGermWithin
    exact ⟨half (hh.add ho), half (ho.sub hh)⟩
  have inside (p : P.X) (g : Interval) (hg : g ∈ t p) : g.closedBall ⊆ (b p).closedBall := by
    rw [Homothety.closedBall_real, Homothety.closedBall_real]
    simp only [b, LittleDisk.lo_interval, LittleDisk.hi_interval]
    exact Icc_subset_Icc (((spaced_cons ..).mp (h p)).1 g hg) g.hi_le_one
  obtain ⟨u, hu, he⟩ := divide hb ht inside
  exact ⟨b, u, hb, hu, fun p => (LittleDisk.lo_interval ..).symm.le, he⟩

end Intervals

abbrev RelativeMarks (Y : Manifold.Collars.OrientedManifold 2) := List (Field (infiniteCylinder Y))

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d : Cylinder.Boundary h Y}

inductive ComposableMarks : Cylinder.Boundary h Y → RelativeMarks Y → Prop
| nil (p : PhasedTangle.Boundary h Y.toOpenManifold) : ComposableMarks (.unit p) []
| cons {e d : Cylinder.Boundary h Y} {i : RelativeMarks Y} (x : DecoratedTangle e.signature) (ed : e.tgt = d.src) :
    ComposableMarks d i → ComposableMarks (e.seq d ed) (defect x :: i)

lemma ComposableMarks.singleton (x : DecoratedTangle e.signature) : ComposableMarks e [defect x] :=
  ComposableMarks.cons (d := .unit e.tgt) x rfl (.nil e.tgt)

lemma ComposableMarks.append {i j : RelativeMarks Y} (hi : ComposableMarks e i)
    (hj : ComposableMarks d j)
    (ed : e.tgt = d.src) : ComposableMarks (e.seq d ed) (i ++ j) := by
  induction hi with
  | nil p =>
    change p = _ at ed
    subst p
    exact hj
  | @cons e b i x eb _ ih =>
    exact ComposableMarks.cons (d := b.seq d ed) x eb (ih ed)

def glueMarks (i : RelativeMarks Y) (t : Intervals) : Field (infiniteCylinder Y) :=
  (List.zipWith (fun p g => g.pushMark p) i t).sum

lemma glueMarks_nil (Y : Manifold.Collars.OrientedManifold 2) : glueMarks (Y := Y) [] [] = 0 := rfl

lemma glueMarks_cons (p : Field (infiniteCylinder Y)) (g : Interval) (i : RelativeMarks Y)
    (t : Intervals) :
    glueMarks (p::i) (g::t) = g.pushMark p + glueMarks i t := rfl

lemma glueMarks_append {i : RelativeMarks Y} {t : Intervals} (hi : i.length = t.length)
    (j : RelativeMarks Y) (u : Intervals) :
    glueMarks (i ++ j) (t ++ u) = glueMarks i t + glueMarks j u := by
  rw [glueMarks, List.zipWith_append hi, List.sum_append]
  rfl

lemma glueMarks_scale (i : RelativeMarks Y) (t : Intervals) (g : Interval) :
    glueMarks i (Intervals.scale g t) = g.pushMark (glueMarks i t) := by
  induction i generalizing t with
  | nil => exact (map_zero _).symm
  | cons p i ih =>
    cases t with
    | nil => exact (map_zero _).symm
    | cons a t =>
      change glueMarks _ (g*a :: Intervals.scale g t) = _
      rw [glueMarks_cons, glueMarks_cons, map_add, ih, Interval.pushMark_mul]

structure Realizes (x : DecoratedTangle e.signature) (i : RelativeMarks Y) (t : Intervals) :
    Prop where
  composableMarks : ComposableMarks e i
  length : i.length = t.length
  spaced : t.Spaced
  defect_eq : defect x = glueMarks i t

namespace Realizes

lemma singleton (x : DecoratedTangle e.signature) : Realizes x [defect x] [1] :=
  ⟨ComposableMarks.singleton x, rfl, Intervals.spaced_one
      _, by rw [glueMarks_cons, Interval.pushMark_one, glueMarks_nil, add_zero]⟩

lemma constantDecoration (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    Realizes (CylinderReparam.constantDecoration p) [] [] :=
  ⟨ComposableMarks.nil p, rfl, Intervals.spaced_nil, constantDecoration_defect p⟩

variable {i j : RelativeMarks Y} {t u : Intervals} {x : DecoratedTangle e.signature}

lemma unique {x' : DecoratedTangle e.signature} (hx : Realizes x i t) (hx' : Realizes x' i t) :
    x = x' :=
  defect_inj (hx.defect_eq.trans hx'.defect_eq.symm)

lemma same_length {x' : DecoratedTangle d.signature} (hx : Realizes x i t) (hx' : Realizes x' i u) :
    t.length = u.length :=
  hx.length.symm.trans hx'.length

variable [IntervalOperations]

lemma rescale (hx : Realizes x i t) (g : Interval) :
    Realizes (CylinderReparam.rescale x g) i (Intervals.scale g t) :=
  ⟨hx.composableMarks,by rw [Intervals.scale_length,hx.length],(Intervals.scale_spaced ..).mpr hx.spaced,
    by rw [rescale_defect,hx.defect_eq,glueMarks_scale]⟩

lemma concat {y : DecoratedTangle d.signature} (hx : Realizes x i t) (hy : Realizes y j u)
    (ed : e.tgt = d.src) (g : OrderedPair) :
    Realizes (CylinderReparam.concat x y ed g) (i++j) (Intervals.orderedPair t u g) where
  composableMarks := hx.composableMarks.append hy.composableMarks ed
  length := by rw [List.length_append,hx.length,hy.length,Intervals.orderedPair_length]
  spaced := Intervals.orderedPair_spaced hx.spaced hy.spaced _
  defect_eq := by
    rw [Intervals.orderedPair, glueMarks_append (hx.rescale g.l).length, glueMarks_scale,
        glueMarks_scale,
      concat_defect, hx.defect_eq, hy.defect_eq]

end Realizes

open Intervals

variable [IntervalOperations]

/-- Realize an entire smooth family of spacings. -/
theorem exists_realization {i : RelativeMarks Y} (hi : ComposableMarks e i) {k : ℕ}
    {P : OpenManifold k}
    [T2Space P.X] [Nonempty P.X] {s : Set P.X} (hs : IsCompact s)
    {t : P.X → Intervals} (ht : Family P s t)
    (hl : ∀ p, i.length = (t p).length) (hp : ∀ p, (t p).Spaced) :
    ∃ x : P.X → DecoratedTangle e.signature, DecoratedTangleFamilyOn P s x ∧ ∀ p,
      Realizes (x p) i (t p) := by
  obtain ⟨q⟩ := (inferInstance : Nonempty P.X)
  induction hi generalizing t with
  | nil p =>
    refine ⟨_, .const (constantDecoration p), fun v => ?_⟩
    rw [List.length_eq_zero_iff.mp (hl v).symm]
    exact Realizes.constantDecoration p
  | @cons e d i x ed hi ih =>
    cases ht with
    | nil => cases hl q
    | @cons a t ha ht =>
      have htl (p) : i.length = (t p).length :=
        Nat.succ.inj (hl p)
      by_cases empty : i = []
      · subst i
        cases hi
        rename_i p
        change e.tgt = p at ed
        subst p
        refine ⟨_, rescale_family hs (.const x) ha, fun v => ?_⟩
        change Realizes (rescale x (a v)) _ (a v :: t v)
        rw [List.length_eq_zero_iff.mp (htl v).symm]
        simpa only [scale, List.map_cons, List.map_nil, mul_one]
          using (Realizes.singleton x).rescale (a v)
      · have ne (p) : t p ≠ [] := by
          intro h
          exact empty (List.length_eq_zero_iff.mp (by rw [htl p, h];rfl))
        obtain ⟨b, u, hb, hu, hab, eq⟩ := allot ha ht hp ne
        let g (p) : OrderedPair := ⟨a p, b p, hab p⟩
        have ul (p) : i.length = (u p).length := by rw [htl p,eq,scale_length]
        have usp (p) : (u p).Spaced :=
          (scale_spaced ..).mp ((eq p) ▸ (((spaced_cons ..).mp (hp p)).2))
        obtain ⟨y, hy, hsy⟩ := ih hu ul usp
        refine ⟨_, concat_family hs (.const x) hy (fun _ => ed) (g := g) ⟨ha, hb⟩, fun p => ?_⟩
        have ef : a p :: t p = orderedPair [1] (u p) (g p) := by
          change _ = a p * 1 :: scale (b p) (u p)
          rw [mul_one, eq]
        change Realizes _ _ (a p :: t p)
        rw [ef]
        exact (Realizes.singleton x).concat (hsy p) ed (g p)

end

end OAI.Geometry.Skein.CylinderReparam
