import OAI.Geometry.Skein.CupCap.AmbientIsotopy

/-!
Cup charts place a collared movie in either input slot. An ambient isotopy slides the movie around
the cup.
-/

/-!
## `CupChart` geometry

The two slots are the affine rectangular placements, with time increasing in the left slot
and decreasing in the right.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff
open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y} {x y : DecoratedTangle e.signature}

lemma lower_here (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (lowerMap _) z := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation lower :=
    Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_pos_val.comp
      (Manifold.Orientation.positive_real (f := fun x => x/2) (by fun_prop)
        (fun _ => by rw [deriv_div_const,deriv_id'']; norm_num)))
  exact localDiffeoAt_id.prod (p.regular z.2)

lemma upper_here (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (upperMap _) z := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation upper :=
    Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_pos_val.comp
      (Manifold.Orientation.positive_real (f := fun x => (1+x)/2) (by fun_prop)
        (fun _ => by rw [deriv_div_const,deriv_const_add,deriv_id'']; norm_num)))
  exact localDiffeoAt_id.prod (p.regular z.2)

abbrev reverseTime (Y : Manifold.Collars.OrientedManifold 2) :
    (MovieDomain Y).X → (MovieDomain Y).X :=
  Prod.map id backward

abbrev reverseWidth (Y : Manifold.Collars.OrientedManifold 2) :
    (MovieDomain Y).X → (MovieDomain Y).X :=
  Prod.map (flipBand Y) id

abbrev inset (g : Interval) : (MovieDomain Y).X → (MovieDomain Y).X :=
  Prod.map (Prod.map id g.bandMap) id

lemma time_here (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (reverseTime Y) z := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation.neg backward :=
    Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_pos_val.comp
      (Manifold.Orientation.negative_real (f := fun x => 1-x) (by fun_prop)
        (fun _ => by rw [deriv_const_sub,deriv_id'']; norm_num)))
  exact localDiffeoAt_id.prod (p.regular z.2)

lemma time_twice (z : (MovieDomain Y).X) : reverseTime Y (reverseTime Y z) = z :=
  Prod.ext rfl (Subtype.ext (sub_sub_cancel _ _))

lemma width_here (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (reverseWidth Y) z :=
  (flipBand_here z.1).prod localDiffeoAt_id

lemma width_twice (z : (MovieDomain Y).X) : reverseWidth Y (reverseWidth Y z) = z :=
  Prod.ext (flipBand_involutive _) rfl

lemma inset_here (g : Interval) (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (inset g) z := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.bandOrientation g.bandMap :=
    Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_band_val.comp
      (Manifold.Orientation.positive_real (scale_smooth g.toHomothety)
        (fun x => by rw [(SmoothCutoff.scale_deriv _ _).deriv]; exact g.pos)))
  exact (localDiffeoAt_id.prod (p.regular z.1.2)).prod localDiffeoAt_id

inductive Side
 | left | right

def Side.offset : Side → ℝ
  | .left => 5
  | .right => -5

structure CupChart (d : ℝ) where
  g : OrderedPair
  s : SmoothCutoff
  fix : s.Fix d
  pos : 0 < d
  lt : d < 1

namespace CupChart

variable {d : ℝ} (D : CupChart d)

abbrev scalar := accelerate (D.s.cupFlow D.g)

lemma cupCoordinates : CupCoordinates D.scalar D.g.l.hi 0 :=
  (D.s.cup_coords D.g.l.neg_one_le_lo D.g.r.hi_le_one D.g.le).accelerate_cupCoordinates

abbrev B (z : (MovieDomain Y).X) := D.scalar (plot z)

abbrev L (z : (MovieDomain Y).X) := D.cupCoordinates.len (plot z)

lemma extBL {z z' : (MovieDomain Y).X} (hz : D.B z ∈ Band)
    (hb : base z = base z') (hB : D.B z = D.B z') (hL : D.L z = D.L z') : z = z' :=
  movieDomain_ext hb (D.cupCoordinates.coords_bij.injOn
    ⟨plot_mem _, hz⟩ ⟨plot_mem _, show D.B z' ∈ Band from hB ▸ hz⟩
    (Prod.ext hB hL))

lemma bounds {z : (MovieDomain Y).X} (hz : D.B z ∈ Band) : D.L z ∈ Ioo (-6) 6 :=
  (D.cupCoordinates.coords_maps ⟨plot_mem _, hz⟩).2

def slot : Side → (MovieDomain Y).X → (MovieDomain Y).X
  | .left => upperMap _ ∘ inset D.g.l
  | .right => upperMap _ ∘ inset D.g.r ∘ reverseWidth Y ∘ reverseTime Y

lemma base_slot (i) (z : (MovieDomain Y).X) : base (D.slot i z) = base z := by
  cases i <;> rfl

lemma slot_here (i) (z : (MovieDomain Y).X) :
    LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) (D.slot i) z := by
  cases i with
  | left => exact (upper_here _).comp (inset_here _ z)
  | right =>
    exact (upper_here _).comp ((inset_here _ _).comp ((width_here _).comp (time_here z)))

lemma plot_left (z : (MovieDomain Y).X) :
    plot (D.slot .left z) = (D.g.l.f (plot z).1, z.2.val) :=
  Prod.ext rfl (show 2*((1+z.2.val)/2)-1 = z.2.val by ring)

lemma plot_right (z : (MovieDomain Y).X) :
    plot (D.slot .right z) = (D.g.r.f (-(plot z).1), 1-z.2.val) :=
  Prod.ext rfl (show 2*((1+(1-z.2.val))/2)-1 = 1-z.2.val by ring)

lemma scalar_late {x t} (ht : 0 ≤ t) :
    D.scalar (x, t) = D.s.doubleProfile D.g.l.toHomothety D.g.r.toHomothety x := by
  obtain ⟨r, hr, c⟩ := (D.s.cupFlow_regular D.g).collar
  exact ((c x (2*t+1)).2 (by linarith)).trans (D.s.sweep_top ..)

private lemma west (z : (MovieDomain Y).X) :
    D.g.l.f (plot z).1 ≤ D.g.l.hi :=
  D.g.l.mono.monotone (plot_mem z).1.2.le

private lemma east (z : (MovieDomain Y).X) :
    D.g.l.hi ≤ D.g.r.f (-(plot z).1) :=
  D.g.le.trans (D.g.r.mono.monotone (neg_le_neg (plot_mem z).1.2.le))

lemma B_slot (i) (z : (MovieDomain Y).X) :
    D.B (D.slot i z) = D.s (plot z).1 := by
  cases i with
  | left =>
    rw [B, D.plot_left, D.scalar_late z.2.prop.1.le,
      D.s.doubleProfile_left ((D.west z).trans D.g.le), SmoothCutoff.interval, Homothety.inv_cancel]
  | right =>
    rw [B, D.plot_right, D.scalar_late (sub_nonneg.mpr z.2.prop.2.le),
      D.s.doubleProfile_right (D.east z), SmoothCutoff.interval, Homothety.inv_cancel, D.s.neg, neg_neg]

lemma L_slot (i) (z : (MovieDomain Y).X) (hz : D.B (D.slot i z) ∈ Band) :
    D.L (D.slot i z) = i.offset + (plot z).2 := by
  have c := D.cupCoordinates.isLengthCoordinate.tail_eq _ ⟨plot_mem _, hz⟩
  cases i with
  | left =>
    rw [D.plot_left] at c
    rw [L, D.plot_left, (c z.2.prop.1.le).1 (D.west z)]
    change 2*(z.2.val+2) = 5+(2*z.2.val-1)
    ring
  | right =>
    rw [D.plot_right] at c
    rw [L, D.plot_right, (c (sub_nonneg.mpr z.2.prop.2.le)).2 (D.east z)]
    change -(2*((1-z.2.val)+2)) = -5+(2*z.2.val-1)
    ring

lemma B_central {z : (MovieDomain Y).X} (i) (hz : |(plot z).1| < d) :
    D.B (D.slot i z) = (plot z).1 :=
  (D.B_slot i z).trans (D.fix _ (abs_le.mp hz.le))

lemma central_slot (i : Side) {z : (MovieDomain Y).X} (hz : |D.B z| < d)
    (hl : |D.L z - i.offset| < 1) :
    ∃ w, D.slot i w = z ∧ plot w = (D.B z, D.L z - i.offset) := by
  have b := abs_lt.mp (hz.trans D.lt)
  obtain ⟨w, h⟩ := (field_range (base z, D.B z, D.L z - i.offset)).mpr ⟨b, abs_lt.mp hl⟩
  have p : plot w = (D.B z, D.L z - i.offset) := congrArg Prod.snd h
  have q : D.B (D.slot i w) = D.B z := by
    rw [D.B_slot, p]
    exact D.fix _ (abs_le.mp hz.le)
  have u : D.B (D.slot i w) ∈ Band := by rw [q]; exact b
  refine ⟨w, D.extBL u ((D.base_slot i w).trans (without_expected_type congrArg Prod.fst h)) q ?_,
      p⟩
  rw [D.L_slot i w u, p, add_sub_cancel]

end CupChart

/-- The open core box. -/
def ActiveRegionBox (d : ℝ) (z : (MovieDomain Y).X) : Prop :=
  |(plot z).1| < d ∧ |(plot z).2| < d

lemma ActiveRegionBox.nhds {d : ℝ} {z : (MovieDomain Y).X} (hz : ActiveRegionBox d z) :
    ∀ᶠ w in 𝓝 z, ActiveRegionBox d w :=
  smooth_plot.continuous ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const) |>.mem_nhds hz)

namespace CupChart

variable {d : ℝ} (D : CupChart d)

structure ShiftLaw (r : PlaneIsotopy) : Prop where
  width {Y : Manifold.Collars.OrientedManifold 2} (z : (MovieDomain Y).X) : D.B (r.ambientMap 1 z) = D.B z
  preservesSourceTail {Y : Manifold.Collars.OrientedManifold 2} (z : (MovieDomain Y).X) (hz : |D.B z| < d) :
    D.L z + 5 ≤ -d → D.L (r.ambientMap 1 z) - 5 ≤ -d
  preservesTargetTail {Y : Manifold.Collars.OrientedManifold 2} (z : (MovieDomain Y).X) (hz : |D.B z| < d) :
    d ≤ D.L z + 5 → d ≤ D.L (r.ambientMap 1 z) - 5
  slot {Y : Manifold.Collars.OrientedManifold 2} (z : (MovieDomain Y).X) (hz : ActiveRegionBox d z) :
    r.ambientMap 1 (D.slot .right z) = D.slot .left z

lemma shiftLaw : ∃ r, ShiftLaw D r := by
  obtain ⟨r, w, p, m, v⟩ := D.cupCoordinates.lengthShift D.pos D.lt
  have width {Y : Manifold.Collars.OrientedManifold 2} (z : (MovieDomain Y).X) :
      D.B (r.ambientMap 1 z) = D.B z := by
    rw [B, r.ambientMap_plot, w]
  have shift {Y : Manifold.Collars.OrientedManifold 2} (z : (MovieDomain Y).X) (hz : |D.B z| < d) :
      D.L (r.ambientMap 1 z) = p (D.L z) := by
    rw [L, r.ambientMap_plot]
    exact v _ ⟨plot_mem _, abs_lt.mp (hz.trans D.lt)⟩ hz.le
  refine ⟨r, width, ?_, ?_, ?_⟩
  · intro Y z hz h
    rw [shift z hz]
    linarith [m (-d) (by rw [abs_neg, abs_of_pos D.pos]),
      p.mono (show D.L z ≤ -5 + -d by linarith)]
  · intro Y z hz h
    rw [shift z hz]
    linarith [m d (by rw [abs_of_pos D.pos]),
      p.mono (show -5+d ≤ D.L z by linarith)]
  · intro Y z hz
    have u (i) : |D.B (D.slot i z)| < d := by
      rw [D.B_central i hz.1]; exact hz.1
    have h (i) : D.B (D.slot i z) ∈ Band := abs_lt.mp ((u i).trans D.lt)
    refine D.extBL (by rw [width]; exact h _) ?_ ?_ ?_
    · rw [r.ambientMap_base, D.base_slot, D.base_slot]
    · rw [width, D.B_slot, D.B_slot]
    · rw [shift _ (u _), D.L_slot _ z (h _), D.L_slot _ z (h _)]
      exact m _ hz.2.le

end CupChart

end

end OAI.Geometry.Skein.CupCap

/-!
## Movies in the two slots

We use splice and paired placement directly. Each total movie has one copy of the movie f in
its slot, and outside is drawn from the width and an endpoint of f. `PlacedMovie` expresses
this form of insertion.
-/

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff
open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y} {x y : DecoratedTangle e.signature}

structure PlacedMovie (p : (MovieDomain Y).X → (MovieDomain Y).X)
    (f a : Picture K Y.cylinder) (bg : Field (MovieDomain Y)) : Prop where
  localDiffeoAt (z) : LocalDiffeoAt (MovieDomain Y) (MovieDomain Y) p z
  field : gaugePull (MovieDomain Y) p 1 a.field = f.field
  pins : a.labeledGerms = f.labeledGerms.map (LabeledGerm.map _ p)
  out : EqOn a.field bg (range p)ᶜ

lemma PlacedMovie.comp {p q : (MovieDomain Y).X → (MovieDomain Y).X}
    {f a b : Picture K Y.cylinder} {bg bg' : Field (MovieDomain Y)}
    (h : PlacedMovie q a b bg') (g : PlacedMovie p f a bg)
    (hb : gaugePull (MovieDomain Y) q 1 bg' = bg) :
    PlacedMovie (q ∘ p) f b bg' where
  localDiffeoAt z := (h.localDiffeoAt (p z)).comp (g.localDiffeoAt z)
  field := funext fun z => (pullField_comp (g.localDiffeoAt z).smoothAt (h.localDiffeoAt _).smoothAt _).symm.trans
    (by rw [h.field, g.field])
  pins := by rw [h.pins,g.pins,List.map_map,LabeledGerm.map_comp]
  out := by
    intro z hz
    by_cases e : z ∈ range q
    · obtain ⟨w, rfl⟩ := e
      rw [← gaugePull_cancel (g := 1) (h.localDiffeoAt w).bij.2, h.field, hb]
      exact g.out (by rintro ⟨_, rfl⟩; exact hz ⟨_, rfl⟩)
    exact h.out e

private lemma constantParam_inset {d : Cylinder.Boundary h Y} (g : Interval)
    (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (eq : gaugePull (TangleCategory.cylinder Y) (B := TangleCategory.cylinder Y)
        (Prod.map id g.bandMap) 1 x.field = y.field) :
    gaugePull (MovieDomain Y) (inset g) 1 (still x) = still y := by
  have s (z : (TangleCategory.cylinder Y).X) :
      SmoothAt (TangleCategory.cylinder Y) (TangleCategory.cylinder Y)
        (Prod.map id g.bandMap) z := by
    have s :
        SmoothAt (TangleCategory.cylinder Y) (MovieDomain Y) (inset g ∘ fun z => (z, midTime)) z :=
      (inset_here g (z, midTime)).smoothAt.comp (A := TangleCategory.cylinder Y) (B := MovieDomain Y) (f := fun z => (z, midTime))
        (smoothAt_id.pair (smoothAt_const _))
    exact smoothAt_fst.comp s
  rw [still, still, ← eq]
  funext z
  exact (pullField_comp (inset_here g z).smoothAt smoothAt_fst _).trans
    (pullField_comp smoothAt_fst (s _) _).symm

section

variable [HasMovieOperations]

lemma placedMovie_left [IntervalOperations] {d : Cylinder.Boundary h Y}
    (f : Movie K x y) (z : DecoratedTangle d.signature) (ed : e.tgt = d.src) (g : OrderedPair) :
    PlacedMovie (inset g.l) f.val (concatPathClass f (idle K z) ed g).val
      (still (CylinderReparam.concat x z ed g)) := by
  have s := joinSpec ed g
  obtain ⟨p, q, r, o⟩ := placeBinary_spec (joinOp ed g) f (idle K z)
  rw [s.placeL, s.gauge] at p
  rw [s.placeR, s.gauge] at q
  rw [s.placeL, s.placeR, show (idle K z).val.labeledGerms = [] from rfl, List.map_nil,
      List.append_nil] at r
  refine ⟨inset_here _, p, r, ?_⟩
  have h := (joinOp ed g).pull_insert (both x z) true
  rw [s.placeR, s.gauge] at h
  intro w hw
  by_cases i : w.1 ∈ range (Prod.map id g.r.bandMap)
  · rcases w with ⟨v, t⟩
    obtain ⟨u, rfl⟩ := i
    rw [show (Prod.map id g.r.bandMap u, t) = inset g.r (Y := Y) (u, t) from rfl,
      ← gaugePull_cancel (g := 1) (inset_here _ _).bij.2, constantParam_inset g.r (CylinderReparam.concat x z ed g) z h]
    exact congrFun q _
  refine o x z ?_
  rw [s.placeL, s.placeR]
  rintro (⟨v,hv⟩ | hi)
  · exact hw ⟨(v, w.2), Prod.ext hv rfl⟩
  exact i hi

lemma placedMovie_right [IntervalOperations] {d : Cylinder.Boundary h Y}
    (f : Movie K x y) (z : DecoratedTangle d.signature) (ed : d.tgt = e.src) (g : OrderedPair) :
    PlacedMovie (inset g.r) f.val (concatPathClass (idle K z) f ed g).val
      (still (CylinderReparam.concat z x ed g)) := by
  have s := joinSpec ed g
  obtain ⟨q, p, r, o⟩ := placeBinary_spec (joinOp ed g) (idle K z) f
  rw [s.placeR, s.gauge] at p
  rw [s.placeL, s.gauge] at q
  rw [s.placeR, s.placeL, show (idle K z).val.labeledGerms = [] from rfl, List.map_nil,
      List.nil_append] at r
  refine ⟨inset_here _, p, r, ?_⟩
  have h := (joinOp ed g).pull_insert (both z x) false
  rw [s.placeL, s.gauge] at h
  intro w hw
  by_cases i : w.1 ∈ range (Prod.map id g.l.bandMap)
  · rcases w with ⟨v, t⟩
    obtain ⟨u, rfl⟩ := i
    rw [show (Prod.map id g.l.bandMap u, t) = inset g.l (Y := Y) (u, t) from rfl,
      ← gaugePull_cancel (g := 1) (inset_here _ _).bij.2, constantParam_inset g.l (CylinderReparam.concat z x ed g) z h]
    exact congrFun q _
  refine o z x ?_
  rw [s.placeR, s.placeL]
  rintro (hi | ⟨v,hv⟩)
  · exact i hi
  · exact hw ⟨(v, w.2), Prod.ext hv rfl⟩

abbrev rotateMovie (f : Movie K x y) : Movie K y.mirror x.mirror :=
  without_expected_type placeUnary e.flip (mirror f)

lemma placedMovie_rotate (f : Movie K x y) (bg) :
    PlacedMovie (reverseWidth Y ∘ reverseTime Y) f.val (rotateMovie f).val bg where
  localDiffeoAt z := (width_here _).comp (time_here z)
  field := by
    have p : gaugePull (MovieDomain Y) (reverseWidth Y) 1 (rotateMovie f).val.field =
        gaugePull (MovieDomain Y) (reverseTime Y) 1 f.val.field :=
      (placeUnary_spec e.flip (mirror f)).field
    funext z
    rw [← pullField_comp (time_here z).smoothAt (width_here _).smoothAt, p,
      pullField_comp (time_here z).smoothAt (time_here _).smoothAt,
      show reverseTime Y ∘ reverseTime Y = id from funext time_twice, gaugePull_id]
  pins := by
    refine (placeUnary_spec e.flip (mirror f)).pins.trans ?_
    rw [LabeledGerm.map_comp (V := CylinderMovie.cylinder Y.cylinder.neg), ← List.map_map]
    rfl
  out := by
    intro z hz
    exact (hz ⟨reverseTime Y (reverseWidth Y z), by rw [comp_apply, time_twice, width_twice]⟩).elim

end

namespace CupChart

variable {d : ℝ} (D : CupChart d)

abbrev background (x : DecoratedTangle e.signature) :=
  restrictDomain (pullFlow x.flat D.scalar)

abbrev via (z : (MovieDomain Y).X) : (infiniteCylinder Y).X := (base z, D.B z)

lemma smooth_via (z : (MovieDomain Y).X) : SmoothAt (MovieDomain Y) (infiniteCylinder Y) D.via z :=
  smooth_base.pair ((smooth_pair D.cupCoordinates.smooth).comp smooth_plot)

lemma background_eq (x : DecoratedTangle e.signature) :
    D.background x = gaugePull (MovieDomain Y) D.via 1 x.flat.field :=
  funext fun z => pullField_comp (here_field z).smoothAt
    (smoothAt_prodMap_id (smooth_pair D.cupCoordinates.smooth)) x.flat.field

lemma background_slot (hx : Covers D.s x.flat) (i : Side) :
    gaugePull (MovieDomain Y) (D.slot i) 1 (D.background x) = still x := by
  let f : (MovieDomain Y).X → (infiniteCylinder Y).X := bandIncl ∘ Prod.fst
  have sf (z) : SmoothAt (MovieDomain Y) (infiniteCylinder Y) f z :=
    (bandIncl_here _).smoothAt.comp smoothAt_fst
  have still : still x = gaugePull (MovieDomain Y) f 1 (pullProfile x.flat D.s) := by
    rw [hx.pullProfile_eq, still, ← congrArg DecoratedTangle.field x.flat_decoratedTangle]
    exact funext fun z => pullField_comp smoothAt_fst (bandIncl_here _).smoothAt x.flat.field
  have cross : D.via ∘ D.slot i = Prod.map id D.s ∘ f :=
    funext fun z => Prod.ext (D.base_slot i z) (D.B_slot i z)
  rw [D.background_eq, still]
  funext z
  rw [pullField_comp (D.slot_here i z).smoothAt (D.smooth_via _), cross]
  exact (pullField_comp (sf z) (smoothAt_prodMap_id (smooth_line D.s.smooth)) _).symm

lemma ShiftLaw.background {D : CupChart d} {r : PlaneIsotopy} (h : D.ShiftLaw r)
    (x : DecoratedTangle e.signature) :
    gaugePull (MovieDomain Y) (r.ambientMap 1) 1 (D.background x) = D.background x := by
  rw [D.background_eq]
  funext z
  rw [pullField_comp (r.ambientMap_here 1 z).smoothAt (D.smooth_via _),
    show D.via (Y := Y) ∘ r.ambientMap 1 = D.via from
      funext fun z => Prod.ext (r.ambientMap_base ..) (h.width z)]

lemma background_agree (hx : ConstantEnds e x.flat.field d) (hy : ConstantEnds e y.flat.field d)
    {z} (hz : d ≤ |D.B z|) : D.background x z = D.background y z := by
  rw [D.background_eq, D.background_eq]
  apply gaugePull_mono
  rcases le_abs.mp hz with h|h
  · exact (hx.east _ h).trans (hy.east _ h).symm
  · exact (hx.west _ (le_neg.mp h)).trans (hy.west _ (le_neg.mp h)).symm

variable [IntervalOperations]

lemma background_late (hx : Covers D.s x.flat)
    {z : (MovieDomain Y).X} (hz : 0 ≤ (plot z).2) :
    D.background x z = still (cupTarget x D.g) z := by
  have m := FlowMovie.cup hx D.g
  obtain ⟨c, hc, a⟩ := m.flow.collar
  apply restrictDomain_constantParam
  refine FlowMovie.frozen x _ m.flow.regular_at_one.smooth m.finish ?_
  have v := eventually_ge_nhds (show (c-1)/2 < (plot z).2 by linarith)
  filter_upwards [continuous_snd.continuousAt v] with w hw
  exact (a _ _).2 (by change c ≤ 2*w.2+1; change (c-1)/2 ≤ w.2 at hw; linarith)

lemma background_upper (hx : Covers D.s x.flat) :
    gaugePull (MovieDomain Y) (upperMap _) 1 (D.background x) = still (cupTarget x D.g) := by
  funext z
  have hc : 0 ≤ (plot (upperMap _ z)).2 := by
    change 0 ≤ 2*((1+z.2.val)/2)-1; linarith [z.2.prop.1]
  exact (gaugePull_mono (D.background_late hx hc)).trans
    (pullField_comp (upper_here z).smoothAt smoothAt_fst _)

lemma background_lower (K : BallOperations) (hx : Covers D.s x.flat) :
    gaugePull (MovieDomain Y) (lowerMap _) 1 (D.background x) =
      (cupSmoothCutoff K x D.g hx).val.field := by
  rw [cupSmoothCutoff_field]
  refine field_rect x D.cupCoordinates.smooth (fun z => (z.1, (z.2-1)/2)) (by fun_prop) ?_ ?_
  · funext z
    exact Prod.ext rfl (Prod.ext rfl (show 2*(z.2.val/2)-1 = ((2*z.2.val-1)-1)/2 by ring))
  · rintro ⟨w, t⟩ _ _
    change D.s.cupFlow D.g (w, 2*((t-1)/2)+1) = _
    rw [show 2*((t-1)/2)+1 = t by ring]

variable [HasMovieOperations]

lemma place {w : DecoratedTangle (Boundary.unit e.src).signature}
    (hx : Covers D.s x.flat) (f : Movie K (cupTarget x D.g) w) :
    PlacedMovie (upperMap _) f.val (splice f (cupSmoothCutoff K x D.g hx)).val
      (D.background x) := by
  have s := splice_spec f (cupSmoothCutoff K x D.g hx)
  refine ⟨upper_here, s.upper, ?_, ?_⟩
  · rw [s.pins, show (cupSmoothCutoff K x D.g hx).val.labeledGerms = [] from rfl, List.map_nil,
        List.append_nil]
  · intro z hz
    obtain ⟨a, b⟩ := z.2.prop
    rcases lt_trichotomy z.2.val (1/2) with h|h|h
    · let q : (MovieDomain Y).X := (z.1, ⟨2*z.2.val, by linarith, by linarith⟩)
      have eq : lowerMap _ q = z :=
        Prod.ext rfl (Subtype.ext (show 2*z.2.val/2 = z.2.val by ring))
      rw [← eq, ← gaugePull_cancel (g := 1) (lower_here q).bij.2, s.lower, D.background_lower K hx]
    · have eq : (z.1, midTime) = z := Prod.ext rfl (Subtype.ext h.symm)
      rw [D.background_late hx (show 0 ≤ 2*z.2.val-1 by linarith), ← eq]
      exact s.seam _
    · let q : (MovieDomain Y).X := (z.1, ⟨2*z.2.val-1, by linarith, by linarith⟩)
      exact (hz ⟨q, Prod.ext rfl (Subtype.ext
        (show (1+(2*z.2.val-1))/2 = z.2.val by ring))⟩).elim

def leftMovie (hx : Covers D.s x.flat) (f : Movie K x y) :
    Movie K (constantDecoration e.src) (CylinderReparam.concat y x.mirror rfl D.g) :=
  splice (concatPathClass f (idle K x.mirror) rfl D.g) (cupSmoothCutoff K x D.g hx)

def rightMovie (hy : Covers D.s y.flat) (f : Movie K x y) :
    Movie K (constantDecoration e.src) (CylinderReparam.concat y x.mirror rfl D.g) :=
  splice (concatPathClass (idle K y) (rotateMovie f) rfl D.g) (cupSmoothCutoff K y D.g hy)

lemma left (hx : Covers D.s x.flat) (f : Movie K x y) :
    PlacedMovie (D.slot .left) f.val (D.leftMovie hx f).val (D.background x) :=
  (D.place hx (concatPathClass f (idle K x.mirror) rfl D.g)).comp
    (placedMovie_left f x.mirror rfl D.g) (D.background_upper hx)

lemma right (hy : Covers D.s y.flat) (f : Movie K x y) :
    PlacedMovie (D.slot .right) f.val (D.rightMovie hy f).val (D.background y) :=
  (D.place hy (concatPathClass (idle K y) (rotateMovie f) rfl D.g)).comp
    ((placedMovie_right (rotateMovie f) y rfl D.g).comp (placedMovie_rotate f _) rfl)
    (D.background_upper hy)

end CupChart

end

end OAI.Geometry.Skein.CupCap

namespace OAI.Geometry.Skein.CupCap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open scoped ContDiff
open LittleDisks CylinderReparam

variable {h : PhaseMode} {K : BallOperations} {Y : Manifold.Collars.OrientedManifold 2}
variable {e : Cylinder.Boundary h Y} {x y : DecoratedTangle e.signature}

structure CollaredMovie (f : Movie K x y) (d : ℝ) : Prop where
  sx : ConstantEnds e x.flat.field d
  sy : ConstantEnds e y.flat.field d
  tips (j) (hj : j ∈ f.val.labeledGerms) : ActiveRegionBox d j.center
  constantNearSource (z) (hz : (plot z).2 ≤ -d) : f.val.field z = still x z
  constantNearTarget (z) (hz : d ≤ (plot z).2) : f.val.field z = still y z
  off (z) (hz : d ≤ |(plot z).1|) : f.val.field z = still x z

private lemma small_bound {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {g : X → ℝ} (cg : Continuous g) (b : ∀ x, g x ∈ Band) :
    ∀ᶠ d in 𝓝 (1 : ℝ), ∀ x ∈ s, |g x| < d := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨x, _, m⟩ := hs.exists_isMaxOn ne cg.abs.continuousOn
  filter_upwards [lt_mem_nhds (abs_lt.mpr (b x))] with d hd z hz
  exact lt_of_le_of_lt (m hz) hd

lemma collaredMovie (f : Movie K x y) : ∃ d, 0 < d ∧ d < 1 ∧ CollaredMovie f d := by
  obtain ⟨dx, _, hx, sx⟩ := x.flat.constantEnds
  obtain ⟨dy, _, hy, sy⟩ := y.flat.constantEnds
  obtain ⟨t, ht⟩ := eventually_startFilter.mp f.endCondition.initialSlice
  obtain ⟨u, hu⟩ := eventually_endFilter.mp f.endCondition.finalSlice
  obtain ⟨T, hT, o⟩ := mem_cocompact.mp f.endCondition.off
  have s : IsCompact f.val.centers := finite_centers.isCompact
  have p : Continuous (plot (Y := Y)) :=
    continuous_iff_continuousAt.mpr (fun _ => smooth_plot.continuous)
  refine Eventually.exists (f := 𝓝[<] (1 : ℝ)) ?_
  have hn : ∀ᶠ d in 𝓝 (1 : ℝ), CollaredMovie f d := by
    filter_upwards [
        eventually_ge_nhds hx, eventually_ge_nhds hy,
        lt_mem_nhds (show 1-2*t.val < 1 by linarith [t.prop.1]),
        lt_mem_nhds (show 2*u.val-1 < 1 by linarith [u.prop.2]),
        small_bound hT (continuous_subtype_val.comp continuous_snd) (fun z => z.2.prop),
        small_bound s p.fst (fun z => (plot_mem z).1),
        small_bound s p.snd (fun z => (plot_mem z).2)]
      with d ax ay at' au off bx bt
    refine ⟨sx.mono ax, sy.mono ay, fun j hj => ⟨bx _ ⟨j, hj, rfl⟩, bt _ ⟨j, hj, rfl⟩⟩, ?_, ?_, ?_⟩
    · intro z hz
      change 2*z.2.val-1 ≤ -d at hz
      change 1-2*t.val < d at at'
      exact ht z.2 (show z.2.val < t.val by linarith) z.1
    · intro z hz
      change d ≤ 2*z.2.val-1 at hz
      change 2*u.val-1 < d at au
      exact hu z.2 (show u.val < z.2.val by linarith) z.1
    · intro z hz
      exact o (show z.1 ∈ Tᶜ from fun h => (off _ h).not_ge hz) z.2
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hn,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ)),
    self_mem_nhdsWithin] with d n h k
  exact ⟨h, k, n⟩

namespace CupChart

variable {d : ℝ} {D : CupChart d} {f : Movie K x y}

private lemma in_slot {bg} {i : Side} {a : Picture K Y.cylinder}
    (h : PlacedMovie (D.slot i) f.val a bg)
    {x' : DecoratedTangle e.signature} (hx : Covers D.s x'.flat) {z}
    (m : f.val.field z = still x' z) :
    a.field (D.slot i z) = D.background x' (D.slot i z) := by
  rw [← gaugePull_cancel (g := 1) (h.localDiffeoAt z).bij.2, h.field, D.background_slot hx]
  exact m

structure PlacementLaw (D : CupChart d) (f : Movie K x y) (i : Side) (a : Picture K Y.cylinder) :
    Prop where
  field : gaugePull (MovieDomain Y) (D.slot i) 1 a.field = f.val.field
  pins : a.labeledGerms = f.val.labeledGerms.map (LabeledGerm.map _ (D.slot i))
  side (z) (hz : d ≤ |D.B z|) : a.field z = D.background x z
  low (z) (hz : |D.B z| < d) (hl : D.L z - i.offset ≤ -d) : a.field z = D.background x z
  high (z) (hz : |D.B z| < d) (hl : d ≤ D.L z - i.offset) : a.field z = D.background y z

def companion (x y : DecoratedTangle e.signature) : Side → DecoratedTangle e.signature
  | .left => x
  | .right => y

lemma placementLaw (na : CollaredMovie f d)
    (hx : Covers D.s x.flat) (hy : Covers D.s y.flat)
    {i : Side} {a : Picture K Y.cylinder}
    (h : PlacedMovie (D.slot i) f.val a (D.background (companion x y i))) :
    D.PlacementLaw f i a := by
  have pos := D.pos
  have o {z : (MovieDomain Y).X} (hn : z ∉ range (D.slot i)) (hz : |D.B z| < d) :
      ¬ |D.L z - i.offset| < 1 := by
    intro hl
    obtain ⟨_, e, _⟩ := D.central_slot i hz hl
    exact hn ⟨_, e⟩
  refine ⟨h.field, h.pins, ?_, ?_, ?_⟩
  · intro z hz
    by_cases t : z ∈ range (D.slot i)
    · obtain ⟨u, rfl⟩ := t
      refine in_slot h hx (na.off _ (le_of_not_gt fun hu => ?_))
      rw [D.B_central i hu] at hz
      exact hu.not_ge hz
    rw [h.out t]
    cases i
    · rfl
    · exact D.background_agree na.sy na.sx hz
  · intro z hz hl
    have b : D.B z ∈ Band := abs_lt.mp (hz.trans D.lt)
    by_cases t : z ∈ range (D.slot i)
    · obtain ⟨u, rfl⟩ := t
      rw [D.L_slot _ _ b] at hl
      exact in_slot h hx (na.constantNearSource _ (by linarith))
    rw [h.out t]
    cases i
    · rfl
    · unfold Side.offset at hl
      exfalso; apply o t hz
      unfold Side.offset
      rw [abs_lt]
      exact ⟨by linarith [(D.bounds b).1], by linarith⟩
  · intro z hz hl
    have b : D.B z ∈ Band := abs_lt.mp (hz.trans D.lt)
    by_cases t : z ∈ range (D.slot i)
    · obtain ⟨u, rfl⟩ := t
      rw [D.L_slot _ _ b] at hl
      exact in_slot h hy (na.constantNearTarget _ (by linarith))
    rw [h.out t]
    cases i
    · unfold Side.offset at hl
      exfalso; apply o t hz
      unfold Side.offset
      rw [abs_lt]
      exact ⟨by linarith, by linarith [(D.bounds b).2]⟩
    · rfl

lemma ShiftLaw.carries {r : PlaneIsotopy} (g : D.ShiftLaw r)
    (na : CollaredMovie f d) {a b : Picture K Y.cylinder}
    (ha : D.PlacementLaw f .right a) (hb : D.PlacementLaw f .left b) :
    gaugePull (MovieDomain Y) (r.ambientMap 1) 1 b.field = a.field ∧
      b.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ (r.ambientMap 1)) := by
  have comm (u : (MovieDomain Y).X) (hu : ActiveRegionBox d u) :
      r.ambientMap 1 ∘ D.slot .right =ᶠ[𝓝 u] D.slot .left := by
    filter_upwards [hu.nhds] with w hw using g.slot w hw
  have rear (z) (x : DecoratedTangle e.signature)
      (h : b.field (r.ambientMap 1 z) = D.background x (r.ambientMap 1 z))
      (k : a.field z = D.background x z) :
      gaugePull (MovieDomain Y) (r.ambientMap 1) 1 b.field z = a.field z :=
    (gaugePull_mono h).trans ((congrFun (g.background x) z).trans k.symm)
  constructor
  · funext z
    rcases le_or_gt d |D.B z| with hz|hz
    · exact rear z x (hb.side _ (by rw [g.width]; exact hz)) (ha.side z hz)
    have hw : |D.B (r.ambientMap 1 z)| < d := by rw [g.width]; exact hz
    rcases le_or_gt (D.L z + 5) (-d) with l|l
    · exact rear z x (hb.low _ hw (g.preservesSourceTail z hz l))
        (ha.low z hz (by simpa [Side.offset] using l))
    rcases le_or_gt d (D.L z + 5) with h|h
    · exact rear z y (hb.high _ hw (g.preservesTargetTail z hz h))
        (ha.high z hz (by simpa [Side.offset] using h))
    have hl : |D.L z - Side.right.offset| < d := by
      simpa [Side.offset] using abs_lt.mpr ⟨l, h⟩
    obtain ⟨u, rfl, p⟩ := D.central_slot .right hz (hl.trans D.lt)
    have hu : ActiveRegionBox d u := by rw [ActiveRegionBox,p]; exact ⟨hz,hl⟩
    rw [← gaugePull_cancel (g := 1) (D.slot_here .right u).bij.2,
      pullField_comp (D.slot_here .right u).smoothAt (r.ambientMap_here 1 _).smoothAt,
      gaugePull_germ (g' := 1) _ (comm u hu) rfl, hb.field, ha.field]
  · rw [ha.pins, hb.pins, List.map_map, ← LabeledGerm.map_comp]
    exact List.map_congr_left (fun j hj =>
      (f.admissible.fits j hj).map_congr (comm _ (na.tips j hj)).symm)

lemma slide [IntervalOperations] [HasMovieOperations] (na : CollaredMovie f d)
    (hx : Covers D.s x.flat) (hy : Covers D.s y.flat) :
    MovieIsotopy (D.rightMovie hy f) (D.leftMovie hx f) := by
  obtain ⟨r, g⟩ := D.shiftLaw
  obtain ⟨p, i⟩ := g.carries na
    (placementLaw na hx hy (D.right hy f))
    (placementLaw na hx hy (D.left hx f))
  exact r.movieIsotopy p i

end CupChart

lemma cup_slide [IntervalOperations] [HasMovieOperations] (f : Movie K x y) (g : OrderedPair) :
    ∃ s : SmoothCutoff, ∃ hx : Covers s x.flat, ∃ hy : Covers s y.flat,
      MovieIsotopy (splice (concatPathClass (idle K y) (rotateMovie f) rfl g)
          (cupSmoothCutoff K y g hy))
        (splice (concatPathClass f (idle K x.mirror) rfl g) (cupSmoothCutoff K x g hx)) := by
  obtain ⟨d, p, h, n⟩ := collaredMovie f
  obtain ⟨s, q⟩ := SmoothCutoff.available h
  let D : CupChart d := ⟨g, s, q, p, h⟩
  exact ⟨s, ⟨d, p, n.sx, q⟩, ⟨d, p, n.sy, q⟩, D.slide n _ _⟩

end

end OAI.Geometry.Skein.CupCap
