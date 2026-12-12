import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.CouponArray.EndCollars
import OAI.Geometry.Skein.CouponArray.Substitution

/-!
Compression in a smaller box gives homotopies of substitutions and of their induced operations.
-/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open SpatialAlgebra PhasedTangle Cylinder Skein

variable {P Q : Topology.Prism}

/- Shrink at controlled radius, centred. -/
namespace CompressionPath

open OAI.Topology.Prism

def early : interval ⟶ interval :=
  ⟨fun t => ⟨min (t.val*2) 1, le_min (mul_nonneg t.prop.1 (by norm_num)) zero_le_one,
        min_le_right _ _⟩,
    ((Topology.AffinePlot.IsPlot.coord interval.cell).mul 2).min (Topology.AffinePlot.isPL_const interval.cell 1)⟩

def late : interval ⟶ interval :=
  ⟨fun t => ⟨max (t.val*2 - 1) 0, le_max_right _ _, max_le
      (by linarith [show (t.val : ℝ) ≤ 1 from t.prop.2]) zero_le_one⟩,
    (((Topology.AffinePlot.IsPlot.coord interval.cell).mul 2).sub (Topology.AffinePlot.isPL_const interval.cell 1)).max
      (Topology.AffinePlot.isPL_const interval.cell 0)⟩

lemma early_zero : early 0 = 0 :=
  Subtype.ext (by change min ((0 : ℝ)*2) 1 = 0; norm_num)

lemma early_one : early 1 = 1 :=
  Subtype.ext (by change min ((1 : ℝ)*2) 1 = 1; norm_num)

lemma late_zero : late 0 = 0 :=
  Subtype.ext (by change max ((0 : ℝ)*2-1) 0 = 0; norm_num)

lemma late_one : late 1 = 1 :=
  Subtype.ext (by change max ((1 : ℝ)*2-1) 0 = 1; norm_num)

lemma cases_phase (t : interval) : late t = 0 ∨ early t = 1 := by
  rcases le_total ((t.val : ℝ)*2) 1 with a|a
  · exact Or.inl (Subtype.ext (max_eq_right (sub_nonpos.mpr a)))
  · exact Or.inr (Subtype.ext (min_eq_right a))

variable (E : Type) [NormedAddCommGroup E]

def half : LittleDisk E :=
  ⟨⟨0, 1/2, by norm_num⟩, by change ‖(0 : E)‖ + (1 : ℝ)/2 ≤ 1; norm_num⟩

variable [NormedSpace ℝ E]

def interpolatedDisk (t : interval) : LittleDisk E :=
  AffineInterpolation.interpolatedDisk 1 (half E) (AffineInterpolation.smoothParameter t.val)

lemma interpolatedDisk_zero : interpolatedDisk E 0 = 1 := by
  change AffineInterpolation.interpolatedDisk _ _ (AffineInterpolation.smoothParameter 0) = _
  rw [AffineInterpolation.smoothParameter_zero, AffineInterpolation.interpolatedDisk_zero]

lemma interpolatedDisk_one : interpolatedDisk E 1 = half E := by
  change AffineInterpolation.interpolatedDisk _ _ (AffineInterpolation.smoothParameter 1) = _
  rw [AffineInterpolation.smoothParameter_one, AffineInterpolation.interpolatedDisk_one]

lemma interpolatedDisk_center (t : interval) : (interpolatedDisk E t).c = 0 := AffineInterpolation.fixed 0 _

lemma valid [FiniteDimensional ℝ E] : (LittleDisk.plot E).IsPlot (interpolatedDisk E) :=
  Topology.AffinePlot.Admissible.isPlot (hs := interval.cell)
    (g := fun t : ℝ => AffineInterpolation.interpolatedDisk 1 (half E) (AffineInterpolation.smoothParameter t))
    (fun _ hx => AffineInterpolation.smoothParameterIsSmoothFamily 1 _ hx
        smoothAt_id.smoothGermWithin)

def path (t : interval) : BoxPlacement := ⟨interpolatedDisk Diagram.Plane (late t), interpolatedDisk ℝ (early t)⟩

lemma isPlot : BoxPlacement.plot.IsPlot path :=
  BoxPlacement.valid.mpr ⟨(valid Diagram.Plane).reindex (piecewiseLinear late),
      (valid ℝ).reindex (piecewiseLinear early)⟩

lemma path_zero : path 0 = 1 := by
  rw [path, early_zero, late_zero, interpolatedDisk_zero, interpolatedDisk_zero]; rfl

lemma path_one : path 1 = ⟨half Diagram.Plane, half ℝ⟩ := by
  rw [path, early_one, late_one, interpolatedDisk_one, interpolatedDisk_one]

def radius (t : interval) : ℝ := (path t).strip.r

lemma radius_zero : radius 0 = 1 := by rw [radius, path_zero]; rfl

lemma height (t : interval) (x : BoxCoordinates) (hx : x ∈ (path t).body) :
    |x.2| ≤ radius t := by
  have h := ((path t).strip.mem_closedBall _).mp hx.2
  rwa [show (path t).strip.c = 0 from interpolatedDisk_center ℝ _, sub_zero, Real.norm_eq_abs] at h

end CompressionPath

namespace DiskConfig

lemma placeValid {w : P → DiskConfig} (h : plot.IsPlot w)
    {d : P → LittleDisk Diagram.Plane} (m : (LittleDisk.plot Diagram.Plane).IsPlot d) :
    plot.IsPlot (fun p => place (d p) (w p)) :=
  (m.prod h).map (q := fun z => place z.1 z.2)
    (by apply Topology.AffinePlot.Map.piece; intro _ _ _ _ _ _ _ k; exact DiskConfig.IsFamily.place k.2 k.1)

end DiskConfig

namespace WiredDiagram

def put (r : Diagram.BoxPlacement) (v : WiredDiagram) : WiredDiagram :=
  ⟨_, (rescaleHeight r.strip v).isRegularFamily.place (d := fun _ => r.disk)
    (fun _ _ => Homothety.smoothFamilyAt_const _)⟩

lemma put_bot (r : Diagram.BoxPlacement) (v : WiredDiagram) :
    (put r v).bot = DiskConfig.place r.disk v.bot := rfl

lemma put_top (r : Diagram.BoxPlacement) (v : WiredDiagram) :
    (put r v).top = DiskConfig.place r.disk v.top := rfl

lemma put_thread (r : Diagram.BoxPlacement) (v : WiredDiagram) :
    (put r v).wire = r.productScale.push v.wire := by
  change ProductScale.push _ (ProductScale.push _ _) = _
  rw [← ProductScale.push_mul, ← BoxPlacement.productScale_mul, heightPlacement.join]

lemma put_slots (r : Diagram.BoxPlacement) (v : WiredDiagram) :
    (put r v).slots = Slot.put r '' v.slots := by
  change _ '' (_ '' _) = _
  rw [image_image]
  simp only [← Slot.put_mul, heightPlacement.join]

lemma putValid {r : P → Diagram.BoxPlacement} (m : BoxPlacement.plot.IsPlot r)
    {v : P → WiredDiagram} (h : plot.IsPlot v) :
    plot.IsPlot (fun p => put (r p) (v p)) := by
  refine (WiredDiagram.cover_iff P.cell).mpr ?_
  filter_upwards [BoxPlacement.valid_cover_iff.mp m, (WiredDiagram.cover_iff P.cell).mp h]
  exact fun p a k => (k.rescaleHeight (d := BoxPlacement.strip ∘ r ∘ p.r)
    (fun _ hx => (a _ hx).2)).place (d := BoxPlacement.disk ∘ r ∘ p.r) (fun _ hx => (a _ hx).1)

end WiredDiagram

open OAI.Topology.Prism

lemma HasConfigTransport.inset (rb : HasConfigTransport) (t : P ⟶ interval) {x : LabelPair P}
    (a : TangleFamily x) :
    ∃ v : TangleFamily x, ∀ p (z : BoxCoordinates), |z.2| ≤ CompressionPath.radius (t p) + 1/8 →
      (v.get p).wire z = (CompressionPath.path (t p)).productScale.push (a.get p).wire z := by
  let u (g : VertexLabel P) (s : P.prod interval) :=
    DiskConfig.place (CompressionPath.interpolatedDisk Diagram.Plane (right s)) (g.diskConfigAt (left s))
  have hu (g) : DiskConfig.plot.IsPlot (u g) :=
    DiskConfig.placeValid (g.valid.reindex (piecewiseLinear (fst P interval)))
      ((CompressionPath.valid Diagram.Plane).reindex (piecewiseLinear (snd P interval)))
  let k p := WiredDiagram.put (CompressionPath.path (t p)) (a.get p).toWiredDiagram
  have hk : WiredDiagram.plot.IsPlot k :=
    WiredDiagram.putValid (CompressionPath.isPlot.reindex (piecewiseLinear t)) a.isPlot
  let r := OAI.Topology.Prism.liftProd (𝟙 P) (t ≫ CompressionPath.late)
  let s := onLeft P (0 : interval)
  have us (g) (p) : u g (s p) = g.diskConfigAt p := by
    change DiskConfig.place (CompressionPath.interpolatedDisk Diagram.Plane 0) (g.diskConfigAt p) = _
    rw [CompressionPath.interpolatedDisk_zero, DiskConfig.place_one]
  have bot p : (k p).bot = u x.1 (r p) := by rw [WiredDiagram.put_bot, Tangle.bot_eq]; rfl
  have top p : (k p).top = u x.2 (r p) := by rw [WiredDiagram.put_top, Tangle.top_eq]; rfl

  obtain ⟨w, hw, h⟩ := rb.adjust r s (hu _) (hu _) hk bot top
  let v (p : P) : Tangle (boundary x p) := {
    toWiredDiagram := w p
    bot_eq := (h p).1.trans (us ..)
    top_eq := (h p).2.1.trans (us ..)
    empty := by rw [(h p).2.2.1,WiredDiagram.put_slots,Tangle.empty,image_empty]
  }
  refine ⟨⟨v, hw⟩, fun p z hz => ?_⟩
  rw [← WiredDiagram.put_thread]
  change (w p).wire z = (k p).wire z
  rcases CompressionPath.cases_phase (t p) with e|e
  · rw [(h p).2.2.2.1 (show r p = s p from congrArg (pair p) e)]
  · have E : CompressionPath.radius (t p) = 1/2 := by
      change (CompressionPath.interpolatedDisk ℝ (CompressionPath.early (t p))).r = _
      rw [e, CompressionPath.interpolatedDisk_one]; rfl
    exact (h p).2.2.2.2 z (by linarith)

structure Compression {ι : Type} (t : P ⟶ interval) (b : ι → Diagram.BoundaryFamily P) (i : ι) where
  substitution : Substitution b (b i)
  used : substitution.used = {i}
  zone (p : P) (h : i ∈ substitution.used) : substitution.zone p h = CompressionPath.path (t p)
  inset (p : P) (u) (x : BoxCoordinates) : |x.2| ≤ CompressionPath.radius (t p) + 1/8 →
    (substitution.applyTangles p u).wire x = (CompressionPath.path (t p)).productScale.push (u i).wire x

variable {ι : Type}

namespace Compression

variable {t : P ⟶ interval} {b : ι → Diagram.BoundaryFamily P} {i : ι}

def pull (c : Compression t b i) (r : Q ⟶ P) :
    Compression (r ≫ t) (fun j => (b j).pull r) i where
  substitution := c.substitution.pull r
  used := c.used
  zone _ h := (Substitution.zone_pull ..).trans (c.zone _ h)
  inset _ := c.inset _

lemma mem (c : Compression t b i) : i ∈ c.substitution.used := c.used.symm.subset rfl

lemma start (c : Compression t b i) (p : P) (e : t p = 0) (u) :
    c.substitution.applyTangles p u = u i := by
  refine Tangle.same (funext fun z => ?_)
  have hx : openCylinderVal z ∈ (c.substitution.zone p c.mem).core := by
    rw [c.zone, e, CompressionPath.path_zero]
    simpa only [show (1 : Diagram.BoxPlacement).productScale = 1 from rfl,
        ProductScale.one_f] using ((1 : Diagram.BoxPlacement).core_f (openCylinderVal z)).mpr
      (openCylinder_in z)
  have k := c.substitution.read p u c.mem _ hx
  rw [c.zone, e, CompressionPath.path_zero] at k
  exact k.trans (congrFun (ProductScale.push_one _) _)

lemma zero (c : Compression t b i) (e : ∀ p, t p = 0) :
    c.substitution = Operation.var _ i := by
  change _ = Substitution.select b i rfl
  refine Substitution.ext c.used ?_ (fun p => ⟨fun j => ((b j).sample p).some, ?_⟩)
  · intro p j h k
    have E : j = i := c.used.subset h
    subst j
    rw [c.zone, e, CompressionPath.path_zero, Substitution.zone_select]
  · rw [c.start p (e p)]
    apply Tangle.ext
    rw [Substitution.applyTangles_select]

end Compression

lemma HasConfigTransport.compress (rb : HasConfigTransport) (A : HasTangleFamilies) [Finite ι]
    (t : P ⟶ interval) (b : ι → Diagram.BoundaryFamily P) (i : ι) :
    Nonempty (Compression t b i) := by
  let a j := (A (b j)).some
  obtain ⟨v, hv⟩ := rb.inset t (a i)
  let bp : SubstitutionData b (b i) := {
    used := {i}
    boxPlacement p {_} _ := CompressionPath.path (t p)
    isPlot _ := CompressionPath.isPlot.reindex (piecewiseLinear t)
    apart _ {j k} h l e := (e ((mem_singleton_iff.mp h).trans (mem_singleton_iff.mp l).symm)).elim
    inputs := a
    output := v
    read p {j} hj x hx := by
      obtain rfl := (mem_singleton_iff.mp hj).symm
      exact hv p x ((CompressionPath.height _ x (BoxPlacement.core_body _ hx)).trans
        (le_add_of_nonneg_right (by norm_num)))
  }
  refine ⟨bp.substitution, rfl, fun p h => bp.zone p h, ?_⟩
  intro p u x hx
  have e : bp.substitution.zone p (i := i) rfl = CompressionPath.path (t p) := bp.zone p rfl
  by_cases m : x ∈ (CompressionPath.path (t p)).core
  · have h := bp.substitution.read p u (i := i) rfl x
    rw [e] at h
    exact h m
  · have o := bp.substitution.vanishesOutside p u (fun j => (bp.inputs j).get p) (x := x)
      (fun j h => by rw [bp.zone]; exact m)

    rw [o, bp.hit]
    exact (hv p x hx).trans ((ProductScale.cancel _).mpr
      (WiredDiagram.out _ _ (by rw [Tangle.bot_eq, Tangle.bot_eq])
        (by rw [Tangle.top_eq,Tangle.top_eq]) m))

lemma HasConfigTransport.half (rb : HasConfigTransport) (A : HasTangleFamilies)
    (c : EdgeColor P) (t : P ⟶ interval) :
    ∃ op : ∀ p, Insertion (fun _ : Unit => c.signature p) (c.signature p),
      InsertionPlot op ∧ (∀ p, (op p).placements () = (CompressionPath.path (t p)).place) ∧
      ∀ p, t p = 0 → op p = .unit _ () := by
  obtain ⟨b, rfl⟩ := (BoundaryFamily.equiv P).surjective c
  obtain ⟨a⟩ := A b
  obtain ⟨v, hv⟩ := rb.inset t a
  let sd (p : P) : InsertionSample (fun _ : Unit => b.color.signature p) (b.color.signature p) := {
    placements := fun _ => (CompressionPath.path (t p)).place
    disjoint_ranges := fun {_ _} ne => (ne (Subsingleton.elim ..)).elim
    inputs := fun _ => (a.get p).act
    output := (v.get p).act
    frame := fun _ => by
      rw [Tangle.act_w, Tangle.act_w]
      exact BoxPlacement.back_place _ (fun x hx => hv p x
        ((CompressionPath.height _ x (BoxPlacement.core_body _ hx)).trans (le_add_of_nonneg_right (by norm_num))))
  }
  refine ⟨fun p => (sd p).insertion, op_plotFilter.mpr ?_, fun _ => rfl, ?_⟩
  · filter_upwards [act_plotFilter.mp (Tangle.actIsPlot P.cell a.isPlot),
      act_plotFilter.mp (Tangle.actIsPlot P.cell v.isPlot),
      BoxPlacement.valid_cover_iff.mp (CompressionPath.isPlot.reindex (piecewiseLinear t))] with q ha hz hm

    refine InsertionSmooth.familyOn ?_ (fun x => (sd (q.r x)).inputs) (fun _ => ha) ?_
    · exact fun _ y hy => BoxPlacement.smoothAt_joint hy (hm y.1 hy) y.2
    · simp_rw [InsertionSample.insert_inputs]
      exact hz
  · intro p hp
    refine Insertion.insertionSample_ext (funext fun _ => ?_) (sd p).inputs ?_
    · change (CompressionPath.path (t p)).place = _
      rw [hp, CompressionPath.path_zero, BoxPlacement.place_one]
      rfl
    · rw [InsertionSample.insert_inputs]
      refine congrArg Tangle.act (Tangle.same (funext fun z => ?_))
      have k := hv p (openCylinderVal z)
      rw [hp, CompressionPath.radius_zero, CompressionPath.path_zero] at k
      exact (k ((abs_lt.mpr z.2.prop).le.trans (by norm_num))).trans
        (congrFun (ProductScale.push_one _) _)

end

end OAI.Geometry.Skein.CouponArray.Diagram

/-! Unary note transport between reparametrised colours, for flattening `Diagram.BoxPlacement`
along intervals. -/

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open SpatialAlgebra PhasedTangle Cylinder Skein

open OAI.Topology.Prism

variable {P Q : Topology.Prism} {ι : Type}

namespace Substitution

lemma unit {b : ι → Diagram.BoundaryFamily P} {i : ι} (z : Substitution b (b i))
    (u : z.used = {i})
    (h : ∀ p (k : i ∈ z.used), z.zone p k = 1) :
    z = Operation.var _ i := by
  change z = select b i rfl
  refine Substitution.ext u ?_ (fun p => ?_)
  · intro p j k l
    have e : j = i := u.subset k
    subst j
    rw [h, zone_select]
  · let a := fun j => ((b j).sample p).some
    refine ⟨a, Tangle.ext ?_⟩
    rw [applyTangles_select]
    refine congrArg Tangle.toWiredDiagram (Tangle.same (funext fun x => ?_))
    have g := z.read p a (i := i) (u.symm.subset rfl) (openCylinderVal x)
    have k := ((1 : Diagram.BoxPlacement).core_f _).mpr (openCylinder_in x)
    rw [h, show (1 : Diagram.BoxPlacement).productScale = 1 from rfl, ProductScale.push_one] at g
    rw [show (1 : Diagram.BoxPlacement).productScale = 1 from rfl, ProductScale.one_f] at k
    exact g k

end Substitution

/-- Transport simultaneously between matched labels. -/
lemma HasConfigTransport.exists_transportOperation (rb : HasConfigTransport) (A : HasTangleFamilies)
    [Finite ι] (b : ι → Diagram.BoundaryFamily P)
    (r s : Q ⟶ P) (t : Q ⟶ interval)
    (matchup : ∀ q, r q = s q ∨ t q = 1) (i : ι) :

    ∃ z : Substitution (fun j => (b j).pull r) ((b i).pull s),
      z.used = {i} ∧ ∀ q, t q = 0 → ∀ h : i ∈ z.used, z.zone q h = 1 := by
  let a j := (A ((b j).pull r)).some
  let d q := heightPlacement (CompressionPath.interpolatedDisk ℝ (t q))
  have m : BoxPlacement.plot.IsPlot d :=
    BoxPlacement.valid.mpr ⟨Topology.AffinePlot.IsPlot.const _ Q.cell _, (CompressionPath.valid ℝ).reindex (piecewiseLinear t)⟩
  let w q := WiredDiagram.put (d q) ((a i).get q).toWiredDiagram
  have hw : WiredDiagram.plot.IsPlot w := WiredDiagram.putValid m (a i).isPlot
  have bot q : (w q).bot = (b i).boundaries.1.diskConfigAt (r q) := by
    rw [WiredDiagram.put_bot, show (d q).disk = 1 from rfl, DiskConfig.place_one]
    exact Tangle.bot_eq _
  have top q : (w q).top = (b i).boundaries.2.diskConfigAt (r q) := by
    rw [WiredDiagram.put_top, show (d q).disk = 1 from rfl, DiskConfig.place_one]
    exact Tangle.top_eq _
  obtain ⟨v, hv, h⟩ := rb.adjust r s (b i).boundaries.1.valid (b i).boundaries.2.valid hw bot top
  let k (q : Q) : Tangle (boundary (b i).boundaries (s q)) :=
    ⟨v q, (h q).1, (h q).2.1, by rw [(h q).2.2.1, WiredDiagram.put_slots, Tangle.empty, image_empty]⟩
  let bp : SubstitutionData (fun j => (b j).pull r) ((b i).pull s) := {
    used := {i}
    boxPlacement q {_} _ := d q
    isPlot _ := m

    apart _ {_ _} h l e := (e ((mem_singleton_iff.mp h).trans (mem_singleton_iff.mp l).symm)).elim
    inputs := a
    output := ⟨k, hv⟩
    read q {j} hj x hx := by
      have e : j = i := hj
      subst j
      change (v q).wire x = _
      rw [← WiredDiagram.put_thread]
      change _ = (w q).wire x
      rcases matchup q with e|e
      · rw [(h q).2.2.2.1 e]
      · apply (h q).2.2.2.2
        have r := ((d q).strip.mem_openBall x.2).mp hx.2
        rw [show (d q).strip = CompressionPath.interpolatedDisk _ (t q) from rfl, e,
            CompressionPath.interpolatedDisk_one] at r
        change ‖x.2 - 0‖ < 1/2 at r
        rw [sub_zero, Real.norm_eq_abs] at r
        linarith
  }
  refine ⟨bp.substitution, rfl, fun q e l => (bp.zone q l).trans ?_⟩
  change d q = _
  rw [show d q = heightPlacement (CompressionPath.interpolatedDisk ℝ (t q)) from rfl, e,
      CompressionPath.interpolatedDisk_zero]
  rfl

namespace ParameterContraction

variable [Finite ι]

abbrev base (P : Topology.Prism) := fst P interval

abbrev atZero (P : Topology.Prism) := onLeft P (0 : interval)

abbrev atOne (P : Topology.Prism) := onLeft P (1 : interval)

def contract (P : Topology.Prism) : P.prod interval ⟶ P :=
  OAI.Topology.Prism.interpolationMap (base P) (Topology.Prism.const _ P.point) (snd P interval ≫ CompressionPath.late)

lemma atOne_contract : atOne P ≫ contract P = Topology.Prism.const _ P.point :=
  ext (fun p => by
    change OAI.Topology.Prism.interpolation p P.point (CompressionPath.late 1) = _
    rw [CompressionPath.late_one, interpolation_one]
    rfl)

lemma exists_substitutions (rb : HasConfigTransport) (A : HasTangleFamilies)
    (b : ι → Diagram.BoundaryFamily P) :
    ∃ (f : ∀ i, Substitution (fun j => (b j).pull (base P)) ((b i).pull (contract P)))
      (g : ∀ i, Substitution (fun j => (b j).pull (contract P)) ((b i).pull (base P)))
      (d : DisjointUses f),
      DisjointUses g ∧ (∀ i, (f i).used = {i}) ∧ (∀ i, (g i).used = {i}) ∧
      ∀ i, ((g i).sub f d).pull (atZero P) = Operation.var _ i := by
  let t := snd P interval ≫ CompressionPath.early
  have k q : base P q = contract P q ∨ t q = 1 :=
    (CompressionPath.cases_phase (snd P interval q)).imp
      (fun e => by
        change _ = interpolation (base P q) P.point (CompressionPath.late (snd P interval q))
        rw [e, interpolation_zero])
      id
  choose f uf mf using rb.exists_transportOperation A b _ _ t k
  choose g ug mg using rb.exists_transportOperation A b _ _ t (fun q => (k q).imp Eq.symm id)

  have d : DisjointUses f := fun {i j _} a b =>
    (mem_singleton_iff.mp ((uf i).subset a)).symm.trans ((uf j).subset b)
  have s : DisjointUses g := fun {i j _} a b =>
    (mem_singleton_iff.mp ((ug i).subset a)).symm.trans ((ug j).subset b)
  refine ⟨f, g, d, s, uf, ug, fun i => Substitution.unit (((g i).join f d).pull (atZero P)) ?_ ?_⟩
  · change ((g i).sub f d).used = _
    ext j
    simp [Operation.used_sub, uf, ug]
  · intro p _
    have l : i ∈ (f i).used := (uf i).symm.subset rfl
    have r : i ∈ (g i).used := (ug i).symm.subset rfl
    have q : t (atZero P p) = 0 := CompressionPath.early_zero
    rw [Substitution.zone_pull, Substitution.zone_join _ _ _ _ r l, mf i _ q, mg i _ q, one_mul]

lemma exists_operations (rb : HasConfigTransport) (A : HasTangleFamilies) {H : Decoration}
    (b : ι → Color (Rectangles H) P) :
    ∃ (f : ∀ i, Operation (fun j => (b j).pull (base P)) ((b i).pull (contract P)))
      (g : ∀ i, Operation (fun j => (b j).pull (contract P)) ((b i).pull (base P)))
      (d : DisjointUses f),
      DisjointUses g ∧ (∀ i, (f i).used = {i}) ∧ (∀ i, (g i).used = {i}) ∧
      ∀ i, ((g i).sub f d).pull (atZero P) = Operation.var _ i := by
  let D := Decoration.trivialDecoration H
  obtain ⟨x, rfl⟩ : ∃ x : ι → Diagram.BoundaryFamily P, b = (fun i => D.color (x i).color) := by
    choose x h using fun i => ((BoundaryFamily.equiv P).trans D.color).surjective (b i)
    exact ⟨x, (funext h).symm⟩

  obtain ⟨f, g, d, s, uf, ug, e⟩ := exists_substitutions rb A x
  refine ⟨fun i => D.operation (f i), fun i => D.operation (g i), d, s, uf, ug, fun i => ?_⟩
  have sub := congrArg (fun z => z.pull (atZero P)) (D.sub (g i) f d).symm
  exact sub.trans ((congrArg D.operation (e i)).trans (D.var ..))

end ParameterContraction

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Opposite OAI.Topology.Prism SpatialAlgebra
open CouponArray (Decoration)

abbrev shiftedBoxCategory (H : Decoration) :=
  IndexedSubstitution.indexedCat (ColorsOverPrism (Rectangles H))

lemma flatten_env (rb : HasConfigTransport) (A : HasTangleFamilies) (H : Decoration) :
    Grothendieck.IntervalRetract (shiftedBoxCategory H).activeCat := by
  let s := shiftedBoxCategory H
  intro P a
  obtain ⟨f, g, d, k, u, v, e⟩ := ParameterContraction.exists_operations rb A a.underlying.color
  let x := (Grothendieck.cylinder s P).obj a.underlying
  let b := (s.activeCat.act (ParameterContraction.contract P).op).obj a
  let F : x ⟶ b.underlying := ⟨f, d⟩
  let G : b.underlying ⟶ x := ⟨g, k⟩
  have hf : Active F := (TermContext.active_iff F).mpr (fun i => ⟨i, (u i).symm.subset rfl⟩)
  have hg : Active G := (TermContext.active_iff G).mpr (fun i => ⟨i, (v i).symm.subset rfl⟩)
  refine ⟨b, ⟨F, hf⟩, ⟨G, hg⟩, ActiveCat.Hom.ext (TermContext.hom_ext e), ?_⟩
  let p := (const unit P.point).op
  let r := (const P unit.point).op
  have h : s.activeCat.act p ⋙ s.activeCat.act r =
      s.activeCat.act (ParameterContraction.contract P).op ⋙ Grothendieck.endpoint s.activeCat P 1 := by

    unfold Grothendieck.endpoint
    rw [← s.activeCat.comp_act, ← s.activeCat.comp_act,
      show (ParameterContraction.contract P).op ≫ (onLeft P (1 : interval)).op = p ≫ r from
        Quiver.Hom.unop_inj ParameterContraction.atOne_contract]
  exact ⟨(s.activeCat.act p).obj a, r, ⟨eqToIso (congrArg (fun D => D.obj a) h)⟩⟩

end

end OAI.Geometry.Skein.CouponArray.Diagram
