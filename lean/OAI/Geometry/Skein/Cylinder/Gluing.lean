import OAI.Geometry.Skein.CylinderSpacing

/-!
Disjoint rectangles and compatible boundary data glue to a marked cylinder. The resulting operations
vary in families and respect the specified supports.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open CylinderReparam LittleDisks

structure Rect (Y Z : Manifold.Collars.OrientedManifold 2) where
  map : Manifold.Collars.OrientedEmbedding Y Z
  interval : Interval

namespace Rect

variable {X Y Z : Manifold.Collars.OrientedManifold 2}

def refl (Y : Manifold.Collars.OrientedManifold 2) : Rect Y Y := ⟨.refl _, 1⟩

def seq (a : Rect X Y) (b : Rect Y Z) : Rect X Z :=
  ⟨a.map.comp b.map, b.interval * a.interval⟩

theorem positive_endpoint (g : Interval) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation g.bandMap := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation g.f := by
    apply Manifold.Orientation.positive_real
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · intro x
      have hd := ((hasDerivAt_id' x).const_mul g.r).const_add g.c
      change 0 < deriv (fun x => g.c + g.r * x) x
      rw [hd.deriv, mul_one]
      exact g.pos
  exact Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp h)

def placement (a : Rect X Y) :
    Manifold.Collars.OrientedEmbedding X.cylinder.inside Y.cylinder.inside where
  f := Prod.map a.map.f a.interval.bandMap
  inj _ _ h := Prod.ext (a.map.inj (congrArg Prod.fst h))
    (Subtype.ext (a.interval.inj (congrArg (fun z => z.2.val) h)))
  preservesOrientation := by
    have e (M : Manifold.Collars.OrientedManifold 2) :
        M.cylinder.inside.orientation = Manifold.Orientation.rightFirst M.orientation
          Manifold.Orientation.bandOrientation :=
      Manifold.Orientation.withBand_eq _
    rw [e, e]
    exact a.map.preservesOrientation.prod (positive_endpoint _)

theorem placement_refl : (refl X).placement = .refl _ :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun _ => Prod.ext rfl
      (Subtype.ext (Homothety.one_f (E := ℝ) _)))

theorem placement_seq (a : Rect X Y) (b : Rect Y Z) :
    (a.seq b).placement = a.placement.comp b.placement :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun _ => Prod.ext rfl
      (Subtype.ext (Homothety.mul_f (E := ℝ) ..)))

/-- Extended place at all heights. -/
def post (a : Rect X Y) : OpenInclusion (infiniteCylinder X) (infiniteCylinder Y) :=
  (OpenInclusion.place a.map).prod (OpenInclusion.scale a.interval.toHomothety)

theorem post_refl : (refl X).post = .refl _ :=
  OpenInclusion.ext fun _ => Prod.ext rfl (Homothety.one_f (E := ℝ) _)

theorem post_seq (a : Rect X Y) (b : Rect Y Z) : (a.seq b).post = a.post.comp b.post :=
  OpenInclusion.ext fun _ => Prod.ext rfl (Homothety.mul_f (E := ℝ) ..)

abbrev push (a : Rect X Y) : Field (infiniteCylinder X) →+ Field (infiniteCylinder Y) :=
  a.post.push

theorem push_refl (p : Field (infiniteCylinder X)) : (refl X).push p = p := by
  rw [push, post_refl, OpenInclusion.push_refl]

theorem push_seq (a : Rect X Y) (b : Rect Y Z) (p : Field (infiniteCylinder X)) :
    (a.seq b).push p = b.push (a.push p) := by
  rw [push, post_seq, OpenInclusion.push_seq]

theorem post_range (a : Rect X Y) (z) : z ∈ range a.post.f ↔ z.1 ∈ range a.map.f := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨y, h⟩; exact ⟨(y, _), Prod.ext h (a.interval.f_inv _)⟩

theorem push_same (a : Rect X Y) {p q : Field (infiniteCylinder X)}
    (h : ∀ z, z.2 ∉ Band → p z = q z)
    {y : (cylinder Y).X} (hy : y ∉ range a.placement.f) :
    a.push p (bandIncl y) = a.push q (bandIncl y) := by
  by_cases e : bandIncl y ∈ range a.post.f
  · obtain ⟨x, e⟩ := e
    rw [← e]
    exact a.post.push_mono (h x fun ht =>
      hy ⟨(x.1, ⟨_, ht⟩), Prod.ext (without_expected_type congrArg Prod.fst e) (Subtype.ext (congrArg Prod.snd e))⟩)
  · exact (a.post.push_off _ e).trans (a.post.push_off _ e).symm

end Rect

structure RectFamily {k : ℕ} (P : OpenManifold k) (s : Set P.X)
    {X Y : Manifold.Collars.OrientedManifold 2}
    (a : P.X → Rect X Y) : Prop where
  map : PlacementFamily P s (fun p => (a p).map)
  interval : HeightFamily P s (fun p => (a p).interval)

namespace RectFamily
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {X Y : Manifold.Collars.OrientedManifold 2}
variable {a : P.X → Rect X Y}

theorem post (ha : RectFamily P s a)
    (z : (P.prod (infiniteCylinder X)).X) (hz : z ∈ Prod.fst ⁻¹' s) :
    SmoothGermWithin (P.prod (infiniteCylinder X)) (infiniteCylinder Y)
      (fun w => (a w.1).post.f w.2) (Prod.fst ⁻¹' s) z := by
  apply SmoothGermWithin.pair
  · exact SmoothGermWithin.comp (A := P.prod (infiniteCylinder X)) (B := P.prod X.toOpenManifold)
      (g := fun w => (a w.1).map.f w.2) (t := Prod.fst ⁻¹' s)
      (x := z) (f := fun w => (w.1, w.2.1))
      (ha.map (z.1, z.2.1) hz)
      (smoothAt_fst.pair smoothAt_snd.fst).smoothGermWithin hz self_mem_nhdsWithin
  · have m :=
      (ha.interval z.1 hz).comp (a := z) smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin
    have h : SmoothGermWithin (P.prod (infiniteCylinder X)) straightR
        (fun w => w.2.2) (Prod.fst ⁻¹' s) z := smoothAt_snd.snd.smoothGermWithin
    exact m.f h

private theorem bandIncl_og {f : P.X → (cylinder Y).X} {p} (hp : p ∈ s)
    (h : SmoothGermWithin P (infiniteCylinder Y) (bandIncl ∘ f) s p) :
    SmoothGermWithin P (cylinder Y) f s p := by
  have hi := bandIncl_here (f p)
  refine (hi.localDiffeoAt_inv.smoothAt.compOn (x := p) (f := bandIncl ∘ f) h hp).congr ?_
  filter_upwards [(h.continuous hp).tendsto.eventually hi.right] with q hq
  exact Prod.ext (congrArg (Prod.fst : (infiniteCylinder Y).X → _) hq)
    (Subtype.ext (congrArg (Prod.snd : (infiniteCylinder Y).X → _) hq))

theorem placement (ha : RectFamily P s a) : PlacementFamily P s (fun p => (a p).placement) := by
  intro z hz
  have hm : z ∈ Prod.fst ⁻¹' s := hz
  apply bandIncl_og (P := P.prod (cylinder X)) (s := Prod.fst ⁻¹' s) (p := z) (Y := Y) hm
  exact SmoothGermWithin.comp (A := P.prod (cylinder X)) (B := P.prod (infiniteCylinder X))
    (g := fun w => (a w.1).post.f w.2) (s := Prod.fst ⁻¹' s) (t := Prod.fst ⁻¹' s)
    (x := z)
    (f := fun w => (w.1, bandIncl w.2)) (ha.post (z.1, bandIncl z.2) hz)
    (smoothAt_fst.pair ((bandIncl_here z.2).smoothAt.comp (A := P.prod (cylinder X)) (x := z) (f := Prod.snd) smoothAt_snd)).smoothGermWithin hm
    self_mem_nhdsWithin

end RectFamily

section

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}

def forgetPhase : Field A →+ Field A where
  toFun p := makeField p.frame 1
  map_zero' := rfl
  map_add' _ _ := Field.ext rfl (one_mul _).symm

theorem forgetPhase_pick (f : A.X → B.X) (p : Field B) :
    forgetPhase (pull A f p) = pull A f (forgetPhase p) := rfl

theorem forgetPhase_pushConfig (j : OpenInclusion A B) (p : Field A) :
    forgetPhase (j.push p) = j.push (forgetPhase p) := by
  refine j.eq_send ?_ ?_
  · rw [← forgetPhase_pick, OpenInclusion.pull_push]
  · intro y hy
    exact Fiber.ext (without_expected_type congrArg Fiber.frame (j.push_off p hy)) rfl

end

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev restrictBand : Field (infiniteCylinder Y) →+ Field (cylinder Y) := pull _ bandIncl

theorem restrictBand_extendedDecoration {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    restrictBand a.field = a.act.field :=
  (gaugePull_one _ _).symm

theorem restrictBand_act {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature) :
    restrictBand a.flat.field = a.field := by
  rw [restrictBand_extendedDecoration, DecoratedTangle.flat_decoratedTangle]

abbrev constantInTime : Field Y.toOpenManifold →+ Field (infiniteCylinder Y) :=
  pull _ Prod.fst

abbrev Boundary.sourceMark (e : Cylinder.Boundary h Y) : Field (infiniteCylinder Y) :=
  constantInTime e.src.field

abbrev Boundary.targetMark (e : Cylinder.Boundary h Y) : Field (infiniteCylinder Y) :=
  constantInTime e.tgt.field

abbrev FixedEnds (e : Cylinder.Boundary h Y) (u : Field (infiniteCylinder Y)) := ConstantEnds e u 1

theorem west_eq {e : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)} (hu : FixedEnds e u)
    (z) (hz : z.2 ≤ -1) : u z = e.sourceMark z :=
  (hu.west z hz).trans (congrFun (gaugePull_one ..) _)

theorem east_eq {e : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)} (hu : FixedEnds e u)
    (z) (hz : 1 ≤ z.2) : u z = e.targetMark z :=
  (hu.east z hz).trans (congrFun (gaugePull_one ..) _)

theorem ExtendedDecoration.fixedEnds {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    FixedEnds e a.field :=
  ⟨a.west, a.east⟩

theorem same_fixedEnds {e : Cylinder.Boundary h Y} {u v : Field (infiniteCylinder Y)}
    (hu : FixedEnds e u) (hv : FixedEnds e v) (z) (hz : z.2 ∉ Band) :
    u z = v z := by
  rcases le_or_gt z.2 (-1) with h | h
  · exact (hu.west z h).trans (hv.west z h).symm
  have h : 1 ≤ z.2 := le_of_not_gt fun q => hz ⟨h, q⟩
  exact (hu.east z h).trans (hv.east z h).symm

theorem fixedEnds_ext {e : Cylinder.Boundary h Y} {u v : Field (infiniteCylinder Y)}
    (hu : FixedEnds e u) (hv : FixedEnds e v) (eq : restrictBand u = restrictBand v) :
    u = v := by
  funext z
  by_cases hz : z.2 ∈ Band
  · exact (pull_cancel (bandIncl_here (Y := Y) (z.1, ⟨_, hz⟩)).bij.2).mp (congrFun eq _)
  · exact same_fixedEnds hu hv z hz

theorem exists_fixedEnds (e : Cylinder.Boundary h Y) : ∃ u, FixedEnds e u :=
  ⟨fun z => if z.2 ≤ -1 then e.sourceMark z else e.targetMark z,
    fun z h => (ite_eq_left h).trans (congrFun (gaugePull_one ..) _).symm,
    fun z h => (ite_eq_right (show ¬ z.2 ≤ -1 by linarith)).trans (congrFun (gaugePull_one ..) _).symm⟩

theorem fixedEnds_forgetPhase {e : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)}
    (hu : FixedEnds e u) :
    FixedEnds e.forget (forgetPhase u) := by
  constructor
  · intro z hz; rw [gaugePull_one]
    exact Fiber.ext (without_expected_type congrArg Fiber.frame (west_eq hu z hz)) rfl
  · intro z hz; rw [gaugePull_one]
    exact Fiber.ext (without_expected_type congrArg Fiber.frame (east_eq hu z hz)) rfl

def ExtendedDecoration.forget {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    ExtendedDecoration e.forget :=
  DecoratedTangle.flat (e := e.forget) a.act.forget

theorem ExtendedDecoration.forget_act {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    a.forget.act = a.act.forget := DecoratedTangle.flat_decoratedTangle (e := e.forget) _

theorem ExtendedDecoration.forget_field {e : Cylinder.Boundary h Y} (a : ExtendedDecoration e) :
    a.forget.field = forgetPhase a.field := by
  apply fixedEnds_ext a.forget.fixedEnds (fixedEnds_forgetPhase a.fixedEnds)
  rw [restrictBand_extendedDecoration, a.forget_act]
  change forgetPhase a.act.field = forgetPhase (restrictBand a.field)
  rw [restrictBand_extendedDecoration]
  rfl

theorem extendedDecoration_forget {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature) :
    a.flat.forget = DecoratedTangle.flat (e := e.forget) a.forget := by
  rw [ExtendedDecoration.forget, DecoratedTangle.flat_decoratedTangle]

theorem forgetPhase_root (e : Cylinder.Boundary h Y) :
    forgetPhase e.sourceMark = e.forget.sourceMark := rfl

variable {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}

def glueMarks (a : ∀ i, Cylinder.Boundary h (X i)) (b : Cylinder.Boundary h Y)
    (r : ∀ i, Rect (X i) Y) (K : Field (infiniteCylinder Y))
    (u : ∀ i, Field (infiniteCylinder (X i))) : Field (infiniteCylinder Y) :=
  b.sourceMark + (K + ∑ᶠ i, (r i).push (u i - (a i).sourceMark))

variable {a : ∀ i, Cylinder.Boundary h (X i)} {b : Cylinder.Boundary h Y}
variable {r : ∀ i, Rect (X i) Y} {K : Field (infiniteCylinder Y)}

theorem forgetPhase_glueMarks [Finite ι] (u : ∀ i, Field (infiniteCylinder (X i))) :
    forgetPhase (glueMarks a b r K u) =
    glueMarks (fun i => (a i).forget) b.forget r (forgetPhase K) (fun i => forgetPhase (u i)) := by
  let := Fintype.ofFinite ι
  simp only [glueMarks, finsum_eq_sum_of_fintype, map_add, map_sum, Rect.push,
      forgetPhase_pushConfig,
    map_sub, forgetPhase_root]

theorem glueMarks_off [Finite ι] {u v : ∀ i, Field (infiniteCylinder (X i))}
    (hu : ∀ i, FixedEnds (a i) (u i)) (hv : ∀ i, FixedEnds (a i) (v i)) :
    EqOn (restrictBand (glueMarks a b r K u)) (restrictBand (glueMarks a b r K v))
      (⋃ i, range (r i).placement.f)ᶜ := by
  let := Fintype.ofFinite ι
  intro y hy
  apply pull_mono
  simp only [glueMarks, finsum_eq_sum_of_fintype, Pi.add_apply, Finset.sum_apply]
  refine congrArg (fun t => b.sourceMark (bandIncl y) + (K (bandIncl y) + t))
    (Finset.sum_congr rfl ?_)
  intro i _
  apply Rect.push_same _ _ (fun h => hy (mem_iUnion.mpr ⟨i, h⟩))
  intro z hz
  rw [Pi.sub_apply, Pi.sub_apply, same_fixedEnds (hu i) (hv i) z hz]

structure GluingFormula (r : ∀ i, Rect (X i) Y) (K : Field (infiniteCylinder Y))
    (F : Insertion (fun i => (a i).signature) b.signature) : Prop where
  placement (i) : F.placements i = (r i).placement
  act (x) : (F.insert x).flat.field = glueMarks a b r K (fun i => (x i).flat.field)
  fixedEnds {u : ∀ i, Field (infiniteCylinder (X i))} (hu : ∀ i, FixedEnds (a i) (u i)) :
    FixedEnds b (glueMarks a b r K u)
  read {u : ∀ i, Field (infiniteCylinder (X i))} (hu : ∀ i, FixedEnds (a i) (u i)) (i) :
    gaugePull (cylinder (X i)) (F.placements i).f (F.gauges i) (restrictBand (glueMarks a b r K u)) = restrictBand (u i)

structure Realizes (r : ∀ i, Rect (X i) Y) (K : Field (infiniteCylinder Y))
    (F : Insertion (fun i => (a i).signature) b.signature) : Prop extends GluingFormula r K F where
  bare : GluingFormula (a := fun i => (a i).forget) (b := b.forget) r 0 F.forget

theorem GluingFormula.agree {F G : Insertion (fun i => (a i).signature) b.signature}
    (hF : GluingFormula r K F) (hG : GluingFormula r K G) : F.insert = G.insert := by
  funext x
  exact (ExtendedDecoration.equiv b).symm.injective (ExtendedDecoration.ext
      ((hF.act x).trans (hG.act x).symm))

theorem Realizes.unique {F G : Insertion (fun i => (a i).signature) b.signature}
    (hF : Realizes r K F) (hG : Realizes r K G) : F = G := by
  refine Insertion.ext (fun i => by rw [hF.placement, hG.placement]) ?_ ?_
    (hF.toGluingFormula.agree hG.toGluingFormula)
  · choose u hu using fun i => exists_fixedEnds (a i)
    funext i y
    have H := (hF.read hu i).trans (hG.read hu i).symm
    rw [hF.placement, hG.placement] at H
    exact div_right_inj.mp (without_expected_type congrArg Fiber.phase (congrFun H y))
  · funext x
    exact congrArg DecoratedTangle.tangle (congrFun (hF.bare.agree hG.bare)
      (fun i => unphasedDecoratedTangle (a i).signature.forget (x i)))

section Substitution

-- Outer slots j with edges d, inner slots J j drawn from ι along k.
variable {κ : Type} {J : κ → Type} {Z : κ → Manifold.Collars.OrientedManifold 2}
variable {k : ∀ j, J j → ι}
variable {d : ∀ j, Cylinder.Boundary h (Z j)}
variable {s : ∀ j, Rect (Z j) Y}
variable {t : ∀ j x, Rect (X (k j x)) (Z j)}
variable {L : Field (infiniteCylinder Y)} {M : ∀ j, Field (infiniteCylinder (Z j))}
variable {F : Insertion (fun j => (d j).signature) b.signature}
variable {G : ∀ j, Insertion (fun x => (a (k j x)).signature) (d j).signature}

private theorem split_sum (hk : InputPartition k) [Fintype κ] [Fintype ι] [∀ j, Fintype (J j)]
    {α : Type} [AddCommMonoid α] (f : ι → α) :
    ∑ i, f i = ∑ j, ∑ x, f (k j x) := by
  rw [← Fintype.sum_sigma']
  exact ((Equiv.ofBijective _ hk).sum_comp f).symm

variable [Finite κ] [Finite ι] [∀ j, Finite (J j)]

theorem glueMarks_split
    (hk : InputPartition k)
    (hr : ∀ j x, r (k j x) = (t j x).seq (s j))
    (hK : K = L + ∑ᶠ j, (s j).push (M j))
    (u : ∀ i, Field (infiniteCylinder (X i))) :
    glueMarks a b r K u =
      glueMarks d b s L (fun j =>
        glueMarks (fun x => a (k j x)) (d j) (t j) (M j) (fun x => u (k j x))) := by
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  let : ∀ j, Fintype (J j) := fun _ => Fintype.ofFinite _
  rw [hK]
  simp only [glueMarks, finsum_eq_sum_of_fintype, add_sub_cancel_left,
    map_add, map_sum, Finset.sum_add_distrib]
  rw [split_sum hk]
  simp only [hr, Rect.push_seq, add_assoc]

theorem GluingFormula.subst (hf : GluingFormula s L F) (hg : ∀ j, GluingFormula (t j) (M j) (G j))
    (hk : InputPartition k)
    (hr : ∀ j x, r (k j x) = (t j x).seq (s j))
    (hK : K = L + ∑ᶠ j, (s j).push (M j)) :
    GluingFormula r K (F.subst (fun i => (a i).signature) hk G) where
  placement i := by
    obtain ⟨j, x, rfl⟩ := hk.cover i
    rw [Insertion.placements_subst, hf.placement, (hg j).placement, hr, Rect.placement_seq]
  act y := by
    change (F.insert (fun j => (G j).insert (fun x => y (k j x)))).flat.field = _
    rw [hf.act, glueMarks_split (d := d) hk hr hK]
    exact congrArg _ (funext fun j => (hg j).act _)
  fixedEnds hu := by
    rw [glueMarks_split (d := d) hk hr hK]
    exact hf.fixedEnds (fun j => (hg j).fixedEnds (fun _ => hu _))
  read hu i := by
    obtain ⟨j, x, rfl⟩ := hk.cover i
    rw [Insertion.placements_subst, Insertion.gauges_subst, glueMarks_split (d := d) hk hr hK]
    funext z
    refine (gaugePull_comp (place_here ((G j).placements x) z).smoothAt
      (place_here (F.placements j) _).smoothAt _).symm.trans ?_
    erw [hf.read (fun j => (hg j).fixedEnds (fun _ => hu _)) j]
    exact congrFun ((hg j).read (fun _ => hu _) x) z

theorem Realizes.subst (hf : Realizes s L F) (hg : ∀ j, Realizes (t j) (M j) (G j))
    (hk : InputPartition k)
    (hr : ∀ j x, r (k j x) = (t j x).seq (s j))
    (hK : K = L + ∑ᶠ j, (s j).push (M j)) :
    Realizes r K (F.subst (fun i => (a i).signature) hk G) := by
  refine ⟨hf.toGluingFormula.subst (fun j => (hg j).toGluingFormula) hk hr hK, ?_⟩
  have e : (F.subst (fun i => (a i).signature) hk G).forget =
      F.forget.subst (fun i => (a i).signature.forget) hk (fun j => (G j).forget) :=
    Insertion.unphased_ext (fun _ => rfl) rfl
  rw [e]
  exact hf.bare.subst (fun j => (hg j).bare) hk hr (by simp)

end Substitution

section Unit

variable [Subsingleton ι] (a : ∀ i, Cylinder.Boundary h (X i)) (i : ι)
variable {r : ∀ j, Rect (X j) (X i)}

theorem glueMarks_unit (hr : r i = Rect.refl _) (u : ∀ i, Field (infiniteCylinder (X i))) :
    glueMarks a (a i) r 0 u = u i := by
  rw [glueMarks, finsum_eq_single _ i (fun _ h => (h (Subsingleton.elim ..)).elim),
    hr, Rect.push_refl, zero_add, add_sub_cancel]

theorem GluingFormula.unit (hr : r i = Rect.refl _) :
    GluingFormula r 0 (Insertion.unit (fun j => (a j).signature) i) where
  placement j := by
    rw [Subsingleton.elim j i, hr, Rect.placement_refl]
    rfl
  act x := (glueMarks_unit a i hr (fun j => (x j).flat.field)).symm
  fixedEnds hu := by rw [glueMarks_unit a i hr]; exact hu i
  read _ j := by
    rw [glueMarks_unit a i hr, Subsingleton.elim j i]
    exact gaugePull_id _

theorem Realizes.unit (hr : r i = Rect.refl _) :
    Realizes r 0 (Insertion.unit (fun j => (a j).signature) i) := by
  refine ⟨GluingFormula.unit a i hr, ?_⟩
  rw [show (Insertion.unit (fun j => (a j).signature) i).forget = Insertion.unit _ i from
    Insertion.unphased_ext (fun _ => rfl) rfl]
  exact GluingFormula.unit (fun j => (a j).forget) i hr

end Unit

structure GluingData (a : ∀ i, Cylinder.Boundary h (X i)) (b : Cylinder.Boundary h Y)
    (r : ∀ i, Rect (X i) Y) (K : Field (infiniteCylinder Y))
    (g : ∀ i, (cylinder (X i)).X → Circle) : Prop where
  disjointImages : Pairwise fun i j => Disjoint (range (r i).placement.f) (range (r j).placement.f)
  phaseCompat (i) : GaugeOn h (a i).signature.phases (b.signature.phases ∘ (r i).placement.f) (g i) univ
  fixedEnds {u : ∀ i, Field (infiniteCylinder (X i))} (hu : ∀ i, FixedEnds (a i) (u i)) :
    FixedEnds b (glueMarks a b r K u)
  read {u : ∀ i, Field (infiniteCylinder (X i))} (hu : ∀ i, FixedEnds (a i) (u i)) (i) :
    gaugePull (cylinder (X i)) (r i).placement.f (g i) (restrictBand (glueMarks a b r K u)) = restrictBand (u i)
  realize (x : ∀ i, ExtendedDecoration (a i)) :
    ∃ y : ExtendedDecoration b, y.field = glueMarks a b r K (fun i => (x i).field)

variable {g : ∀ i, (cylinder (X i)).X → Circle}

namespace GluingData

variable (m : GluingData a b r K g)

def act (x : ∀ i, DecoratedTangle (a i).signature) : DecoratedTangle b.signature :=
  (m.realize (fun i => (x i).flat)).choose.act

theorem extendedDecoration_act (x : ∀ i, DecoratedTangle (a i).signature) :
    (m.act x).flat.field = glueMarks a b r K (fun i => (x i).flat.field) := by
  rw [act, ExtendedDecoration.act_extendedDecoration]
  exact (m.realize _).choose_spec

theorem read_act (x : ∀ i, DecoratedTangle (a i).signature) (i) :
    gaugePull (cylinder (X i)) (r i).placement.f (g i) (m.act x).field = (x i).field := by
  rw [← restrictBand_act, m.extendedDecoration_act, m.read (fun j => (x j).flat.fixedEnds),
      restrictBand_act]

variable [Finite ι]

theorem out_act (x y : ∀ i, DecoratedTangle (a i).signature) :
    EqOn (m.act x).field (m.act y).field (⋃ i, range (r i).placement.f)ᶜ := by
  rw [← restrictBand_act, ← restrictBand_act, m.extendedDecoration_act, m.extendedDecoration_act]
  exact glueMarks_off (fun i => (x i).flat.fixedEnds) (fun i => (y i).flat.fixedEnds)

variable (d : GluingData (fun i => (a i).forget) b.forget r 0 1)

theorem forget_act (hp : forgetPhase K = 0) (x : ∀ i, DecoratedTangle (a i).signature) :
    (m.act x).forget = d.act (fun i => (x i).forget) := by
  apply (ExtendedDecoration.equiv b.forget).symm.injective
  apply ExtendedDecoration.ext
  change (DecoratedTangle.flat (e := b.forget) (m.act x).forget).field = (d.act _).flat.field
  rw [d.extendedDecoration_act, ← extendedDecoration_forget, ExtendedDecoration.forget_field,
      m.extendedDecoration_act, forgetPhase_glueMarks, hp]
  simp only [← extendedDecoration_forget, ExtendedDecoration.forget_field]

def op (hp : forgetPhase K = 0) : Insertion (fun i => (a i).signature) b.signature where
  placements i := (r i).placement
  disjoint_ranges := m.disjointImages
  insertRaw x := (d.act (fun i => unphasedDecoratedTangle (a i).forget.signature (x i))).tangle
  pull_insertRaw x i := congrArg Field.frame (d.read_act (fun j => unphasedDecoratedTangle (a j).forget.signature (x j)) i)
  insertRaw_eq_off x y _ h := congrArg Fiber.frame (d.out_act
    (fun j => unphasedDecoratedTangle (a j).forget.signature (x j))
    (fun j => unphasedDecoratedTangle (a j).forget.signature (y j)) h)
  gauges := g
  gaugeOn := m.phaseCompat
  insert := m.act
  underlying_insert x := congrArg DecoratedTangle.tangle (m.forget_act d hp x)
  pull_insert := m.read_act
  insert_eq_off := m.out_act

theorem op_realizes (hp : forgetPhase K = 0) :
    Realizes r K (m.op d hp) where
  placement _ := rfl
  act := m.extendedDecoration_act
  read := m.read
  fixedEnds := m.fixedEnds
  bare := by
    refine ⟨fun _ => rfl, fun x => ?_, d.fixedEnds, d.read⟩
    suffices (m.op d hp).forget.insert x = d.act x by
      rw [this, d.extendedDecoration_act]
    exact DecoratedTangle.unphased_ext (congrArg (fun y => (d.act y).tangle)
        (funext fun i => DecoratedTangle.unphased_ext rfl))

end GluingData

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

structure AdmissibleMarks (P : OpenManifold k) (s : Set P.X) (b : P.X → Cylinder.Boundary h Y)
    (u : P.X → Field (infiniteCylinder Y)) : Prop where
  phaseCondition : CompatibleFamily h P (infiniteCylinder Y) s (fun p => (b p).src.phases ∘ Prod.fst) u
  small : ∀ᶠ y in cocompact Y.X, ∀ p ∈ s, ∀ t, u p (y, t) = 0
  constantEnds : ∃ d, 0 < d ∧ d < 1 ∧ ∀ p ∈ s, ConstantEnds (b p) (u p) d

theorem AdmissibleMarks.realize {b : P.X → Cylinder.Boundary h Y}
    {u : P.X → Field (infiniteCylinder Y)}
    (h : AdmissibleMarks P s b u) {p} (hp : p ∈ s) :
    ∃ y : ExtendedDecoration (b p), y.field = u p :=
  ⟨⟨_, fun z => (h.phaseCondition (p, z) hp).fiberwise hp (.of_forall fun _ => hp),
    h.small.mono (fun _ h => h p hp),
    let ⟨_, a, b, H⟩ := h.constantEnds; ⟨_, a, b, H p hp⟩⟩, rfl⟩

theorem AdmissibleMarks.point {b : Cylinder.Boundary h Y} {u : Field (infiniteCylinder Y)}
    (h : AdmissibleMarks straightR {0} (fun _ => b) (fun _ => u)) :
    ∃ y : ExtendedDecoration b, y.field = u :=
  h.realize (p := (0 : ℝ)) rfl

theorem AdmissibleMarks.family {b : P.X → Cylinder.Boundary h Y} {y : ∀ p, ExtendedDecoration (b p)}
    (hb : Cylinder.BoundaryFamily P s b)
    (h : AdmissibleMarks P s b (fun p => (y p).field)) : ExtendedDecorationFamily P s y :=
  ⟨hb, h.phaseCondition, h.small, h.constantEnds⟩

variable {a : P.X → ∀ i, Cylinder.Boundary h (X i)} {b : P.X → Cylinder.Boundary h Y}
variable {r : P.X → ∀ i, Rect (X i) Y} {K : P.X → Field (infiniteCylinder Y)}
variable {F : ∀ p, Insertion (fun i => (a p i).signature) (b p).signature}

theorem GluingFormula.family_act (hF : ∀ p, GluingFormula (r p) (K p) (F p))
    (hb : Cylinder.BoundaryFamily P s b)
    (x : ∀ p i, DecoratedTangle (a p i).signature)
    (hx : AdmissibleMarks P s b (fun p => glueMarks (a p) (b p) (r p) (K p)
          (fun i => (x p i).flat.field))) :
    DecoratedTangleFamilyOn P s (fun p => (F p).insert (x p)) := by
  let y p := ((F p).insert (x p)).flat
  have h : ExtendedDecorationFamily P s y :=
    AdmissibleMarks.family hb (by simpa only [y, fun p => (hF p).act] using hx)
  simpa only [y, DecoratedTangle.flat_decoratedTangle] using h.act

theorem BoundaryFamily.reparam {l : ℕ} {Q : OpenManifold l} {t : Set Q.X} {f : Q.X → P.X}
    (hb : Cylinder.BoundaryFamily P s b) (hf : SmoothChangeOn Q P t s f) :
      Cylinder.BoundaryFamily Q t (b ∘ f) :=
  ⟨hb.src.reparam hf, hb.tgt.reparam hf⟩

def RespectsSupports (P : OpenManifold k) (s : Set P.X) (a : P.X → ∀ i, Cylinder.Boundary h (X i))
    (b : P.X → Cylinder.Boundary h Y) (r : P.X → ∀ i, Rect (X i) Y) (K : P.X →
        Field (infiniteCylinder Y)) : Prop :=
  ∀ {l : ℕ} {Q : OpenManifold l} [T2Space Q.X] {t : Set Q.X} {f : Q.X → P.X},
    SmoothChangeOn Q P t s f → IsCompact t →
    ∀ x : ∀ q i, ExtendedDecoration (a (f q) i), (∀ i, ExtendedDecorationFamily Q t
        (fun q => x q i)) →
      AdmissibleMarks Q t (b ∘ f) (fun q => glueMarks (a (f q)) (b (f q)) (r (f q)) (K (f q))
          (fun i => (x q i).field))

theorem Realizes.family (hF : ∀ p, Realizes (r p) (K p) (F p))
    (ha : ∀ i, Cylinder.BoundaryFamily P s (fun p => a p i)) (hb : Cylinder.BoundaryFamily P s b)
    (hr : ∀ i, RectFamily P s (fun p => r p i))
    (hg : ∀ i, GaugeOn h
      (fun z : P.X × (cylinder (X i)).X => (a z.1 i).signature.phases z.2)
      (fun z => (b z.1).signature.phases ((r z.1 i).placement.f z.2))
      (fun z => (F z.1).gauges i z.2) (Prod.fst ⁻¹' s))
    (ml : RespectsSupports P s a b r K)
    (mb : RespectsSupports P s (fun p i => (a p i).forget) (Cylinder.Boundary.forget ∘ b) r 0) :
    InsertionFamilyOn P s F where
  dom i := (ha i).signature
  cod := hb.signature
  smooth i := by simp only [fun p => (hF p).placement]; exact (hr i).placement
  gauge i := by simp only [fun p => (hF p).placement]; exact hg i
  insert_familyOn hf ht x hx :=
    GluingFormula.family_act (fun _ => (hF _).toGluingFormula) (hb.reparam hf) x
      (ml hf ht (fun q i => (x q i).flat) (fun i => (hx i).flat))
  insertRaw_familyOn := by
    intro _ _ _ _ f hf ht x hx
    let y q i := unphasedDecoratedTangle (a (f q) i).forget.signature (x q i)
    exact (GluingFormula.family_act (fun q => (hF (f q)).bare) ((hb.reparam hf).forget) y
      (mb hf ht (fun q i => (y q i).flat)
        (fun i => (DecoratedTangleFamilyOn.of_unphased (a := fun q => y q i) (hx i)).flat))).undecorated

end

end OAI.Geometry.Skein.Cylinder
