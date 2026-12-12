import OAI.Geometry.ExoticSphere.Sweep.UnwrappedIntervals
import OAI.Geometry.Manifold.CircleReparametrization

/-!
Place intervals in annular charts and compare the induced orientations under reparametrization.
-/

namespace OAI.Geometry.ExoticSphere

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Sweep
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Set Function

open scoped _root_.Topology _root_.Manifold ContDiff

variable {U V : Manifold.Collars.OrientedManifold 2} {M N : Manifold.Collars.CollaredPiece 2}

abbrev StripPlacement (U : Manifold.Collars.OrientedManifold 2)
    (N : Manifold.Collars.CollaredPiece 2) :=
  Manifold.Collars.OrientedEmbedding U.cylinder.inside N.inside

lemma cylinder_inside_orientation (U : Manifold.Collars.OrientedManifold 2) :
    U.cylinder.inside.orientation = Manifold.Orientation.rightFirst U.orientation Manifold.Orientation.bandOrientation :=
  Manifold.Orientation.withBand_eq _

def onStrip (p : Manifold.Collars.OrientedEmbedding U V) : StripPlacement U V.cylinder where
  f := Prod.map p.f id
  preservesOrientation := by rw [cylinder_inside_orientation,cylinder_inside_orientation]; exact p.preservesOrientation.prod (.identity _)
  inj := p.inj.prodMap injective_id

namespace Interval

lemma positive (i : Interval) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation i.f :=
  Manifold.Orientation.positive_real (contDiff_const.add (contDiff_const.mul contDiff_id))
    fun x => by
    have : HasDerivAt i.f i.r x := by
      have h := ((hasDerivAt_id' x).const_mul i.r).const_add i.c
      rw [mul_one] at h; exact h
    exact this.deriv.symm ▸ i.pos

lemma band_mem (i : Interval) (x : Band) : i.f x ∈ i.openBall := by
  rw [i.openBall_real]
  exact ⟨i.mono x.prop.1, i.mono x.prop.2⟩

open scoped Classical in
def restrictToBand (i : Interval) (x : Band) : Band :=
  if h : i ≤ 1 then
    ⟨i.f x, by
      have := core_mono h (i.band_mem x)
      rwa [(1 : Interval).openBall_real, one_lo, one_hi] at this⟩
  else x

lemma restrictToBand_val {i} (h : i ≤ 1) (x) : (restrictToBand i x).val = i.f x := by
  rw [restrictToBand, dite_eq_left h]

lemma positive_restrictToBand (i : Interval) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation i.restrictToBand := by
  by_cases h : i ≤ 1
  · apply Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    rw [show Subtype.val ∘ i.restrictToBand = i.f ∘ Subtype.val from funext (restrictToBand_val h)]
    exact Manifold.Orientation.positive_band_val.comp i.positive
  · rw [show i.restrictToBand = id from funext (fun x => dite_eq_right h)]
    exact .identity _

lemma restrictToBand_inj (i : Interval) : Injective i.restrictToBand := by
  by_cases h : i ≤ 1
  · intro x y e
    exact Subtype.ext (i.inj (by rw [← restrictToBand_val h, ← restrictToBand_val h, e]))
  rw [show i.restrictToBand = id from funext (fun x => dite_eq_right h)]
  exact injective_id

end Interval

def rescaleSlot (U : Manifold.Collars.OrientedManifold 2) (i : Interval) :
    StripPlacement U U.cylinder where
  f := Prod.map id i.restrictToBand
  preservesOrientation := by rw [cylinder_inside_orientation]; exact (Manifold.Orientation.PreservesOrientation.identity _).prod i.positive_restrictToBand
  inj := injective_id.prodMap i.restrictToBand_inj

variable {i j k : Interval}

lemma rescaleSlot_snd (U : Manifold.Collars.OrientedManifold 2) (h : i ≤ 1) (x : U.X × Band) :
    ((rescaleSlot U i).f x).2.val = i.f x.2 := Interval.restrictToBand_val h _

lemma rescaleSlot_fst (U : Manifold.Collars.OrientedManifold 2) (i : Interval) (x : U.X × Band) :
    ((rescaleSlot U i).f x).1 = x.1 := rfl

lemma rescaleSlot_one (U : Manifold.Collars.OrientedManifold 2) : rescaleSlot U 1 = .refl _ := by
  refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => Prod.ext rfl (Subtype.ext ?_))
  exact (rescaleSlot_snd U le_rfl x).trans (Interval.one_f _)

lemma rescaleSlot_mul (U : Manifold.Collars.OrientedManifold 2) (a : i ≤ 1) (b : j ≤ 1) :
    rescaleSlot U (i*j) = (rescaleSlot U j).comp (rescaleSlot U i) := by
  refine Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => Prod.ext rfl (Subtype.ext ?_))
  change _ = ((rescaleSlot U i).f ((rescaleSlot U j).f x)).2.val
  rw [rescaleSlot_snd U ((i.mul_le_self b).trans a), rescaleSlot_snd U a, rescaleSlot_snd U b,
      Interval.mul_f]

lemma onStrip_rescaleSlot (p : Manifold.Collars.OrientedEmbedding U V) (i : Interval) :
    (onStrip p).comp (rescaleSlot V i) = (rescaleSlot U i).comp (onStrip p) := rfl

lemma rescaleSlot_disjoint (U : Manifold.Collars.OrientedManifold 2) (s : i.Before j) (a : i ≤ 1)
    (b : j ≤ 1) :
    Disjoint (range (rescaleSlot U i).f) (range (rescaleSlot U j).f) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  exact disjoint_left.mp s.disjoint (i.band_mem x.2) (by
    rw [← rescaleSlot_snd U a, ← e, rescaleSlot_snd U b]
    exact j.band_mem y.2)

structure Slots (U : Manifold.Collars.OrientedManifold 2)
    (N : Manifold.Collars.CollaredPiece 2) where
  slot : Interval → StripPlacement U N
  ok : Interval → Prop
  mono {i j : Interval} : ok j → i ≤ j → ok i
  mul {i j : Interval} : ok i → j ≤ 1 → slot (i*j) = (rescaleSlot U j).comp (slot i)

def base (U : Manifold.Collars.OrientedManifold 2) (k : Interval) : Slots U U.cylinder where
  slot i := rescaleSlot U (k⁻¹ * i)
  ok i := i ≤ k
  mono a b := b.trans a
  mul a b := by rw [← mul_assoc,rescaleSlot_mul U (Interval.inv_le a) b]

lemma base_one (U : Manifold.Collars.OrientedManifold 2) (i : Interval) :
    (base U 1).slot i = rescaleSlot U i := by
  change rescaleSlot U _ = _
  rw [inv_one, one_mul]

namespace Slots

variable (c : Slots U M)

lemma sub (g : c.ok k) (h : i ≤ k) :
    c.slot i = ((base U k).slot i).comp (c.slot k) := by
  conv_lhs => rw [← mul_inv_cancel_left k i]
  exact c.mul g (Interval.inv_le h)

/-- Region affected by an operator. -/
def zone (i : Interval) := range (c.slot i).f

lemma sub_zone (g : c.ok k) (h : i ≤ k) : c.zone i ⊆ c.zone k := by
  rw [zone, c.sub g h]
  exact range_comp_subset_range ((base U k).slot i).f (c.slot k).f

lemma disjoint (g : c.ok k) (a : i ≤ k) (b : j ≤ k) (s : i.Before j) :
    Disjoint (c.zone i) (c.zone j) := by
  rw [zone, zone, c.sub g a, c.sub g b, disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  exact disjoint_left.mp (rescaleSlot_disjoint U (s.mul k⁻¹) (Interval.inv_le a)
      (Interval.inv_le b))
    ⟨x, rfl⟩ ⟨y, (c.slot k).inj e⟩

def post (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) : Slots U N where
  slot i := (c.slot i).comp f
  ok := c.ok
  mono := c.mono
  mul a b := by rw [c.mul a b]; rfl

end Slots

open Skein.FramedCurve (spin spin_positive)

/-- Oriented circular strip. -/
structure AnnularChart (U : Manifold.Collars.OrientedManifold 2)
    (N : Manifold.Collars.CollaredPiece 2) where
  f : U.X × Circle → N.inside.X
  pos : Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst U.orientation Manifold.Orientation.circleOrientation) N.inside.orientation f
  inj : Injective f

namespace Interval

lemma short_exists : ∃ i : Interval, i.Short :=
  ⟨join 0 (1/2) (by norm_num), by rw [short_iff, join_hi, join_lo]; norm_num⟩

open scoped Classical in
def clip (i : Interval) : Interval := if i.Short then i else short_exists.choose

lemma clip_short (i : Interval) : i.clip.Short := by
  unfold clip
  split
  · assumption
  · exact short_exists.choose_spec

lemma Short.clip (h : i.Short) : i.clip = i := ite_eq_left h

lemma Short.spin (h : i.Short) :
    Injective (fun x : Band => spin (i.f x)) := by
  have t (x : Band) : i.f x ∈ Ico i.lo (i.lo + 1) :=
    ⟨(i.mono x.prop.1).le, (i.mono x.prop.2).trans (short_iff.mp h)⟩
  exact fun x y e => Subtype.ext (i.inj ((Manifold.PlanarIsotopy.spin_bijIco _).injOn (t x)
        (t y) e))

end Interval

namespace AnnularChart
variable (c : AnnularChart U M)

lemma ext {c d : AnnularChart U M} (e : c.f = d.f) : c = d := by
  cases c; cases d; cases e; rfl

def slot (i : Interval) : StripPlacement U M where
  f := c.f ∘ Prod.map id (fun x : Band => spin (i.clip.f x))
  preservesOrientation := by
    rw [cylinder_inside_orientation]
    exact ((Manifold.Orientation.PreservesOrientation.identity _).prod
      ((Manifold.Orientation.positive_band_val.comp i.clip.positive).comp spin_positive)).comp c.pos
  inj := c.inj.comp (injective_id.prodMap i.clip_short.spin)

lemma slot_f (h : i.Short) (x : U.X × Band) :
    (c.slot i).f x = c.f (x.1, spin (i.f x.2)) := by
  show c.f (x.1, spin (i.clip.f x.2)) = _
  rw [h.clip]

def slots : Slots U M where
  slot := c.slot
  ok := Interval.Short
  mono h := h.mono
  mul {i j} h a := by
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    funext x
    show _ = (c.slot i).f ((rescaleSlot U j).f x)
    rw [slot_f _ (h.mono (i.mul_le_self a)), slot_f _ h, Interval.mul_f, rescaleSlot_snd U a,
        rescaleSlot_fst]

lemma portless (n : ℤ) (i : Interval) : c.slot (Interval.shift n * i) = c.slot i := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  by_cases h : i.Short
  · rw [slot_f _ (h.shift _), slot_f _ h, Interval.mul_f, Interval.shift_f,
        Manifold.PlanarIsotopy.spin_z]

  · have g : ¬ (Interval.shift n * i).Short := by
      intro g
      have := g.shift (-n)
      rw [← mul_assoc, ← Interval.shift_add, neg_add_cancel, Interval.shift_zero, one_mul] at this
      exact h this
    show c.f (x.1, spin ((Interval.shift n * i).clip.f x.2)) = c.f (x.1, spin (i.clip.f x.2))
    rw [Interval.clip, ite_eq_right g, Interval.clip, ite_eq_right h]

lemma dn (i : Interval) : c.slot i.dn = c.slot i := c.portless _ _

def post (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) : AnnularChart U N where
  f := p.f ∘ c.f
  pos := c.pos.comp p.preservesOrientation
  inj := p.inj.comp c.inj

def pre (p : Manifold.Collars.OrientedEmbedding V U) : AnnularChart V M where
  f := c.f ∘ Prod.map p.f id
  pos := (p.preservesOrientation.prod (.identity _)).comp c.pos
  inj := c.inj.comp (p.inj.prodMap injective_id)

lemma subset (i : Interval) : c.slots.zone i ⊆ range c.f :=
  fun _ ⟨_, e⟩ => ⟨_, e⟩

lemma disjoint (h : i.Pair j) : Disjoint (c.slots.zone i) (c.slots.zone j) :=
  c.slots.disjoint h.short le_sup_left le_sup_right h.1

end AnnularChart

namespace AnnularChart

open Skein.FramedFamily

def between (c : AnnularChart U M) (d' : AnnularChart V M)
    (r : U.X → V.X) (e : ∀ x z, d'.f (r x, z) = c.f (x, z)) :
    Manifold.Collars.OrientedEmbedding U V where
  f := r
  preservesOrientation := by
    have p :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst U.orientation
            Manifold.Orientation.circleOrientation) (Manifold.Orientation.rightFirst V.orientation
            Manifold.Orientation.circleOrientation)
        (Prod.map r id) := d'.pos.of_comp_left d'.inj (by
      rw [show d'.f ∘ Prod.map r id = c.f from funext (fun x => e x.1 x.2)]
      exact c.pos)
    apply Manifold.Orientation.positive_of
    intro x
    apply (p.pointwise (x, 1)).of_prod_left ((Manifold.Orientation.PreservesOrientation.identity
          _).pointwise _)
    have h : LocalDiffeoAt (U.toOpenManifold.prod smoothCircle) (V.toOpenManifold.prod smoothCircle)
        (Prod.map r id) (x, 1) := p.regular _
    have sm : SmoothAt U.toOpenManifold V.toOpenManifold r x :=
      (h.smoothAt.comp (A := U.toOpenManifold) (B := U.toOpenManifold.prod smoothCircle) (f := fun y => (y, 1)) (smoothAt_id.pair (smoothAt_const (B := smoothCircle) 1))).fst
    have eq : derivAt (U.toOpenManifold.prod smoothCircle) (V.toOpenManifold.prod smoothCircle)
        (Prod.map r id) (x, 1) =
        (derivAt U.toOpenManifold V.toOpenManifold r x).prodMap (derivAt smoothCircle smoothCircle id 1) :=
      mfderiv_prodMap sm.diff smoothAt_id.diff
    refine sm.localDiffeoAt_inj (fun a b he => ?_) rfl
    have inj := h.bij.1
    rw [eq] at inj
    exact congrArg Prod.fst (@inj (a, 0) (b, 0) (Prod.ext he rfl))
  inj := by
    intro x y h
    have eq : (x, 1) = (y, (1 : Circle)) := by
      apply c.inj; rw [← e, ← e, h]
    exact congrArg Prod.fst eq

end AnnularChart

private theorem factor_aux {m n : ℕ} (A : OpenManifold m) (B : OpenManifold n)
    (w : Orientation.Field (A.prod B)) (v : Orientation.Field B) (b : B.X) (s : A.X →
        ModelOrientation A.atlas.E m)
    (hs : ∀ x, Manifold.Orientation.RightFirst.mul A.atlas.dim B.atlas.dim (s x) (v.field b) =
        w.field (x, b)) :
    ∃ u : Orientation.Field A, ∀ x, (Manifold.Orientation.rightFirst u v).field (x, b) =
      w.field (x, b) := by
  let u : Orientation.Field A := AtlasOrientation.ofLocal A.atlas.dim s (by
    intro x
    refine ⟨x, mem_extChartAt_source _, ?_⟩
    have hb := mem_extChartAt_source (I := B.atlas.I) b
    have ct : ContinuousAt (fun y => ((y, b) : A.X × B.X)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ct.eventually (w.eventually_eq_in_chart (x, b)), ct
      (extChartAt_source_mem_nhds (I := A.atlas.I.prod B.atlas.I) (x, b))]
      with y h p a
    rw [AtlasOrientation.map_toChart_self]
    apply Manifold.Orientation.RightFirst.right_injective A.atlas.dim B.atlas.dim (v.field b)
    change (y, b) ∈ chartDomain (A.atlas.I.prod B.atlas.I) (x, b) at p
    dsimp only
    rw [hs x, ← h p, ← hs y, Manifold.Orientation.RightFirst.through_prod p a hb]
    have nat :=
      Manifold.Orientation.RightFirst.natural A.atlas.dim B.atlas.dim A.atlas.dim B.atlas.dim
      (toChart a) (toChart hb) (s y) (v.field b)
    rw [AtlasOrientation.map_toChart_self] at nat
    exact nat.symm)
  have eq (x) : (Manifold.Orientation.rightFirst u v).field (x, b) = w.field (x, b) := hs x
  exact ⟨u, eq⟩

/-- Any orientation of a product splits off a prescribed orientation on a connected factor. -/
theorem orientation_of_product {m n : ℕ} (A : OpenManifold m) (B : OpenManifold n)
    [ConnectedSpace B.X] (w : Orientation.Field (A.prod B)) (v : Orientation.Field B) :
    ∃ u : Orientation.Field A, Manifold.Orientation.rightFirst u v = w := by
  let b : B.X := Classical.ofNonempty
  have pick (x : A.X) :
      ∃ p, Manifold.Orientation.RightFirst.mul A.atlas.dim B.atlas.dim p (v.field b) = w.field (x, b) := by
    let p := (Manifold.Orientation.RightFirst.canonical A.atlas.dim).orientation
    let r := Manifold.Orientation.RightFirst.mul A.atlas.dim B.atlas.dim p (v.field b)
    obtain h|h := Orientation.eq_or_eq_neg (w.field (x,b)) r
      (by simp [(A.prod B).atlas.dim])
    · exact ⟨p, h.symm⟩
    · exact ⟨-p, (Manifold.Orientation.RightFirst.neg_mul ..).trans h.symm⟩
  choose s hs using pick

  obtain ⟨u, eq⟩ := factor_aux A B w v b s hs
  have pos :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst u v) w id := by
    apply Manifold.Orientation.positive_of
    rintro ⟨x, y⟩
    have h :
        Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst u v) w id
          (x, b) := by
      refine ⟨(Manifold.Orientation.PreservesOrientation.identity w).regular _, ?_⟩
      rw [AtlasOrientation.PreservesAt, eq]
      exact (Manifold.Orientation.PreservesOrientation.identity w).preserves _
    exact h.extend (s := range (Prod.mk x))
      (isPreconnected_range (continuous_const.prodMk continuous_id))
      (fun _ _ => (Manifold.Orientation.PreservesOrientation.identity w).regular _) ⟨_, rfl⟩ ⟨_, rfl⟩
  exact ⟨u, pos.uniq (.identity _)⟩

theorem orientable {A : OpenManifold 2} (f : A.X × Circle → M.inside.X)
    (r : (A.prod smoothCircle).atlas.LocalDiffeo M.inside.atlas f) (h : Injective f) :
    T2Space A.X ∧ SecondCountableTopology A.X ∧
      ∃ u : Orientation.Field A, Manifold.Orientation.PreservesOrientation
        (Manifold.Orientation.rightFirst u Manifold.Orientation.circleOrientation)
        M.inside.orientation f := by
  have emb : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (r x).contMDiffAt.continuousAt) h r.isOpenMap
  have i : Topology.IsEmbedding (fun x : A.X => f (x, 1)) :=
    emb.isEmbedding.comp (f := fun x => (x, 1)) (.of_comp (g := Prod.fst)
      (continuous_id.prodMk continuous_const) continuous_fst .id)
  have : ConnectedSpace smoothCircle.X := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨u, e⟩ :=
    orientation_of_product A smoothCircle (Manifold.Orientation.pullOrientation r
        M.inside.orientation) Manifold.Orientation.circleOrientation
  exact ⟨i.t2Space, i.secondCountableTopology, u,
      e.symm ▸ Manifold.Orientation.positive_pullOrientation r _⟩

end Sweep

end

end OAI.Geometry.ExoticSphere
