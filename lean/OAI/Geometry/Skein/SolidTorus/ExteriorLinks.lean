import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.Geometry.ExoticSphere.Annulus.MixedPlacement
import OAI.Geometry.ExoticSphere.VertexCharge.BandSuspension
import OAI.Geometry.Skein.SolidTorus.EmbeddedTori

/-!
Shrinking an embedded tube separates its core from a fixed exterior link while preserving the framed
diagram.
-/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology
open Manifold.Gluing FramedFamily ExoticSphere.Decomposition FramedCurve OAI.Topology.HermitianLine
  OAI.Topology.HermitianLine.Hc

open TorusSlopes Manifold.TorusGluing Manifold.Cutting Manifold.Surface

namespace Complement

def shrinkFactor (t : ℝ) := 1 / (1 + t^2)

lemma shrinkFactor_pos (t) : 0 < shrinkFactor t := by unfold shrinkFactor; positivity

lemma shrinkFactor_le (t) : shrinkFactor t ≤ 1 :=
  (div_le_one (by positivity : (0 : ℝ) < 1+t^2)).mpr (by nlinarith)

lemma shrinkFactor_smoothAt (t) : SmoothAt R R shrinkFactor t := by
  rw [smoothAt_self_iff]
  refine .of_forall (fun _ => ContDiff.contDiffAt ?_)
  exact contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) (fun _ => by positivity)

def scale (t : ℝ) (x : Band) : Band :=
  ⟨shrinkFactor t * x.val, abs_lt.mp (by
    rw [abs_mul, abs_of_pos (shrinkFactor_pos t)]
    exact (mul_lt_of_lt_one_right (shrinkFactor_pos t) (abs_lt.mpr x.property)).trans_le (shrinkFactor_le t))⟩

lemma scale_pos (t) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation (scale t) :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
          (f := fun x => shrinkFactor t * x)
      (by fun_prop) (fun _ => by simpa using shrinkFactor_pos t)))

lemma scale_inj (t) : Injective (scale t) :=
  fun _ _ e => Subtype.ext (mul_left_cancel₀ (shrinkFactor_pos t).ne' (congrArg Subtype.val e))

lemma scale_zero (x : Band) : scale 0 x = x := Subtype.ext (by simp [scale, shrinkFactor])

private lemma scale_smoothAt {k : ℕ} {A : OpenManifold k} {f : A.X → ℝ} {g : A.X → Band} {x}
    (hf : SmoothAt A R f x) (hg : SmoothAt A openBand g x) :
    SmoothAt A openBand (fun y => scale (f y) (g y)) x := by
  let F y := scale (f y) (g y)
  let h := localDiffeoAt_band (F x)
  have s : SmoothAt A R (Subtype.val ∘ F) x :=
    ((shrinkFactor_smoothAt _).comp hf).mul ((localDiffeoAt_band _).smoothAt.comp hg)
  refine (h.localDiffeoAt_inv.smoothAt.comp s).congr ?_
  exact (s.continuous.eventually h.right).mono (fun _ h => Subtype.ext h)

def shrink (t : ℝ) :
    Manifold.Collars.OrientedEmbedding AnnularDomain.inside AnnularDomain.inside where
  f := Prod.map (Prod.map id (scale t)) (scale t)
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation, ExoticSphere.AnnularWords.models.annulus_dir]
    exact ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).prod (scale_pos t)).prod (scale_pos t)
  inj := (injective_id.prodMap (scale_inj t)).prodMap (scale_inj t)

lemma shrink_zero : shrink 0 = .refl _ :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun _ => Prod.ext (Prod.ext rfl (scale_zero _))
      (scale_zero _))

lemma shrink_smoothAt (z) :
    SmoothAt (R.prod AnnularDomain.inside.toOpenManifold) AnnularDomain.inside.toOpenManifold
      (fun z => (shrink z.1).f z.2) z := by
  have h := smoothAt_snd (A := R) (B := (smoothCircle.prod openBand).prod openBand) (z := z)
  exact (h.fst.fst.pair (scale_smoothAt smoothAt_fst h.fst.snd)).pair
    (scale_smoothAt smoothAt_fst h.snd)

def spanBand (s : unitInterval) : Band :=
  ⟨s.val - 1/2, by constructor <;> linarith [s.property.1, s.property.2]⟩

lemma span_inj : Injective spanBand :=
  fun _ _ e => Subtype.ext ((sub_left_inj (a := (1/2 : ℝ))).mp (congrArg Subtype.val e))

lemma span_ct : Continuous spanBand :=
  (continuous_subtype_val.sub continuous_const).subtype_mk _

lemma span_hits (z : Band) : scale 1 z ∈ range spanBand := by
  have r : shrinkFactor 1 = 1/2 := by norm_num [shrinkFactor]
  refine ⟨⟨z.val / 2 + 1/2, by constructor <;> linarith [z.property.1, z.property.2]⟩, Subtype.ext ?_⟩
  dsimp [scale, spanBand]
  rw [r]
  ring

abbrev Box := (unitInterval × unitInterval) × Circle

lemma box_vanish : Subsingleton (Hc Box 2) := by
  have := circle_vanish
  exact (contractible_snd (n := 2)).surjective.subsingleton

def box (x : Box) : AnnularDomain.inside.X :=
  ((x.2, spanBand x.1.1), spanBand x.1.2)

lemma box_closed : IsClosedEmbedding box := by
  have c : Continuous box :=
    (continuous_snd.prodMk (span_ct.comp continuous_fst.fst)).prodMk
      (span_ct.comp continuous_fst.snd)
  apply c.isClosedEmbedding
  intro x y e
  obtain ⟨⟨k, g⟩, h⟩ : (x.2 = y.2 ∧ spanBand x.1.1 = spanBand y.1.1) ∧
      spanBand x.1.2 = spanBand y.1.2 := ⟨⟨congrArg (·.1.1) e, congrArg (·.1.2) e⟩, congrArg (·.2) e⟩
  exact Prod.ext (Prod.ext (span_inj g) (span_inj h)) k

lemma box_hits (x : AnnularDomain.inside.X) : (shrink 1).f x ∈ range box := by
  obtain ⟨s, e⟩ := span_hits x.1.2
  obtain ⟨t, f⟩ := span_hits x.2
  exact ⟨((s, t), x.1.1), Prod.ext (Prod.ext rfl e) f⟩

variable {Y : Manifold.Collars.OrientedManifold 3}
  (e : Manifold.Collars.OrientedEmbedding AnnularDomain.inside Y)

lemma outer_closed : IsClosedEmbedding (e.f ∘ box) :=
  (e.embedding.continuous.comp box_closed.continuous).isClosedEmbedding
    (e.inj.comp box_closed.injective)

def opens : TopologicalSpace.Opens Y.X :=
  ⟨_, (outer_closed e).isClosed_range.isOpen_compl⟩

def Outside : Manifold.Collars.CollaredPiece 2 := (Y.part (opens e)).withoutBoundary

def complementEmbedding : Manifold.Collars.OrientedEmbedding (Outside e).inside Y :=
  Y.partPlace _

lemma outer_eq : range (complementEmbedding e).f = (range (e.f ∘ box))ᶜ :=
  Subtype.range_val

lemma outer_surj : Surjective (pushCharge (complementEmbedding e)) := by
  let p : OpenClosedPair (complementEmbedding e).f (e.f ∘ box) :=
    ⟨(complementEmbedding e).embedding, outer_closed e, outer_eq e⟩
  let : LocallyCompactSpace Y.X := locallyCompact _
  exact fun x => (p.exact_pull 2 x).mp (box_vanish.allEq _ _)

end Complement

variable {Y : Manifold.Collars.OrientedManifold 3}

structure ComplementDecomposition (T : EmbeddedSolidTorus Y) where
  O : Manifold.Collars.CollaredPiece 2
  outerEmbedding : Manifold.Collars.OrientedEmbedding O.inside Y
  outerLink : Ribbon O.inside.toOpenManifold
  innerEmbedding : Manifold.Collars.OrientedEmbedding AnnularDomain.inside Y
  disjoint_ranges : Disjoint (range outerEmbedding.f) (range innerEmbedding.f)
  surj : Surjective (pushCharge outerEmbedding)
  move (b : SolidTorus.FramedLink) :
    Ribbon.Isotopic (T.act b)
      ((outerLink.place outerEmbedding).union ((b.place cylinderEquiv).place innerEmbedding)
        (disjoint_ranges.mono (image_subset_range ..) (image_subset_range ..)))

open _root_.OAI.Geometry.Skein.SolidTorus.Complement

lemma EmbeddedSolidTorus.complementDecomposition (T : EmbeddedSolidTorus Y) :
    Nonempty (ComplementDecomposition T) := by
  let e := inverseCylinderEquiv.comp T.embedding
  have d : Disjoint T.framedLink.s (range e.f) :=
    T.free.mono_right (by rintro _ ⟨x, rfl⟩; exact mem_range_self (inverseCylinderEquiv.f x))
  have dout : T.framedLink.s ⊆ range (complementEmbedding e).f := by
    rw [outer_eq]
    intro x hx
    rintro ⟨z, rfl⟩
    exact disjoint_left.mp d hx ⟨box z, rfl⟩
  obtain ⟨a, ha⟩ := Ribbon.in_aperture _ dout
  let f t := (shrink t).comp e
  have apart : Disjoint (range (complementEmbedding e).f) (range (f 1).f) := by
    rw [outer_eq]
    apply disjoint_right.mpr
    rintro _ ⟨x, rfl⟩ h
    obtain ⟨z, hz⟩ := box_hits x
    exact h ⟨z, congrArg e.f hz⟩
  refine ⟨⟨Outside e, complementEmbedding e, a, f 1, apart, outer_surj e, ?_⟩⟩
  intro b
  have sf (t) (_ : t ∈ seg) (x) :
      SmoothAt (R.prod AnnularDomain.inside.toOpenManifold) Y.toOpenManifold
        (fun z => (f z.1).f z.2) (t, x) :=
    (placeHere e _).smoothAt.comp (shrink_smoothAt _)
  have sep t : Disjoint T.framedLink.s ((b.place cylinderEquiv).place (f t)).s :=
    d.mono_right (by rintro _ ⟨x, _, rfl⟩; exact ⟨(shrink t).f x, rfl⟩)
  have zero : (b.place cylinderEquiv).place (f 0) = b.place T.embedding := by
    rw [← Ribbon.place_then]
    congr 1
    dsimp only [f]
    rw [shrink_zero]
    exact Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => congrArg T.embedding.f
        (leftInverse_cylinderEquiv x))
  convert Ribbon.isotopic_with (b.place cylinderEquiv) T.framedLink (f := f) sf sep using 1
  · apply Ribbon.graph_inj
    rw [EmbeddedSolidTorus.act, Ribbon.graph_union, Ribbon.graph_union, zero]
  · apply Ribbon.graph_inj
    rw [Ribbon.graph_union, Ribbon.graph_union, ha]

end

end OAI.Geometry.Skein.SolidTorus

namespace OAI.Geometry.Skein.SolidTorus

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function FramedFamily ExoticSphere.Decomposition FramedCurve
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases
open OAI.Algebra.BigradedComplex EnhancedSewing
  TorusSlopes ExoticSphere.Annulus.MixedDiagrams

private local instance : LocallyCompactSpace Band := isOpen_Ioo.locallyCompactSpace

theorem annularDomain_degree_zero :
    Subsingleton (Topology.HermitianLine.Hc AnnularDomain.inside.X 0) :=
  ExoticSphere.VertexCharge.bandSuspension_0 (X := Circle × Band)

theorem annularDomain_degree_one :
    Subsingleton (Topology.HermitianLine.Hc AnnularDomain.inside.X 1) :=
  ⟨fun _ _ =>
    (ExoticSphere.VertexCharge.bandSuspension (X := Circle × Band) (n := 0)
        (by decide)).symm.injective
      (ExoticSphere.VertexCharge.bandSuspension_0.allEq _ _)⟩

theorem annularDomain_twiceFree :
    NoTwoTorsion AnnularDomain.inside.X := by
  let c : Charge AnnularDomain.inside ≃+ ℤ :=
    (ExoticSphere.VertexCharge.bandSuspension (X := Circle × Band) (n := 1) (by decide)).symm.trans ExoticSphere.VertexCharge.bandSuspensionPhaseClass
  intro u h
  apply c.injective
  have := congrArg c h
  rw [map_add, map_zero] at this
  rw [map_zero]
  omega

variable {F : TangleOperad} {g : MixedEvaluation F} {h h' : PhaseMode}
  {M N : Manifold.Collars.CollaredPiece 2}
variable {i : TangleOperad.Color h M} {u : Charge M.inside} {a b : Ribbon (Inner M)}
  {x y : F.category i}
    {j : TangleOperad.Color h' N} {v : Charge N.inside}

lemma GeneratedBy.all (P : F.OperadLaws)
    (free : NoTwoTorsion M.inside.X)
    {allow} (t : GeneratedBy g i u allow x)
    (hx : x ∈ g.val i u a) (hy : y ∈ g.val i u a) :
    GeneratedBy g i u allow y := by
  obtain ⟨p, hp, d, ⟨c⟩⟩ := g.val_unique free hx hy
  have e : GeneratedBy g i u allow (F.one i i p x) := by
    unfold GeneratedBy at *
    apply t.push_rate (P.one i i p) (F.closedUnderConesAndRetracts i)
    rintro z _ ⟨_, h, hz⟩
    exact ⟨_, ⟨_, h, g.val_gauge i i p hp (g.val_live hx).closed hz⟩, .refl ..⟩
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.shift
    (F.shift i) e ?_ c
  rintro z k ⟨b, r, s⟩
  have q : totalDegree (ExoticSphere.AnnularWords.writheShift d + k) = totalDegree k := by
    simp [totalDegree, ExoticSphere.AnnularWords.writheShift]
    abel
  exact ⟨b, q.symm ▸ r, s⟩

def IsRetractOfValue (g : MixedEvaluation F) (i : TangleOperad.Color h M) (u : Charge M.inside)
    (b : Ribbon (Inner M)) (x : F.category i) : Prop :=
  ∃ z ∈ g.val i u b, Nonempty ((F.category i).Retract x z)

lemma IsRetractOfValue.all (P : F.OperadLaws)
    (free : NoTwoTorsion M.inside.X)
    (t : IsRetractOfValue g i u b x)
    (hx : x ∈ g.val i u a) (hy : y ∈ g.val i u a) :
    IsRetractOfValue g i u b y := by
  obtain ⟨p, hp, d, ⟨c⟩⟩ := g.val_unique free hx hy
  obtain ⟨z, hz, ⟨r⟩⟩ := t
  let q := (F.shift i).iso (ExoticSphere.AnnularWords.writheShift d) (F.one i i p z)
  exact ⟨_, g.val_shift (g.val_gauge i i p hp (g.val_live hx).closed hz) q,
    ⟨(r.map (P.one i i p)).shift c q⟩⟩

variable {L : Type*}

structure LinkInsertion (g : MixedEvaluation F)
    (i : TangleOperad.Color h M) (u : Charge M.inside) (A : L → Ribbon (Inner M))
    (j : TangleOperad.Color h' N) (v : Charge N.inside) (B : L → Ribbon (Inner N))
    (a : L) : Prop where
  build {allow : L → ℤ → Prop} :
    (∀ x ∈ g.val i u (A a),
      GeneratedBy g i u (fun ink k => ∃ b, allow b k ∧ ink = A b) x) →
    ∀ y ∈ g.val j v (B a),
      GeneratedBy g j v (fun ink k => ∃ b, allow b k ∧ ink = B b) y
  retract {b : L} :
    (∀ x ∈ g.val i u (A a), IsRetractOfValue g i u (A b) x) →
    ∀ y ∈ g.val j v (B a), IsRetractOfValue g j v (B b) y

namespace LinkInsertion
variable {A : L → Ribbon (Inner M)} {B : L → Ribbon (Inner N)} {l : L}

lemma trans {H : PhaseMode} {O : Manifold.Collars.CollaredPiece 2} {k : TangleOperad.Color H O}
    {w C}
    (p : LinkInsertion g i u A j v B l)
    (q : LinkInsertion g j v B k w C l) :
    LinkInsertion g i u A k w C l :=
  ⟨fun h => q.build (p.build h), fun h => q.retract (p.retract h)⟩

lemma of_op (P : F.OperadLaws)
    (free : NoTwoTorsion N.inside.X)
    (ne : (g.val i u (A l)).Nonempty)
    (R : F.category i ⥤ₕ F.category j)
    (hr : ∀ a, ∀ x ∈ g.val i u (A a), R.obj x ∈ g.val j v (B a)) :
    LinkInsertion g i u A j v B l := by
  obtain ⟨x, hx⟩ := ne
  constructor
  · intro allow t y hy
    refine GeneratedBy.all P free ?_ (hr l x hx) hy
    unfold GeneratedBy at *
    refine CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.push_rate R
      (F.closedUnderConesAndRetracts _) ?_ (t x hx)
    rintro z d ⟨_, ⟨b, h, rfl⟩, hz⟩
    exact ⟨_, ⟨_, ⟨b, h, rfl⟩, hr b z hz⟩, .refl ..⟩
  · intro b t y hy
    obtain ⟨z, hz, ⟨r⟩⟩ := t x hx
    exact IsRetractOfValue.all P free ⟨_, hr b z hz, ⟨r.map R⟩⟩ (hr l x hx) hy

/-- Changing indices/feet on bare closed sites. -/
lemma horizontal (P : F.OperadLaws)
    (free : NoTwoTorsion M.inside.X) {j : TangleOperad.Color h M}
    (ne : (g.val i u (A l)).Nonempty) (live : j.background.RealizedClosedWeight u) :
    LinkInsertion g i u A j u A l := by
  obtain ⟨p, hp, _⟩ := g.blank_exists (fun _ : Unit => i) j
    (fun _ => .refl _) (fun _ _ h => (h rfl).elim)
    (fun _ => u) (fun _ => g.val_live ne.some_mem) (by
      have : pushCharge (.refl _) u = u := Topology.HermitianLine.Hc.push_id u
      simpa only [this, Fintype.sum_unique] using live)
  refine of_op P free ne (P.one i j p) ?_
  intro a x hx
  exact g.val_gauge i j p (by rw [hp]; rfl) live.closed hx

lemma erase {i : TangleOperad.Color .lifted M}
    (free : NoTwoTorsion M.inside.X) (ff : (F.forgetPhase i).underlying.FullyFaithful)
    (live : i.background.RealizedClosedWeight u) :
    LinkInsertion g i.forgetPhase u A i u A l := by
  have pre (b) (z) (hz : z ∈ g.val i.forgetPhase u b) :
      ∃ x ∈ g.val i u b, (F.category _).Isomorphic z ((F.forgetPhase i).obj x) := by
    obtain ⟨x, hx⟩ := (g.val_ne (i := i)).mpr ⟨live, g.val_accept hz⟩
    obtain ⟨d, ⟨c⟩⟩ := g.val_bare free (g.val_erase hx) hz
    let q := (F.shift i).iso (ExoticSphere.AnnularWords.writheShift d) x
    exact ⟨_, g.val_shift hx q, ⟨c.compare (q.map (F.forgetPhase i))⟩⟩
  constructor
  · intro allow t x hx
    unfold GeneratedBy at *
    refine CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.reflect_rate
      (F.forgetPhase i) ff (F.closedUnderConesAndRetracts i) ?_
      (t _ (g.val_erase hx))
    rintro z d ⟨b, h, hz⟩
    obtain ⟨y, hy, l⟩ := pre b z hz
    exact ⟨y, ⟨b, h, hy⟩, l⟩
  · intro b t x hx
    obtain ⟨z, hz, ⟨r⟩⟩ := t _ (g.val_erase hx)
    obtain ⟨y, hy, l⟩ := pre _ z hz
    exact ⟨y, hy, ⟨CategoryTheory.BigradedDG.Morita.BundledCategory.Retract.lift ff
          (r.trans l.some.retract)⟩⟩

end LinkInsertion

abbrev Erases (F : TangleOperad) : Prop :=
  ∀ i : TangleOperad.Color .lifted AnnularDomain, (F.forgetPhase i).underlying.FullyFaithful

lemma LinkInsertion.annularDomain (P : F.OperadLaws) (ff : Erases F)
    {i : TangleOperad.Color h AnnularDomain} {v : Charge AnnularDomain.inside}
    {A : L → Ribbon (Inner AnnularDomain)} {l : L}
    (live : i.background.RealizedClosedWeight v)
    (ha : (A l).AdmitsFraming v) :
    LinkInsertion g AnnularUnit v A i v A l := by
  have ne : (g.val AnnularUnit v (A l)).Nonempty :=
    g.val_ne.mpr ⟨g.live_bare (i := AnnularUnit.background) rfl v, ha⟩
  cases h with
  | bare => exact horizontal P annularDomain_twiceFree ne live
  | lifted =>
    exact (horizontal (j := i.forgetPhase) P annularDomain_twiceFree ne live.forget).trans
      (erase annularDomain_twiceFree (ff i) live)

def Insertion (g : MixedEvaluation F) : Prop :=
  ∀ {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {i : TangleOperad.Color h M} {u}
      (T : EmbeddedSolidTorus M.inside) (a : SolidTorus.FramedLink)
        (v : Charge AnnularDomain.inside),
    (a.place cylinderEquiv).AdmitsFraming v →
    (g.val i u (T.act a)).Nonempty →
    ∃ j : TangleOperad.Color h AnnularDomain, j.background.RealizedClosedWeight v ∧
    ∃ R : F.category j ⥤ₕ F.category i, ∀ b : SolidTorus.FramedLink,
      ∀ y ∈ g.val j v (b.place cylinderEquiv), R.obj y ∈ g.val i u (T.act b)

lemma linkInsertion_of_insert (P : F.OperadLaws) (ff : Erases F) (ins : SolidTorus.Insertion g)
    (T : EmbeddedSolidTorus M.inside) (a : SolidTorus.FramedLink) (v : Charge AnnularDomain.inside)
    (free : NoTwoTorsion M.inside.X)
    (ha : (a.place cylinderEquiv).AdmitsFraming v)
    (ne : (g.val i u (T.act a)).Nonempty) :
    LinkInsertion g AnnularUnit v (fun b => b.place cylinderEquiv) i u T.act a := by
  obtain ⟨j, live, R, hr⟩ := ins T a v ha ne
  refine (LinkInsertion.annularDomain (A := fun b : SolidTorus.FramedLink => b.place cylinderEquiv)
      (l := a) P ff live ha).trans ?_
  exact LinkInsertion.of_op P free (g.val_ne.mpr ⟨live, ha⟩) R hr

theorem transportGeneration_of_insert (P : F.OperadLaws) (ff : Erases F)
    (ins : SolidTorus.Insertion g) :
    TransportGeneration g where
  build ha t _ _ i u T free x hx :=
    (linkInsertion_of_insert (i := i) (u := u) P ff ins T _ _ free ha ⟨x, hx⟩).build t x hx
  retract ha t _ _ i u T free x hx :=
    (linkInsertion_of_insert (i := i) (u := u) P ff ins T _ _ free ha ⟨x, hx⟩).retract t x hx

end

end OAI.Geometry.Skein.SolidTorus

/-! ## Insertion into a tube -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function FramedFamily ExoticSphere.Decomposition FramedCurve EnhancedSewing TorusSlopes
  ExoticSphere.Annulus.MixedDiagrams
open OAI.Geometry.Skein.PhasedTangle hiding Fiber LocalPhases

variable {F : TangleOperad} {M : Manifold.Collars.CollaredPiece 2}

namespace ComplementDecomposition

variable {T : EmbeddedSolidTorus M.inside} (H : ComplementDecomposition T)

lemma split (g : MixedEvaluation F) {a : SolidTorus.FramedLink} {u v}
    (ha : (a.place cylinderEquiv).AdmitsFraming v)
    (hu : (T.act a).AdmitsFraming u) :
    ∃ w, H.outerLink.AdmitsFraming w ∧ pushCharge H.outerEmbedding w +
      pushCharge H.innerEmbedding v = u := by
  obtain ⟨f, tf, fit⟩ := g.orient H.O.inside H.outerLink
  let w := cohomologyClass _ f
  have hw : H.outerLink.AdmitsFraming w := fit.accept tf
  have hs :
      (T.act a).AdmitsFraming (pushCharge H.outerEmbedding w + pushCharge H.innerEmbedding v) :=
    (g.accept_move (M := M) (H.move a)).mpr ((hw.place H.outerEmbedding).union (ha.place H.innerEmbedding) _)
  obtain ⟨z, rfl⟩ := g.parity2 (X := M.inside) _ _ rfl hu hs
  obtain ⟨r, rfl⟩ := H.surj z
  exact ⟨_, hw.even r, by rw [map_add, map_add]; abel⟩

end ComplementDecomposition

lemma insertion (P : F.OperadLaws) (g : MixedEvaluation F) : SolidTorus.Insertion g := by
  rintro h M i u T a v ha ⟨_, hx⟩
  obtain ⟨H⟩ := T.complementDecomposition
  obtain ⟨w, hw, eq⟩ := H.split g ha (g.val_accept hx)
  have li := g.val_live hx
  obtain ⟨j, lj⟩ := g.live_exists h AnnularDomain v
  obtain ⟨k, lk⟩ := g.live_exists h H.O w

  let B : Bool → Manifold.Collars.CollaredPiece 2 := both H.O AnnularDomain
  let s : ∀ t, TangleOperad.Color h (B t) := both k j
  let e : ∀ t, Manifold.Collars.OrientedEmbedding (B t).inside M.inside :=
    both H.outerEmbedding H.innerEmbedding
  let W : ∀ t, Charge (B t).inside := both w v
  have hd : ColoredLink.DisjointRanges e := by
    rintro (_|_) (_|_) n
    · exact (n rfl).elim
    · exact H.disjoint_ranges
    · exact H.disjoint_ranges.symm
    · exact (n rfl).elim
  obtain ⟨p, hp, blank⟩ := g.blank_exists s i e hd W (both lk lj) (by
    rw [Fintype.sum_bool, add_comm]
    exact eq.symm ▸ li)

  obtain ⟨z, hz⟩ := (g.val_ne (i := k)).mpr ⟨lk, hw⟩
  refine ⟨j, lj, (P.two s i p).right z, ?_⟩
  intro b y hy
  rw [g.val_move i u (H.move b), ← eq]
  have hp₀ : p.placements false = H.outerEmbedding := congrFun hp false
  have hp₁ : p.placements true = H.innerEmbedding := congrFun hp true
  have t := g.val_binary s i p blank li.closed hz hy
  simp only [hp₀, hp₁] at t
  exact t

/-- `MixedEvaluation` tube transfer. -/
theorem transportGeneration (P : F.OperadLaws) (ff : Erases F) (g : MixedEvaluation F) :
    TransportGeneration g :=
  transportGeneration_of_insert P ff (insertion P g)

end

end OAI.Geometry.Skein.SolidTorus
