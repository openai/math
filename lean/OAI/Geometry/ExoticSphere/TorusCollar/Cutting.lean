import OAI.Geometry.ExoticSphere.TorusCollar.Compression
import OAI.Geometry.Skein.SeamPosition

/-!
A cut disjoint from the collar cores can be made while intertwining all the sweep modes.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

namespace UnitSlice

variable {y : EnhancedSewing.PhasedTangle s} (H : PhasedComparison R A)

private lemma transports {u v : UnaryOp t s}
    (r : OperationPath (phasedUnary u) (phasedUnary v)) (a : EnhancedSewing.PhasedTangle t)
      (d : (R.C t).cohomHom a a)
    (e : u.obj a = x) (g : v.obj a = y)
    (j : ObjectPath (decoratedTangle x) (decoratedTangle y))
    (eq : ∀ z, applyUnary (r.curve z) (decoratedTangle a) = j.curve z) :
    (H.transportIso j).val ⋄ Morita.castEnd e ((R.one u).mapCohomology d) =
      Morita.castEnd g ((R.one v).mapCohomology d) ⋄ (H.transportIso j).val := by
  cases e; cases g
  have k : (H.isotopyIso r a).val = (H.transportIso j).val := by
    apply (H.bij _ _).injective
    rw [PhasedComparison.isotopyIso, H.toLocal_transportIso, H.toLocal_transportIso]
    exact A.agrees (fun _ _ => eq _)
  rw [← k]
  exact H.natural r d

private lemma transportsOf (u : ℝ → UnaryOp t s)
    (e : Manifold.Collars.OrientedEmbedding t.piece.inside s.piece.inside)
    (k : ∀ z, (u z).embedding = e)
    (a : EnhancedSewing.PhasedTangle t) (j : ObjectPath (decoratedTangle x) (decoratedTangle y))
    (eq : ∀ z, decoratedTangle ((u z).obj a) = j.curve z)
    (p : (u 0).obj a = x) (q : (u 1).obj a = y) (d : (R.C t).cohomHom a a) :
    (H.transportIso j).val ⋄ Morita.castEnd p ((R.one (u 0)).mapCohomology d) =
      Morita.castEnd q ((R.one (u 1)).mapCohomology d) ⋄ (H.transportIso j).val := by
  have sm : InsertionSmooth FramedFamily.R unitIntervalSet (fun z => phasedUnary (u z)) := by
    intro i x _
    change SmoothGermWithin (FramedFamily.R.prod (Inner t.piece)) (Inner s.piece)
      (fun z => (u z.1).embedding.f z.2) _ _
    simp only [k]
    exact ((place_here e _).smoothAt.comp smoothAt_snd).smoothGermWithin
  have g : DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet (fun z => decoratedTangle ((u z).obj a)) := by
    exact Eq.mpr (congrArg (DecoratedTangleFamilyOn FramedFamily.R unitIntervalSet) (funext eq)) j.smoothFamily
  let r : OperationPath (phasedUnary (u 0)) (phasedUnary (u 1)) :=
    ⟨fun z => phasedUnary (u z), rfl, rfl, sm.familyOn (fun _ _ => decoratedTangle a) (fun _ => .const _) g⟩
  exact transports H r a d p q j eq

private lemma transport (h : UnitSlice M b x)
    (j : ObjectPath (decoratedTangle x) (decoratedTangle y))
    (u : ℝ → UnaryOp (b.atQ h.p h.p) s)
    (k : ∀ z, (u z).embedding = h.placement.embedding)
    (eq : ∀ z, decoratedTangle ((u z).obj (b.unit h.p)) = j.curve z) :
    ∃ g : UnitSlice M b y, g.f = h.f ∧
      ∀ i, (H.transportIso j).val ⋄ h.mode T i = g.mode T i ⋄ (H.transportIso j).val := by
  have a := congrArg (basedTangle s) ((eq 0).trans j.start)
  have d := congrArg (basedTangle s) ((eq 1).trans j.finish)
  refine ⟨⟨h.p, u 1, d⟩, congrArg Manifold.Collars.OrientedEmbedding.f (k 1), fun i => ?_⟩
  have v : h = ⟨h.p, u 0, a⟩ :=
    unique _ _ (congrArg Manifold.Collars.OrientedEmbedding.f (k 0).symm)
  rw [congrArg (fun h : UnitSlice M b x => h.mode T i) v]
  exact transportsOf H u _ k (b.unit h.p) j eq a d (T.mode h.p i)

lemma isotopy (h : UnitSlice M b x)
    (j : ObjectPath (decoratedTangle x) (decoratedTangle y))
    (eq : ∀ z, gaugePull (torusBand M) h.f 1 (j.curve z).field = productMarking h.p) :
    ∃ k : UnitSlice M b y, k.f = h.f ∧
      ∀ i, (H.transportIso j).val ⋄ h.mode T i = k.mode T i ⋄ (H.transportIso j).val := by
  let w z := ofProductFrame (e := h.placement.embedding) (x := basedTangle s (j.curve z)) b (eq z)

  exact transport H h j (fun z => (w z).placement) (fun _ => rfl) (fun z => congrArg decoratedTangle
      (w z).image_eq)

end UnitSlice

open Skein.CollaredCut

lemma exists_isotopy_fixedOn (G : CutCollar .lifted) [CompactSpace G.Y.X]
    (x : DecoratedTangle G.Signature)
    {K : Set G.z.piece.inside.X} (k : IsClosed K)
    (empty : ∀ z, G.band (z, 0) ∉ K) :
    ∃ y p, ∃ (_ : G.Spans y 0 p) (j : ObjectPath x y), ∀ t z, z ∈ K → (j.curve t).field z =
      x.field z := by
  have ok : ∀ᶠ r : Band in 𝓝 0, ∀ z ∈ (univ : Set G.Y.X), G.band (z, r) ∉ K := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact (G.continuous_band.comp continuous_swap).tendsto (0, z) |>.eventually
      (k.isOpen_compl.mem_nhds (empty z))
  obtain ⟨⟨l, r⟩, ⟨lo, hi⟩, h⟩ := (nhds_basis_Ioo _).mem_iff.mp ok
  obtain ⟨a, la, a0⟩ := exists_between lo
  obtain ⟨d, d0, dhi⟩ := exists_between hi
  obtain ⟨q, hq, w, wf, st⟩ := ((G.transverseToSlice_often x 0).and_eventually
    (Reparametrization.single 0 (Icc a d) (Icc_mem_nhds a0 d0))).exists
  obtain ⟨p, e⟩ := G.exists_pointLabel x q hq
  have tr : ∀ r ∈ ({q} : Set Band), G.TransverseToSlice x.field r := by simpa
  refine ⟨w.act G 1 x tr, p, wf.through (x := fun _ => x) _ (fun _ => e),
    ⟨fun t => w.act G t x tr, DecoratedTangle.ext (w.field_zero G _), rfl,
      w.family G (.const x) (fun _ _ => tr) id (fun _ _ => smoothAt_id.smoothGermWithin) (fun _ _ => rfl)⟩, ?_⟩
  intro t z hz
  have off : z ∉ G.band '' (Prod.snd ⁻¹' Icc a d) := by
    rintro ⟨⟨y, u⟩, hu, rfl⟩
    exact h (show u ∈ Ioo l r from ⟨la.trans_le hu.1, lt_of_le_of_lt hu.2 dhi⟩) y trivial hz
  have same : w.lift G t =ᶠ[𝓝 z] id := by
    filter_upwards [(G.proper a d).isOpen_compl.mem_nhds off] with v hv
    by_contra ne
    obtain ⟨y, u, rfl, n⟩ := w.where_change G ne
    exact n (st t u fun hu => hv ⟨(y, u), hu, rfl⟩)
  exact (gaugePull_germ _ same rfl).trans (congrFun (gaugePull_id _) z)

attribute [local instance] compact

lemma shorten (h : UnitSlice M b x) :
    ∃ (k : UnitSlice M b x) (K : Set s.piece.inside.X),
      FactorsThroughProduct k.f h.f ∧ IsClosed K ∧ range k.f ⊆ K ∧ K ⊆ range h.f := by
  obtain ⟨l, lt⟩ := exists_lt (0 : Band)
  let c : CollarEmbedding M s :=
    ⟨_, h.placement.embedding.preservesOrientation.regular, h.placement.embedding.inj⟩
  obtain ⟨k, g, eq, r⟩ := CollarEmbedding.subcollar_unitSlice (c := c) (p := h.p) b lt
    (fun t _ z => congrFun h.read (z, t))
  refine ⟨k, h.f '' (univ ×ˢ Icc l 0), ⟨_, _, eq⟩,
    ((isCompact_univ.prod (CutCollar.bandIcc l 0)).image
      h.placement.embedding.preservesOrientation.regular.contMDiff.continuous).isClosed, ?_, image_subset_range _ _⟩
  rw [eq]
  rintro _ ⟨⟨z, t⟩, rfl⟩
  exact ⟨(z, g t), ⟨trivial, Ioo_subset_Icc_self (r ⟨t, rfl⟩)⟩, rfl⟩

variable {Y : Manifold.Collars.OrientedManifold 3} {V : OpenManifold 2}
  {L N : Manifold.Collars.OrientedBody V}
variable (g : Manifold.Collars.OrientedCut Y L N)

def AvoidsCore {x : EnhancedSewing.PhasedTangle (closedSite .lifted Y)} (h : UnitSlice M b x) :
    Prop :=
  ∀ z, g.tube (z, 0) ∉ range h.f

lemma avoidsCore_l {x : EnhancedSewing.PhasedTangle (closedSite .lifted Y)} (h : UnitSlice M b x)
    (k : range h.f ⊆ range g.left.f) : AvoidsCore g h := by
  intro z hz
  have a := k hz
  rw [g.left_range] at a
  exact a ⟨_, (g.tube_pos z 0).symm⟩

lemma avoidsCore_r {x : EnhancedSewing.PhasedTangle (closedSite .lifted Y)} (h : UnitSlice M b x)
    (k : range h.f ⊆ range g.right.f) : AvoidsCore g h := by
  intro z hz
  have a := k hz
  rw [g.right_range, ← Band.neg_zero] at a
  exact a ⟨_, (g.tube_neg z 0).symm⟩

variable [CompactSpace V.X] {I : Type} [Finite I]

lemma exists_cut_preserving_modes {c : Gluing} (rig : c.PreservesSeam) (H : PhasedComparison R A)
    (sound : IndependentOfSlice T)
    (x : EnhancedSewing.PhasedTangle (closedSite .lifted Y)) (h : I → UnitSlice M b x)
    (k : ∀ i, AvoidsCore g (h i)) :
    ∃ p u v, ∃ e : Morita.CohomologyIso (R.C (closedSite .lifted Y)) x (c.join g p u v),
      ∀ i, ∃ d : UnitSlice M b (c.join g p u v), FactorsThroughProduct d.f (h i).f ∧
        ∀ n, e.val ⋄ (h i).mode T n = d.mode T n ⋄ e.val := by
  choose d K sub cl inside all using fun i => shorten (h i)
  have : CompactSpace (g.toCutCollar .lifted).Y.X := ‹CompactSpace V.X›
  obtain ⟨y, p, w, j, still⟩ := exists_isotopy_fixedOn (g.toCutCollar .lifted) (decoratedTangle x)
    (isClosed_iUnion_of_finite cl)
    (by intro z hz; obtain ⟨i, a⟩ := mem_iUnion.mp hz; exact k i z (all i a))
  obtain ⟨u, v, eq⟩ := rig.join_of_spans g (x := basedTangle _ y) w
  let j' : ObjectPath (decoratedTangle x) (decoratedTangle (c.join g p u v)) :=
    ⟨j.curve, j.start, j.finish.trans (congrArg decoratedTangle eq), j.smoothFamily⟩
  refine ⟨p, u, v, H.transportIso j', fun i => ?_⟩
  obtain ⟨b, f, m⟩ := UnitSlice.isotopy H (T := T) (d i) j' (fun t => by
    rw [← (d i).read]
    exact funext fun z => gaugePull_mono (still t _ (mem_iUnion_of_mem i (inside i ⟨z, rfl⟩))))
  refine ⟨b, f.symm ▸ sub i, fun n => ?_⟩
  rw [← sound.inside H _ _ (sub i), m]

end TorusCollar

end

end OAI.Geometry.ExoticSphere
