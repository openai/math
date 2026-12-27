module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn

/-!
# Open subgroups and the identity component

For group schemes locally of finite type over a field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {R S K L : Type} [CommRing R] [CommRing S] [Field K] [Field L]

namespace GS

/-- An open subgroup, tested on field points. -/
structure OpenSubgroup (G : GS R) where
  sub : G.space.OpenSub
  zero {K : Type} [Field K] (f : R →+* K) : sub.contains (0 : G.pt f)
  sub_closed {K : Type} [Field K] {f : R →+* K} {x y : G.pt f} :
    sub.contains x → sub.contains y → sub.contains (x - y)

namespace OpenSubgroup

variable {G H : GS R} (P : G.OpenSubgroup)

lemma zero_mem (f : R →+* S) : P.sub.contains (0 : G.pt f) := by
  refine (P.sub.testedByFields _).mpr (fun i => ?_)
  change P.sub.contains (G.map i rfl 0)
  rw [map_zero]
  exact P.zero _

lemma sub_mem {f : R →+* S} {x y : G.pt f} (hx : P.sub.contains x) (hy : P.sub.contains y) :
    P.sub.contains (x - y) := by
  refine (P.sub.testedByFields _).mpr (fun i => ?_)
  change P.sub.contains (G.map i rfl (x-y))
  rw [map_sub]
  exact P.sub_closed (P.sub.contains_map hx i rfl) (P.sub.contains_map hy i rfl)

def group (f : R →+* S) : AddSubgroup (G.pt f) where
  carrier := {x | P.sub.contains x}
  zero_mem' := P.zero_mem _
  add_mem' {x y} hx hy := by
    change P.sub.contains _
    simpa using P.sub_mem hx (P.sub_mem (P.zero_mem _) hy)
  neg_mem' {x} hx := by
    change P.sub.contains _
    simpa using P.sub_mem (P.zero_mem _) hx

/-- The open subgroup as a group scheme. -/
@[instance_reducible]
def obj : GS R where
  pt f := P.group f
  map i h := ((G.map i h).comp (P.group _).subtype).codRestrict _
    (fun x => P.sub.contains_map x.property i h)
  representable := P.sub.representable

def ι : P.obj ⟶ G where
  app f := (P.group f).subtype
  naturality _ _ _ := rfl

lemma ι_injective (f : R →+* S) : Function.Injective (P.ι.app f) :=
  Subtype.val_injective

instance : IsOpenImmersion P.ι.scheme.left :=
  inferInstanceAs (IsOpenImmersion P.sub.ι.scheme.left)

instance : Mono P.ι where
  right_cancellation _ _ e := hom_ext fun f x => P.ι_injective f (congr($(e).app f x))

instance smooth [G.IsSmooth] : P.obj.IsSmooth := by
  refine ⟨P.obj.model, ?_⟩
  rw [← Over.w P.ι.scheme]
  infer_instance

instance separated [G.Separated] : P.obj.Separated := by
  refine ⟨P.obj.model, ?_⟩
  rw [← Over.w P.ι.scheme]
  infer_instance

instance lft [G.LocallyFiniteType] : P.obj.LocallyFiniteType := by
  refine ⟨P.obj.model, ?_⟩
  rw [← Over.w P.ι.scheme]
  infer_instance

lemma exists_lift (u : H ⟶ G)
    (h : ∀ {K : Type} [Field K] (f : R →+* K) (x : H.pt f), P.sub.contains (u.app f x)) :
    ∃ v, v ≫ P.ι = u := by
  refine ⟨{ app := fun f => (u.app f).codRestrict (P.group f) (fun x => ?_)
            naturality := fun i hi x => Subtype.ext (u.naturality i hi x) }, rfl⟩
  refine (P.sub.testedByFields _).mpr (fun i => ?_)
  change P.sub.contains (G.map i rfl _)
  rw [← u.naturality]
  exact h _ _

instance ft [IsNoetherianRing R] [G.FiniteType] : P.obj.FiniteType := by
  have := LocallyOfFiniteType.isLocallyNoetherian G.scheme.hom
  refine ⟨P.obj.model, ?_⟩
  rw [← Over.w P.ι.scheme]
  exact ⟨by infer_instance, by infer_instance⟩

end OpenSubgroup
end GS

lemma component_open {X : Scheme.{0}} [IsLocallyNoetherian X] (x : X) :
    IsOpen (connectedComponent x) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rw [connectedComponent_eq hy]
  obtain ⟨i,z,rfl⟩ := X.affineCover.exists_eq y
  have : AlgebraicGeometry.IsNoetherian (X.affineCover.X i) := {}
  exact ⟨_, (X.affineCover.f i).continuous.image_connectedComponent_subset z,
    (X.affineCover.f i).isOpenMap _ (SmoothIntegral.clopen_component z).isOpen,
    z, mem_connectedComponent, rfl⟩

lemma Sch.OpenSub.preconnected_iff {X : Sch R} (P : X.OpenSub) :
    PreconnectedSpace P.obj.scheme.left ↔ _root_.IsPreconnected (P.opens : Set X.scheme.left) := by
  rw [← P.range_ι, preconnectedSpace_iff_univ, ← Set.image_univ]
  exact P.ι.scheme.left.isOpenEmbedding.isInducing.isPreconnected_image.symm

lemma Sch.geomConnected_of_rat {X : Sch K} [PreconnectedSpace X.scheme.left]
    (x : X.pt (RingHom.id K)) : GeometricallyConnected X.scheme.hom := by
  apply GeomConn.of_section _ (X.probe x)
  rw [X.probe_over, spMap_id]

namespace GS

variable (G : GS K)

/-- The identity as a topological point. -/
def origin : G.scheme.left :=
  G.space.support (0 : G.pt (RingHom.id K))

lemma support_zero [IsLocalRing S] (f : K →+* S) :
    G.space.support (0 : G.pt f) = G.origin := by
  rw [← map_zero (G.map f (f := RingHom.id K) rfl)]
  exact Sch.support_map f rfl _

variable [G.LocallyFiniteType]

/-- The identity component as open subscheme. -/
def originComp : G.space.OpenSub :=
  .ofOpens ⟨connectedComponent G.origin, by
    have := LocallyOfFiniteType.isLocallyNoetherian G.scheme.hom
    exact component_open _⟩

lemma originComp_set : (G.originComp.opens : Set _) = connectedComponent G.origin := by
  simp [originComp]

lemma originComp_contains [IsLocalRing S] {f : K →+* S} (x : G.pt f) :
    G.originComp.contains x ↔ G.space.support x ∈ connectedComponent G.origin := by
  rw [← originComp_set]
  exact G.originComp.contains_local _

lemma originComp_zero [IsLocalRing S] (f : K →+* S) :
    G.originComp.contains (0 : G.pt f) := by
  rw [originComp_contains, support_zero]
  exact mem_connectedComponent

lemma originComp_geom : GeometricallyConnected G.originComp.obj.scheme.hom := by
  have : PreconnectedSpace G.originComp.obj.scheme.left := by
    rw [G.originComp.preconnected_iff, originComp_set]
    exact isPreconnected_connectedComponent
  exact Sch.geomConnected_of_rat ⟨_, G.originComp_zero _⟩

lemma originComp_bc (a : K →+* L) :
    G.originComp.bc a = (G.bc a).originComp := by
  have hconn := G.originComp_geom.geometrically_connectedSpace _ _ _
    (G.originComp.obj.isPullback_bc a)
  have hpre := (G.originComp.bc a).preconnected_iff.mp hconn.toPreconnectedSpace
  have hcl : IsClopen (G.originComp.opens : Set G.scheme.left) :=
    ⟨by rw [originComp_set]; exact isClosed_connectedComponent, G.originComp.opens.isOpen⟩
  have hcl' : IsClopen ((G.originComp.bc a).opens : Set (G.bc a).scheme.left) := by
    rw [Sch.OpenSub.opens_bc]
    exact hcl.preimage (G.space.bcProj a).continuous
  have hor : (G.bc a).origin ∈ (G.originComp.bc a).opens :=
    ((G.originComp.bc a).contains_local (a := RingHom.id L) _).mp (G.originComp_zero _)
  apply Sch.OpenSub.opens_injective
  apply SetLike.coe_injective
  rw [originComp_set]
  exact Set.Subset.antisymm (hpre.subset_connectedComponent hor)
    (hcl'.connectedComponent_subset hor)

lemma originComp_sub_K {x y : G.pt (RingHom.id K)}
    (h : G.space.support x ∈ connectedComponent (G.space.support y)) :
    G.originComp.contains (x - y) := by
  let t := G.translate (-y)
  have ht (z : G.pt (RingHom.id K)) : t.app _ z = z - y := by
    rw [translate_app, sub_eq_add_neg]
    exact congrArg (z + ·) (G.map_id (-y))
  have := t.scheme.left.continuous.image_connectedComponent_subset (G.space.support y)
    (Set.mem_image_of_mem _ h)
  rw [← Sch.support_app, ← Sch.support_app, ht, ht, sub_self] at this
  exact (G.originComp_contains _).mpr this

lemma originComp_rat_bc (a : K →+* L) (x : G.pt a) :
    G.originComp.contains x ↔
      (G.bc a).originComp.contains (a := RingHom.id L) x := by
  rw [← G.originComp_bc]; rfl

/-- Identity component as open subgroup. -/
@[instance_reducible]
def component : G.OpenSubgroup where
  sub := G.originComp
  zero := G.originComp_zero
  sub_closed {L} _ {f x y} hx hy := by
    rw [originComp_rat_bc _ f, originComp_contains] at hx hy
    rw [originComp_rat_bc _ f]
    apply (G.bc f).originComp_sub_K
    rwa [← connectedComponent_eq hy]

instance : G.component.obj.GeomConnected :=
  ⟨_, G.originComp_geom⟩

lemma originComp_map {H : GS K} [H.LocallyFiniteType] {f : K →+* S}
    (u : G ⟶ H) {x : G.pt f} (hx : G.originComp.contains x) :
    H.originComp.contains (u.app f x) := by
  have ho : u.scheme.left G.origin = H.origin := by
    rw [origin]
    exact (Sch.support_app u.space _).symm.trans (congrArg _ (map_zero (u.app _)))
  rw [Sch.OpenSub.contains_iff, originComp_set] at hx ⊢
  rw [show u.app f x = u.space.app f x from rfl, Sch.probe_app, ← ho]
  rintro _ ⟨z,rfl⟩
  exact u.scheme.left.continuous.image_connectedComponent_subset G.origin
    (Set.mem_image_of_mem _ (hx (Set.mem_range_self z)))

lemma originComp_all [G.GeomConnected] {f : K →+* S} (x : G.pt f) :
    G.originComp.contains x := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton G.scheme.hom
  rw [Sch.OpenSub.contains_iff, originComp_set]
  exact Set.subset_univ _ |>.trans
    (isPreconnected_univ.subset_connectedComponent (Set.mem_univ _))

lemma component_ump {H : GS K} [H.LocallyFiniteType] [H.GeomConnected] :
    Function.Bijective (fun u : H ⟶ G.component.obj => u ≫ G.component.ι) :=
  ⟨fun _ _ => (cancel_mono G.component.ι).mp,
   fun u => G.component.exists_lift u (fun _ x => H.originComp_map u (H.originComp_all x))⟩

omit [G.LocallyFiniteType] in
private lemma finite_aux {X : Scheme.{0}} [CompactSpace X] [IsLocallyNoetherian X]
    {α : Type} (f : α → X) (hf : ∀ a b, f a ∈ connectedComponent (f b) → a = b) : Finite α := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover connectedComponent
    (fun x : X => component_open x)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  have (a : α) : ∃ x : s, f a ∈ connectedComponent x.1 := by
    simpa using hs (Set.mem_univ (f a))
  choose g hg using this
  refine Finite.of_injective g (fun a b h => hf a b ?_)
  rw [← connectedComponent_eq (hg b), ← h]
  exact hg a

lemma finite_quotient_component [G.FiniteType] (a : K →+* L) (H : AddSubgroup (G.pt a))
    (h : ∀ x, G.originComp.contains x → x ∈ H) :
    Finite (G.pt a ⧸ H) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (G.bc a).scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace (G.bc a).scheme.hom
  refine finite_aux (X := (G.bc a).scheme.left)
    (fun x => (G.bc a).space.support (f := RingHom.id L) (Quotient.out x)) ?_
  intro x y hxy
  rw [← QuotientAddGroup.out_eq' x, ← QuotientAddGroup.out_eq' y,
    QuotientAddGroup.eq_iff_sub_mem]
  exact h _ ((G.originComp_rat_bc a _).mpr ((G.bc a).originComp_sub_K hxy))

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
