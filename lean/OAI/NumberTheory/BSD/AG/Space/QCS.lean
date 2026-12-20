module
public import OAI.NumberTheory.BSD.AG.Space.Local

/-!
# Quasi-compact semi-separated spaces

We call these QCS. They have a finite affine open cover and affine
diagonal. In particular every map from an affine into them is affine.
They are stable under finite limits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {ι : Type*} {P W X Y Z : Space}

theorem Hom.cart_prod_right (X : Space) (g : Hom Y Z) :
    Cart ((Hom.id X).prod g) (Hom.snd X Y) (Hom.snd X Z) g where
  comm := rfl
  lifts u v h := by
    refine ⟨((Hom.fst _ _).comp u).pair v, ⟨Hom.ext _ _ (fun x =>
      Prod.ext rfl (Hom.congr_app h x).symm), rfl⟩, ?_⟩
    rintro w ⟨rfl,rfl⟩
    rfl

theorem Hom.cart_prod_left (f : Hom X Y) (Z : Space) :
    Cart (f.prod (Hom.id Z)) (Hom.fst X Z) (Hom.fst Y Z) f where
  comm := rfl
  lifts u v h := by
    refine ⟨v.pair ((Hom.snd _ _).comp u), ⟨Hom.ext _ _ (fun x =>
      Prod.ext (Hom.congr_app h x).symm rfl), rfl⟩, ?_⟩
    rintro w ⟨rfl,rfl⟩
    rfl


theorem Hom.IsAff.prod {f : Hom W Y} {g : Hom X Z} (hf : f.IsAff) (hg : g.IsAff) :
    (f.prod g).IsAff :=
  IsAff.comp ((cart_prod_left f Z).isAff hf) ((cart_prod_right W g).isAff hg)

namespace Open

@[implicit_reducible] def prod (U : Open X) (V : Open Y) : Open (X.prod Y) :=
  (Hom.fst X Y).pre U ⊓ (Hom.snd X Y).pre V

@[implicit_reducible] def prodIn (U : Open X) (V : Open Y) :
    Hom (U.space.prod V.space) (prod U V).space :=
  (prod U V).lift (U.incl.prod V.incl) (fun p => ⟨p.x.1.property,p.x.2.property⟩)

theorem iso_prod (U : Open X) (V : Open Y) : (prodIn U V).IsIso :=
  ⟨(U.lift ((Hom.fst _ _).comp (prod U V).incl) (fun p => p.x.property.1)).pair
    (V.lift ((Hom.snd _ _).comp (prod U V).incl) (fun p => p.x.property.2)),rfl,rfl⟩

instance (U : Open X) (V : Open Y) [Affine U.space] [Affine V.space] :
    Affine (prod U V).space :=
  (iso_prod U V).affine

theorem isAff_prod {U : Open X} {V : Open Y}
    (h : U.incl.IsAff) (k : V.incl.IsAff) : (prod U V).incl.IsAff := by
  have hg : ((prod U V).incl.comp (prodIn U V)).IsAff := h.prod k
  have : (((prod U V).incl.comp (prodIn U V)).comp (iso_prod U V).inv).IsAff :=
    hg.comp (iso_prod U V).isIso_inv.isAff
  rwa [Hom.comp_assoc,(iso_prod U V).comp_inv,Hom.comp_id] at this

end Open

/-- A pullback sits inside the product, cut out by the diagonal. -/
theorem Cart.diagonal {a : Hom P X} {b : Hom P Y} {f : Hom X Z} {g : Hom Y Z}
    (c : Cart a b f g) :
    Cart (a.pair b) (f.comp a) (f.prod g) ((Hom.id Z).pair (Hom.id Z)) where
  comm := Hom.ext _ _ fun p => Prod.ext rfl (c.comm_apply p).symm
  lifts u v h := by
    have e : f.comp ((Hom.fst _ _).comp u) = v := Hom.congr_left h (Hom.fst _ _)
    have d : g.comp ((Hom.snd _ _).comp u) = v := Hom.congr_left h (Hom.snd _ _)
    obtain ⟨w,i,j⟩ := c.exists_lift _ _ (e.trans d.symm)
    refine ⟨w,⟨Hom.ext _ _ (fun t => Prod.ext (Hom.congr_app i t) (Hom.congr_app j t)),
      (Hom.congr_left i f).trans e⟩,?_⟩
    rintro w' ⟨h,_⟩
    exact c.hom_ext ((Hom.congr_left h (Hom.fst _ _)).trans i.symm)
      ((Hom.congr_left h (Hom.snd _ _)).trans j.symm)

namespace QCS

theorem isAff [Affine X] [QCS Y] (f : Hom X Y) : f.IsAff := by
  intro A _ g
  exact Hom.IsAff.affine ((FP.cart g f).diagonal.isAff (QCS.diag (X := Y)))

theorem affine_inf [QCS X] (U V : Open X) [Affine U.space] [Affine V.space] :
    Affine (U ⊓ V).space :=
  (Open.cart_inf U V).affine (isAff V.incl)


theorem of_cover [Finite ι] (U : ι → Open X)
    (cover : ∀ p : Point X, ∃ i, p ∈ U i)
    (aff : ∀ i, Affine (U i).space)
    (inter : ∀ i j, Affine (U i ⊓ U j).space) : QCS X where
  diag := Hom.isAff_of_affine_pre (fun p => by
    obtain ⟨i,hi⟩ := cover ((Hom.fst _ _).point p)
    obtain ⟨j,hj⟩ := cover ((Hom.snd _ _).point p)
    exact ⟨Open.prod (U i) (U j),⟨hi,hj⟩,inferInstance,inter i j⟩)
  cover := by
    let := Fintype.ofFinite ι
    let e := Fintype.equivFin ι
    exact ⟨_,fun i => U (e.symm i),fun i => aff _,fun p => by
      obtain ⟨i,h⟩ := cover p
      obtain ⟨j,rfl⟩ := e.symm.surjective i
      exact ⟨j,h⟩⟩

theorem of_isAff_cover [Finite ι] (U : ι → Open X)
    (cover : ∀ p : Point X, ∃ i, p ∈ U i)
    (aff : ∀ i, Affine (U i).space)
    (incl : ∀ i, (U i).incl.IsAff) : QCS X :=
  of_cover U cover aff (fun i j => (Open.cart_inf (U i) (U j)).affine (incl j))


instance (priority := low) [Affine X] : QCS X :=
  have : Affine (⊤ : Open X).space :=
    ((⊤ : Open X).isOpenImmersion_incl.isIso (fun x => ⟨⟨x,trivial⟩,rfl⟩)).affine_iff.mpr
      inferInstance
  of_isAff_cover (fun _ : Unit => ⊤) (fun _ => ⟨(),trivial⟩) (fun _ => this)
    (fun _ => Hom.isAff_of_affine _)

instance prod [QCS X] [QCS Y] : QCS (X.prod Y) := by
  obtain ⟨n,U,a,h⟩ := QCS.cover (X := X)
  obtain ⟨m,V,b,k⟩ := QCS.cover (X := Y)
  refine of_isAff_cover (fun i : Fin n × Fin m => Open.prod (U i.1) (V i.2)) ?_
    (fun _ => inferInstance) (fun _ => Open.isAff_prod (isAff _) (isAff _))
  intro p
  obtain ⟨i,hi⟩ := h ((Hom.fst _ _).point p)
  obtain ⟨j,hj⟩ := k ((Hom.snd _ _).point p)
  exact ⟨(i,j),hi,hj⟩

end QCS

theorem Hom.IsAff.qcs {f : Hom X Y} (h : f.IsAff) [QCS Y] : QCS X := by
  obtain ⟨n,U,a,k⟩ := QCS.cover (X := Y)
  exact QCS.of_isAff_cover (fun i => f.pre (U i)) (fun p => k (f.point p))
    (fun i => h.affine_pre _) (fun i => (f.cart_restrict _).isAff (QCS.isAff _))


theorem Hom.IsIso.qcs {f : Hom X Y} (h : f.IsIso) [QCS X] : QCS Y :=
  Hom.IsAff.qcs h.isIso_inv.isAff

theorem Hom.IsIso.qcs_iff {f : Hom X Y} (h : f.IsIso) : QCS X ↔ QCS Y :=
  ⟨fun _ => h.qcs,fun _ => h.isIso_inv.qcs⟩

theorem Cart.qcs [QCS X] [QCS Y] [QCS Z]
    {a : Hom P X} {b : Hom P Y} {f : Hom X Z} {g : Hom Y Z}
    (c : Cart a b f g) : QCS P :=
  Hom.IsAff.qcs (c.diagonal.isAff (QCS.diag (X := Z)))

instance [QCS X] [QCS Y] [QCS Z] (f : Hom X Z) (g : Hom Y Z) :
    QCS (FP f g) := (FP.cart f g).qcs

instance [QCS X] (s : O X) : QCS (basicOpen s).space :=
  Hom.IsAff.qcs (isAff_basicOpen s)

namespace QCS
variable [QCS X]

instance (priority := low) small : Small.{0} (O X) := by
  obtain ⟨_,_,a,h⟩ := QCS.cover (X := X)
  exact Atlas.small h a

instance (priority := low) localization (s : O X) :
    IsLocalization.Away s (O (basicOpen s).space) := by
  obtain ⟨_,_,a,h⟩ := QCS.cover (X := X)
  exact Atlas.localization h a (fun _ _ => affine_inf _ _) s


instance (priority := low) compact : CompactSpace (Point X) where
  isCompact_univ := by
    obtain ⟨_,U,a,h⟩ := QCS.cover (X := X)
    have e : (⋃ i, (U i : Set (Point X))) = Set.univ :=
      Set.eq_univ_of_forall (fun p => Set.mem_iUnion.mpr (h p))
    rw [← e]
    exact isCompact_iUnion (fun i => by
      rw [← Open.range_incl]
      exact isCompact_range (U i).incl.continuous_point)

open Topology

theorem affine_basis {U : Set (Point X)} {p} (h : U ∈ 𝓝 p) :
    ∃ V : Open X, p ∈ V ∧ (V : Set (Point X)) ⊆ U ∧ Affine V.space := by
  obtain ⟨_,W,a,k⟩ := QCS.cover (X := X)
  obtain ⟨i,hp⟩ := k p
  let q : Point (W i).space := ⟨p.R,p.x,hp⟩
  obtain ⟨s,hs,e⟩ := Affine.mem_nhds_iff.mp (((W i).incl.continuous_point.tendsto q) h)
  have hg := (W i).isOpenImmersion_incl.comp (basicOpen s).isOpenImmersion_incl
  refine ⟨hg.opensRange,⟨⟨q.R,q.x,hs⟩,rfl⟩,?_,(hg.affine_iff_open rfl).mp inferInstance⟩
  rintro _ ⟨r,rfl⟩
  exact e (a := (basicOpen s).incl.point r) r.x.property


end QCS

theorem Hom.IsOpenImmersion.qcs {f : Hom X Y} (hf : f.IsOpenImmersion) [QCS Y]
    [CompactSpace (Point X)] : QCS X := by
  have h (p : Point X) : ∃ U : Open X, p ∈ U ∧ Affine U.space ∧ U.incl.IsAff := by
    obtain ⟨V,hV,e,a⟩ := QCS.affine_basis
      (hf.isOpen_range.mem_nhds (x := f.point p) ⟨p,rfl⟩)
    have c := f.cart_restrict V
    have hi : (f.restrict V).IsIso := by
      refine (c.flip.isEmbedding hf.toIsEmbedding).isIso ?_
      intro R y
      obtain ⟨x,h⟩ := (f.point_mem_range ⟨R,y.val⟩).mp (e y.property)
      change f x = y.val at h
      exact ⟨⟨x,show (⟨R,f x⟩ : Point Y) ∈ V by rw [h]; exact y.property⟩,Subtype.ext h⟩
    exact ⟨f.pre V,hV,hi.affine_iff.mpr a,c.isAff (QCS.isAff _)⟩
  choose U hu a b using h
  obtain ⟨s,k⟩ := isCompact_univ.elim_finite_subcover (fun p => (U p : Set (Point X)))
    (fun p => (U p).2) (fun p _ => Set.mem_iUnion.mpr ⟨p,hu p⟩)
  refine QCS.of_isAff_cover (fun p : s => U p.val) ?_ (fun p => a _) (fun p => b _)
  intro p
  obtain ⟨q,e⟩ := Set.mem_iUnion.mp (k (Set.mem_univ p))
  obtain ⟨hq,e⟩ := Set.mem_iUnion.mp e
  exact ⟨⟨q,hq⟩,e⟩

/-- If the composite is affine and the intermediate space is QCS,
then the first map is affine. -/
theorem Hom.IsAff.of_comp [QCS Y] {f : Hom X Y} {g : Hom Y Z}
    (h : (g.comp f).IsAff) : f.IsAff := by
  let a := FP.fst (g.comp f) g
  let b := FP.snd (g.comp f) g
  let k := FP.lift (g.comp f) g (Hom.id X) f rfl
  have c : Cart k f ((f.comp a).pair b) ((Hom.id Y).pair (Hom.id Y)) := by
    refine Cart.of_lift_ext rfl ?_ (fun _ _ e _ => Hom.congr_left e a)
    intro T u v e
    have e₁ : f.comp (a.comp u) = v := Hom.congr_left e (Hom.fst _ _)
    have e₂ : b.comp u = v := Hom.congr_left e (Hom.snd _ _)
    exact ⟨a.comp u,(FP.cart _ _).hom_ext rfl (e₁.trans e₂.symm),e₁⟩
  change (b.comp k).IsAff
  exact Hom.IsAff.comp ((FP.cart _ g).flip.isAff h) (c.isAff (QCS.diag (X := Y)))

end OAI.NumberTheory.BSD.AG
