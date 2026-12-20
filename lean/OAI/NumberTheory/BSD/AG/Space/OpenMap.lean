module
public import OAI.NumberTheory.BSD.AG.Space.Germ
public import OAI.NumberTheory.BSD.AG.Space.Cart

/-!
# Open immersions

They are embeddings (induced plot structure) with open range. We show
they are open maps; in particular the topology of any open subspace is
the induced topology. Also the maps on germs are isomorphisms.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

open Filter Topology
variable {A : Type} [CommRing A]
variable {P W X Y Z : Space} {R : LR}

def basicOpen (s : O X) : Open X :=
  ⟨{p | IsUnit (s.val p.x)}, isOpen_iff_mem_nhds.mpr fun p hp =>
    (s.reg.regAt p).eventually_unit hp⟩

@[simp] theorem mem_basicOpen {s : O X} {p : Point X} :
    p ∈ basicOpen s ↔ IsUnit (s.val p.x) := Iff.rfl

theorem Hom.pre_basicOpen (f : Hom X Y) (s : O Y) :
    f.pre (basicOpen s) = basicOpen (f.reg s) := rfl

theorem basicOpen_mul (s t : O X) :
    basicOpen (s*t) = basicOpen s ⊓ basicOpen t :=
  TopologicalSpace.Opens.ext (Set.ext fun _ => IsUnit.mul_iff)

namespace Hom

@[simp] theorem point_id (p : Point X) : (Hom.id X).point p = p := rfl

theorem point_comp (g : Hom Y Z) (f : Hom X Y) (p : Point X) :
    (g.comp f).point p = g.point (f.point p) := rfl


theorem point_mem_range (f : Hom X Y) (p : Point Y) :
    p ∈ Set.range f.point ↔ ∃ x, f x = p.x := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.x,rfl⟩
  · rcases p with ⟨R,y⟩
    change (∃ x, f x = y) → _
    rintro ⟨x,rfl⟩
    exact ⟨⟨R,x⟩,rfl⟩

variable {f : Hom X Y} {g : Hom Y Z}

theorem IsEmbedding.injective_point (hf : f.IsEmbedding) :
    Function.Injective f.point := by
  rintro ⟨R,x⟩ ⟨S,y⟩ e
  have : R = S := congrArg Point.R e
  subst S
  have : x = y := hf.injective (by simpa [Hom.point] using e)
  subst y
  rfl

theorem IsIso.surjective_point (hf : f.IsIso) : Function.Surjective f.point :=
  fun p => (point_mem_range f p).mpr (hf.surjective p.x)

/-- Open immersion. -/
structure IsOpenImmersion (f : Hom X Y) : Prop extends IsEmbedding f where
  isOpen_range : IsOpen (Set.range f.point)

theorem IsIso.isOpenImmersion (hf : f.IsIso) : f.IsOpenImmersion where
  toIsEmbedding := hf.isEmbedding
  isOpen_range := by rw [hf.surjective_point.range_eq]; exact isOpen_univ

end Hom


theorem point_spec_mem_nhds {p : Point (Spec A)} {U : Set (Point (Spec A))} :
    U ∈ 𝓝 p ↔ ∃ s : A, IsUnit (p.x s) ∧ ∀ q : Point (Spec A), IsUnit (q.x s) → q ∈ U := by
  constructor
  · intro h
    obtain ⟨_,hV,hV',h⟩ := mem_nhds_iff.mp h
    obtain ⟨s,hs,k⟩ := principal_at hV' p h
    exact ⟨s,hs,fun q h => hV (k q h)⟩
  · rintro ⟨s,hs,k⟩
    exact mem_of_superset ((basicOpen (Spec.scalar A s)).2.mem_nhds (x := p) hs)
      (fun q h => k q h)

/-- Localization away from one element preserves neighborhoods. -/
theorem mem_nhds_of_away (s : A) (p : Point (Spec (Localization.Away s)))
    {U : Set (Point (Spec A))}
    (h : (Spec.map (away s)).point ⁻¹' U ∈ 𝓝 p) :
    U ∈ 𝓝 ((Spec.map (away s)).point p) := by
  obtain ⟨b,hb,k⟩ := point_spec_mem_nhds.mp h
  obtain ⟨⟨t,m⟩,e⟩ := IsLocalization.surj (Submonoid.powers s) b
  change b * away s m.val = away s t at e
  have um : IsUnit (away s m.val) := IsLocalization.map_units (Localization.Away s) m
  refine point_spec_mem_nhds.mpr ⟨s*t,?_,?_⟩

  · change IsUnit (p.x (away s (s*t)))
    rw [map_mul,← e,map_mul,map_mul]
    exact ((unit_away s).map p.x).mul (hb.mul (um.map p.x))
  · rintro ⟨R,x⟩ hx
    change IsUnit (x (s*t)) at hx
    rw [map_mul,IsUnit.mul_iff] at hx
    obtain ⟨i,rfl⟩ := factor_away hx.1
    apply k ⟨R,i⟩
    have h : IsUnit (i (b * away s m.val)) := by rw [e]; exact hx.2
    rw [map_mul,IsUnit.mul_iff] at h
    exact h.1

namespace Hom.IsOpenImmersion

variable {f : Hom X Y} {g : Hom Y Z}

theorem isOpenMap (hf : f.IsOpenImmersion) : IsOpenMap f.point := by
  intro U hU
  apply isOpen_point_iff.mpr
  intro A _ k p h
  change k.point p ∈ f.point '' U at h
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨s,hs,h⟩ := isOpen_point_iff.mp hf.isOpen_range k p ⟨x,e⟩
  obtain ⟨j,hj⟩ := hf.exists_lift (k.comp (Spec.map (away s)))
    (fun {R} i => (f.point_mem_range _).mp (h ⟨R,i.comp (away s)⟩ ((unit_away s).map i)))
  have eq (q) : f.point (j.point q) = k.point ((Spec.map (away s)).point q) :=
    congrArg (fun l => l.point q) hj

  obtain ⟨q,rfl⟩ : p ∈ Set.range (Spec.map (away s)).point :=
    (Hom.point_mem_range _ _).mpr (factor_away hs)
  have hx' : j.point q = x := hf.injective_point ((eq q).trans e.symm)
  apply (point_spec_mem_nhds (U := k.point ⁻¹' (f.point '' U))).mp
  apply mem_nhds_of_away
  have hn : j.point ⁻¹' U ∈ 𝓝 q := j.continuous_point.continuousAt
    (hU.mem_nhds (hx'.symm ▸ hx))
  exact mem_of_superset hn fun q' hq' => ⟨_,hq',eq q'⟩


theorem isOpenEmbedding (hf : f.IsOpenImmersion) : IsOpenEmbedding f.point :=
  .of_continuous_injective_isOpenMap f.continuous_point hf.injective_point hf.isOpenMap

theorem map_nhds (hf : f.IsOpenImmersion) (p : Point X) :
    map f.point (𝓝 p) = 𝓝 (f.point p) :=
  hf.isOpenMap.map_nhds_eq f.continuous_point.continuousAt

theorem comp (hg : g.IsOpenImmersion) (hf : f.IsOpenImmersion) :
    (g.comp f).IsOpenImmersion where
  toIsEmbedding := hg.toIsEmbedding.comp hf.toIsEmbedding
  isOpen_range := by
    rw [show (g.comp f).point = g.point ∘ f.point from rfl, Set.range_comp]
    exact hg.isOpenMap _ hf.isOpen_range

theorem of_comp (h : (g.comp f).IsOpenImmersion) (hg : g.IsEmbedding) :
    f.IsOpenImmersion where
  toIsEmbedding := h.toIsEmbedding.of_comp
  isOpen_range := by
    have op := h.isOpen_range.preimage g.continuous_point
    rwa [show (g.comp f).point = g.point ∘ f.point from rfl, Set.range_comp,
      Set.preimage_image_eq _ hg.injective_point] at op

def opensRange (hf : f.IsOpenImmersion) : Open Y :=
  ⟨_,hf.isOpen_range⟩

end Hom.IsOpenImmersion

namespace Open

theorem range_incl (U : Open X) : Set.range U.incl.point = U := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact q.x.property
  · intro h
    exact ⟨⟨p.R,p.x,h⟩,rfl⟩


theorem isOpenImmersion_incl (U : Open X) : U.incl.IsOpenImmersion where
  toIsEmbedding := U.piece.isEmbedding_incl
  isOpen_range := by rw [range_incl]; exact U.2

theorem isOpenImmersion_map {U V : Open X} (h : U ≤ V) : (map h).IsOpenImmersion :=
  .of_comp (g := V.incl) U.isOpenImmersion_incl V.isOpenImmersion_incl.toIsEmbedding

end Open

namespace Hom.IsEmbedding

variable {f : Hom X Y}

theorem isIso_lift (hf : f.IsEmbedding) {U : Open Y}
    (h : Set.range f.point = U) :
    (U.lift f (fun p => h.le ⟨p,rfl⟩)).IsIso := by
  refine IsEmbedding.isIso (.of_comp (g := U.incl) hf) ?_
  intro R y
  have : (⟨R,y.val⟩ : Point Y) ∈ Set.range f.point := by rw [h]; exact y.property
  obtain ⟨x,e⟩ := (f.point_mem_range _).mp this
  exact ⟨x,Subtype.ext e⟩

theorem affine_iff_open (hf : f.IsEmbedding) {U : Open Y}
    (h : Set.range f.point = U) : Affine X ↔ Affine U.space :=
  (hf.isIso_lift h).affine_iff

theorem surjective_val (hf : f.IsEmbedding) : Function.Surjective f.val := by
  classical
  intro s
  exact ⟨.ofFun (fun y => Function.extend f.app s.app (fun _ => 0) y),
    Val.ext _ _ (fun x => hf.injective.extend_apply s.app (fun _ => 0) x)⟩

end Hom.IsEmbedding

namespace Hom.IsOpenImmersion

variable {f : Hom X Y}

theorem regAt_iff (hf : f.IsOpenImmersion) {p : Point X} {s : Val Y} :
    RegAt (f.point p) s ↔ RegAt p (f.val s) := by
  refine ⟨RegAt.pull,?_⟩
  rintro ⟨U,hU,h⟩
  have hg := hf.comp U.isOpenImmersion_incl
  let V := hg.opensRange
  refine ⟨V,⟨⟨p.R,p.x,hU⟩,rfl⟩,?_⟩
  obtain ⟨k,e⟩ := hg.exists_lift V.incl
    (fun {R} x => ((f.comp U.incl).point_mem_range ⟨R,x.val⟩).mp x.property)
  rw [← e]
  exact h.pull k

theorem bijective_germ (hf : f.IsOpenImmersion) (p : Point X) :
    Function.Bijective (f.germ p) := by
  constructor
  · intro u v e
    obtain ⟨s,hs,rfl⟩ := Germ.mouth_surj u
    obtain ⟨t,ht,rfl⟩ := Germ.mouth_surj v
    rw [germ_mouth _ _ hs,germ_mouth _ _ ht,Germ.mouth_eq hs.pull ht.pull] at e
    rw [Germ.mouth_eq hs ht, ← hf.map_nhds]
    exact e
  · intro u
    obtain ⟨s,hs,rfl⟩ := Germ.mouth_surj u
    obtain ⟨t,rfl⟩ := hf.surjective_val s
    exact ⟨_,f.germ_mouth p (hf.regAt_iff.mpr hs)⟩

end Hom.IsOpenImmersion

namespace Cart
variable {a : Hom P X} {b : Hom P Y} {f : Hom X Z} {g : Hom Y Z}

theorem range_point (c : Cart a b f g) :
    Set.range a.point = f.point ⁻¹' Set.range g.point := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨b.point p, congrArg (fun k => k.point p) c.comm.symm⟩
  · intro h
    obtain ⟨y,e⟩ := (g.point_mem_range (f.point x)).mp h
    obtain ⟨p,hp,_⟩ := c.point_lift x.x y e.symm
    exact (a.point_mem_range x).mpr ⟨p,hp⟩

theorem isOpenImmersion (c : Cart a b f g) (hg : g.IsOpenImmersion) :
    a.IsOpenImmersion where
  toIsEmbedding := c.isEmbedding hg.toIsEmbedding
  isOpen_range := by rw [c.range_point]; exact hg.isOpen_range.preimage f.continuous_point

theorem of_range (e : f.comp a = g.comp b) (ha : a.IsEmbedding) (hg : g.IsEmbedding)
    (h : f.point ⁻¹' Set.range g.point ⊆ Set.range a.point) : Cart a b f g := by
  refine of_point e ?_ (fun _ _ e _ => ha.injective e) (fun _ hp _ => ha.reflects hp)
  intro R x y k
  obtain ⟨p,hp⟩ := (a.point_mem_range ⟨R,x⟩).mp
    (h ((g.point_mem_range _).mpr ⟨y,k.symm⟩))
  change a p = x at hp
  exact ⟨p,hp,hg.injective ((Hom.congr_app e p).symm.trans ((congrArg f.app hp).trans k))⟩

end Cart

theorem Hom.cart_restrict (f : Hom X Y) (U : Open Y) :
    Cart (f.pre U).incl (f.restrict U) f U.incl :=
  Cart.of_range rfl (f.pre U).isOpenImmersion_incl.toIsEmbedding
    U.isOpenImmersion_incl.toIsEmbedding
    (by rw [Open.range_incl,Open.range_incl]; exact fun _ => id)

theorem Open.cart_inf (U V : Open X) :
    Cart (Open.map (inf_le_left (a := U) (b := V))) (Open.map inf_le_right) U.incl V.incl :=
  Cart.of_range rfl (Open.isOpenImmersion_map _).toIsEmbedding
    V.isOpenImmersion_incl.toIsEmbedding (by
      rw [Open.range_incl]
      intro p hp
      exact ⟨⟨p.R,p.x.val,p.x.property,hp⟩,rfl⟩)

theorem reg_open_iff {s : Val X} {U : Open X} :
    Reg (U.incl.val s) ↔ ∀ p ∈ U, RegAt p s := by
  rw [reg_iff_regAt]
  simp_rw [← U.isOpenImmersion_incl.regAt_iff]
  exact ⟨fun h p hp => h ⟨p.R,p.x,hp⟩, fun h p => h _ p.x.property⟩

end OAI.NumberTheory.BSD.AG
