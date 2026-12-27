module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# Pulling schemes along point families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

set_option autoImplicit false

namespace BSD.Common.Sch

variable {k l R S T : Type} [CommRing k] [CommRing l] [CommRing R] [CommRing S] [CommRing T]
  {X Y : Sch R} {B C : Sch k} {s : k →+* S}

set_option backward.isDefEq.respectTransparency false

lemma probe_ext' {Z : Scheme.{0}} {u v : B.scheme.left ⟶ Z}
    (h : ∀ {S} [CommRing S] (s : k →+* S) (b : B.pt s),
      B.probe b ≫ u = B.probe b ≫ v) : u = v := by
  apply AffineDensity.ext
  intro S x
  obtain ⟨s,b,rfl⟩ := exists_probe x
  exact h s b

lemma probe_existsHom {Z : Scheme.{0}}
    (q : ∀ {S} [CommRing S] (s : k →+* S), B.pt s → (Spec (.of S) ⟶ Z))
    (nat : ∀ {S T} [CommRing S] [CommRing T] {s : k →+* S} {t : k →+* T}
      (i : S →+* T) (h : i.comp s = t) (b : B.pt s),
      q t (B.map i h b) = spMap i ≫ q s b) :
    ∃ u : B.scheme.left ⟶ Z, ∀ {S} [CommRing S] (s : k →+* S) (b : B.pt s),
      B.probe b ≫ u = q s b := by
  have step {S : CommRingCat} (x : Spec S ⟶ B.scheme.left) :
      ∃ z : Spec S ⟶ Z, ∀ (s : k →+* S) (b : B.pt s), B.probe b = x → q s b = z := by
    obtain ⟨s,b,rfl⟩ := exists_probe x
    refine ⟨q s b, fun t c h => ?_⟩
    have : t = s := spMap_injective (by rw [← probe_over c, h, probe_over])
    subst t
    rw [B.probe_injective h]
  choose w hw using @step
  refine (AffineDensity.exists_hom (@w) ?_).imp (fun u hu => ?_)
  swap
  · exact fun s b => (hu _).trans (hw (B.probe b) s b rfl).symm
  · intro T S j x
    obtain ⟨s,b,rfl⟩ := exists_probe x
    obtain ⟨i,rfl⟩ : ∃ i, spMap i = j := ⟨_, spMap_spPreimage j⟩
    rw [← hw _ s b rfl, ← nat i rfl b]
    exact hw _ _ _ (probe_map ..)

/-- A family of points of Spec R over B. -/
structure PointMap (B : Sch k) (R : Type) [CommRing R] where
  app {S : Type} [CommRing S] (s : k →+* S) : B.pt s → (R →+* S)
  naturality {S T : Type} [CommRing S] [CommRing T] {s : k →+* S} {t : k →+* T}
    (i : S →+* T) (h : i.comp s = t) (b : B.pt s) :
    i.comp (app s b) = app t (B.map i h b)

namespace PointMap

variable (p : B.PointMap R)

@[instance_reducible]
def pre (a : S →+* R) : B.PointMap S where
  app s b := (p.app s b).comp a
  naturality i h b := right_whisker a (p.naturality i h b)

@[instance_reducible]
def pull (g : C ⟶ B) : C.PointMap R where
  app s c := p.app s (g.app s c)
  naturality i h c := by rw [g.naturality, p.naturality i h]

@[instance_reducible]
def bc (v : k →+* l) : (B.bc v).PointMap R where
  app s b := p.app (s.comp v) b
  naturality i h b := p.naturality i (right_whisker v h) b

@[instance_reducible]
def spec (a : k →+* R) : (Sch.spec a).PointMap R where
  app _ x := x.1
  naturality _ _ _ := rfl

@[instance_reducible]
def base (B : Sch k) : B.PointMap k where
  app s _ := s
  naturality _ h _ := h

lemma exists_scheme : ∃ u : B.scheme.left ⟶ Spec (.of R),
    ∀ {S} [CommRing S] (s : k →+* S) (b : B.pt s),
      B.probe b ≫ u = spMap (p.app s b) :=
  probe_existsHom (fun s b => spMap (p.app s b)) (fun i h b => by
    rw [← p.naturality, spMap_comp])

def scheme : B.scheme.left ⟶ Spec (.of R) := p.exists_scheme.choose

@[reassoc]
lemma probe_scheme (b : B.pt s) : B.probe b ≫ p.scheme = spMap (p.app s b) :=
  p.exists_scheme.choose_spec s b

lemma pre_scheme (a : S →+* R) : (p.pre a).scheme = p.scheme ≫ spMap a := by
  apply probe_ext'
  intros
  rw [probe_scheme, probe_scheme_assoc, ← spMap_comp]
  rfl

lemma pull_scheme (g : C ⟶ B) : (p.pull g).scheme = g.scheme.left ≫ p.scheme := by
  apply probe_ext'
  intros
  rw [probe_scheme, ← Category.assoc, ← probe_app, probe_scheme]
  rfl

lemma bc_scheme (v : k →+* l) : (p.bc v).scheme = B.bcProj v ≫ p.scheme := by
  apply probe_ext'
  intros
  rw [probe_scheme, ← Category.assoc, probe_bc, probe_scheme]
  rfl

lemma base_scheme (B : Sch k) : (base B).scheme = B.scheme.hom := by
  apply probe_ext'
  intros
  rw [probe_scheme, probe_over]
  rfl

lemma specId_scheme (a : k →+* R) :
    (Sch.spec a).probe (specId a) ≫ (spec a).scheme = 𝟙 _ := by
  rw [probe_scheme]
  exact spMap_id

instance (a : k →+* R) : IsIso (spec a).scheme := by
  have : IsIso ((Sch.spec a).probe (specId a) ≫ (spec a).scheme) := by
    rw [specId_scheme]
    infer_instance
  exact IsIso.of_isIso_comp_left ((Sch.spec a).probe (specId a)) _

lemma spec_scheme_spMap (a : k →+* R) :
    (spec a).scheme ≫ spMap a = (Sch.spec a).scheme.hom := by
  rw [← cancel_epi ((Sch.spec a).probe (specId a)), ← Category.assoc,
    specId_scheme, Category.id_comp, probe_over]

end PointMap

namespace AlongModel

variable (X) (p : B.PointMap R)

abbrev obj : Over (Spec (.of k)) :=
  .mk (pullback.snd X.scheme.hom p.scheme ≫ B.scheme.hom)

def lift (z : Σ b : B.pt s, X.pt (p.app s b)) : spOver s ⟶ obj X p :=
  Over.homMk (pullback.lift (X.probe z.2) (B.probe z.1)
    (by rw [probe_over, p.probe_scheme])) (by
      rw [show (obj X p).hom = _ ≫ B.scheme.hom from rfl, pullback.lift_snd_assoc,
        probe_over]
      rfl)

lemma fst (z : Σ b : B.pt s, X.pt (p.app s b)) :
    (lift X p z).left ≫ pullback.fst _ _ = X.probe z.2 :=
  pullback.lift_fst ..

lemma snd (z : Σ b : B.pt s, X.pt (p.app s b)) :
    (lift X p z).left ≫ pullback.snd _ _ = B.probe z.1 :=
  pullback.lift_snd ..

lemma bijective : Function.Bijective (lift X p (s := s)) := by
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ h
    have : b = c := B.probe_injective
      ((snd ..).symm.trans ((congrArg (fun z => z.left ≫ _) h).trans (snd ..)))
    subst c
    have : x = y := X.probe_injective
      ((fst ..).symm.trans ((congrArg (fun z => z.left ≫ _) h).trans (fst ..)))
    subst y
    rfl
  · intro z
    obtain ⟨b,hb⟩ := exists_probe_of_over (f := s) (X := B)
      (z.left ≫ pullback.snd _ _) (by rw [Category.assoc]; exact Over.w z)
    obtain ⟨x,hx⟩ := exists_probe_of_over (f := p.app s b) (X := X)
      (z.left ≫ pullback.fst _ _) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ← hb, p.probe_scheme])
    refine ⟨⟨b,x⟩, ?_⟩
    ext1
    exact pullback.hom_ext ((fst ..).trans hx) ((snd ..).trans hb)

def model : SchemeModel (fun s => Σ b : B.pt s, X.pt (p.app s b))
    (fun i h z => ⟨_, X.map i (p.naturality i h z.1) z.2⟩) where
  obj := obj X p
  equiv _ := .ofBijective _ (bijective X p)
  naturality i h z := by
    change lift .. = _ ≫ lift ..
    ext1
    rw [Over.comp_left]
    apply pullback.hom_ext
    · rw [Category.assoc, fst, fst]
      exact probe_map ..
    · rw [Category.assoc, snd, snd]
      exact probe_map ..

end AlongModel

variable (X) (p : B.PointMap R)

/-- Pullback family over B as a scheme over k. Defeq through base changes of
either X or B. -/
@[instance_reducible]
def along : Sch k where
  pt s := Σ b : B.pt s, X.pt (p.app s b)
  map i h z := ⟨_, X.map i (p.naturality i h z.1) z.2⟩
  representable := ⟨AlongModel.model X p⟩

@[instance_reducible]
def projAlong : X.along p ⟶ B where
  app _ z := z.1
  naturality _ _ _ := rfl

/-- Absolute structure map of the pullback family to X. -/
def backAlong : (X.along p).scheme.left ⟶ X.scheme.left :=
  (compareModel (X.along p).model (AlongModel.model X p)).hom.left ≫ pullback.fst _ _

lemma probe_backAlong (z : (X.along p).pt s) :
    (X.along p).probe z ≫ X.backAlong p = X.probe z.2 := by
  rw [probe, backAlong, ← Category.assoc, ← Over.comp_left, compareModel_app]
  exact AlongModel.fst ..

lemma support_backAlong [IsLocalRing S] (z : (X.along p).pt s) :
    X.backAlong p ((X.along p).support z) = X.support z.2 := by
  rw [support, ← Scheme.Hom.comp_apply, probe_backAlong]
  rfl

lemma isPullback_along :
    IsPullback (X.backAlong p) (X.projAlong p).scheme.left X.scheme.hom p.scheme := by
  refine .of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso
    (compareModel (X.along p).model (AlongModel.model X p))) rfl ?_
  · apply probe_ext'
    intro S _ s z
    rw [← Category.assoc, probe_backAlong, probe_over, ← Category.assoc, ← probe_app,
      p.probe_scheme]
    rfl
  · apply probe_ext'
    intro S _ s z
    rw [← probe_app, ← Category.assoc, probe]
    change (_ ≫ (compareModel ..).hom.left) ≫ _ = _
    rw [← Over.comp_left, compareModel_app]
    exact AlongModel.snd ..

variable {X} {p}

@[instance_reducible]
def NatHom.along (u : X ⟶ Y) (p : B.PointMap R) : X.along p ⟶ Y.along p where
  app _ z := ⟨z.1, u.app _ z.2⟩
  naturality i h _ := congrArg (Sigma.mk _) (u.naturality i (p.naturality i h _) _)

@[instance_reducible]
def alongFunctor (p : B.PointMap R) : Sch R ⥤ Sch k where
  obj X := X.along p
  map u := u.along p

lemma along_projAlong (u : X ⟶ Y) (p : B.PointMap R) :
    u.along p ≫ Y.projAlong p = X.projAlong p := rfl

lemma backAlong_naturality (u : X ⟶ Y) (p : B.PointMap R) :
    (u.along p).scheme.left ≫ Y.backAlong p = X.backAlong p ≫ u.scheme.left := by
  apply probe_ext'
  intro S _ s z
  rw [← Category.assoc, ← probe_app, probe_backAlong, ← Category.assoc, probe_backAlong]
  exact probe_app ..

lemma isPullback_backAlong (u : X ⟶ Y) (p : B.PointMap R) :
    IsPullback (u.along p).scheme.left (X.backAlong p) (Y.backAlong p) u.scheme.left := by
  apply IsPullback.of_right _ (backAlong_naturality u p) (Y.isPullback_along p).flip
  rw [← Over.comp_left, ← scheme_comp, along_projAlong, Over.w]
  exact (X.isPullback_along p).flip

variable (X) in
lemma prop_projAlong (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] (h : P X.scheme.hom) (p : B.PointMap R) :
    P (X.projAlong p).scheme.left :=
  MorphismProperty.of_isPullback (X.isPullback_along p) h

lemma prop_along (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    (u : X ⟶ Y) (h : P u.scheme.left) (p : B.PointMap R) :
    P (u.along p).scheme.left :=
  MorphismProperty.of_isPullback (isPullback_backAlong u p).flip h

variable (X) (p)

lemma sigma_probe_ext {I : Type} (f : I → R →+* S)
    {x y : Σ i, X.pt (f i)} (h : x.1 = y.1) (e : X.probe x.2 = X.probe y.2) : x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain rfl : i = j := h
  exact congrArg _ (X.probe_injective e)

lemma along_ext {x y : (X.along p).pt s}
    (h : x.1 = y.1) (e : X.probe x.2 = X.probe y.2) : x = y :=
  X.sigma_probe_ext _ h e

@[instance_reducible]
def pullAlong (g : C ⟶ B) : X.along (p.pull g) ⟶ X.along p where
  app _ z := ⟨g.app _ z.1, z.2⟩
  naturality i h z := by
    refine X.along_ext p (g.naturality i h _) ?_
    exact (probe_map ..).trans (probe_map ..).symm

lemma pb_pullAlong (g : C ⟶ B) :
    PtPullback (X.pullAlong p g) (X.projAlong (p.pull g)) (X.projAlong p) g where
  w := rfl
  ext {_ _ s} _ _ h e := X.along_ext _ e (congrArg (fun z => X.probe z.2) h)
  lift {_ _ s} z c h := by
    obtain ⟨b,x⟩ := z
    change b = _ at h
    subst b
    exact ⟨⟨c,x⟩, rfl, rfl⟩

lemma pullAlong_backAlong (g : C ⟶ B) :
    (X.pullAlong p g).scheme.left ≫ X.backAlong p = X.backAlong (p.pull g) := by
  apply probe_ext'
  intros
  rw [← Category.assoc, ← probe_app, probe_backAlong, probe_backAlong]
  rfl

/-- Inclusion of a fiber. For points over S, use this on `p.bc s`. -/
@[instance_reducible]
def fiberAlong (b : B.pt (.id k)) : X.bc (p.app _ b) ⟶ X.along p where
  app s x := ⟨B.map s rfl b, X.map (.id _) (p.naturality s rfl b) x⟩
  naturality {S T} _ _ {s t} i h x := by
    subst t
    refine X.along_ext p (B.map_map s rfl i rfl b).symm ?_
    change X.probe (X.map (.id T) _ (X.map i _ x)) =
      X.probe (X.map i _ (X.map (.id S) _ x))
    simp only [probe_map, spMap_id, Category.id_comp]

lemma fiberAlong_app (b : B.pt (.id k)) (x : X.pt (p.app _ b)) :
    (X.fiberAlong p b).app (.id k) x = (⟨b, x⟩ : (X.along p).pt _) := by
  refine X.along_ext p (B.map_id b) ((probe_map ..).trans ?_)
  rw [spMap_id, Category.id_comp]

variable {X} {p} in
lemma fiberAlong_naturality (u : X ⟶ Y) (p : B.PointMap R) (b : B.pt (.id k)) :
    X.fiberAlong p b ≫ u.along p = u.bc (p.app _ b) ≫ Y.fiberAlong p b :=
  hom_ext fun _ _ => congrArg (Sigma.mk _) (u.naturality _ _ _)

lemma fiberAlong_backAlong (b : B.pt (.id k)) :
    (X.fiberAlong p b).scheme.left ≫ X.backAlong p = X.bcProj (p.app _ b) := by
  apply probe_ext'
  intro S _ s x
  rw [← Category.assoc, ← probe_app, probe_backAlong, probe_bc]
  refine (probe_map ..).trans ?_
  rw [spMap_id, Category.id_comp]

lemma isPullback_fiberAlong (b : B.pt (.id k)) :
    IsPullback (X.fiberAlong p b).scheme.left (X.bc (p.app _ b)).scheme.hom
      (X.projAlong p).scheme.left (B.probe b) := by
  have w : (X.fiberAlong p b).scheme.left ≫ (X.projAlong p).scheme.left =
      (X.bc (p.app _ b)).scheme.hom ≫ B.probe b := by
    apply probe_ext'
    intros
    rw [← Category.assoc, ← probe_app, ← probe_app, ← Category.assoc, probe_over]
    exact probe_map ..
  apply IsPullback.of_right _ w (X.isPullback_along p)
  rw [fiberAlong_backAlong, p.probe_scheme]
  exact X.isPullback_bc _

/-- Restriction of the base ring (not Weil restriction). -/
abbrev restrict (a : k →+* R) : Sch k :=
  X.along (.spec a)

variable {X} in
abbrev NatHom.restrict (u : X ⟶ Y) (a : k →+* R) : X.restrict a ⟶ Y.restrict a :=
  u.along (.spec a)

abbrev restrictFunctor (a : k →+* R) := alongFunctor (.spec a)

variable (a : k →+* R)

abbrev projRestrict : X.restrict a ⟶ spec a :=
  X.projAlong _

abbrev backRestrict : (X.restrict a).scheme.left ⟶ X.scheme.left :=
  X.backAlong _

instance : IsIso (X.backAlong (.spec a)) :=
  (X.isPullback_along (.spec a)).isIso_fst_of_isIso

lemma backRestrict_hom :
    X.backRestrict a ≫ X.scheme.hom ≫ spMap a = (X.restrict a).scheme.hom := by
  rw [← Category.assoc, (X.isPullback_along (.spec a)).w, Category.assoc,
    PointMap.spec_scheme_spMap, Over.w]

lemma prop_restrict_obj (P : MorphismProperty Scheme.{0}) [P.RespectsIso] :
    P (X.restrict a).scheme.hom ↔ P (X.scheme.hom ≫ spMap a) := by
  rw [← backRestrict_hom, P.cancel_left_of_respectsIso]

lemma prop_restrict_hom (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (u : X ⟶ Y) :
    P (u.restrict a).scheme.left ↔ P u.scheme.left := by
  rw [← P.cancel_right_of_respectsIso _ (Y.backRestrict a), backAlong_naturality,
    P.cancel_left_of_respectsIso]

@[instance_reducible]
def restrictLift (u : X ⟶ B.bc a) : X.restrict a ⟶ B where
  app _ z := B.map (.id _) z.1.2 (u.app z.1.1 z.2)
  naturality {S T} _ _ {s t} i h z := by
    subst t
    obtain ⟨⟨f, rfl⟩, x⟩ := z
    change B.map (f := (i.comp f).comp a) (g := _) (.id T) _
      (u.app _ (X.map i rfl x)) = B.map i _ (B.map (.id S) _ (u.app f x))
    rw [B.map_id, B.map_id]
    exact u.naturality i rfl _

@[instance_reducible]
def restrictIncl : X ⟶ (X.restrict a).bc a where
  app f x := ⟨⟨f, rfl⟩, x⟩
  naturality _ h x := by cases h; rfl

lemma restrictIncl_back :
    (X.restrictIncl a).scheme.left ≫ (X.restrict a).bcProj a ≫ X.backRestrict a =
      𝟙 X.scheme.left := by
  apply probe_ext'
  intros
  rw [Category.comp_id, ← Category.assoc, ← probe_app, ← Category.assoc,
    probe_bc, probe_backAlong]
  rfl

lemma restrictLift_back (u : X ⟶ B.bc a) :
    (X.restrictLift a u).scheme.left = X.backRestrict a ≫ u.scheme.left ≫ B.bcProj a := by
  apply probe_ext'
  intros
  rw [← probe_app, ← Category.assoc, probe_backAlong, ← Category.assoc,
    ← probe_app, probe_bc]
  refine (probe_map ..).trans ?_
  rw [spMap_id, Category.id_comp]; rfl

lemma restrictLift_app (u : X ⟶ B.bc a) (f : R →+* S) (x : X.pt f) :
    (X.restrictLift a u).app (f.comp a) ⟨⟨f, rfl⟩, x⟩ = u.app f x :=
  B.map_id _

def restrictAdj : (X ⟶ B.bc a) ≃ (X.restrict a ⟶ B) where
  toFun := X.restrictLift a
  invFun v := X.restrictIncl a ≫ v.bc a
  left_inv u := hom_ext fun f x => X.restrictLift_app a u f x
  right_inv v := hom_ext fun _ z => by
    obtain ⟨⟨f,rfl⟩, x⟩ := z
    exact X.restrictLift_app a _ f x

/-- Inclusion of a fiber in the restricted scheme, definitionally
mapping `x` to `⟨b,x⟩` on points over `S`. -/
@[instance_reducible]
def fiberRestrict (b : (spec a).pt s) : X.bc b.1 ⟶ (X.restrict a).bc s where
  app f x := ⟨⟨f.comp b.1, by rw [RingHom.comp_assoc, b.2]⟩, x⟩
  naturality _ h x := by cases h; rfl

lemma fiberRestrict_eq (b : (spec a).pt s) :
    X.fiberRestrict a b = X.fiberAlong ((PointMap.spec a).bc s) b :=
  hom_ext fun _ _ => congrArg (Sigma.mk _) (X.map_id _).symm

namespace AffChart

variable {X} (c : X.AffChart)

/-- A chart still gives a chart of the restricted scheme. -/
@[instance_reducible]
def restrict : (X.restrict a).AffChart where
  S := c.S
  a := c.a.comp a
  pt := ⟨⟨c.a, rfl⟩, c.pt⟩
  openImmersion := by
    rw [← MorphismProperty.cancel_right_of_respectsIso (@IsOpenImmersion) _
      (X.backRestrict a), probe_backAlong]
    exact c.openImmersion

lemma restrict_mem_opens (z : (X.restrict a).scheme.left) :
    z ∈ (c.restrict a).opens ↔ X.backRestrict a z ∈ c.opens := by
  have h : (X.restrict a).probe (c.restrict a).pt ≫ X.backRestrict a =
      X.probe c.pt :=
    probe_backAlong ..
  rw [mem_opens, mem_opens, ← h]
  exact exists_congr (fun y => (X.backRestrict a).isOpenEmbedding.injective.eq_iff.symm)

lemma restrict_contains (z : (X.restrict a).pt s) :
    (c.restrict a).contains z ↔ c.contains z.2 := by
  simp only [contains, Set.range_subset_iff]
  exact forall_congr' fun y =>
    (c.restrict_mem_opens a _).trans (by
      rw [← Scheme.Hom.comp_apply, probe_backAlong]
      rfl)

lemma restrict_lift (z : (X.restrict a).pt s) (h : (c.restrict a).contains z) :
    (c.restrict a).lift h = c.lift ((c.restrict_contains a z).mp h) := by
  obtain ⟨f,hf,rfl⟩ := (c.restrict a).exists_lift h
  rw [lift_map_pt]
  exact (c.lift_map_pt f rfl).symm

end AffChart

@[instance_reducible]
def alongBase (B C : Sch k) : C.along (.base B) ≅ B.prod C where
  hom := ⟨fun _ z => ⟨z.1, z.2⟩, fun _ _ _ => rfl⟩
  inv := ⟨fun _ z => ⟨z.1, z.2⟩, fun _ _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma isIso_trivial_projAlong : IsIso ((trivial R).projAlong p) :=
  ⟨⟨⟨fun _ b => ⟨b, ()⟩, fun _ _ _ => rfl⟩, rfl, rfl⟩⟩

variable (Y)

lemma pb_along_prod :
    PtPullback ((prodFst X Y).along p) ((prodSnd X Y).along p)
      (X.projAlong p) (Y.projAlong p) where
  w := rfl
  ext := by
    rintro S _ s ⟨b,x,y⟩ ⟨c,x',y'⟩ h k
    obtain rfl : b = c := congrArg Sigma.fst h
    obtain rfl : x = x' := (Sigma.mk.inj_iff.mp h).2.eq
    obtain rfl : y = y' := (Sigma.mk.inj_iff.mp k).2.eq
    rfl
  lift := by
    rintro S _ s ⟨b,x⟩ ⟨c,y⟩ h
    obtain rfl : b = c := h
    exact ⟨⟨b,x,y⟩, rfl, rfl⟩

variable {X Y} {p}

lemma PtPullback.along {P Z : Sch R} {f : P ⟶ X} {g : P ⟶ Y} {u : X ⟶ Z}
    {v : Y ⟶ Z} (h : PtPullback f g u v) (p : B.PointMap R) :
    PtPullback (f.along p) (g.along p) (u.along p) (v.along p) where
  w := congrArg (alongFunctor p).map h.w
  ext := by
    rintro S _ s ⟨b,x⟩ ⟨c,y⟩ e d
    obtain rfl : b = c := congrArg Sigma.fst e
    obtain rfl : x = y := h.ext (Sigma.mk.inj_iff.mp e).2.eq (Sigma.mk.inj_iff.mp d).2.eq
    rfl
  lift := by
    rintro S _ s ⟨b,x⟩ ⟨c,y⟩ e
    obtain rfl : b = c := congrArg Sigma.fst e
    obtain ⟨z,rfl,rfl⟩ := h.lift x y (Sigma.mk.inj_iff.mp e).2.eq
    exact ⟨⟨b,z⟩, rfl, rfl⟩

-- Strictness examples
example (u : X ⟶ Y) (a : R →+* S) (p : B.PointMap S) :
    (u.bc a).along p = u.along (p.pre a) := rfl

example (u : X ⟶ Y) (v : k →+* l) (p : B.PointMap R) :
    (u.along p).bc v = u.along (p.bc v) := rfl

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
