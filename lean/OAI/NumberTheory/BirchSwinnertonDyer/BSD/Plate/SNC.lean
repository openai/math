module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary

/-!
# Category of projective pairs with normal crossings boundary
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


/-- A smooth projective pair with strict normal crossings boundary
and specified open complement. -/
structure SNC (R : Type) [CommRing R] where
  X : QP R
  proj : X.Proj
  D : Boundary X
  U : QP R
  j : U ⟶ X
  good : D.Complement j

@[instance_reducible]
def Boundary.snc (D : Boundary X) (h : X.Proj) : SNC R :=
  ⟨X,h,D,D.away,D.ι,D.complement⟩

namespace SNC

variable {K L M N : SNC R}

instance : IsProper K.X.space.scheme.hom := K.proj

instance : Mono K.j := K.good.mono'
instance : Epi K.j := K.good.epi
instance : Mono K.j.hom := K.good.mono
instance : IsOpenImmersion K.j.hom.scheme.left := K.good.isOpen
instance : IsAffineHom K.j.hom.scheme.left := K.good.affine
instance : IsSchemeTheoreticallyDominant K.j.hom.scheme.left := K.good.dense

/-- A map of SNC pairs. -/
structure Hom (K L : SNC R) where
  outer : K.X ⟶ L.X
  inner : K.U ⟶ L.U
  comm : K.j ≫ outer = inner ≫ L.j

instance : Category (SNC R) where
  Hom := Hom
  id _ := ⟨𝟙 _,𝟙 _,rfl⟩
  comp u v := ⟨u.outer ≫ v.outer,u.inner ≫ v.inner,by
    rw [← Category.assoc,u.comm,Category.assoc,v.comm]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl


attribute [reassoc] Hom.comm

@[simp] lemma id_inner (K : SNC R) : (𝟙 K : K ⟶ K).inner = 𝟙 K.U := rfl
@[simp] lemma id_outer (K : SNC R) : (𝟙 K : K ⟶ K).outer = 𝟙 K.X := rfl

@[simp] lemma comp_inner (u : K ⟶ L) (v : L ⟶ M) : (u ≫ v).inner = u.inner ≫ v.inner := rfl
@[simp] lemma comp_outer (u : K ⟶ L) (v : L ⟶ M) : (u ≫ v).outer = u.outer ≫ v.outer := rfl

lemma ext_both {u v : K ⟶ L} (h : u.outer = v.outer) (g : u.inner = v.inner) : u = v := by
  cases u; cases v; cases h; cases g; rfl

@[ext]
lemma ext_inner {u v : K ⟶ L} (h : u.inner = v.inner) : u = v :=
  ext_both ((cancel_epi K.j).mp (by rw [u.comm,v.comm,h])) h

lemma ext_outer {u v : K ⟶ L} (h : u.outer = v.outer) : u = v :=
  ext_inner ((cancel_mono L.j).mp (by rw [← u.comm,← v.comm,h]))

lemma Hom.mapsTo (u : K ⟶ L) : K.D.MapsTo L.D u.outer :=
  Boundary.MapsTo.of_comp K.good L.good u.inner u.comm

@[instance_reducible]
def ofMapsTo (f : K.X ⟶ L.X) (h : K.D.MapsTo L.D f) : K ⟶ L where
  outer := f
  inner := L.good.lift (K.j ≫ f) (fun x => h.good (K.good.good x))
  comm := (L.good.lift_comp (K.j ≫ f) (fun x => h.good (K.good.good x))).symm


@[simp]
lemma ofMapsTo_outer (f : K.X ⟶ L.X) (h : K.D.MapsTo L.D f) :
    (ofMapsTo f h).outer = f := rfl

@[instance_reducible]
def inside (R : Type) [CommRing R] : SNC R ⥤ QP R where
  obj := SNC.U
  map := Hom.inner

@[instance_reducible]
def outside (R : Type) [CommRing R] : SNC R ⥤ QP R where
  obj := SNC.X
  map := Hom.outer

@[instance_reducible]
def incl (R : Type) [CommRing R] : inside R ⟶ outside R where
  app := j
  naturality _ _ u := u.comm.symm

instance : (inside R).Faithful where map_injective := ext_inner
instance : (outside R).Faithful where map_injective := ext_outer

instance : Small.{0} (K ⟶ L) := small_of_injective (inside R).map_injective

instance (u : K ⟶ L) [IsIso u] : IsIso u.inner :=
  inferInstanceAs (IsIso ((inside R).map u))
instance (u : K ⟶ L) [IsIso u] : IsIso u.outer :=
  inferInstanceAs (IsIso ((outside R).map u))

@[instance_reducible]
def isoMk (e : K.X ≅ L.X) (f : K.U ≅ L.U)
    (w : K.j ≫ e.hom = f.hom ≫ L.j) : K ≅ L where
  hom := ⟨e.hom,f.hom,w⟩
  inv := ⟨e.inv,f.inv, by rw [← cancel_epi f.hom, f.hom_inv_id_assoc,
    ← Category.assoc, ← w, Category.assoc, e.hom_inv_id]; rfl⟩
  hom_inv_id := ext_outer e.hom_inv_id
  inv_hom_id := ext_outer e.inv_hom_id


@[instance_reducible]
def isoOfMapsTo (e : K.X ≅ L.X) (h : K.D.MapsTo L.D e.hom) (g : L.D.MapsTo K.D e.inv) :
    K ≅ L where
  hom := ofMapsTo e.hom h
  inv := ofMapsTo e.inv g
  hom_inv_id := ext_outer e.hom_inv_id
  inv_hom_id := ext_outer e.inv_hom_id

@[instance_reducible]
def isoCanonical (K : SNC R) : K ≅ K.D.snc K.proj :=
  isoOfMapsTo (.refl _) (.id _) (.id _)

@[instance_reducible]
def bc (K : SNC R) (a : R →+* S) : SNC S where
  X := K.X.bc a
  proj := K.proj.bc a
  D := K.D.bc a
  U := K.U.bc a
  j := K.j.bc a
  good := K.good.baseChange a

@[instance_reducible]
def Hom.bc (u : K ⟶ L) (a : R →+* S) : K.bc a ⟶ L.bc a where
  outer := u.outer.bc a
  inner := u.inner.bc a
  comm := congrArg (QP.baseChange a).map u.comm

@[instance_reducible]
def baseChange (a : R →+* S) : SNC R ⥤ SNC S where
  obj K := K.bc a
  map u := u.bc a

lemma ofMapsTo_bc (f : K.X ⟶ L.X) (h : K.D.MapsTo L.D f) (a : R →+* S) :
    (ofMapsTo f h).bc a = ofMapsTo (K := K.bc a) (L := L.bc a) (f.bc a) (h.bc a) := rfl


@[instance_reducible]
def prod (K L : SNC R) : SNC R where
  X := K.X.prod L.X
  proj := K.proj.prod L.proj
  D := K.D.prod L.D
  U := K.U.prod L.U
  j := K.j.prod L.j
  good := K.good.prod L.good

@[instance_reducible]
def prodFst (K L : SNC R) : K.prod L ⟶ K where
  outer := QP.prodFst _ _
  inner := QP.prodFst _ _
  comm := rfl

@[instance_reducible]
def prodSnd (K L : SNC R) : K.prod L ⟶ L where
  outer := QP.prodSnd _ _
  inner := QP.prodSnd _ _
  comm := rfl

@[instance_reducible]
def prodLift (u : M ⟶ K) (v : M ⟶ L) : M ⟶ K.prod L where
  outer := QP.prodLift u.outer v.outer
  inner := QP.prodLift u.inner v.inner
  comm := congrArg₂ QP.prodLift u.comm v.comm

@[simp]
lemma prodLift_fst (u : M ⟶ K) (v : M ⟶ L) : prodLift u v ≫ prodFst K L = u := rfl
@[simp]
lemma prodLift_snd (u : M ⟶ K) (v : M ⟶ L) : prodLift u v ≫ prodSnd K L = v := rfl

lemma prod_ext {u v : M ⟶ K.prod L}
    (h : u ≫ prodFst K L = v ≫ prodFst K L)
    (k : u ≫ prodSnd K L = v ≫ prodSnd K L) : u = v :=
  congrArg₂ prodLift h k


@[instance_reducible]
def Hom.prod (u : K ⟶ M) (v : L ⟶ N) : K.prod L ⟶ M.prod N :=
  prodLift (prodFst _ _ ≫ u) (prodSnd _ _ ≫ v)

@[instance_reducible]
def prodFunctor (R : Type) [CommRing R] : SNC R × SNC R ⥤ SNC R where
  obj p := p.1.prod p.2
  map f := f.1.prod f.2

@[instance_reducible]
def diagonal (K : SNC R) : K ⟶ K.prod K := prodLift (𝟙 K) (𝟙 K)

@[instance_reducible]
def prodIsLimit (K L : SNC R) :
    IsLimit (BinaryFan.mk (prodFst K L) (prodSnd K L)) :=
  BinaryFan.isLimitMk (fun s => prodLift s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h k => prod_ext h k)

lemma prod_bc (K L : SNC R) (a : R →+* S) :
    (K.prod L).bc a = (K.bc a).prod (L.bc a) := rfl

/-- Pure projective pair: no boundary. -/
@[instance_reducible]
def pure (X : QP R) (h : X.Proj) : SNC R :=
  ⟨X,h,Boundary.none X,X,𝟙 X,Boundary.complement_none X⟩

@[instance_reducible]
def toPure (h : X.Proj) (f : K.X ⟶ X) : K ⟶ pure X h :=
  ⟨f,K.j ≫ f,rfl⟩

@[instance_reducible]
def fromPure (h : X.Proj) (f : X ⟶ K.U) : pure X h ⟶ K :=
  ⟨f ≫ K.j,f,rfl⟩


@[instance_reducible]
def pureMap (h : X.Proj) (g : Y.Proj) (f : X ⟶ Y) : pure X h ⟶ pure Y g :=
  ⟨f,f,rfl⟩

@[instance_reducible]
def pureF (R : Type) [CommRing R] : SNC R ⥤ SNC R where
  obj K := pure K.X K.proj
  map u := pureMap _ _ u.outer

@[instance_reducible]
def toPureNat (R : Type) [CommRing R] : 𝟭 (SNC R) ⟶ pureF R where
  app K := toPure K.proj (𝟙 _)
  naturality _ _ _ := ext_outer rfl

@[instance_reducible]
def toPureEquiv (K : SNC R) (h : X.Proj) : (K.X ⟶ X) ≃ (K ⟶ pure X h) where
  toFun := toPure h
  invFun := Hom.outer
  left_inv _ := rfl
  right_inv _ := ext_outer rfl

@[instance_reducible]
def fromPureEquiv (K : SNC R) (h : X.Proj) : (X ⟶ K.U) ≃ (pure X h ⟶ K) where
  toFun := fromPure h
  invFun := Hom.inner
  left_inv _ := rfl
  right_inv _ := ext_inner rfl

@[instance_reducible]
def trivial (R : Type) [CommRing R] : SNC R := pure _ (QP.trivial_proj R)

@[instance_reducible]
def toTrivial (K : SNC R) : K ⟶ trivial R := toPure _ K.X.toTrivial

instance : Subsingleton (K ⟶ trivial R) := ⟨fun _ _ => ext_outer
  (@Subsingleton.elim (K.X ⟶ QP.trivial R) _ _ _)⟩

def trivialIsTerminal (R : Type) [CommRing R] : IsTerminal (trivial R) :=
  IsTerminal.ofUniqueHom toTrivial fun _ _ => Subsingleton.elim ..


@[instance_reducible]
def sub (K : SNC R) (s : Set K.D.I) : SNC R := (K.D.sub s).snc K.proj

@[instance_reducible]
def stratum (K : SNC R) (s : Set K.D.I) : SNC R :=
  (K.D.onStratum s).snc ((K.D.sub s).proj K.proj)

@[instance_reducible]
def toSub (K : SNC R) (s : Set K.D.I) : K ⟶ K.sub s where
  outer := 𝟙 _
  inner := ⟨(K.D.sub s).openSub.lift K.j.hom (fun x i => K.good.good x i.val)⟩
  comm := rfl

@[instance_reducible]
def stratumι (K : SNC R) (s : Set K.D.I) : K.stratum s ⟶ K.sub sᶜ where
  outer := K.D.stratumι s
  inner := (K.D.mapsTo_stratum s).away
  comm := rfl

abbrev Hom.Cartesian (u : K ⟶ L) : Prop :=
  QP.PB K.j u.inner u.outer L.j

lemma stratum_cartesian (K : SNC R) (s : Set K.D.I) : (K.stratumι s).Cartesian :=
  QP.PB.flip (K.D.interior_pb s)

@[instance_reducible]
def single (X : QP R) (h : X.Proj) (c : Cut X.space) (g : c.Regular) : SNC R :=
  ⟨X,h,Boundary.single c g,X.basic c,X.basicι c,X.basic_complement c g⟩

end SNC
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
