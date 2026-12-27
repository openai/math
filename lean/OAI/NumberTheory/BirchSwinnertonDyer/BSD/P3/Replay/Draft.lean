module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Recover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CochainAb

/-!
# The H⁰ section data used for recovery

`Ports`: meromorphic, Laurent (local coefficients), and
expansion. We use H⁰ of the complexes. For any index over
the place diagram, this determines H⁰ input on finite banners.
For clarity, the definitions themselves will be independent of
comparison, so give functions just of this section data.

First we set up a two-variable "draft", for data of a functor.
A proof that the data make a functor lets us "print" the draft
with that proof, a functor determined only by the draft data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

section
variable {J A D : Type*} [Category* J] [Category* A] [Category* D]
  [Preadditive A] [Preadditive D]

/-- Object and arrow assignments of a prospective functor. -/
structure Draft (A J D : Type*) [Category* A] [Category* J] [Category* D] where
  obj (M : A) (j : J) : D
  point (M : A) {i j : J} (f : i ⟶ j) : obj M i ⟶ obj M j
  coeff {M N : A} (u : M ⟶ N) (i : J) : obj M i ⟶ obj N i

namespace Draft


structure Lawful (d : Draft A J D) : Prop where
  pid (M i) : d.point M (𝟙 i) = 𝟙 _
  pcomp (M) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    d.point M (f ≫ g) = d.point M f ≫ d.point M g
  cid (M i) : d.coeff (𝟙 M) i = 𝟙 _
  ccomp {M N P} (u : M ⟶ N) (v : N ⟶ P) (i) :
    d.coeff (u ≫ v) i = d.coeff u i ≫ d.coeff v i
  add {M N} (u v : M ⟶ N) (i) :
    d.coeff (u + v) i = d.coeff u i + d.coeff v i
  nat {M N} (u : M ⟶ N) {i j} (f : i ⟶ j) :
    d.point M f ≫ d.coeff u j = d.coeff u i ≫ d.point N f

def print (d : Draft A J D) (h : d.Lawful) : A ⥤ J ⥤ D where
  obj M := {
    obj := d.obj M
    map := d.point M
    map_id := h.pid M
    map_comp := h.pcomp M
  }
  map u := {
    app := d.coeff u
    naturality _ _ f := h.nat u f
  }
  map_id M := NatTrans.ext (funext <| h.cid M)
  map_comp u v := NatTrans.ext (funext <| h.ccomp u v)

instance (d : Draft A J D) (h : d.Lawful) : (d.print h).Additive :=
  ⟨fun {_ _ u v} ↦ NatTrans.ext (funext <| h.add u v)⟩


/-- Comparison. -/
structure Relay (d : Draft A J D) (F : A ⥤ J ⥤ D) where
  α (M : A) (i : J) : (F.obj M).obj i ≅ d.obj M i
  pt (M : A) {i j} (f : i ⟶ j) :
    (α M i).hom ≫ d.point M f = (F.obj M).map f ≫ (α M j).hom
  cf {M N} (u : M ⟶ N) (i : J) :
    (α M i).hom ≫ d.coeff u i = (F.map u).app i ≫ (α N i).hom

attribute [reassoc] Relay.pt Relay.cf

variable {d : Draft A J D} {F : A ⥤ J ⥤ D}

lemma Relay.law [F.Additive] (s : Relay d F) : d.Lawful where
  pid M i := by rw [← cancel_epi (s.α M i).hom, s.pt]; simp
  pcomp M {i _ _} _ _ := by
    rw [← cancel_epi (s.α M i).hom, s.pt, s.pt_assoc, s.pt, Functor.map_comp, Category.assoc]
  cid M i := by rw [← cancel_epi (s.α M i).hom, s.cf]; simp
  ccomp {M _ _} _ _ i := by
    rw [← cancel_epi (s.α M i).hom, s.cf, s.cf_assoc, s.cf, F.map_comp,
        NatTrans.comp_app, Category.assoc]
  add {M _} _ _ i := by
    rw [← cancel_epi (s.α M i).hom, Preadditive.comp_add, s.cf, s.cf, s.cf,
        F.map_add, ← Preadditive.add_comp]
    rfl
  nat {M _} u {i _} _ := by
    rw [← cancel_epi (s.α M i).hom, s.pt_assoc, s.cf, s.cf_assoc, s.pt,
        (F.map u).naturality_assoc]


def Relay.iso (s : Relay d F) (h : d.Lawful) : F ≅ d.print h :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (s.α M) (fun f ↦ (s.pt M f).symm))
    (fun u ↦ NatTrans.ext (funext fun i ↦ (s.cf u i).symm))

end Draft
end

open BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {J : Type*} [Category* J]
  {D : Type*} [Category* D]

open BSD.P3.Raw (FRep)

abbrev Here (v : SPlace K S) := GalAbs ((v : Place K).Completion)

variable (S) in
/-- Replay input ports on H⁰. -/
structure Ports (r : Ref K) (D : Type*) [Category* D] where
  mero : FRep (GalS K S) ⥤ D
  laur (v : SPlace K S) : FRep (Here v) ⥤ D
  expand (v : SPlace K S) (N) : mero.obj N ⟶ (laur v).obj (N.res (GalS.loc S r v))

variable {r : Ref K} {a b : Arms K S}

namespace Ports
variable (P : Ports S r D)

def take : (a : Arms K S) → FRep (groupAt a) ⥤ D
  | .star => P.mero
  | .place v => P.laur v

def shift (f : a ⟶ b) (N : FRep (groupAt a)) :
    (P.take a).obj N ⟶ (P.take b).obj (N.res (placeMap r f)) :=
  match a,b,f,N with
  | _,_, .id _, _ => 𝟙 _
  | _,_, .loc v,N => P.expand v N


abbrev Banners (r : Ref K) (R : Type) [CommRing R] (p : J ⥤ Arms K S) :=
  Short ((world S r).reindex p) R S

variable {p : J ⥤ Arms K S}

/-- Local label of a banner vertex, forgetting coefficients to ℤ. -/
def label (M : Banners r R p) (i : J) : FRep (groupAt (p.obj i)) :=
  ⟨(M.obj i).ab, M.finite i, M.disc i⟩

def labelMap (M : Banners r R p) {i j} (f : i ⟶ j) :
    (label M i).res (placeMap r (p.map f)) ⟶ label M j :=
  ⟨(M.map f).ab⟩

def labelCoeff {M N : Banners r R p} (u : M ⟶ N) (i : J) :
    label M i ⟶ label N i :=
  ⟨(u.app i).ab⟩

variable (R p) in
/-- Section H⁰ to be used in the recovery model. -/
def draft : Draft (Banners r R p) J D where
  obj M i := (P.take _).obj (label M i)
  point M {i j} f := P.shift (p.map f) (label M i) ≫ (P.take (p.obj j)).map (labelMap M f)
  coeff u i := (P.take _).map (labelCoeff u i)

end Ports

structure Conductor (P : Ports S r D) (W : Modules ℤ ⥤ D) where
  m (N : FRep (GalS K S)) : W.obj (N.obj.H 0) ⟶ P.mero.obj N
  l (v : SPlace K S) (N : FRep (Here v)) : W.obj (N.obj.H 0) ⟶ (P.laur v).obj N
  mero (N) (h : Admissible S N.obj) : IsIso (m N)
  laur (v N) (h : Admissible S N.obj) : IsIso (l v N)

  m_nat {N N'} (u : N ⟶ N') :
    m N ≫ P.mero.map u = W.map (u.hom.H 0) ≫ m N'
  l_nat (v) {N N'} (u : N ⟶ N') :
    l v N ≫ (P.laur v).map u = W.map (u.hom.H 0) ≫ l v N'
  shift (v : SPlace K S) (N) :
    m N ≫ P.expand v N = W.map (N.obj.restH (GalS.loc S r v) 0) ≫ l v (N.res (GalS.loc S r v))

abbrev through (R : Type) [CommRing R] (W : Modules ℤ ⥤ D) : Modules R ⥤ D :=
  forgetAb R ⋙ W

variable {P : Ports S r D} {W : Modules ℤ ⥤ D}

namespace Conductor
variable (c : Conductor P W)

def α : (a : Arms K S) → (N : FRep (groupAt a)) →
    (W.obj (N.obj.H 0) ⟶ (P.take a).obj N)
  | .star, N => c.m N
  | .place v, N => c.l v N

lemma iso (N : FRep (groupAt a)) (h : Admissible S N.obj) : IsIso (c.α a N) := by
  cases a
  · exact c.mero N h
  · exact c.laur _ N h

@[reassoc]
lemma α_nat {N N' : FRep (groupAt a)} (u : N ⟶ N') :
    c.α a N ≫ (P.take a).map u = W.map (u.hom.H 0) ≫ c.α a N' := by
  cases a
  · exact c.m_nat u
  · exact c.l_nat _ u


@[reassoc]
lemma α_shift (f : a ⟶ b) (N : FRep (groupAt a)) :
    c.α a N ≫ P.shift f N =
      W.map (N.obj.restH (placeMap r f) 0) ≫ c.α b (N.res (placeMap r f)) := by
  cases f
  · change c.α a N ≫ 𝟙 _ = W.map (homologyMap (CRep.map (.id _) (𝟙 N.obj)) 0) ≫ c.α a N
    rw [CRep.map_id, homologyMap_id, W.map_id, Category.id_comp, Category.comp_id]
  · exact c.shift _ N

lemma α_shift_map (f : a ⟶ b) {N : FRep (groupAt a)} {N' : FRep (groupAt b)}
    (u : N.res (placeMap r f) ⟶ N') :
    c.α a N ≫ P.shift f N ≫ (P.take b).map u =
      W.map (CRep.mapH (placeMap r f) u.hom 0) ≫ c.α b N' := by
  rw [α_shift_assoc, α_nat, ← W.map_comp_assoc]
  congr 2
  exact (homologyMap_comp ..).symm.trans
    (congrArg (homologyMap · 0) (CRep.rest_map _ u.hom))


section
variable {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']
  {M : CRep R G} {M' : CRep R G'} (φ : G' →ₜ* G) (f : M.res φ ⟶ M')

lemma square {X X' : D} {u : W.obj (M.ab.H 0) ⟶ X} {u' : W.obj (M'.ab.H 0) ⟶ X'} {x : X ⟶ X'}
    (hx : u ≫ x = W.map (CRep.mapH φ f.ab 0) ≫ u') :
    (W.map (M.HAb 0).inv ≫ u) ≫ x =
      W.map ((forgetAb R).map (CRep.mapH φ f 0)) ≫ W.map (M'.HAb 0).inv ≫ u' := by
  have h : CRep.mapH φ f.ab 0 ≫ (M'.HAb 0).hom =
      (M.HAb 0).hom ≫ (forgetAb R).map (CRep.mapH φ f 0) :=
    CRep.forgetHIso_naturality _ _ _ _ _
      (BSD.Common.Nonneg.hom_ext CRep.cochains_isZero_neg (fun _ ↦ rfl))
  rw [Category.assoc, hx, ← W.map_comp_assoc, ← W.map_comp_assoc]
  congr 2
  rw [← cancel_mono (M'.HAb 0).hom, Category.assoc, h, (M.HAb 0).inv_hom_id_assoc,
      Category.assoc, (M'.HAb 0).inv_hom_id, Category.comp_id]

end


open Ports
variable (R) (p : J ⥤ Arms K S)

variable (r) in
abbrev vertexwise : Banners r R p ⥤ J ⥤ Modules R :=
  Banner.cochainsFun _ _ _ ⋙ post J (homologyFunctor _ _ 0)

variable (r) in
def vertexwiseIso :
    (((world S r).reindex p).C R (some S)).H ≅ vertexwise R r p :=
  Functor.isoWhiskerLeft (((world S r).reindex p).C R (some S)).F (splitH 0)

def relay : Draft.Relay (P.draft R p) (vertexwise R r p ⋙ post J (through R W)) where
  α M i :=
    W.mapIso (M.obj i |>.HAb 0).symm ≪≫ @asIso _ _ _ _ _ (c.iso (label M i) (M.adm i))
  pt M {_ _} f := square _ (M.map f) (c.α_shift_map (p.map f) (labelMap M f))
  cf u i := square (M := _) (.id _) (u.app i) (c.α_nat (labelCoeff u i))


variable [Preadditive D]
include c

lemma law [W.Additive] : (P.draft R p).Lawful :=
  (c.relay R p).law

lemma compare (h : (P.draft R p).Lawful) :
    Nonempty ((((world S r).reindex p).C R (some S)).H ⋙ post J (through R W) ≅
      (P.draft R p).print h) :=
  ⟨Functor.isoWhiskerRight (vertexwiseIso R r p) _ ≪≫ (c.relay R p).iso h⟩

end Conductor
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
