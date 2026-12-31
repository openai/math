module

import Mathlib.Algebra.FreeAlgebra.Cardinality
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover
public import Mathlib.SetTheory.Cardinal.Regular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Adjunction.Triple

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Cardinal Function

/-- A size cutoff on the coefficient rings. We assume strong limit,
not regularity. Includes all rings (small universe). -/
structure Size where
  fits : Type → Prop
  down {X Y} : #X ≤ #Y → fits Y → fits X
  nat : fits ℕ
  prod {X Y} : fits X → fits Y → fits (X × Y)
  sum {X Y} : fits X → fits Y → fits (X ⊕ Y)
  pow {X} : fits X → fits (Set X)

namespace Size

def all : Size where
  fits _ := True
  down _ _ := trivial
  nat := trivial
  prod _ _ := trivial
  sum _ _ := trivial
  pow _ := trivial

def below (κ : Cardinal) (h : κ.IsStrongLimit) (hu : ℵ₀ < κ) : Size where
  fits X := #X < κ
  down h g := h.trans_lt g
  nat := by simpa
  prod p q := by rw [mk_prod]; simpa using mul_lt_of_lt hu.le p q
  sum p q := by rw [mk_sum]; simpa using add_lt_of_lt hu.le p q
  pow p := by rw [mk_set]; exact h.isStrongPrelimit p

variable {X Y : Type} {s : Size}

lemma fits.inj (h : s.fits Y) {f : X → Y} (hf : Injective f) : s.fits X :=
  s.down (mk_le_of_injective hf) h

lemma fits.surj (h : s.fits X) {f : X → Y} (hf : Surjective f) : s.fits Y :=
  s.down (mk_le_of_surjective hf) h

lemma countable (s : Size) (X : Type) [Countable X] : s.fits X :=
  let ⟨_,i⟩ := Countable.exists_injective_nat X
  s.nat.inj i

lemma arrow (s : Size) (h : s.fits X) (g : s.fits Y) : s.fits (X → Y) := by
  refine (s.pow (s.prod h g)).inj (f := fun f => {p | f p.1 = p.2}) ?_
  intro a b e
  exact funext (fun x => (Set.ext_iff.mp e (x,b x)).mpr rfl)

lemma fits.sub (h : s.fits X) {p : X → Prop} : s.fits (Subtype p) :=
  h.inj Subtype.val_injective

variable {k : Type} [CommRing k]

abbrev ok (s : Size) (A : Aff k) : Prop := s.fits A.unop

lemma iso {A B : Aff k} (e : A ≅ B) (h : s.ok A) : s.ok B := by
  apply h.inj (f := coeff e.hom)
  have w := congrArg Quiver.Hom.unop e.inv_hom_id
  exact LeftInverse.injective (g := coeff e.inv)
    (fun x => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom w) x)

lemma basic {ι : Type*} {A : Aff k} {B : ι → Aff k} {p : ∀ i, B i ⟶ A}
    (h : s.ok A) (g : AffBasic p) (i : ι) : s.ok (B i) := by
  let := (coeff (p i)).toRingHom.toAlgebra
  rcases g with ⟨a,_,g⟩ | ⟨_,g⟩
  · have : IsLocalization (Submonoid.powers (a i)) (B i).unop := g i
    exact (s.prod h h.sub).surj (IsLocalization.mk'_surjective (Submonoid.powers (a i)))
  · obtain ⟨n,⟨b⟩⟩ := g i
    exact (s.arrow (s.countable _) h).inj b.equivFun.injective

lemma sup (s : Size) {Z : Type} (h : s.fits X) (g : s.fits Y)
    (m : #Z ≤ #X ⊔ #Y ⊔ ℵ₀) : s.fits Z := by
  rcases le_sup_iff.mp m with e|e
  · rcases le_sup_iff.mp e with e|e
    · exact s.down e h
    · exact s.down e g
  · exact s.down (by simpa) s.nat

lemma adjoin (s : Size) {B : Type} [Semiring B] [Algebra k B]
    {u : Set B} (h : s.fits k) (g : s.fits u) :
    s.fits (Algebra.adjoin k u) :=
  s.sup h g (Algebra.cardinalMk_adjoin_le k _)

lemma union (s : Size) {u v : Set X} (h : s.fits u) (g : s.fits v) :
    s.fits ↑(u ∪ v) :=
  (s.sum h g).surj (f := Sum.elim
    (Set.inclusion Set.subset_union_left) (Set.inclusion Set.subset_union_right))
    (by rintro ⟨x,hx|hx⟩; exact ⟨.inl ⟨_,hx⟩, rfl⟩; exact ⟨.inr ⟨_,hx⟩, rfl⟩)

lemma fits.image {u : Set X} (h : s.fits u) (f : X → Y) : s.fits ↑(f '' u) :=
  h.surj (f := Set.imageFactorization f u) (by
    rintro ⟨_,x,h,rfl⟩; exact ⟨⟨x,h⟩,rfl⟩)

lemma fits.range (h : s.fits X) (f : X → Y) : s.fits (Set.range f) :=
  h.surj (f := Set.rangeFactorization f) Set.rangeFactorization_surjective

lemma pair {A B P : Aff k} (hk : s.fits k)
    (ha : s.ok A) (hb : s.ok B) (a : P ⟶ A) (b : P ⟶ B) :
    ∃ (C : Aff k) (e : P ⟶ C) (a' : C ⟶ A) (b' : C ⟶ B),
      s.ok C ∧ Injective (coeff e) ∧ e ≫ a' = a ∧ e ≫ b' = b := by
  let C := Algebra.adjoin k (Set.range (coeff a) ∪ Set.range (coeff b))
  have h : s.fits C :=
    s.adjoin hk (s.union (ha.range _) (hb.range _))
  refine ⟨_, (CommAlgCat.ofHom C.val).op, (CommAlgCat.ofHom
    ((coeff a).codRestrict C (fun x => Algebra.subset_adjoin (.inl ⟨x,rfl⟩)))).op,
    (CommAlgCat.ofHom ((coeff b).codRestrict C (fun x =>
      Algebra.subset_adjoin (.inr ⟨x,rfl⟩)))).op, h, Subtype.val_injective, rfl, rfl⟩

lemma epi {P C : Aff k} {e : P ⟶ C} (h : Injective (coeff e)) : Epi e where
  left_cancellation a b w := by
    apply Quiver.Hom.unop_inj
    ext x
    exact h (DFunLike.congr_fun (congrArg coeff w) x)

lemma pullback {A B P Z : Aff k} (hk : s.fits k)
    (ha : s.ok A) (hb : s.ok B) {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (h : IsPullback a b f g) : s.ok P := by
  obtain ⟨C,e,a',b',ok,i,ea,eb⟩ := pair hk ha hb a b
  have := epi i
  obtain ⟨j,hj,hj'⟩ := h.exists_lift a' b' (by
    rw [← cancel_epi e, ← Category.assoc, ← Category.assoc, ea, eb, h.w])
  have u : e ≫ j = 𝟙 _ := h.hom_ext (by simp [hj,ea]) (by simp [hj',eb])
  exact ok.surj (f := coeff e)
    (fun x => ⟨coeff j x, DFunLike.congr_fun (congrArg coeff u) x⟩)

end Size
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
The bounded site. Its topology is the usual one generated by basics. It is
not literally an `IsSite`, since arbitrary flat maps from large affines
cannot lift. We prove continuity and cocontinuity of inclusion directly,
by observing that the BasicCovers correspond.
-/

variable {k : Type} [CommRing k]

abbrev small (s : Size) (D : Display k) :=
  Ambient.Full.sub (fun X : D.Test => s.ok X.base)

abbrev send (s : Size) (D : Display k) : DisplayMap (small s D) D :=
  Ambient.Full.incl _

variable {s : Size} {D : Display k}

abbrev val (X : (small s D).Test) := (send s D).obj X
abbrev valMap {X Y : (small s D).Test} (f : X ⟶ Y) : val X ⟶ val Y := f
abbrev cut (X : D.Test) (h : s.ok X.base) : (small s D).Test :=
  ⟨_,X.data,h⟩

def submap (s : Size) {E : Display k} (F : DisplayMap D E) :
    DisplayMap (small s D) (small s E) :=
  Ambient.Full.into _ ((send s D).comp F) fun X => X.data.property

instance : (send s D).functor.Full where
  map_surjective f := ⟨f,rfl⟩

instance : (send s D).functor.Faithful where
  map_injective h := h

variable {X Y : (small s D).Test}

def basic (c : BasicCover (val X)) : BasicCover X where
  ι := c.ι
  Y i := cut (c.Y i) (Size.basic X.data.property c.basic i)
  f := c.f
  cartesian i := Ambient.Full.cartesian (c.cartesian i)
  basic := c.basic

variable [IsSite D]

instance : IsSiteMap (send s D) where
  cartesian {X Y f} hp hf := by
    obtain ⟨z,g,hg,e⟩ := IsSite.hasLift (val Y) _ hp
    let Z := cut (D := D) ⟨_,z⟩ X.data.property
    let j : Z ⟶ Y := g
    have hj : Cartesian j := Ambient.Full.cartesian hg
    let i := hf.iso hj (.refl _) (by simp; exact e.symm)
    have : IsIso ((send s D).map i.hom) := (send s D).functor.map_isIso i.hom
    have q := (Cartesian.of_iso ((send s D).map i.hom)).comp
      (show Cartesian ((send s D).map j) from hg)
    rwa [← DisplayMap.map_comp, Cartesian.iso_fac] at q

lemma isSheaf_basic (F : (small s D).Psh) :
    Presheaf.IsSheaf (small s D).J F ↔
      ∀ ⦃X : (small s D).Test⦄ (c : BasicCover X), Glues F c.f := by
  refine ⟨fun h _ c => c.covering.glues h, fun h => ?_⟩
  rw [isSheaf_iff_isSheaf_of_type, Display.J, Precoverage.isSheaf_toGrothendieck_iff]
  rintro X Y g _ ⟨c, rfl⟩
  let d := c.map (send s D)
  let p : BasicCover Y := basic (d.pull (valMap g))
  let snd (i : c.ι) : p.Y i ⟶ c.Y i := d.snd (valMap g) i
  have w (i) : IsPullback (p.f i) (snd i) g (c.f i) := by
    apply IsPullback.of_map (send s D).functor
    exact (d.square (valMap g) i).w
    exact d.square (valMap g) i
  change Presieve.IsSheafFor F ((Sieve.ofArrows c.Y c.f).pullback g).arrows
  erw [← Sieve.ofArrows_eq_pullback_of_isPullback _ w]
  exact (Presieve.isSheafFor_iff_generate _).mp
    ((Presieve.isSheafFor_arrows_iff _ _).mpr (h p))

instance : (send s D).functor.IsContinuous (small s D).J D.J where
  op_comp_isSheaf_of_types G := by
    rw [← isSheaf_iff_isSheaf_of_type, isSheaf_basic]
    intro X c x hx
    let d := c.map (send s D)
    refine d.covering.glues G.property x ?_
    apply Matching.of_squares
    intro i j
    have sq := d.square (d.f i) j
    exact ⟨_,_,_,sq, hx i j ((basic (X := c.Y i) (d.pull (d.f i))).Y j) _ _ sq.w⟩

omit [IsSite D] in
private lemma pull {Z : D.Test} {R : Sieve Z} (h : Built R) (hz : s.ok Z.base) :
    R.functorPullback (X := cut Z hz) (send s D).functor ∈ (small s D).J _ := by
  induction h with
  | leaf e =>
    exact Built.mem (.leaf e)
  | node c _ ih =>
    let d := basic (X := cut _ hz) c
    exact d.covering.trans fun i => ih i (d.Y i).data.property

instance : (send s D).functor.IsCocontinuous (small s D).J D.J :=
  ⟨fun {X} _ h => pull (Built.of_mem h) X.data.property⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A local assertion at a small test holds along a bounded VCover. -/
lemma cover {X : D.Test} (hx : s.ok X.base)
    {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (h : Locally X P) :
    ∃ c : VCover X, ∀ i, s.ok (c.Y i).base ∧ P (c.f i) := by
  have u := h.induction (fun Y f => s.ok Y.base → ∃ c : VCover Y,
    ∀ i, s.ok (c.Y i).base ∧ P (c.f i ≫ f))
    (fun Y f _ hf hy => ⟨.id Y, fun _ => ⟨hy, by change P (𝟙 _ ≫ _); simpa⟩⟩)
    (fun Y f _ c ih hy => by
      choose d hd using fun i => ih i (Size.basic hy c.basic i)
      refine ⟨c.vcover.bind d, fun ⟨i,j⟩ => ⟨(hd i j).1,?_⟩⟩
      change P (((d i).f j ≫ c.f i) ≫ _)
      rw [Category.assoc]
      exact (hd i j).2)
  simpa only [Category.comp_id] using u hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Limits

variable {k : Type} [CommRing k] (s : Size) (D : Display k)

/-- Concrete refinement criterion. -/
class Refines : Prop where
  hit (X : D.Test) : ∃ (A : D.Test) (_ : X ⟶ A), s.ok A.base
  pair {X A B : D.Test} (a : X ⟶ A) (b : X ⟶ B) :
    s.ok A.base → s.ok B.base →
      ∃ (C : D.Test) (e : X ⟶ C) (p : C ⟶ A) (q : C ⟶ B),
        s.ok C.base ∧ e ≫ p = a ∧ e ≫ q = b
  eq {X A B : D.Test} (a : X ⟶ A) (f g : A ⟶ B) :
    s.ok A.base → s.ok B.base → a ≫ f = a ≫ g →
      ∃ (C : D.Test) (e : X ⟶ C) (p : C ⟶ A),
        s.ok C.base ∧ e ≫ p = a ∧ p ≫ f = p ≫ g

instance [Refines s D] : RepresentablyFlat (send s D).functor where
  cofiltered X := by
    let into (A : D.Test) (a : X ⟶ A) (h : s.ok A.base) :
        StructuredArrow X (send s D).functor :=
      .mk (show X ⟶ (send s D).functor.obj (cut A h) from a)
    exact {
      nonempty := by
        obtain ⟨A,a,h⟩ := Refines.hit (s := s) X
        exact ⟨into A a h⟩
      cone_objs A B := by
        obtain ⟨_,e,p,q,h,he,he'⟩ :=
          Refines.pair A.hom B.hom A.right.data.property B.right.data.property
        exact ⟨into _ e h, StructuredArrow.homMk p he, StructuredArrow.homMk q he', trivial⟩
      cone_maps {A B} f g := by
        obtain ⟨_,e,p,h,he,w⟩ := Refines.eq A.hom _ _
          A.right.data.property B.right.data.property
          ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)
        exact ⟨into _ e h, StructuredArrow.homMk p he, StructuredArrow.hom_ext _ _ w⟩
    }

variable [IsSite D]

/-- The inclusion of the small-test topos. -/
def includeSheaf : (small s D).Sh ⥤ D.Sh :=
  (send s D).functor.sheafPullback _ _ _

instance [Refines s D] : PreservesFiniteLimits (includeSheaf s D) := by
  unfold includeSheaf
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

/-- Plain restriction. -/
abbrev restrict : D.Sh ⥤ (small s D).Sh :=
  (send s D).functor.sheafPushforwardContinuous _ _ _

def adj : includeSheaf s D ⊣ restrict s D :=
  (send s D).functor.sheafAdjunctionContinuous _ _ _

instance : (includeSheaf s D).IsLeftAdjoint := (adj s D).isLeftAdjoint

instance : (restrict s D).IsLeftAdjoint :=
  ((send s D).functor.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint

instance : (restrict s D).IsRightAdjoint := (adj s D).isRightAdjoint

private def fullyFaithful : (includeSheaf s D).FullyFaithful := by
  let b := (send s D).functor.sheafAdjunctionCocontinuous (Type 1) (small s D).J D.J
  let t : Adjunction.Triple _ _ _ := ⟨adj s D,b⟩
  have inst : IsIso b.counit := by
    suffices ∀ X, IsIso (b.counit.app X) from NatIso.isIso_of_isIso_app _
    intro X
    suffices IsIso ((sheafToPresheaf _ _).map (b.counit.app X)) from
       isIso_of_reflects_iso (b.counit.app X) (sheafToPresheaf _ _)
    change IsIso (((send s D).functor.sheafAdjunctionCocontinuous
      (Type 1) (small s D).J D.J).counit.app X).hom
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
    exact inferInstanceAs (IsIso (((send s D).functor.op.ranAdjunction (Type 1)).counit.app X.obj))
  exact t.fullyFaithfulEquiv.symm b.fullyFaithfulROfIsIsoCounit

instance : (includeSheaf s D).Full := (fullyFaithful s D).full
instance : (includeSheaf s D).Faithful := (fullyFaithful s D).faithful

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-- Comparison of small-site topoi extends to an equivalence of large-site
topoi along the inclusions. -/
def Extends {k l : Type} [CommRing k] [CommRing l]
    {D : Display k} {E : Display l} [IsSite D] [IsSite E] {s t : Size}
    (p : (small s D).Sh ⥤ (small t E).Sh) : Prop :=
  ∃ q : D.Sh ⥤ E.Sh, q.IsEquivalence ∧
    Nonempty (includeSheaf s D ⋙ q ≅ p ⋙ includeSheaf t E)

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
