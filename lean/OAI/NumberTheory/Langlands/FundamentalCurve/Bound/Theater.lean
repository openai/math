module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Vessel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Labels
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.RingCompare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Side
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.LensBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Widen

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
The bounded category as theater (replete full subcategory)
in the full category. The objects occurring in the ambient determination
are themselves in this theater, so all arrows, isos and equations
can be read literally.
-/

open Functor Ambient

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} [IsSite D] {E : Display l} [IsSite E]
variable {C : Type 2} [Category.{1} C]

abbrev entry (s : Size) (p : D.Sh ⥤ C) := includeSheaf s D ⋙ p

abbrev theater (s : Size) (p : D.Sh ⥤ C) := (entry s p).essImage

variable {p : D.Sh ⥤ C} {q : E.Sh ⥤ C} (s : Size)

/-- Observe arrows out of bounded test realizations. -/
abbrev watch (S : Ambient.Tower p) := S.observe ⋙ restrict s D

def watchEntry (S : Ambient.Tower p) :
    𝟭 _ ≅ entry s p ⋙ watch s S :=
  asIso (adj s D).unit ≪≫ isoWhiskerLeft (includeSheaf s D)
    (isoWhiskerRight S.window (restrict s D))

/-- Equivalence of the theater with the bounded topos: observing
by the realizations of bounded tests. -/
theorem theater_equivalence [p.IsEquivalence] (S : Ambient.Tower p) :
    ((theater s p).ι ⋙ watch s S).IsEquivalence := by
  have : ((entry s p).toEssImage ⋙ (theater s p).ι ⋙ watch s S).IsEquivalence :=
    isEquivalence_of_iso (watchEntry s S)
  exact isEquivalence_of_comp_left (entry s p).toEssImage _

/-- Commutes with any given comparison extended along entries. -/
theorem theater_agree [p.IsEquivalence] (S : Ambient.Tower p) (T : Ambient.Tower q)
    {r : (small s D).Sh ⥤ (small s E).Sh} [r.IsEquivalence]
    (a : entry s p ≅ r ⋙ entry s q) :
    theater s p = theater s q ∧
    Nonempty ((theater s p).ι ⋙ watch s S ⋙ r ≅
      (theater s p).ι ⋙ watch s T) := by
  refine ⟨(essImage_eq_of_natIso a).trans (essImage_comp_of_essSurj ..),?_⟩
  have b : entry s p ⋙ watch s S ⋙ r ≅ entry s p ⋙ watch s T :=
    isoWhiskerRight (watchEntry s S).symm r ≪≫
      isoWhiskerLeft r (watchEntry s T) ≪≫ isoWhiskerRight a.symm (watch s T)
  exact ⟨((whiskeringLeft ..).obj (entry s p).toEssImage).preimageIso b⟩

theorem theater_test (S : Ambient.Tower p) (X : D.Test) (h : s.ok X.base) :
    theater s p (S.obj X) := by
  obtain ⟨L,_⟩ := exists_lens (.refl : (small s D).Sh ≌ _)
  let W := L.observe.obj (L.obj (cut X h))
  let A := (includeSheaf s D).obj W
  let i : p.obj A ≅ S.observe.inv.obj A :=
    S.observe.preimageIso ((S.window.app A).symm ≪≫
      (S.observe.asEquivalence.counitIso.app A).symm)
  exact ⟨W,⟨i ≪≫ ((realize L S.toLens).app (cut X h)).symm⟩⟩

/-- Observation at a sheafified presentation. -/
def watchLabel (S : Ambient.Tower p) :
    snip s ≅ presheafToSheaf D.J _ ⋙ p ⋙ watch s S :=
  (send s D).functor.pushforwardContinuousSheafificationCompatibility _ _ _ ≪≫
    isoWhiskerLeft _ (isoWhiskerRight S.window (restrict s D))

abbrev snippet (P : Presentation D) (X : (small s D).Test) (x : P.val (val X)) :
    SAt ((snip s).obj P.quot).obj X :=
  asec (toSheafify (small s D).J (narrow s P.quot)) X (Quotient.mk _ x)

lemma watch_label (S : Ambient.Tower p) (P : Presentation D) (X : (small s D).Test)
    (x : P.val (val X)) :
    asec ((watchLabel s S).hom.app P.quot).hom X (snippet s P X x) = S.atLabel P x :=
  let h := (send s D).functor.toSheafify_pullbackSheafificationCompatibility
    (Type 1) (small s D).J D.J P.quot
  congrArg (fun f : narrow s P.quot ⟶ ((restrict s D).obj P.sheaf).obj => S.into (X := val X) (A := P.sheaf)
    (asec f X (Quotient.mk _ x))) h

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites Functor Ambient Context

variable {k Z : Type} [Field k] [Group Z] {F : Frame k Z} [F.Vertical]
variable {C : Type 2} [Category.{1} C] {p : F.site.Sh ⥤ C} (s : Size)

theorem theater_stage (h : Steady s F) (sep) (c) :
    theater s p (p.obj (F.object sep c)) := by
  have := stage_iso sep c h
  exact ⟨(snip s).obj (F.space sep c).quot,⟨p.mapIso (@asIso _ _ _ _ _ this)⟩⟩

variable (S : Ambient.Tower p)

abbrev legPresentation (F : Frame k Z) (sep) := F.space sep (free Z 1)

/-- Stage agreement for legs. The same leg objects via the bounded test
category, represented by observing them by the bounded test realizations. -/
abbrev legIso sep :
    (snip s).obj (legPresentation F sep).quot ≅ (watch s S).obj (leg p sep) :=
  (watchLabel s S).app (legPresentation F sep).quot

theorem leg_label sep (X : (small s F.site).Test) (x : F.idx (val X) ⟶ free Z 1) :
    asec (legIso s S sep).hom.hom X (snippet s (legPresentation F sep) X (.up x)) =
      S.legPt sep x :=
  watch_label ..

theorem leg_quotient :
    (legIso s S false).hom ≫ (watch s S).map (quotient p) =
      (snip s).map (F.quotHom _).quotMap ≫ (legIso s S true).hom := by
  rw [quotient,Frame.objectQuot,Presentation.Hom.map_eq]
  exact ((watchLabel s S).hom.naturality _).symm

theorem leg_action sep (g : Z) :
    (legIso s S sep).hom ≫ (watch s S).map (action p sep g) =
      (snip s).map (F.subHom sep (shift _ g)).quotMap ≫ (legIso s S sep).hom := by
  change _ ≫ (watch s S).map (p.map (F.subHom sep _).map) = _
  rw [Presentation.Hom.map_eq]
  exact ((watchLabel s S).hom.naturality _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
Uniqueness of the affine and ring comparisons also on the actual
bounded category (restrict to **all** bounded affines).
-/

open Functor Ambient Scene Polynomial Opposite

variable {k l : Type} [Field k] [Field l] {s : Size}

theorem line_ok (hk : s.fits k) : s.ok (line k) :=
  (s.arrow s.nat hk).inj (f := fun p n => p.coeff n) (fun _ _ e => Polynomial.ext (congrFun e))

private lemma stiff [CharZero k] (hk : s.fits k)
    (c : ∀ A : Baff s k, A.obj.unop →+* A.obj.unop)
    (nat : ∀ {A B : Baff s k} (f : B.obj ⟶ A.obj) (x : A.obj.unop),
      c B (coeff f x) = coeff f (c A x)) {A : Baff s k} (x : A.obj.unop) :
    c A x = x := by
  let P : Baff s k := ⟨_,line_ok hk⟩
  let p : k[X] := c P X
  have eq (B : Baff s k) (b : B.obj.unop) : aeval b p = c B b := by
    have h := nat (A := P) (B := B) (CommAlgCat.ofHom (aeval b)).op X
    change c B (aeval b X) = aeval b p at h
    rw [aeval_X] at h; exact h.symm
  have h : p = X := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred,eval_X]
    exact (eq ⟨op (CommAlgCat.of k k),hk⟩ n).trans (map_natCast _ _)
  rw [← eq,h,aeval_X]

variable {C : Type 2} [Category.{1} C]

/-- Roll-cast as in FieldRead. -/
theorem match_unique [CharZero k] (hk : s.fits k)
    (F : Baff s k ⥤ C) (G : Baff s l ⥤ C) [G.Full] [G.Faithful] :
    Subsingleton (Σ e : Retag k l, F ≅ retag s e ⋙ G) := by
  let W := (whiskeringRight (Baff s k) _ _).obj G
  constructor
  rintro ⟨e,i⟩ ⟨e',j⟩
  obtain ⟨η,hη⟩ := W.map_surjective
    (show W.obj (retag s e) ⟶ W.obj (retag s e') from i.inv ≫ j.hom)
  have fix (A : Baff s k) (x : A.obj.unop) :
      (η.app A).hom.unop x = x := by
    refine stiff hk (fun B => (η.app B).hom.unop.hom.toRingHom) ?_ (A := A) x
    exact fun {A B} f z => congrArg (fun g => g.hom.unop z)
      (η.naturality (show B ⟶ A from ⟨f⟩)).symm
  obtain rfl : e = e' := by
    apply Retag.ext; ext x
    obtain ⟨y,h⟩ := e'.equiv.surjective (e.equiv x)
    let A : Baff s k := ⟨op (CommAlgCat.of k k),hk⟩
    have w : (η.app A).hom.unop (algebraMap k A.obj.unop y) = algebraMap k A.obj.unop x := by
      rw [← e'.algebraMap_eq,h,← e.algebraMap_eq]
      exact (η.app A).hom.unop.hom.commutes _
    have : y = x := (fix A y).symm.trans w
    rw [← h,this]
  have E : η = 𝟙 _ := by
    apply NatTrans.ext
    funext A
    ext : 1
    apply Quiver.Hom.unop_inj
    ext x
    exact fix A x
  rw [E,W.map_id] at hη
  have : i = j := Iso.ext ((cancel_epi i.inv).mp (i.inv_hom_id.trans hη))
  subst j
  rfl

variable {D : Display k} {E : Display l} [IsSite D] [IsSite E]
variable (S : Scene D C) (T : Scene E C) (B : ObjectProperty C)

/-- Structural ring map restricted to a full subcategory. -/
@[ext] structure Part where
  app {A : C} (h : B A) : S.Func A →+* T.Func A
  natural {A A' : C} (h : B A) (h' : B A') (f : A ⟶ A') (b) :
    app h (S.comap f b) = T.comap f (app h' b)

variable {S T B} {A : C}

def part (c : S.OMap T) (B : ObjectProperty C) : Part S T B where
  app _ := c.app _
  natural _ _ := c.natural

lemma Part.rigid [CharZero k] (hk : s.fits k)
    (b : ∀ P : Baff s k, B (S.aff.obj P.obj))
    (c : Part S S B) (h : B A) (x : S.Func A) :
    c.app h x = x := by
  let d (Q : Baff s k) : Q.obj.unop →+* Q.obj.unop :=
    (S.atPt (𝟙 (S.obj (S.low Q.obj)))).toRingHom.comp
      ((c.app (b Q)).comp (S.liftFunc (S.low Q.obj)).toRingHom)
  have read (Q : Baff s k) (z : Q.obj.unop) :
      S.liftFunc (S.low Q.obj) (d Q z) =
        c.app (b Q) (S.liftFunc (S.low Q.obj) z) := S.lift_val _
  have nat {Q P : Baff s k} (f : P.obj ⟶ Q.obj) (z : Q.obj.unop) :
      d P (coeff f z) = coeff f (d Q z) := by
    apply (S.lift_bij (S.low P.obj)).1
    have e := S.read_emit (X := S.low P.obj) f
    rw [← e,read]
    erw [← S.comap_lift, ← S.comap_lift,read,c.natural _ (b Q)]
    rfl
  obtain ⟨f,rfl⟩ := S.represent_bij.2 x
  change c.app h (S.comap f (S.liftFunc _ X)) = _
  erw [c.natural _ (b ⟨_,line_ok hk⟩),← read,stiff hk d @nat]
  rfl

theorem part_unique [CharZero k] (hk : s.fits k)
    (b : ∀ P : Baff s k, B (S.aff.obj P.obj))
    (d : T.OMap S) (hd : ∀ A : C, Function.Injective (d.app A)) :
    Subsingleton (Part S T B) := by
  have pair (c : Part S T B) {A} (h : B A) (x : S.Func A) :
      d.app A (c.app h x) = x := by
    refine Part.rigid hk b ⟨fun {X} h => (d.app X).comp (c.app h), ?_⟩ h x
    intro _ _ _ h' f y
    rw [RingHom.comp_apply,RingHom.comp_apply,c.natural _ h',d.natural]
  exact ⟨fun c c' => by
    apply Part.ext; funext A h; apply RingHom.ext; intro x
    exact hd A ((pair c h x).trans (pair c' h x).symm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
