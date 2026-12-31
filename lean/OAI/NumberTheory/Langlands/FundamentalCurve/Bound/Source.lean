module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Extension
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Rigidity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Widen
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.Intrinsic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.LensBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens.LensRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.ProbeBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.SceneButtons
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.SceneCart
import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Shrine

/-!
Any bounded comparison lifts given floors and refinements.
Here we assemble the proofs: bounded affine recognition via Shrine,
rigidity across presentations, and the promotion to an instance of
our extension principle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Ambient Function Limits

variable {k : Type} [Field k] {s : Size} {D : Display k}
variable {C E : Type 2} [Category.{1} C] [Category.{1} E]
variable (L : Lens (small s D) C) (S : Scene D E)
variable {A B : (small s D).Test}

/-- Realization of bounded affine (empty context) objects. -/
def aff : Baff s k ⥤ C where
  obj P := L.obj (cut (S.low P.obj) P.property)
  map f := L.map (S.lowest.map f.hom)
  map_id P := (congrArg (fun f => L.map (X := cut (S.low _) P.property)
    (Y := cut (S.low _) P.property) f) (S.lowest.map_id P.obj)).trans (L.map_id _)
  map_comp := by
    intro P Q R f g
    erw [← L.map_comp]
    apply congrArg
    exact S.lowest.map_comp _ _

variable [IsSite D]

abbrev into := widen L S.toLens

abbrev showTest (A : (small s D).Test) : S.obj (val A) ≅ (into L S).obj (L.obj A) :=
  (realize L S.toLens).app A

abbrev showAff (P : Baff s k) : S.aff.obj P.obj ≅ (into L S).obj ((aff L S).obj P) :=
  showTest L S (cut (S.low _) P.property)

def showAffIso : emb ⋙ S.aff ≅ aff L S ⋙ into L S :=
  NatIso.ofComponents (showAff L S)
    (fun {P Q} f => (realize L S.toLens).hom.naturality
      (show cut (S.low _) P.property ⟶ cut (S.low _) Q.property from S.lowest.map f.hom))

private lemma separate {X : Type} {ι : Type*} {Y : ι → Type}
    (f : ∀ i, X → Y i) (h : ∀ i, s.fits (Y i)) (u : Finset ι) :
    ∃ (Z : Type) (g : X → Z), s.fits Z ∧ ∀ x y, g x = g y → ∀ i ∈ u, f i x = f i y := by
  classical
  induction u using Finset.induction with
  | empty => exact ⟨ℕ,fun _ => 0,s.nat,by simp⟩
  | @insert i u _ ih =>
    obtain ⟨_,g,b,c⟩ := ih
    refine ⟨_,fun x => (f i x,g x),s.prod (h i) b,fun x y e j m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · exact congrArg Prod.fst e
    · exact c x y (congrArg Prod.snd e) j m

open Polynomial in
private lemma fits [HasFiniteLimits E] {X : C} (h : Tight ((into L S).obj X))
    {P} (a : (into L S).obj X ⟶ S.aff.obj P) (ha : Envelope S.aff a) :
    s.ok P := by
  let H := op (CommAlgCat.of k (Polynomial k))
  let f (x : P.unop) : P ⟶ H := (CommAlgCat.ofHom (aeval x)).op
  let z (x : P.unop) := a ≫ S.aff.map (f x)
  let r := roofMap (into L S) (L.probes X)
  obtain ⟨u,d⟩ := h r
  choose g e using fun (i : r.I) x => (S.bij (X := val i.1) (U := H)).2
    ((showTest L S i.1).hom ≫ r.p i ≫ z x)
  obtain ⟨_,q,b,c⟩ := separate (s := s) (fun i x => coeff (g i x) Polynomial.X)
    (fun i => i.1.data.property) u
  refine b.inj (f := q) (fun x y w => ?_)
  have zz : z x = z y := d (fun i m => by
    have eg : g i x = g i y := by
      have t : (g i x).unop.hom = (g i y).unop.hom := algHom_ext (c x y w i m)
      apply Quiver.Hom.unop_inj
      exact ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun t)
    have v := (e i x).symm.trans ((congrArg _ eg).trans (e i y))
    exact (cancel_epi (showTest L S i.1).hom).mp v)
  have t : f x = f y := S.ff.1 ((ha.plain H).1 zz)
  have : aeval x Polynomial.X = aeval y Polynomial.X :=
    congrArg (fun p => coeff p Polynomial.X) t
  simpa using this

section
variable [IsAlgClosed k] [CharZero k] [HasFiniteLimits C] [HasFiniteLimits E]
variable [Refines s D]

theorem affine (hk : s.fits k) (X : C) :
    (aff L S).essImage X ↔ Recognized X := by
  have t X : Tight ((into L S).obj X) ↔ Tight X := tight_iff _ (widenAdj L S.toLens)
  have shrine : Shrine s (into L S) S.aff := {
    glass := S.glass
    tiny := tiny hk (probe k)
    tight := t
    reach P p := ⟨_,⟨(showAff L S ⟨P,p⟩).symm⟩⟩
    peel X := by
      refine ⟨L.probes X,fun i h => ?_⟩
      let e := showTest L S i.1
      have w := point_big (into L S) h
      have b := S.bare_of_point (probe k) (X := val i.1)
        (fun _ => (w _).map (· ≫ e.inv))
      have := S.port_iso b
      exact ⟨_,⟨(asIso (S.port (val i.1))).symm ≪≫ e⟩⟩
    fits h a ha := fits L S ((t _).mpr h) a ha
  }
  constructor
  · rintro ⟨P,⟨e⟩⟩
    exact shrine.known ((into L S).mapIso e.symm ≪≫ (showAff L S P).symm)
  · intro x
    obtain ⟨P,p,⟨e⟩⟩ := shrine.image x
    exact ⟨⟨P,p⟩,⟨(into L S).preimageIso ((showAff L S ⟨P,p⟩).symm ≪≫ e.symm)⟩⟩

end

instance : (aff L S).Faithful := by
  have : S.aff.Faithful := ⟨fun h => S.ff.1 h⟩
  have := Functor.Faithful.of_iso (showAffIso L S)
  exact Functor.Faithful.of_comp _ (into L S)

instance : (aff L S).Full where
  map_surjective {X Y} f := by
    have : S.aff.Full := ⟨S.ff.2⟩
    have := Functor.Full.of_iso (showAffIso L S)
    obtain ⟨g,h⟩ := (aff L S ⋙ into L S).map_surjective (X := X) (Y := Y) ((into L S).map f)
    exact ⟨g,(into L S).map_injective h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Function Ambient

namespace Copy

variable {C E : Type*} [Category* C] [Category* E]
variable (I : C ⥤ E) [I.Full] [I.Faithful]
variable {A B D F : C} {X Y Z W : E}
variable (x : X ≅ I.obj A) (y : Y ≅ I.obj B) (z : Z ≅ I.obj D) (w : W ≅ I.obj F)

def relabel : (A ⟶ B) ≃ (X ⟶ Y) :=
  (Equiv.ofBijective I.map ⟨I.map_injective,I.map_surjective⟩).trans
    (x.symm.homCongr y.symm)

lemma comm {f : A ⟶ B} {g : X ⟶ Y} :
    relabel I x y f = g ↔ g ≫ y.hom = x.hom ≫ I.map f := by
  change x.hom ≫ I.map f ≫ y.inv = g ↔ _
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact eq_comm

lemma comp (f : A ⟶ B) (g : B ⟶ D) :
    relabel I x z (f ≫ g) = relabel I x y f ≫ relabel I y z g := by
  change x.hom ≫ I.map (f ≫ g) ≫ z.inv =
    (x.hom ≫ I.map f ≫ y.inv) ≫ y.hom ≫ I.map g ≫ z.inv
  simp

lemma square {p : A ⟶ B} {q : A ⟶ D} {f : B ⟶ F} {g : D ⟶ F}
    (h : IsPullback (relabel I x y p) (relabel I x z q)
      (relabel I y w f) (relabel I z w g)) : IsPullback p q f g :=
  IsPullback.of_map I ((relabel I x w).injective (by
    rw [comp I x y,comp I x z]; exact h.w))
    (h.of_iso x y z w ((comm ..).mp rfl) ((comm ..).mp rfl)
      ((comm ..).mp rfl) ((comm ..).mp rfl))

end Copy

variable {k l : Type} [Field k] [Field l] {s : Size} {D : Display k}
variable {C E : Type 2} [Category.{1} C] [Category.{1} E]
variable {F : Baff s l ⥤ C}

/-- Ingredients for one side, given the affine comparison. -/
structure Source (F : Baff s l ⥤ C) (D : Display k) (E : Type 2)
    [Category.{1} E] where
  L : Lens (small s D) C
  S : Scene D E
  e : Retag k l
  matchAff : aff L S ≅ retag s e ⋙ F

namespace Source

open Copy

variable [IsSite D] (M : Source F D E)

abbrev affIso : emb ⋙ M.S.aff ≅ (retag s M.e ⋙ F) ⋙ into M.L M.S :=
  showAffIso M.L M.S ≪≫ Functor.isoWhiskerRight M.matchAff _

abbrev floor (P : Baff s k) :
    M.S.aff.obj P.obj ≅ (into M.L M.S).obj (F.obj ((retag s M.e).obj P)) := M.affIso.app P

abbrev fst (A) := showTest M.L M.S A

abbrev base (A : (small s D).Test) : Baff s k := ⟨A.base,A.data.property⟩

abbrev snd (A : (small s D).Test) :
    M.S.aff.obj (val A).base ≅ (into M.L M.S).obj (F.obj (foot M.e A)) :=
  M.floor (base A)

def port (A) : M.L.obj A ⟶ F.obj (foot M.e A) :=
  (relabel _ (M.fst A) (M.snd A)).symm (M.S.port _)

variable {A B : (small s D).Test}

lemma proj :
    relabel _ (M.fst A) (M.snd A) (M.port A) = M.S.port _ :=
  Equiv.apply_symm_apply ..

lemma high (f : A ⟶ B) :
    relabel _ (M.fst A) (M.fst B) (M.L.map f) = M.S.map (valMap f) :=
  (Copy.comm ..).mpr ((realize M.L M.S.toLens).hom.naturality f)

lemma low (f : A ⟶ B) :
    relabel _ (M.snd A) (M.snd B) (F.map (footMap M.e f)) =
      M.S.aff.map (baseMap (valMap f)) :=
  (Copy.comm ..).mpr (M.affIso.hom.naturality (show base A ⟶ base B from ⟨baseMap f⟩))

lemma nat (f : A ⟶ B) :
    M.L.map f ≫ M.port B = M.port A ≫ F.map (footMap M.e f) := by
  apply (relabel _ (M.fst A) (M.snd B)).injective
  rw [Copy.comp _ _ (M.fst B),Copy.comp _ _ (M.snd A),proj,proj,high,low]
  exact M.S.port_nat _

lemma coord (T : Baff s l) :
    Bijective (fun p : foot M.e A ⟶ T => M.port A ≫ F.map p) := by
  obtain ⟨P,rfl⟩ : ∃ P, (retag s M.e).obj P = T := by
    refine ⟨(retag s M.e.symm).obj T,?_⟩
    ext
    exact M.e.obj_symm_obj T.obj
  let h (a : (val A).base ⟶ P.obj) : foot M.e A ⟶ (retag s M.e).obj P :=
    ⟨M.e.map a⟩
  have b : Bijective h :=
    bijective_iff_has_inverse.mpr ⟨fun f => M.e.pull f.hom,fun _ => rfl,fun _ => rfl⟩
  rw [← Bijective.of_comp_iff _ b]
  have w : (fun p => M.port A ≫ F.map p) ∘ h =
      (relabel _ (M.fst A) (M.floor P)).symm ∘ M.S.emit := by
    funext a
    dsimp only [Function.comp]
    rw [← Equiv.apply_eq_iff_eq, Equiv.apply_symm_apply, Copy.comp _ _ (M.snd A), proj]
    have v : relabel _ (M.snd A) (M.floor P) (F.map (h a)) = M.S.aff.map a :=
      (Copy.comm ..).mpr (M.affIso.hom.naturality (show base A ⟶ P from ⟨a⟩))
    rw [v,M.S.port_emit]
  rw [w]
  exact (Equiv.bijective _).comp M.S.bij

def side [Refines s D] (d : Dilates s D) : Side F where
  field := k
  D := D
  d := d
  e := M.e
  L := M.L
  port := M.port
  nat := M.nat
  coord := M.coord _
  square {A B} _ h := by
    apply square _ (M.fst A) (M.fst B) (M.snd A) (M.snd B)
    rw [proj,proj,high,low]
    exact M.S.cart h

end Source

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open Sites CategoryTheory Ambient Functor

variable {k l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
variable [CharZero k] [CharZero l] {s t : Size}
variable {D : Display k} {E : Display l} [IsSite D] [IsSite E]
variable [Refines s D] [Refines t E]

/-- Any bounded comparison lifts, given refinements and floors. -/
theorem promote (hk : s.fits k) (hl : t.fits l)
    (d : Dilates s D) (e : Dilates t E) (f : Floor D) (g : Floor E)
    (p : (small s D).Sh ⥤ (small t E).Sh) [p.IsEquivalence] :
    s = t ∧ Extends p := by
  obtain ⟨L,⟨a⟩⟩ := exists_lens (.refl : (small s D).Sh ≌ _)
  obtain ⟨R,⟨b⟩⟩ := exists_lens p.asEquivalence
  obtain ⟨M,_⟩ := exists_lens (.refl : D.Sh ≌ _)
  obtain ⟨N,_⟩ := exists_lens (.refl : E.Sh ≌ _)
  let S : Scene D D.Sh := ⟨M,f⟩
  let T : Scene E E.Sh := ⟨N,g⟩
  have u X : (aff R T).essImage ((aff L S).obj X) :=
    (affine R T hl _).mpr ((affine L S hk _).mp ⟨X,⟨Iso.refl _⟩⟩)
  have v X : (aff L S).essImage ((aff R T).obj X) :=
    (affine L S hk _).mpr ((affine R T hl _).mp ⟨X,⟨Iso.refl _⟩⟩)
  have eq : s = t := by
    obtain ⟨H,_,_⟩ := common _ _ u v
    exact same_size hk hl H
  subst t
  obtain ⟨r,⟨w⟩⟩ := synchronize hk hl _ _ u v
  let P : Source (aff R T) D D.Sh := ⟨L,S,r,w⟩
  let Q : Source (aff R T) E E.Sh := ⟨R,T,.refl l,Iso.refl (aff R T)⟩
  let c : L.observe ⋙ p ≅ R.observe := isoWhiskerRight a p ≪≫ b.symm
  exact ⟨rfl,extend (P.side d) (Q.side e) p c⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
