module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise

/-! # Awning covers for finite sums and quotients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound


namespace Calm
open Wide

variable {R : P2.Realization}

section
variable {J : Type} [Fintype J]

/-- Joint presentation: source centers, through epic quotients, to the sum. -/
structure Awning (X Z : J → Calm R) where
  send (j) : X j ⟶ Z j
  epic (j q) : Epic ((send j).app q)
  ceil (j q) : (epic j q).ceil ≤ ((Z j).X q).ceil
  post (j) : X j ⟶ fleet Z
  factor (j) : send j ≫ ι Z j = post j

namespace Awning
variable {X Z : J → Calm R} (A : Awning X Z)

lemma free (j) : Fits (A.post j) 0 := by
  have e : Fits (A.send j) 0 := fun q => by
    rw [Fee.shift_zero]
    exact (A.epic j q).fits
  rw [← A.factor,← zero_add (0 : Pole (Place ℚ))]
  exact e.comp (fits_ι Z j)
lemma enough (j q) : (A.epic j q).ceil ≤ ((fleet Z).X q).ceil :=
  (A.ceil j q).trans (le_ciSup (Set.finite_range (fun k => ((Z k).X q).ceil)).bddAbove j)

variable (v : Place ℚ)

@[instance_reducible] def cover : XTide.Cover
    (fun j => (X j).toXTide) (fleet Z).toXTide where
  post j := (A.post j).tide
  bill q := ((fleet Z).X q).ceil
  src j q := (A.epic j q).x.trans (A.enough j q)
  tgt _ := le_rfl
  place := v
  raise := id
  mono := monotone_id
  bump _ := .refl ..
  allows j q a := by
    have e := A.free j q
    rw [Fee.shift_zero] at e
    exact e.refl a

variable {a : Pole (Place ℚ)} {q : ℝ} (ha : (A.cover v).bill q ≤ deg a)

lemma app (j) :
    (A.cover v).app ha j =
      ((A.send j).app q).onE ((A.cover v).highX ha j)
        ((A.epic j q).y.trans ((A.enough j q).trans ha)) ((A.epic j q).fits.refl a) ≫
        (Shore.pack R).ι (fun k => ((Z k).X q).E a) j := by
  rw [← Wide.sum.ι_onE _ (fun k => (Z k).X q) _ ha, Wide.Hom.onE_onE]
  exact Wide.Hom.congr_onE (congrArg (fun f => Hom.app f q) (A.factor j).symm)
    ((A.cover v).highX ha j) ((A.cover v).highY ha) ((A.cover v).allows j q a)
def lift : (A.cover v).Lift ha where
  s j := (Shore.pack R).π (fun k => ((Z k).X q).E a) j ≫
    ((A.epic j q).split ((A.enough j q).trans ha)).section_
  total := by
    refine Eq.trans ?_ (((fleet Z).X q).inc_refl ((A.cover v).highY ha)).symm
    refine Eq.trans ?_ ((Shore.pack R).total (fun k => ((Z k).X q).E a))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [app,Category.assoc]
    exact congrArg ((Shore.pack R).π (fun k => ((Z k).X q).E a) j ≫ ·)
      (((A.epic j q).split ((A.enough j q).trans ha)).id_assoc ((Shore.pack R).ι (fun k => ((Z k).X q).E a) j))

end Awning

end
namespace Awning

variable {I : Type} {u : I → ℝ} {J : I → Type} [∀ i, Fintype (J i)]
variable {X Z : ∀ i, J i → Calm R}

structure Tame (w : I → ℝ) (A : ∀ i, Awning (X i) (Z i)) : Prop where
  card : Moderate w (fun i => Nat.card (J i))
  post : Good (fun x : Sigma J => w x.1) (fun x => (A x.1).post x.2) 0
  target : Calm.Tame (fun x : Sigma J => w x.1) (fun x => Z x.1 x.2)
  epic {q} (mq : Poly w q) : Epic.Test R.W.tameA Place.sizeR
    (fun x : Sigma J => w x.1) (fun x => (A x.1).epic x.2 (q x.1))

namespace Tame
variable {A : ∀ i, Awning (X i) (Z i)} (h : Tame u A)
include h

lemma fleet_tame : Calm.Tame u (fun i => fleet (Z i)) :=
  .fleet h.card h.target


lemma check (v : I → Place ℚ) :
    XTide.Cover.Check R.W.tameA Place.sizeR u (fun i => (A i).cover (v i)) where
  card := by simpa [Nat.card_eq_fintype_card] using h.card
  bill mq := (h.fleet_tame.here.frame mq).obj.ceil
  small ma := ma
  app mq ma ha :=
    (h.post.steady.app (mq.comp Sigma.fst)).here.onE (ma.comp _) (ma.comp _) _ _ _
  bandApp mq w mw hw k l mk ml :=
    ((h.post.steady.app (mq.comp Sigma.fst)).localMap (mw.comp Sigma.fst)).here.app
      (mk.comp _) (ml.comp _) (mk.comp _) (ml.comp _) _ _
  lift {q a} mq ma ha := by
    refine ⟨fun i => (A i).lift (v i) (ha i), ?_⟩
    have high (x : Sigma J) := ((A x.1).enough x.2 _).trans (ha x.1)
    refine (TameSys.Packs.π (P:=Shore.pack R)
      (X:=fun i j => ((Z i j).X (q i)).E (a i)) h.card ?_).comp
        ((h.epic mq).split (ma.comp _) high)
    exact (h.target.here.frame (mq.comp Sigma.fst)).obj.E (ma.comp _)
      fun x => ((A x.1).epic x.2 _).y.trans (high x)

end Tame
lemma of_send {A : ∀ i, Awning (X i) (Z i)} (hc : Moderate u (fun i => Nat.card (J i)))
    (hf : Good (fun x : Sigma J => u x.1) (fun x => (A x.1).send x.2) 0)
    (he : ∀ {q}, Poly u q → Epic.Test R.W.tameA Place.sizeR
      (fun x : Sigma J => u x.1) (fun x => (A x.1).epic x.2 (q x.1))) : Tame u A where
  card := hc
  epic := he
  target := hf.target
  post := by
    have t := good_ι (X:=fun x : Sigma J => Z x.1) (hc.comp Sigma.fst)
      (hf.target.reindex fun x : Σ x : Sigma J, J x.1 => ⟨x.1.1,x.2⟩) (fun x => x.2)
    simpa only [factor,zero_add] using hf.comp t

@[instance_reducible] def refl {K : Type} [Fintype K] (X : K → Calm R) : Awning X X where
  send _ := 𝟙 _
  epic _ _ := Epic.refl _
  ceil _ _ := le_rfl
  post := ι X
  factor _ := Category.id_comp _

lemma Tame.refl (hc : Moderate u (fun i => Nat.card (J i)))
    (hx : Calm.Tame (fun x : Sigma J => u x.1) (fun x => X x.1 x.2)) :
    Tame u (fun i => refl (X i)) :=
  of_send hc (.id hx) fun mq =>
    let h := (hx.here.frame (mq.comp Sigma.fst)).obj
    ⟨h.ceil, fun ma ha => (h.E ma ha).id⟩
@[instance_reducible] def quotient {K : Type} [Fintype K] {X : K → Calm R}
    (r : ∀ j, Reef (X j)) : Awning X (fun j => (r j).quay) where
  send j := (r j).give
  epic j := (r j).epic
  ceil j q := by
    rw [Reef.ceil]
    exact ((r j).epic_ceil q).le
  post j := _ ≫ ι _ j
  factor _ := rfl

lemma Tame.quotient (hc : Moderate u (fun i => Nat.card (J i)))
    {r : ∀ i j, Reef (X i j)}
    (ht : Reef.Tame (fun x : Sigma J => u x.1) (fun x => r x.1 x.2)) :
    Tame u (fun i => quotient (r i)) :=
  of_send hc ht.give fun mq => (ht.cut (mq.comp Sigma.fst)).epic.here

lemma firm (A : ∀ i, Awning (X i) (Z i)) (v : I → Place ℚ)
    (h : XTide.Width (ell ∘ u) (fun i => (fleet (Z i)).toXTide)) :
    XTide.Cover.Firm u (fun i => (A i).cover (v i)) where
  bill q := (h.here (.const _ q)).1.poly_ell
  tight ma := ma

end Awning


abbrev Width {I : Type} (v : I → ℝ) (X : I → Calm R) :=
  XTide.Width v (fun i => (X i).toXTide)

lemma width_fleet {I : Type} {v : I → ℝ} {J : I → Type} [∀ i, Finite (J i)]
    {X : ∀ i, J i → Calm R}
    (h : Width (fun x : Sigma J => v x.1) (fun x => X x.1 x.2)) :
    Width v (fun i => fleet (X i)) :=
  XTide.Width.sum (Shore.pack R) h

end Calm

lemma XTide.Width.tight_of_ell
    {C : Type*} [Category* C] [Preadditive C]
    {V : Type} [Nontrivial V] {p : V} {I : Type} {u : I → ℝ}
    {X : I → XTide p C} (h : Width (ell ∘ u) X) : Tight u X :=
  ⟨fun q => (h.here (.const _ q)).1.poly_ell,
   fun q => (h.here (.const _ q)).2.poly_ell⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
