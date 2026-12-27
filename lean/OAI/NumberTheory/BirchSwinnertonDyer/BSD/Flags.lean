module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-!
# Tuple varieties

`hp.flags I` for a finite étale cover p:Y→X represents tuples in fibers,
via finite product and pullback. Analytic points identify homeomorphically
with the topological tuple space `Arrayed`. Reindexing and maps of squares
compute directly under this homeomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP.Hom.IsEtCover

open CategoryTheory Common P6.Spray
open scoped Analytic

variable {k : Type} [Field k]
variable {X Y X' Y' Z : QP k} {p : Y ⟶ X} {q : Y' ⟶ X'}
variable (hp : p.IsEtCover) (hq : q.IsEtCover) (I : Type) [Finite I]


/-- Represent tuples indexed by I. -/
def flags (hp : p.IsEtCover) (I : Type) [Finite I] : QP k :=
  QP.fiberProd _ (QP.piLift (fun _ : I => 𝟙 X))
    ((piMap (fun _ : I => hp)).fiberSmooth _)

def flagsX : hp.flags I ⟶ X := QP.fiberSnd _

def flagsV (i : I) : hp.flags I ⟶ Y := QP.fiberFst _ ≫ QP.piπ _ i

lemma flagsCov : (hp.flagsX I).IsEtCover :=
  (piMap (fun _ : I => hp)).fiberSnd _

@[reassoc (attr := simp)]
lemma flags_w (i : I) : hp.flagsV I i ≫ p = hp.flagsX I :=
  congrArg (fun t => t ≫ QP.piπ _ i) (fiberSquare _).comm

def flagsLift (x : Z ⟶ X) (v : I → (Z ⟶ Y)) (e : ∀ i, v i ≫ p = x) :
    Z ⟶ hp.flags I :=
  QP.fiberLift _ (QP.piLift v) x (pi_ext e)

section
variable (x : Z ⟶ X) (v : I → (Z ⟶ Y)) (e : ∀ i, v i ≫ p = x)
@[reassoc (attr := simp)] lemma flagsLift_x : hp.flagsLift I x v e ≫ hp.flagsX I = x := rfl
@[reassoc (attr := simp)] lemma flagsLift_v (i) :
    hp.flagsLift I x v e ≫ hp.flagsV I i = v i := rfl
end

lemma flags_ext {f g : Z ⟶ hp.flags I} (hx : f ≫ hp.flagsX I = g ≫ hp.flagsX I)
    (hv : ∀ i, f ≫ hp.flagsV I i = g ≫ hp.flagsV I i) :
    f = g :=
  (fiberSquare _).isPullback.hom_ext (pi_ext hv) hx

def flagsHomeo (σ : k →+* ℂ) :
    (hp.flags I).space.pt σ ≃ₜ Arrayed (p.hom.app σ) I where
  toFun t :=
    { x := (hp.flagsX I).hom.app σ t
      v := fun i => (hp.flagsV I i).hom.app σ t
      w := fun i => congrArg (fun m => m.hom.app σ t) (hp.flags_w _ i) }
  invFun t := ⟨(t.v,t.x),funext t.w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Arrayed.continuous_iff.mpr
    ⟨(hp.flagsX I).hom.continuous_app _,fun i => (hp.flagsV I i).hom.continuous_app _⟩
  continuous_invFun := by
    exact ((fiberSquare _).top σ).continuous
      (Sch.continuous_piMk Arrayed.continuous_v) Arrayed.continuous_x

section
variable (σ : k →+* ℂ) (t : (hp.flags I).space.pt σ)
lemma flagsHomeo_x : (hp.flagsHomeo I σ t).x = (hp.flagsX I).hom.app σ t := rfl
lemma flagsHomeo_v (i) : (hp.flagsHomeo I σ t).v i = (hp.flagsV I i).hom.app σ t := rfl
end

variable {I} {J K : Type} [Finite J] [Finite K]

def flagsSub (j : J → I) : hp.flags I ⟶ hp.flags J :=
  hp.flagsLift J _ _ (fun i => hp.flags_w I (j i))

section
variable (j : J → I)
@[reassoc (attr := simp)]
lemma flagsSub_x : hp.flagsSub j ≫ hp.flagsX J = hp.flagsX I := rfl
@[reassoc (attr := simp)]
lemma flagsSub_v (i) : hp.flagsSub j ≫ hp.flagsV J i = hp.flagsV I (j i) := rfl
lemma flagsSub_id : hp.flagsSub (_root_.id : I → I) = 𝟙 _ := by rfl
lemma flagsSub_comp (k : K → J) :
    hp.flagsSub (j ∘ k) = hp.flagsSub j ≫ hp.flagsSub k := by rfl

lemma flagsSub_app (σ : k →+* ℂ) (t) :
    hp.flagsHomeo J σ ((hp.flagsSub j).hom.app σ t) = (hp.flagsHomeo I σ t).sub j := rfl
end

variable (I) (f : X ⟶ X') (g : Y ⟶ Y') (e : g ≫ q = p ≫ f)

def flagsMap (e : g ≫ q = p ≫ f) : hp.flags I ⟶ hq.flags I :=
  hq.flagsLift I (hp.flagsX I ≫ f) (fun i => hp.flagsV I i ≫ g)
    (fun i => by rw [Category.assoc,e,flags_w_assoc])

@[reassoc (attr := simp)]
lemma flagsMap_x : hp.flagsMap hq I f g e ≫ hq.flagsX I = hp.flagsX I ≫ f := rfl
@[reassoc (attr := simp)]
lemma flagsMap_v (i) : hp.flagsMap hq I f g e ≫ hq.flagsV I i = hp.flagsV I i ≫ g := rfl
lemma flagsMap_sub (j : J → I) :
    hp.flagsMap hq I f g e ≫ hq.flagsSub j = hp.flagsSub j ≫ hp.flagsMap hq J f g e := by
  rfl

end BSD.Plate.QP.Hom.IsEtCover

namespace BSD.P6.Spray.Canopy

open Plate
open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]

variable (P) (I : Type) [Finite I]

abbrev flags := P.cov.flags I

/-- Points identify with tuples. -/
abbrev homeo : B.pt (P.flags I) ≃ₜ Arrayed P.map I :=
  P.cov.flagsHomeo I B.emb

lemma homeo_sub {J : Type} [Finite J] (j : J → I) (t) :
    P.homeo J (B.map (P.cov.flagsSub j) t) = (P.homeo I t).sub j := rfl

lemma homeo_map (g : P.Y ⟶ Q.Y) (e : g ≫ Q.p = P.p ≫ f) (t) :
    Q.homeo I (B.map (P.cov.flagsMap Q.cov I f g e) t) =
    (Lift.alg g e).box.map (P.homeo I t) := rfl

lemma homeo_turn (t : B.Turn) (u) :
    P.homeo I (t.on _ u) = P.turn t (P.homeo I u) :=
  Arrayed.ext (t.on_map (P.cov.flagsX I) u).symm
    (funext fun i => (t.on_map (P.cov.flagsV I i) u).symm)

end BSD.P6.Spray.Canopy

end OAI.NumberTheory.BirchSwinnertonDyer
