module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cut
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech

/-! # Pullback on forms before resolution -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory
open AffCoeff (ring ring_comp)

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {U V : Spc} {u : U ⟶ spec R} {I : Band} {i : ℕ}

lemma point_square {v : V ⟶ spec S}
    (σ : R →+* S) (f : V ⟶ U) (w : f ≫ u = v ≫ sp σ)
    (x : spec A ⟶ U) (y : spec B ⟶ V) (g : spec B ⟶ spec A)
    (h : y ≫ f = g ≫ x) :
    ∀ r, ring g (ring (x ≫ u) r) = ring (y ≫ v) (σ r) := by
  intro r
  have e : g ≫ x ≫ u = (y ≫ v) ≫ sp σ := by
    rw [← Category.assoc,← h,Category.assoc,w,Category.assoc]
  exact DFunLike.congr_fun
    ((ring_comp _ _).symm.trans ((congrArg ring e).trans (ring_comp _ _))) r

lemma read_res {v : V ⟶ spec R} (f : V ⟶ U) (w : f ≫ u = v)
    (x : spec A ⟶ U) (y : spec B ⟶ V) (g : spec B ⟶ spec A)
    (h : y ≫ f = g ≫ x)
    (a : ((forms I R).val u).X i) :
    read v y (((forms I R).res f w).f i a) = Forms.map (ring g)
      (.of_comm (.id R) _ (point_square (v:=v) (.id R) f w x y g h)) (read u x a) := by
  subst v
  refine (read_r ..).trans ?_
  suffices ∀ z : spec B ⟶ U, z = g ≫ x →
      ∀ k, read u z a = Forms.map (ring g) k (read u x a) from this _ h _
  rintro _ rfl _
  exact read_point ..

def roof (I : Band) (u : U ⟶ spec R) : LinCx R where
  cx := (forms I R).val u
  mul r := (scale I r).app u
  add_mul _ _ := congrArg (fun p => Coeff.Hom.app p u) (scale_add ..)
  one_mul := congrArg (fun p => Coeff.Hom.app p u) (scale_one ..)
  mul_mul _ _ := congrArg (fun p => Coeff.Hom.app p u) (scale_mul ..)

lemma read_smul (u : U ⟶ spec R)
    (x : spec A ⟶ U) (r : R) (a : (roof I u).term i) :
    read u x (r • a) = ring (x ≫ u) r • read u x a := by
  by_cases ha : a = 0
  · erw [ha,smul_zero,map_zero,smul_zero]
  exact read_scale _ _ _ _ (active_on u ha).2

variable {v : V ⟶ spec S} (σ : R →+* S) (f : V ⟶ U) (w : f ≫ u = v ≫ sp σ)

def across (I) (σ : R →+* S) (f : V ⟶ U) (w : f ≫ u = v ≫ sp σ) :
    (roof I u).cx.Hom (roof I v).cx :=
  ((base I σ).app v).comp ((forms I R).res f w)

lemma read_across (x : spec A ⟶ U) (y : spec B ⟶ V) (g : spec B ⟶ spec A)
    (h : y ≫ f = g ≫ x) (a : (roof I u).term i) :
    read v y ((across I σ f w).f i a) = Forms.map (ring g)
      (.of_comm σ _ (point_square σ f w x y g h)) (read u x a) :=
  (read_base ..).trans <|
    (congrArg _ (read_res f w x y g h a)).trans
      (Forms.map_comp _ _ _ (allows_change σ _) _).symm

lemma across_smul (r : R) (a : (roof I u).term i) :
    (across I σ f w).f i (r • a) = σ r • (show (roof I v).term i from
      (across I σ f w).f i a) := by
  apply read_ext; intro _ B _ y
  rw [read_smul, read_across σ f w (y ≫ f) y (𝟙 _) rfl,
    read_across σ f w (y ≫ f) y (𝟙 _) rfl,
    read_smul, Forms.map_form_smul, point_square σ f w (y ≫ f) y (𝟙 _) rfl]

def braid (u : U ⟶ spec R) :
    (roof full u).Pair (roof full u) (roof full u) where
  p := (product _ (self full)).app u
  left := by
    intro r i j k e a b
    apply read_ext; intro _ _ _ x
    change read u x (((scale full r).app u).f k
      (((product _ (self full)).app u).cup e a b)) =
      read u x (((product _ (self full)).app u).cup e (((scale full r).app u).f i a) b)
    erw [read_scale _ _ _ _ trivial, read_product _ _ _ _ _ _ trivial,
      read_product _ _ _ _ _ _ trivial, read_scale _ _ _ _ trivial,mul_assoc]
  right := by
    intro r i j k e a b
    apply read_ext; intro _ _ _ x
    change read u x (((scale full r).app u).f k
      (((product _ (self full)).app u).cup e a b)) =
      read u x (((product _ (self full)).app u).cup e a (((scale full r).app u).f j b))
    erw [read_scale _ _ _ _ trivial, read_product _ _ _ _ _ _ trivial,
      read_product _ _ _ _ _ _ trivial, read_scale _ _ _ _ trivial,
      ← mul_assoc,Forms.C_comm,mul_assoc]

def aug (I) (X : Over (spec R)) : (roof I X.hom).Hom (chain I X) where
  f := ((forms I R).unit zariski).app X.hom
  comm r := congrArg (fun p => Coeff.Hom.app p X.hom)
    ((scale I r).derived_unit zariski).symm

variable {X : Over (spec R)} {Y : Over (spec S)}

lemma across_aug (f : Y.left ⟶ X.left) (w : f ≫ X.hom = Y.hom ≫ sp σ) (x) :
    (aug I Y).term i ((across I σ f w).f i x) =
      (mapChain I σ f w).term i ((aug I X).term i x) := by
  symm
  change ((Raw.basis I σ).app Y.hom).f i
    (((solved I R).res f w).f i ((((forms I R).unit zariski).app X.hom).f i x)) = _
  erw [Coeff.Hom.res]
  exact congrArg (fun p => Cx.Hom.f (Coeff.Hom.app p Y.hom) i _)
    ((base I σ).derived_unit zariski)

lemma braid_aug {j n} (e : i+j=n) (x y) :
    (aug full X).term n ((braid X.hom).term e x y) =
      (cupChain (self full) X).term e ((aug full X).term i x) ((aug full X).term j y) :=
  (product R (self full)).derived_unit zariski X.hom e x y

lemma aug_down {J} (l : J ≤ I) (x) :
    (aug J X).f.f i (((down R l).app X.hom).f i x) =
      (lowerChain l X).term i ((aug I X).f.f i x) :=
  congrArg (fun p => Cx.Hom.f (Coeff.Hom.app p X.hom) i x)
    ((down R l).derived_unit zariski).symm

lemma at_bij (D : AffCoeff R) (u : U ⟶ spec R)
    (x : spec A ⟶ U) [IsIso x] (i) :
    Function.Bijective ((D.atPt u x).f i) := by
  have ev (y : spec A ⟶ spec R) : Function.Bijective ((D.atPt y (𝟙 _)).f i) := by
    rw [← AffCoeff.sp_ring y]; exact D.ev_bijective ..
  have h : (D.atPt u x).f i =
      ((D.atPt (x ≫ u) (𝟙 _)).comp (D.extend.res x rfl)).f i :=
    congrArg (fun p => Cx.Hom.f p i) (D.at_r u x (𝟙 _)).symm
  rw [h]; exact (ev _).comp (D.extend.res_bijective x _ _)

lemma read_inj (u : U ⟶ spec R) (x : spec A ⟶ U) [IsIso x] :
    Function.Injective (read (I:=I) (i:=i) u x) :=
  val_inj.comp (at_bij _ u x i).1

lemma read_range (u : U ⟶ spec R) (x : spec A ⟶ U) [IsIso x]
    (l : I.lo ≤ i) (w : I.sees i) {z}
    (hz : z ∈ Forms.grade (ring (x ≫ u)) i) :
    ∃ a, read (I:=I) (i:=i) u x a = z := by
  obtain ⟨a,ha⟩ := (at_bij (omega I R) u x i).2 (put I i z hz (fun _ => l))
  exact ⟨a,(congrArg val ha).trans (val_put _ _ _ w)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
