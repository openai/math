module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Omega

/-! # De Rham coefficients and evaluation on affine points -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory Forms
open AffCoeff (ring ring_comp)

abbrev forms (I : Band) (R : Type) [CommRing R] := (omega I R).extend

variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
  {U V : Spc} {I J L : Band} {i j k : ℕ}

def read (u : U ⟶ spec R) (x : spec A ⟶ U) :
    ((forms I R).val u).X i →+ Forms (ring (x ≫ u)) :=
  val.comp (((omega I R).atPt u x).f i)

lemma read_ext (u : U ⟶ spec R) {a b : ((forms I R).val u).X i}
    (h : I.sees i → ∀ {A} [CommRing A] (x : spec A ⟶ U), read u x a = read u x b) : a = b :=
  (omega I R).ext_pt u i fun x => val_ext fun w => h w x

lemma active_on (u : U ⟶ spec R) {a : ((forms I R).val u).X i} (ha : a ≠ 0) :
    I.lo ≤ i ∧ I.sees i := by
  by_contra hn
  apply ha
  apply (omega I R).ext_pt
  intro A _ x
  rw [map_zero]
  by_contra hv
  exact hn (active hv)

lemma read_graded (u : U ⟶ spec R) (x : spec A ⟶ U) (a : ((forms I R).val u).X i) :
    read u x a ∈ grade (ring (x ≫ u)) i := graded _

lemma read_d (u : U ⟶ spec R) (x : spec A ⟶ U) (a : ((forms I R).val u).X i)
    (w : I.sees (i+1)) :
    read u x (((forms I R).val u).d i a) = d _ (read u x a) := by
  simp only [read, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← Cx.Hom.comm]
  exact val_d _ w

lemma read_r (u : U ⟶ spec R) (g : V ⟶ U) (x : spec A ⟶ V)
    (a : ((forms I R).val u).X i) :
    read (g ≫ u) x (((forms I R).r u g).f i a) = read u (x ≫ g) a :=
  congrArg val ((omega I R).at_r_apply u g x i a)

lemma allows_point (u : U ⟶ spec R) (x : spec A ⟶ U) (g : spec B ⟶ spec A) :
    Allows (ring (x ≫ u)) (ring ((g ≫ x) ≫ u)) (ring g) :=
  .of_comm (.id R) _ (DFunLike.congr_fun (ring_comp g (x ≫ u)).symm)

lemma read_point (u : U ⟶ spec R) (x : spec A ⟶ U) (g : spec B ⟶ spec A)
    (a : ((forms I R).val u).X i) :
    read u (g ≫ x) a = map _ (allows_point u x g) (read u x a) :=
  (congrArg val ((omega I R).res_at u x g i a)).symm.trans (val_res ..)

def down (R : Type) [CommRing R] (l : J ≤ I) : (forms I R).Hom (forms J R) :=
  (drop R l).extend

lemma read_down (l : J ≤ I) (u : U ⟶ spec R) (x : spec A ⟶ U)
    (a : ((forms I R).val u).X i) (w : J.sees i) :
    read u x (((down R l).app u).f i a) = read u x a :=
  (congrArg val ((drop R l).at_app u x i a)).trans (val_drop l _ w)

def base (I : Band) (σ : R →+* S) :
    ((forms I R).pull (sp σ)).Hom (forms I S) :=
  (change I σ).extend

lemma read_base (σ : R →+* S) (u : U ⟶ spec S) (x : spec A ⟶ U)
    (a : ((forms I R).val (u ≫ sp σ)).X i) :
    read u x (((base I σ).app u).f i a) =
      map _ (allows_change σ (ring (x ≫ u))) (read (u ≫ sp σ) x a) :=
  (congrArg val ((change I σ).at_app u x i a)).trans (val_change σ (ring (x ≫ u)) _)

def product (R : Type) [CommRing R] (s : Sends I J L) :
    (forms I R).Pair (forms J R) (forms L R) :=
  (pair R s).extend

lemma read_product (s : Sends I J L) (u : U ⟶ spec R) (x : spec A ⟶ U)
    (e : i+j=k) (a : ((forms I R).val u).X i) (b : ((forms J R).val u).X j)
    (w : L.sees k) :
    read u x (((product R s).app u).cup e a b) = read u x a * read u x b :=
  (congrArg val ((pair R s).at_cup u x e a b)).trans (val_pair s e _ _ w)

structure Record (u : U ⟶ spec R) (i : ℕ) where
  val {A : Type} [CommRing A] (x : spec A ⟶ U) : Forms (ring (x ≫ u))
  graded {A : Type} [CommRing A] (x : spec A ⟶ U) : val x ∈ grade _ i
  point {A B : Type} [CommRing A] [CommRing B] (x : spec A ⟶ U) (g : spec B ⟶ spec A) :
    val (g ≫ x) = map _ (allows_point u x g) (val x)

def record (u : U ⟶ spec R) (a : ((forms I R).val u).X i) : Record u i :=
  ⟨fun x => read u x a, fun x => read_graded u x a, fun x g => read_point u x g a⟩

variable {u : U ⟶ spec R}

def Record.sectionOf (r : Record u i) (hl : I.lo ≤ i) : ((forms I R).val u).X i :=
  (omega I R).build u i (fun x => put I i (r.val x) (r.graded x) (fun _ => hl))
    (fun x g => val_ext fun w => by
      rw [val_res, val_put _ _ _ w, val_put _ _ _ w]
      exact (r.point x g).symm)

lemma Record.read_sectionOf (r : Record u i) (x : spec A ⟶ U)
    (hl : I.lo ≤ i) (h : I.sees i) :
    read u x (r.sectionOf hl) = r.val x := by
  simp only [read, AddMonoidHom.coe_comp, Function.comp_apply, sectionOf]
  rw [AffCoeff.at_build, val_put _ _ _ h]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
