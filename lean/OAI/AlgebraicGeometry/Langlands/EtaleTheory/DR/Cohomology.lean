module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LinCx
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Run

/-! # De Rham cohomology -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory Raw

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {I J L M N O : Band} {i j k : ℕ}

@[instance_reducible]
def chain (I : Band) (X : Over (spec R)) : LinCx R where
  cx := run I X.hom
  mul r := times I r X.hom
  add_mul _ _ := times_add ..
  one_mul := times_one ..
  mul_mul _ _ := times_mul ..

def lowerChain (l : J ≤ I) (X : Over (spec R)) : (chain I X).Hom (chain J X) where
  f := zip l X.hom
  comm r := by
    ext i x
    have h := zip_pair (acts I) (acts J) le_rfl l l X.hom (Nat.zero_add i)
      (cst r X.hom) x
    rw [zip_id] at h
    simp only [Cx.id_f, AddMonoidHom.id_apply, times_left] at h
    exact h

variable {X : Over (spec R)} {Y : Over (spec S)} {Z : Over (spec T)}

def mapChain (I) (σ : R →+* S) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp σ) : (chain I X).Map (chain I Y) σ where
  f := Raw.pull I σ f w
  comm r := by
    ext i x
    have h := pull_pair (acts I) σ f w (Nat.zero_add i) (cst r X.hom) x
    rw [times_left, pull_cst, times_left] at h
    exact h

def cupChain (s : Sends I J L) (X : Over (spec R)) :
    (chain I X).Pair (chain J X) (chain L X) where
  p := Raw.pair s X.hom
  left r i j k e x y := by
    have h := assoc (acts I) s s (acts L) X.hom (Nat.zero_add i) e e (Nat.zero_add k)
      (cst r X.hom) x y
    rw [times_left, times_left] at h
    exact h.symm
  right r i j k e x y := by
    have h := assoc s (acts L).swap (acts J).swap s X.hom e (Nat.add_zero k) (Nat.add_zero j) e
      x y (cst r X.hom)
    rw [times_right, times_right] at h
    exact h

/-- De Rham hypercohomology in the indicated band of form degrees. -/
@[instance_reducible]
def H (I : Band) (X : Over (spec R)) : GMod R := (chain I X).H

def lower (l : J ≤ I) (X : Over (spec R)) (i) : H I X i →ₗ[R] H J X i :=
  (lowerChain l X).H i

def map (I) (σ : R →+* S) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp σ) (i) : H I X i →ₛₗ[σ] H I Y i :=
  (mapChain I σ f w).H i

def cup (s : Sends I J L) (X : Over (spec R)) : (H I X).Bilin (H J X) (H L X) :=
  (cupChain s X).H

def unit (X : Over (spec R)) : H full X 0 :=
  (run full X.hom).cls _ (d_cst 1 X.hom)

private lemma of_id {A : Cx} {f : A.Hom A} (e : f = A.id) (i x) : f.H i x = x := by
  rw [e,Cx.Hom.id_H]; rfl

private lemma of_comp {A B C : Cx} {f : A.Hom B} {g : B.Hom C} {h : A.Hom C}
    (e : g.comp f = h) (i x) : g.H i (f.H i x) = h.H i x := by
  rw [← e,Cx.Hom.comp_H]; rfl

private lemma of_sq {A B C D : Cx} {f : A.Hom B} {g : B.Hom D}
    {f' : A.Hom C} {g' : C.Hom D}
    (e : g.comp f = g'.comp f') (i x) : g.H i (f.H i x) = g'.H i (f'.H i x) :=
  (of_comp e i x).trans (of_comp rfl i x).symm

lemma lower_id (x : H I X i) : lower le_rfl X i x = x :=
  of_id (zip_id I X.hom) i x

lemma lower_comp (l : J ≤ I) (m : L ≤ J) (x : H I X i) :
    lower m X i (lower l X i x) = lower (m.trans l) X i x :=
  of_comp (zip_comp l m X.hom) i x

lemma lower_cup (s : Sends I J L) (t : Sends M N O)
    (l : M ≤ I) (m : N ≤ J) (n : O ≤ L)
    (e : i+j=k) (x : H I X i) (y : H J X j) :
    lower n X k (cup s X e x y) = cup t X e (lower l X i x) (lower m X j y) :=
  (zip_pair s t l m n X.hom).H e x y

lemma map_id (x : H I X i) :
    map (Y:=X) I (.id R) (𝟙 X.left) rfl i x = x :=
  of_id (pull_id I X.hom) i x

section

variable (σ : R →+* S) (f : Y.left ⟶ X.left) (w : f ≫ X.hom = Y.hom ≫ sp σ)

lemma map_comp (τ : S →+* T) (g : Z.left ⟶ Y.left) (v : g ≫ Y.hom = Z.hom ≫ sp τ)
    (x : H I X i) :
    map I τ g v i (map I σ f w i x) =
      map I (τ.comp σ) (g ≫ f)
        (by rw [Category.assoc,w,← Category.assoc,v]; rfl) i x :=
  of_comp (pull_comp I σ τ f g w v) i x

lemma map_lower (l : J ≤ I) (x : H I X i) :
    map J σ f w i (lower l X i x) = lower l Y i (map I σ f w i x) :=
  of_sq (pull_zip l σ f w) i x

lemma map_cup (s : Sends I J L) (e : i+j=k) (x : H I X i) (y : H J X j) :
    map L σ f w k (cup s X e x y) = cup s Y e (map I σ f w i x) (map J σ f w j y) :=
  (pull_pair s σ f w).H e x y

lemma map_unit : map full σ f w 0 (unit X) = unit Y :=
  (run full Y.hom).cls_congr ((pull_cst 1 σ f w).trans (by rw [map_one]))

end

lemma cup_assoc (p : Sends I J M) (q : Sends M L O) (r : Sends J L N) (s : Sends I N O)
    {a b c} (e : i+j=a) (f : a+k=c) (g : j+k=b)
    (x : H I X i) (y : H J X j) (z : H L X k) :
    cup q X f (cup p X e x y) z = cup s X (by omega) x (cup r X g y z) :=
  (assoc p q r s X.hom).H e f g (by omega) x y z

lemma unit_cup (x : H I X i) : cup (acts I) X (Nat.zero_add i) (unit X) x = x := by
  refine (run I X.hom).induction (i:=i) ?_ x
  intro x hx
  exact (run I X.hom).cls_congr ((times_left I 1 X.hom i x).trans (by rw [times_one]; rfl))

lemma cup_unit (x : H I X i) : cup (acts I).swap X (Nat.add_zero i) x (unit X) = x := by
  refine (run I X.hom).induction (i:=i) ?_ x
  intro x hx
  exact (run I X.hom).cls_congr ((times_right I 1 X.hom i x).trans (by rw [times_one]; rfl))

lemma cup_comm (s : Sends I J L) (e : i+j=k) (x : H I X i) (y : H J X j) :
    cup s X e x y = sgn (i*j) • cup s.swap X (by omega) y x := by
  rw [Nat.mul_comm i j]
  have h : ((product R s.swap).pull X.hom).opp = (product R s).pull X.hom :=
    congrArg (fun p => Coeff.Pair.pull p X.hom) (product_opp R s.swap)
  exact (congrArg (fun p => Coeff.Pair.cup zariski p e x y) h.symm).trans
    (Coeff.Pair.opp_cup zariski _ e y x)

section

variable {Y Z : Over (spec R)} (f : Y ⟶ X)

def pull (I) (f : Y ⟶ X) : ∀ i, H I X i →ₗ[R] H I Y i :=
  map I (.id R) f.left (Over.w f)

lemma pull_id (x : H I X i) : pull I (𝟙 X) i x = x := map_id x

lemma pull_comp (g : Z ⟶ Y) (x : H I X i) :
    pull I (g ≫ f) i x = pull I g i (pull I f i x) :=
  (map_comp (Y:=Y) (Z:=Z) (.id R) f.left (Over.w f) (.id R) g.left (Over.w g) x).symm

lemma pull_lower (l : J ≤ I) (x : H I X i) :
    pull J f i (lower l X i x) = lower l Y i (pull I f i x) :=
  map_lower (.id R) _ _ l x

lemma pull_cup (s : Sends I J L) (e : i+j=k) (x : H I X i) (y : H J X j) :
    pull L f k (cup s X e x y) = cup s Y e (pull I f i x) (pull J f j y) :=
  map_cup (.id R) _ _ s e x y

lemma pull_unit : pull full f 0 (unit X) = unit Y := map_unit (.id R) _ _

end

/-- De Rham cohomology algebra. -/
@[instance_reducible]
def alg (X : Over (spec R)) : GAlg R where
  toGMod := H full X
  one := unit X
  cup := cup (self full) X
  one_cup _ := unit_cup
  cup_one _ := cup_unit
  cup_assoc := cup_assoc (self full) (self full) (self full) (self full)
  cup_comm := cup_comm (self full)

def pullAlg {Y : Over (spec R)} (f : Y ⟶ X) : (alg X).Hom (alg Y) where
  f := pull full f
  map_one := pull_unit f
  map_cup := pull_cup f (self full)

/-- Hodge filtration. -/
def Fil (X : Over (spec R)) (i p : ℕ) : Submodule R (H full X i) :=
  LinearMap.range (lower (full_tail p) X i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
