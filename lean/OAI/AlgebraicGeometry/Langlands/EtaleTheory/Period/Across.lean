module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Cache
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-! Navigating proper hypercohomology of coefficients. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory

variable {T S X Y : Spc} {A B C : Coeff T} {D E : Coeff S}

abbrev Vat (A : Coeff T) (u : X ⟶ T) (i : ℕ) : Ab := (A.val u).H i
abbrev Hat (A : Coeff T) (u : X ⟶ T) (i : ℕ) : Ab := (A.pull u).HH properSite i

variable (u : X ⟶ T) {t : Y ⟶ T} {v : Y ⟶ S}

abbrev hm (a : A.Hom B) (u : X ⟶ T) (i) : Hat A u i →+ Hat B u i :=
  (a.pull u).HH properSite i

abbrev hn (A : Coeff T) (u : X ⟶ T) (i) : Vat A u i →+ Hat A u i :=
  (A.pull u).enter properSite i

abbrev ht (m : A.Pair B C) (u : X ⟶ T) {i j k : ℕ} (e : i+j=k) :
    Hat A u i →+ Hat B u j →+ Hat C u k :=
  (m.pull u).cup properSite e

lemma hm_comp (b : B.Hom C) (a : A.Hom B) (i x) :
    hm (b.comp a) u i x = hm b u i (hm a u i x) :=
  DFunLike.congr_fun ((b.pull u).comp_HH properSite (a.pull u) i) x

lemma hm_id (i x) : hm A.id u i x = x :=
  DFunLike.congr_fun ((A.pull u).id_HH properSite i) x

lemma hm_hn (a : A.Hom B) (i x) :
    hm a u i (hn A u i x) = hn B u i ((a.app u).H i x) :=
  (a.pull u).HH_enter properSite i x

lemma hm_ht {A' B' C' : Coeff T} {m : A.Pair B C} {n : A'.Pair B' C'}
    {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}
    (h : m.Comm n a b c) {i j k : ℕ} (e : i+j=k) (x y) :
    hm c u k (ht m u e x y) = ht n u e (hm a u i x) (hm b u j y) :=
  (h.pull u).cup properSite e x y

lemma hn_cup (m : A.Pair B C) {i j k : ℕ} (e : i+j=k) (x y) :
    hn C u k ((m.app u).H e x y) = ht m u e (hn A u i x) (hn B u j y) :=
  (m.pull u).enter properSite e x y

variable {u}

abbrev hr (A : Coeff T) (f : Y ⟶ X) (e : f ≫ u = t) (i) : Hat A u i →+ Hat A t i :=
  ((A.derived properSite).res f e).H i

lemma hr_hm (a : A.Hom B) (f : Y ⟶ X) (e : f ≫ u = t) (i x) :
    hr B f e i (hm a u i x) = hm a t i (hr A f e i x) := by
  subst t
  exact (a.pull u).pullH properSite f i x

lemma hr_hn (f : Y ⟶ X) (e : f ≫ u = t) (i x) :
    hr A f e i (hn A u i x) = hn A t i ((A.res f e).H i x) := by
  subst t
  exact (A.pull u).pullH_enter properSite f i x

lemma hr_id (i x) : hr A (𝟙 X) (u:=u) rfl i x = x :=
  (A.pull u).pullH_id properSite i x

lemma hr_cache (M : Ab) (f : Y ⟶ X) (e : f ≫ u = t) (i) :
    hr (cache T M) f e i = (cache X M).pullH properSite f i := by subst t; rfl

def hx (g : S ⟶ T) (c : (A.pull g).Hom D) (f : Y ⟶ X)
    (e : f ≫ u = v ≫ g) (i) : Hat A u i →+ Hat D v i :=
  (hm c v i).comp (hr A f e i)

lemma hx_hn (g : S ⟶ T) (c : (A.pull g).Hom D) (f : Y ⟶ X)
    (e : f ≫ u = v ≫ g) (i x) :
    hx g c f e i (hn A u i x) =
      hn D v i ((c.app v).H i ((A.res f e).H i x)) := by
  rw [hx,AddMonoidHom.comp_apply,hr_hn]
  exact hm_hn v c i _

lemma hx_hm (g : S ⟶ T) {a : A.Hom B} {b : D.Hom E}
    {c : (A.pull g).Hom D} {d : (B.pull g).Hom E}
    (h : d.comp (a.pull g) = b.comp c)
    (f : Y ⟶ X) (e : f ≫ u = v ≫ g) (i x) :
    hx g d f e i (hm a u i x) = hm b v i (hx g c f e i x) := by
  rw [hx,AddMonoidHom.comp_apply,hr_hm]
  refine (hm_comp v d (a.pull g) i _).symm.trans ?_
  rw [h]
  exact hm_comp v b c i _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
