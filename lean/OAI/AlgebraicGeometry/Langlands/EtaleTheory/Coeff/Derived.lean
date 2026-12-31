module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolution

/-! # Hypercohomology -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {X Y Z : Spc}

namespace Coeff

variable (A : Coeff X) {B : Coeff Y} {C : Coeff Z}

def cart (u : Y ⟶ X) : Arrow u A (A.pull u) := (A.pull u).id

lemma cartesian_cart (u : Y ⟶ X) : (A.cart u).Cartesian := fun _ _ _ => bijective_id

variable {A} {u : Y ⟶ X} {v : Z ⟶ Y}

def Arrow.global (f : Arrow u A B) : A.Ob.Hom B.Ob :=
  f.hom.atX.comp (A.ρ u)

lemma Arrow.global_comp (g : Arrow v B C) (f : Arrow u A B) (i x) :
    (g.comp f).global.f i x = g.global.f i (f.global.f i x) := by
  change g.hom.atX.f i _ = g.hom.atX.f i ((B.r (𝟙 Y) v).f i (f.hom.atX.f i ((A.ρ u).f i x)))
  rw [f.hom.natural (𝟙 Y) v i, show (A.pull u).r (𝟙 Y) v = A.r u v from rfl, A.r_ρ]
  rfl

variable (A) (S : Site)

/-- Complex of derived global sections. -/
abbrev R := (S.resolution.obj A).Ob

/-- Hypercohomology. -/
abbrev HH (i : ℕ) := (A.R S).H i

def pullR (u : Y ⟶ X) : (A.R S).Hom ((A.pull u).R S) :=
  (S.resolution.map (A.cart u)).global

lemma pullR_id (i x) : (A.pullR S (𝟙 X)).f i x = x := by
  change (S.resolution.map (Arrow.id A)).global.f i x = x
  rw [Op.map_id]
  exact (S.resolution.obj A).ρ_id ..

lemma pullR_pullR (u : Y ⟶ X) (v : Z ⟶ Y) (i x) :
    ((A.pull u).pullR S v).f i ((A.pullR S u).f i x) = (A.pullR S (v ≫ u)).f i x := by
  rw [pullR, pullR, ← Arrow.global_comp, ← Op.map_comp]
  rfl

/-- Strictified resolution presheaf. -/
@[instance_reducible]
def derived : Coeff X where
  val u := (A.pull u).R S
  r u := (A.pull u).pullR S
  laws.r_id _ := pullR_id _ _
  laws.r_r _ := pullR_pullR _ _

def compare : (S.resolution.obj A).Hom (A.derived S) where
  app u := (S.resolution.map (A.cart u)).hom.atX
  natural u v i x := by
    let f := (S.resolution.map (A.cart u)).hom
    let g := S.resolution.map ((A.pull u).cart v)
    change g.hom.atX.f i (((S.resolution.obj _).ρ v).f i (f.atX.f i x)) = _
    rw [f.natural (𝟙 _) v i x]
    exact congrArg (fun k => k.hom.atX.f i (((S.resolution.obj A).r u v).f i x))
      (S.resolution.map_comp ((A.pull u).cart v) (A.cart u)).symm

lemma compare_bijective (u : Y ⟶ X) (i) : Bijective (((A.compare S).app u).f i) :=
  S.resolution.cartesian (A.cartesian_cart u) _ i

def unit : A.Hom (A.derived S) where
  app u := (S.coaug.app (A.pull u)).atX
  natural u v i x := by
    let F := A.pull u
    let f := S.coaug.app F
    change (S.resolution.map (F.cart v)).hom.atX.f i
      (((S.resolution.obj F).ρ v).f i (f.atX.f i x)) = _
    rw [f.natural (𝟙 _) v i x]
    exact S.coaug.natural_app (F.cart v) (𝟙 _) i _

lemma unit_compare : A.unit S = (A.compare S).comp (S.coaug.app A) := by
  ext Y u i x
  exact (S.coaug.natural_app (A.cart u) (𝟙 _) i x).symm

variable {A} {B C : Coeff X}

def Hom.R (f : A.Hom B) : (A.R S).Hom (B.R S) :=
  (S.resolution.mapX f).atX

lemma Hom.pullR (f : A.Hom B) (u : Y ⟶ X) (i x) :
    (B.pullR S u).f i ((f.R S).f i x) =
    ((f.pull u).R S).f i ((A.pullR S u).f i x) := by
  let g := S.resolution.mapX f
  change (S.resolution.map (B.cart u)).hom.atX.f i
    (((S.resolution.obj B).ρ u).f i (g.atX.f i x)) = _
  rw [g.natural (𝟙 _) u i x]
  have e := (S.resolution.map_comp (B.cart u) f.arrow).symm.trans
    (S.resolution.map_comp (f.pull u).arrow (A.cart u))
  exact congrArg (fun k => k.hom.atX.f i (((S.resolution.obj A).ρ u).f i x)) e

def Hom.derived (f : A.Hom B) : (A.derived S).Hom (B.derived S) where
  app u := (f.pull u).R S
  natural u := (f.pull u).pullR S

lemma id_R : A.id.R S = (A.R S).id :=
  congrArg Hom.atX S.resolution.mapX_id

lemma Hom.comp_R (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).R S = (g.R S).comp (f.R S) :=
  congrArg Hom.atX (S.resolution.mapX_comp g f)

lemma Hom.zero_R : (0 : A.Hom B).R S = 0 :=
  congrArg Hom.atX (map_zero S.resolution.mapX)

lemma Hom.add_R (f g : A.Hom B) : (f+g).R S = f.R S + g.R S :=
  congrArg Hom.atX (map_add S.resolution.mapX f g)

lemma Hom.R_unit (f : A.Hom B) (i x) :
    (f.R S).f i ((A.unit S).atX.f i x) = (B.unit S).atX.f i (f.atX.f i x) :=
  S.coaug.natural_app f.arrow (𝟙 _) i x

lemma Hom.derived_unit (f : A.Hom B) :
    (f.derived S).comp (A.unit S) = (B.unit S).comp f := by
  ext Y u i x
  exact (f.pull u).R_unit S i x

def Pair.R (p : A.Pair B C) : (A.R S).Pair (B.R S) (C.R S) :=
  (S.resolution.pair p).atX

lemma Pair.pullR (p : A.Pair B C) (u : Y ⟶ X) :
    (p.R S).Comm ((p.pull u).R S) (A.pullR S u) (B.pullR S u) (C.pullR S u) := by
  intro i j k e x y
  let r := S.resolution.pair p
  change (S.resolution.map (C.cart u)).hom.atX.f k
    (((S.resolution.obj C).ρ u).f k (r.atX.cup e x y)) = _
  rw [r.natural (𝟙 _) u e x y]
  have h : p.Compatible (p.pull u) (A.cart u) (B.cart u) (C.cart u) :=
    fun _ _ _ _ _ _ _ _ => rfl
  exact S.resolution.compatible h (𝟙 _) e _ _

def Pair.derived (p : A.Pair B C) :
    (A.derived S).Pair (B.derived S) (C.derived S) where
  app u := (p.pull u).R S
  natural u := (p.pull u).pullR S

lemma Pair.derived_unit (p : A.Pair B C) :
    p.Comm (p.derived S) (A.unit S) (B.unit S) (C.unit S) :=
  fun _ u => S.coaug.pair (p.pull u) (𝟙 _)

variable {A' B' C' : Coeff X}
variable {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}

lemma Pair.Comm.R (hc : p.Comm p' f g h) :
    (p.R S).Comm (p'.R S) (f.R S) (g.R S) (h.R S) :=
  S.resolution.comm hc (𝟙 _)

lemma Pair.Comm.derived (hc : p.Comm p' f g h) :
    (p.derived S).Comm (p'.derived S) (f.derived S) (g.derived S) (h.derived S) :=
  fun _ u => (hc.pull u).R S

/-! ## Resolution properties -/

lemma Hom.stalk_comp (g : B.Hom C) (f : A.Hom B) (x : Y ⟶ X) :
    (g.comp f).stalk S x = (g.stalk S x).comp (f.stalk S x) :=
  (S.stalk x).cxMap_comp g f

variable {S}

lemma Hom.Local.comp {f : A.Hom B} {g : B.Hom C}
    (hg : g.Local S) (hf : f.Local S) : (g.comp f).Local S :=
  fun q => by rw [stalk_comp]; exact (hg q).comp (hf q)

lemma Hom.Local.of_comp {f : A.Hom B} {g : B.Hom C}
    (hg : g.Local S) (h : (g.comp f).Local S) : f.Local S :=
  fun q => (hg q).of_comp (by rw [← stalk_comp]; exact h q)

lemma Hom.Local.of_comp' {f : A.Hom B} {g : B.Hom C}
    (hf : f.Local S) (h : (g.comp f).Local S) : g.Local S :=
  fun q => (hf q).of_comp' (by rw [← stalk_comp]; exact h q)

lemma Hom.Local.qi {f : A.Hom B} (h : f.Local S) : (f.R S).QI :=
  S.qi_resolution h

lemma LocalSES.R {f : A.Hom B} {g : B.Hom C} (h : LocalSES S f g) :
    Cx.SES (f.R S) (g.R S) :=
  S.ses_resolution h

def Hom.inv (f : A.Hom B) (h : ∀ ⦃Y⦄ (u : Y ⟶ X) i, Bijective ((f.app u).f i)) :
    B.Hom A where
  app u := (f.app u).inv (h u)
  natural u g i x := (h _ i).1 (by rw [← f.natural, Cx.Hom.f_inv, Cx.Hom.f_inv])

lemma Hom.inv_bijective (f : A.Hom B) (h) (u : Y ⟶ X) (i) :
    Bijective (((f.inv h).app u).f i) :=
  (AddEquiv.ofBijective _ (h u i)).symm.bijective

variable (A S)

lemma local_unit : (A.unit S).Local S := by
  rw [unit_compare]
  exact (Hom.local_of (fun _ u _ => Cx.Hom.qi_of_bijective _ (A.compare_bijective S u))).comp
    (S.local_coaug A)

lemma discontinuous_derived (i) : ((A.derived S).term i).Discontinuous S :=
  ⟨(S.discontinuous_resolution A i).some.of
    (((A.compare S).inv (fun _ => A.compare_bijective S)).term i)
    (fun _ u _ => (A.compare S).inv_bijective (fun _ => A.compare_bijective S) u i)⟩

lemma descent_derived : (A.derived S).Descent S :=
  fun _ u _ => desc_of_discontinuous _ ((A.pull u).discontinuous_derived S)

/-! ## Cohomology -/

abbrev pullH (u : Y ⟶ X) (i) : A.HH S i →+ (A.pull u).HH S i :=
  (A.pullR S u).H i

lemma pullH_id (i x) : A.pullH S (𝟙 X) i x = x :=
  ((A.derived S).H i).ρ_id x

lemma pullH_pullH (u : Y ⟶ X) (v : Z ⟶ Y) (i x) :
    (A.pull u).pullH S v i (A.pullH S u i x) = A.pullH S (v ≫ u) i x :=
  ((A.derived S).H i).r_r (𝟙 _) u v x

abbrev enter (i) : A.Ob.H i →+ A.HH S i := (A.unit S).atX.H i

lemma pullH_enter (u : Y ⟶ X) (i x) :
    A.pullH S u i (A.enter S i x) = (A.pull u).enter S i ((A.ρ u).H i x) :=
  ((A.unit S).H i).natural (𝟙 _) u x

variable {A}

abbrev Hom.HH (f : A.Hom B) (i) : A.HH S i →+ B.HH S i :=
  (f.R S).H i

lemma Hom.HH_enter (f : A.Hom B) (i x) :
    f.HH S i (A.enter S i x) = B.enter S i (f.atX.H i x) :=
  Cx.comm_H (f.R_unit S) i x

lemma Hom.pullH (f : A.Hom B) (u : Y ⟶ X) (i x) :
    B.pullH S u i (f.HH S i x) = (f.pull u).HH S i (A.pullH S u i x) :=
  Cx.comm_H (f.pullR S u) i x

lemma id_HH (i) : A.id.HH S i = AddMonoidHom.id _ := by
  rw [Hom.HH, id_R, Cx.Hom.id_H]

lemma Hom.comp_HH (g : B.Hom C) (f : A.Hom B) (i) :
    (g.comp f).HH S i = (g.HH S i).comp (f.HH S i) := by
  rw [HH, comp_R, Cx.Hom.comp_H]

lemma Hom.zero_HH (i) : (0 : A.Hom B).HH S i = 0 := by
  rw [HH, zero_R, Cx.Hom.zero_H]

lemma Hom.add_HH (f g : A.Hom B) (i) :
    (f+g).HH S i = f.HH S i + g.HH S i := by
  rw [HH, add_R, Cx.Hom.add_H]

variable {i j k : ℕ}

abbrev Pair.cup (p : A.Pair B C) (e : i+j=k) :
    A.HH S i →+ B.HH S j →+ C.HH S k :=
  (p.R S).H e

lemma Pair.pullH (p : A.Pair B C) (u : Y ⟶ X) (e : i+j=k) (x y) :
    C.pullH S u k (p.cup S e x y) =
    (p.pull u).cup S e (A.pullH S u i x) (B.pullH S u j y) :=
  (p.pullR S u).H e x y

lemma Pair.enter (p : A.Pair B C) (e : i+j=k) (x y) :
    C.enter S k (p.atX.H e x y) = p.cup S e (A.enter S i x) (B.enter S j y) :=
  (p.derived_unit S (𝟙 _)).H e x y

lemma Pair.Comm.cup (hc : p.Comm p' f g h) (e : i+j=k) (x y) :
    h.HH S k (p.cup S e x y) = p'.cup S e (f.HH S i x) (g.HH S j y) :=
  (hc.R S).H e x y

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
