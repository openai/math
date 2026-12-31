module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Structure
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomProduct
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-! # De Rham cochains (abelian) -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory

variable {U V W : Spc}

section

variable {A B C : Coeff U} (Z : Site)

lemma derived_id : A.id.derived Z = (A.derived Z).id := by
  apply Coeff.Hom.ext; funext _ u
  exact Coeff.id_R Z

lemma derived_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).derived Z = (g.derived Z).comp (f.derived Z) := by
  apply Coeff.Hom.ext; funext _ u
  exact Coeff.Hom.comp_R Z (g.pull u) (f.pull u)

lemma derived_add (f g : A.Hom B) :
    (f+g).derived Z = f.derived Z + g.derived Z := by
  apply Coeff.Hom.ext; funext _ u
  exact Coeff.Hom.add_R Z (f.pull u) (g.pull u)

end

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {I J L M N O : Band} {u : U ⟶ spec R} {v : V ⟶ spec S} {w : W ⟶ spec T}

@[instance_reducible]
def solved (I : Band) (R : Type) [CommRing R] : Coeff (spec R) :=
  (forms I R).derived zariski

namespace Raw

abbrev run (I) (u : U ⟶ spec R) := (solved I R).val u

def zip (l : J ≤ I) (u : U ⟶ spec R) : (run I u).Hom (run J u) :=
  ((down R l).derived zariski).app u

lemma zip_id (I) (u : U ⟶ spec R) : zip (le_refl I) u = (run I u).id := by
  rw [zip, down_id, derived_id]; rfl

lemma zip_comp (l : J ≤ I) (m : L ≤ J) (u : U ⟶ spec R) :
    (zip m u).comp (zip l u) = zip (m.trans l) u := by
  unfold zip; rw [← down_comp R l m, derived_comp]; rfl

def pair (s : Sends I J L) (u : U ⟶ spec R) :
    (run I u).Pair (run J u) (run L u) :=
  ((product R s).derived zariski).app u

lemma zip_pair (s : Sends I J L) (t : Sends M N O)
    (l : M ≤ I) (m : N ≤ J) (n : O ≤ L) (u : U ⟶ spec R) :
    (pair s u).Comm (pair t u) (zip l u) (zip m u) (zip n u) :=
  (down_product R s t l m n).derived zariski u

lemma assoc (p : Sends I J M) (q : Sends M L O) (r : Sends J L N) (s : Sends I N O)
    (u : U ⟶ spec R) :
    Cx.Assoc (pair p u) (pair q u) (pair r u) (pair s u) :=
  (product_assoc R p q r s).derived zariski u

def basis (I) (σ : R →+* S) :
    ((solved I R).pull (sp σ)).Hom (solved I S) :=
  (base I σ).derived zariski

lemma basis_id (I) : basis I (.id R) = (solved I R).id := by
  rw [basis]
  -- defeq
  exact (congrArg (Coeff.Hom.derived zariski) (base_id R I)).trans (derived_id zariski)

lemma basis_comp (I) (σ : R →+* S) (τ : S →+* T) :
    (basis I τ).comp ((basis I σ).pull (sp τ)) = basis I (τ.comp σ) :=
  (derived_comp zariski (base I τ) ((base I σ).pull (sp τ))).symm.trans
    (congrArg _ (base_comp I σ τ))

lemma basis_zip (l : J ≤ I) (σ : R →+* S) (v : V ⟶ spec S) :
    ((basis J σ).app v).comp (zip l (v ≫ sp σ)) =
      (zip l v).comp ((basis I σ).app v) :=
  congrArg (fun f => Coeff.Hom.app f v) <|
    (derived_comp zariski (base J σ) ((down R l).pull (sp σ))).symm.trans
      ((congrArg _ (base_down l σ)).trans (derived_comp zariski _ _))

def pull (I) (σ : R →+* S) (a : V ⟶ U) (wa : a ≫ u = v ≫ sp σ) :
    (run I u).Hom (run I v) :=
  ((basis I σ).app v).comp ((solved I R).res a wa)

lemma pull_linear (I) {v : V ⟶ spec R} (a : V ⟶ U) (wa : a ≫ u = v) :
    pull I (.id R) a (v:=v) wa = (solved I R).res a wa :=
  Cx.Hom.ext <| funext fun _ => AddMonoidHom.ext fun _ =>
    congrArg (fun f => Cx.Hom.f (Coeff.Hom.app f v) _ _) (basis_id I)

lemma pull_id (I) (u : U ⟶ spec R) :
    pull I (.id R) (𝟙 U) (v:=u) rfl = (run I u).id := by
  rw [pull_linear]; ext; exact (solved I R).res_id ..

lemma res_pull (A : Coeff U) (a : V ⟶ U)
    {X Y} {x : X ⟶ V} {y : Y ⟶ V} (b : Y ⟶ X) (wb : b ≫ x = y) :
    (A.pull a).res b wb = A.res b
      (show b ≫ x ≫ a = y ≫ a from congrArg (· ≫ a) wb) := by
  subst y; rfl

lemma pull_comp (I) (σ : R →+* S) (τ : S →+* T) (a : V ⟶ U) (b : W ⟶ V)
    (wa : a ≫ u = v ≫ sp σ) (wb : b ≫ v = w ≫ sp τ) :
    (pull I τ b wb).comp (pull I σ a wa) =
      pull I (τ.comp σ) (b ≫ a)
        (show (b ≫ a) ≫ u = w ≫ sp (τ.comp σ) by
          rw [Category.assoc, wa, ← Category.assoc, wb]; rfl) := by
  ext i z
  simp only [pull, Cx.Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [(basis I σ).res, res_pull, Coeff.res_res]
  exact congrArg (fun f => Cx.Hom.f (Coeff.Hom.app f w) i _) (basis_comp I σ τ)

lemma pull_zip (l : J ≤ I) (σ : R →+* S) (a : V ⟶ U) (wa : a ≫ u = v ≫ sp σ) :
    (pull J σ a wa).comp (zip l u) = (zip l v).comp (pull I σ a wa) := by
  ext i z
  simp only [pull, Cx.Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply, zip]
  rw [Coeff.Hom.res]
  exact congrArg (fun f => Cx.Hom.f f i _) (basis_zip l σ v)

lemma pull_pair (s : Sends I J L) (σ : R →+* S) (a : V ⟶ U)
    (wa : a ≫ u = v ≫ sp σ) :
    (pair s u).Comm (pair s v) (pull I σ a wa) (pull J σ a wa) (pull L σ a wa) := by
  intro i j k e x y
  refine (congrArg ((basis L σ).app v |>.f k)
    (((product R s).derived zariski).res a wa e x y)).trans ?_
  exact (base_product s σ).derived zariski v e _ _

def cst (r : R) (u : U ⟶ spec R) : (run full u).X 0 :=
  (((forms full R).unit zariski).app u).f 0 (constant r u)

lemma d_cst (r : R) (u : U ⟶ spec R) :
    (run full u).d 0 (cst r u) = 0 :=
  (((forms full R).unit zariski).app u).cocycle (d_constant ..)

lemma res_constant (r : R) {v : V ⟶ spec R} (a : V ⟶ U)
    (wa : a ≫ u = v) :
    ((forms full R).res a wa).f 0 (constant r u) = constant r v := by
  subst v; exact r_constant ..

lemma pull_cst (r : R) (σ : R →+* S) (a : V ⟶ U)
    (wa : a ≫ u = v ≫ sp σ) :
    (pull full σ a wa).f 0 (cst r u) = cst (σ r) v := by
  simp only [pull, Cx.Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply, cst]
  rw [Coeff.Hom.res, res_constant]
  exact (congrArg (fun f => Cx.Hom.f (Coeff.Hom.app f v) 0 (constant r (v ≫ sp σ)))
    ((base full σ).derived_unit zariski)).trans
    (congrArg ((((forms full S).unit zariski).app v).f 0) (base_constant σ r v))

def times (I) (r : R) (u : U ⟶ spec R) : (run I u).Hom (run I u) :=
  ((scale I r).derived zariski).app u

lemma times_add (I) (r s : R) (u : U ⟶ spec R) :
    times I (r+s) u = times I r u + times I s u := by
  unfold times; rw [scale_add, derived_add]; rfl

lemma times_one (I) (u : U ⟶ spec R) : times I 1 u = (run I u).id := by
  unfold times; rw [scale_one, derived_id]; rfl

lemma times_mul (I) (r s : R) (u : U ⟶ spec R) :
    times I (r*s) u = (times I r u).comp (times I s u) := by
  unfold times; rw [scale_mul, derived_comp]; rfl

lemma cst_global (r : R) (u : U ⟶ spec R) :
    ((solved full R).ρ u).f 0 (cst r (𝟙 _)) = cst r u :=
  (((forms full R).unit zariski).natural (𝟙 _) u 0 _).trans
    (congrArg _ (r_constant r (𝟙 _) u))

lemma times_left (I) (r : R) (u : U ⟶ spec R) (i x) :
    (pair (acts I) u).cup (Nat.zero_add i) (cst r u) x = (times I r u).f i x := by
  rw [← cst_global]
  exact (acts_scale I r).derived zariski u i x

lemma times_right (I) (r : R) (u : U ⟶ spec R) (i x) :
    (pair (acts I).swap u).cup (Nat.add_zero i) x (cst r u) = (times I r u).f i x := by
  rw [← cst_global]
  exact (actsRight_scale I r).derived zariski u i x

end Raw
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
