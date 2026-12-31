module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Read
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ResProd

/-! # Algebraic structure of de Rham coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory Forms
open AffCoeff (ring)

variable (R : Type) [CommRing R] {I J L M N O : Band}

lemma down_id (I) : down R (le_refl I) = (forms I R).id := by
  ext U u i a
  exact read_ext u fun w _ _ x => read_down _ u x a w

lemma down_comp (l : J ≤ I) (m : L ≤ J) :
    (down R m).comp (down R l) = down R (m.trans l) := by
  ext U u i a
  apply read_ext; intro w _ _ x
  simp only [Coeff.Hom.comp_app, Cx.Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [read_down _ _ _ _ w, read_down _ _ _ _ w, read_down _ _ _ _ (m.2 _ w)]

lemma down_product (s : Sends I J L) (t : Sends M N O)
    (l : M ≤ I) (m : N ≤ J) (n : O ≤ L) :
    (product R s).Comm (product R t) (down R l) (down R m) (down R n) := by
  rintro U u i j _ rfl a b
  by_cases ha : a = 0
  · subst a; simp
  by_cases hb : b = 0
  · subst b; simp
  apply read_ext; intro w _ _ x
  rw [read_down _ _ _ _ w, read_product _ _ _ _ _ _ (n.2 _ w),
    read_product _ _ _ _ _ _ w,
    read_down _ _ _ _ (t.left (m.1.trans (active_on _ hb).1) w),
    read_down _ _ _ _ (t.right (l.1.trans (active_on _ ha).1) w)]

lemma product_assoc (p : Sends I J M) (q : Sends M L O)
    (r : Sends J L N) (s : Sends I N O) :
    Coeff.Assoc (product R p) (product R q) (product R r) (product R s) := by
  rintro U u i j k _ _ _ rfl rfl rfl _ a b c
  by_cases ha : a = 0
  · subst a; simp
  by_cases hc : c = 0
  · subst c; simp
  apply read_ext; intro w _ _ x
  rw [read_product _ _ _ _ _ _ w, read_product _ _ _ _ _ _ w,
    read_product _ _ _ _ _ _ (q.left (active_on _ hc).1 w),
    read_product _ _ _ _ _ _ (s.right (active_on _ ha).1 ((Nat.add_assoc ..) ▸ w)),
    mul_assoc]

lemma product_opp (s : Sends I J L) :
    (product R s).opp = product R s.swap := by
  ext U u i j k e a b
  change sgn (i*j) • (((product R s).app u).cup _ b a) = _
  symm
  apply read_ext; intro w _ _ x
  rw [read_product _ _ _ _ _ _ w, map_zsmul, read_product _ _ _ _ _ _ w]
  exact graded_comm (read_graded u x a) (read_graded u x b)

lemma base_id (I) : base I (.id R) = (forms I R).id := by
  ext U u i a
  exact read_ext u fun _ _ _ x =>
    (read_base _ u x a).trans (Forms.map_id (ring (x ≫ u)) _)

variable {R} {S T : Type} [CommRing S] [CommRing T]

lemma base_comp (I) (σ : R →+* S) (τ : S →+* T) :
    (base I τ).comp ((base I σ).pull (sp τ)) = base I (τ.comp σ) := by
  ext U u i a
  apply read_ext; intro _ _ _ x
  refine (read_base τ u x _).trans (Eq.trans ?_ (read_base (τ.comp σ) u x a).symm)
  exact (congrArg _ (read_base σ (u ≫ sp τ) x a)).trans
    (Forms.map_comp _ (allows_change σ _) _ (allows_change τ _) _).symm

lemma base_down (l : J ≤ I) (σ : R →+* S) :
    (base J σ).comp ((down R l).pull (sp σ)) = (down S l).comp (base I σ) := by
  ext U u i a
  apply read_ext; intro w _ _ x
  refine (read_base σ u x _).trans (Eq.trans ?_ (read_down l u x _ w).symm)
  exact (congrArg _ (read_down l (u ≫ sp σ) x a w)).trans (read_base σ u x a).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma base_product (s : Sends I J L) (σ : R →+* S) :
    ((product R s).pull (sp σ)).Comm (product S s) (base I σ) (base J σ) (base L σ) := by
  intro U u i j k e a b
  apply read_ext; intro w _ _ x
  rw [read_base, read_product _ _ _ _ _ _ w, read_base, read_base, ← map_mul]
  exact congrArg _ (read_product s (u ≫ sp σ) x e a b w)

variable {U V : Spc} {A : Type} [CommRing A]

def constRecord (r : R) (u : U ⟶ spec R) : Record u 0 where
  val x := C _ (ring (x ≫ u) r)
  graded _ := sym_mem _ _ [] rfl
  point x g := by
    rw [map_C]
    exact congrArg (C _) (DFunLike.congr_fun (AffCoeff.ring_comp g (x ≫ u)) r)

def constant (r : R) (u : U ⟶ spec R) : ((forms full R).val u).X 0 :=
  (constRecord r u).sectionOf le_rfl

lemma read_constant (r : R) (u : U ⟶ spec R) (x : spec A ⟶ U) :
    read u x (constant r u) = C _ (ring (x ≫ u) r) :=
  (constRecord r u).read_sectionOf x le_rfl trivial

lemma d_constant (r : R) (u : U ⟶ spec R) :
    ((forms full R).val u).d 0 (constant r u) = 0 :=
  read_ext u fun w _ _ _ => by rw [read_d _ _ _ w, read_constant, d_C, D_const, map_zero]

lemma r_constant (r : R) (u : U ⟶ spec R) (g : V ⟶ U) :
    ((forms full R).r u g).f 0 (constant r u) = constant r (g ≫ u) :=
  read_ext _ fun _ _ _ _ => by rw [read_r, read_constant, read_constant]; rfl

lemma base_constant (σ : R →+* S) (r : R) (u : U ⟶ spec S) :
    ((base full σ).app u).f 0 (constant r (u ≫ sp σ)) = constant (σ r) u :=
  read_ext _ fun _ _ _ _ => by
    rw [read_base, read_constant, read_constant]
    exact map_C _ (allows_change σ _) _

def scale (I) (r : R) : (forms I R).Hom (forms I R) where
  app u := ((product R (acts I)).app u).act (constant r u) (d_constant ..)
  natural u g i a :=
    ((product R (acts I)).natural u g (Nat.zero_add i) _ _).trans (by rw [r_constant]; rfl)

lemma read_scale (r : R) (u : U ⟶ spec R) (x : spec A ⟶ U) {i : ℕ}
    (a : ((forms I R).val u).X i) (w : I.sees i) :
    read u x (((scale I r).app u).f i a) = C _ (ring (x ≫ u) r) * read u x a :=
  (read_product (acts I) u x (Nat.zero_add i) (constant r u) a w).trans
    (by rw [read_constant])

lemma acts_scale (I) (r : R) :
    (product R (acts I)).Acts (constant r (𝟙 _)) (scale I r) := by
  intro U u i a
  unfold Coeff.ρ
  rw [r_constant]; rfl

lemma actsRight_scale (I) (r : R) :
    (product R (acts I).swap).ActsRight (constant r (𝟙 _)) (scale I r) := by
  intro U u i a
  apply read_ext; intro w _ _ _
  unfold Coeff.ρ
  rw [read_product _ _ _ _ _ _ w, read_scale _ _ _ _ w, r_constant]
  erw [read_constant r u]; exact (C_comm ..).symm

lemma scale_add (I) (r s : R) : scale I (r+s) = scale I r + scale I s := by
  ext U u i a
  apply read_ext; intro w _ _ _
  rw [Coeff.Hom.add_app, Cx.Hom.add_f, AddMonoidHom.add_apply, map_add,
    read_scale _ _ _ _ w, read_scale _ _ _ _ w, read_scale _ _ _ _ w, map_add, map_add, add_mul]

lemma scale_one (I) : scale I (1:R) = (forms I R).id := by
  ext U u i a
  apply read_ext; intro w _ _ _
  rw [read_scale _ _ _ _ w, map_one, map_one, one_mul]; rfl

lemma scale_mul (I) (r s : R) : scale I (r*s) = (scale I r).comp (scale I s) := by
  ext U u i a
  apply read_ext; intro w _ _ _
  rw [Coeff.Hom.comp_app, Cx.Hom.comp_f, AddMonoidHom.comp_apply,
    read_scale _ _ _ _ w, read_scale _ _ _ _ w, read_scale _ _ _ _ w, map_mul, map_mul, mul_assoc]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
