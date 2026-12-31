module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag.Relative
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Comparison on scalars
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

open CategoryTheory NumberTheory.Langlands.AG DR
open AffCoeff (ring ring_comp)

variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
  (d : ℕ) (X : Over (spec S))

abbrev point (S : Type) [CommRing S] := Over.mk (𝟙 (spec S))

lemma dn_unit {U V : Spc} {A B : Coeff U} (f : A.Hom B) (u : V ⟶ U) (i x) :
    ((f.derived zariski).app u).f i (((A.unit zariski).app u).f i x) =
      ((B.unit zariski).app u).f i ((f.app u).f i x) :=
  congrArg (fun g => Cx.Hom.f (Coeff.Hom.app g u) i x) (f.derived_unit zariski)

lemma scalar (s : S) :
    s • unit X = (Raw.run full X.hom).cls _ (Raw.d_cst s X.hom) := by
  have h : ((scale full s).app X.hom).f 0 (constant 1 X.hom) = constant s X.hom := by
    apply read_ext; intro w _ _ x
    rw [read_scale _ _ _ _ w, read_constant, map_one,map_one,mul_one, read_constant]
  refine (Raw.run full X.hom).cls_congr ?_
  exact (dn_unit (scale full s) X.hom 0 (constant 1 X.hom)).trans (congrArg _ h)

variable (a : S)

def const (a : S) : Record (sp σ) 0 where
  val x := Forms.C _ (ring x a)
  graded _ := Forms.sym_mem _ _ [] rfl
  point x g := by
    rw [Forms.map_C]
    exact congrArg (Forms.C _) (DFunLike.congr_fun (ring_comp g x) a)

def z : ((forms (head d) R).val (sp σ)).X 0 :=
  (const σ a).sectionOf le_rfl

lemma read_z {A : Type} [CommRing A] (x : spec A ⟶ spec S) (h : 0 < d) :
    read _ x (z σ d a) = Forms.C _ (ring x a) :=
  (const σ a).read_sectionOf x le_rfl h

lemma base_z :
    ((DR.base (head d) σ).app (𝟙 _)).f 0 (z σ d a) =
      ((down S (head_full d)).app (𝟙 _)).f 0 (constant a (𝟙 _)) := by
  apply read_ext; intro w _ _ x
  rw [read_base,read_down _ _ _ _ w,read_constant]
  exact (congrArg _ (read_z σ d a x w)).trans (Forms.map_C ..)

variable (hσ : σ.FormallyUnramified)
include hσ

lemma cycle_z : ((forms (head d) R).val (sp σ)).d 0 (z σ d a) = 0 := by
  apply ((rhs R d).ev_bijective σ 1).1
  rw [map_zero,← Cx.Hom.comm]
  apply val_ext; intro w
  have eq : val (((rhs R d).ev σ).f 0 (z σ d a)) = Forms.C σ a :=
    read_z σ d a (𝟙 _) (Nat.zero_lt_of_lt w)
  rw [map_zero,val_d _ w,eq,Forms.d_C,Forms.D_zero hσ]



def abs_z (hσ : σ.FormallyUnramified) : DR.H (head d) (restrict σ (point S)) 0 :=
  (Raw.run (head d) (sp σ)).cls _
    ((((forms (head d) R).unit zariski).app _).cocycle (cycle_z σ d a hσ))

lemma rel_z :
    rel σ d (point S) 0 (abs_z σ d a hσ) =
      DR.lower (head_full d) _ _ (a • unit (point S)) := by
  rw [scalar]
  apply (Raw.run (head d) (𝟙 (spec S))).cls_congr
  exact (dn_unit (DR.base _ σ) (𝟙 _) 0 (z σ d a)).trans
    ((congrArg _ (base_z σ d a)).trans
      (dn_unit (down S _) (𝟙 _) 0 (constant a (𝟙 _))).symm)

omit hσ in
lemma ev_extend {A B : AffCoeff R} (f : A.Hom B) (i y) :
    (B.ev σ).f i ((f.extend.app (sp σ)).f i y) =
      (f.app σ).f i ((A.ev σ).f i y) :=
  congrArg (fun g => Cx.Hom.f g i y) (f.ev σ)

lemma cmp_scalar [Concrete]
    (v : (box 0 d σ).X 0) (hv : (box 0 d σ).d 0 v = 0)
    (h : ∀ w : ((rhs R d).val σ).X 0, (0 < d → DR.val w = Forms.C σ a) →
      ((left R d).app σ).f 0 v = ((right R d).app σ).f 0 w) :
    cmp σ d (point S) 0 (atH 0 d σ 0 ((box ..).cls _ hv)) =
      DR.lower (head_full d) _ _ (a • unit (point S)) := by
  have hi : IsScheme (point S).left := (inferInstance : IsScheme (spec S))
  have : IsScheme (restrict σ (point S)).left := hi
  rw [cmp_eq, ← rel_z σ d a hσ]
  apply congrArg
  apply (rhs_qi d (restrict σ (point S)) 0).1
  rw [abs_eq]
  apply ((hz (via R d)).val (sp σ)).cls_congr
  refine (dn_unit (left R d).extend (sp σ) 0 (((lhs R d).inj σ).f 0 v)).trans ?_
  refine Eq.trans ?_ (dn_unit (right R d).extend (sp σ) 0 (z σ d a)).symm
  apply congrArg
  apply ((via R d).ev_bijective σ 0).1
  exact (ev_extend ..).trans
    ((congrArg _ ((lhs R d).ev_inj σ 0 v)).trans
      ((h _ (fun hp ↦ read_z σ d a (𝟙 _) hp)).trans (ev_extend ..).symm))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

