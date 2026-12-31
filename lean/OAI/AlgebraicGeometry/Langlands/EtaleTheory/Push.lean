module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Complex

/-! # Derived pushforward for adic complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space Function

variable {X Y Z : Spc} {S : Site} {ℓ : ℕ}

namespace ProCoeff

variable {A B C : ProCoeff ℓ X}
variable (f : X ⟶ Y) (g : Y ⟶ Z)

@[instance_reducible]
def push (A : ProCoeff ℓ X) (f : X ⟶ Y) : ProCoeff ℓ Y where
  obj n := (A.obj n).push f
  step n := (A.step n).push f
  killed n := (A.killed n).push f

def Hom.push (a : A.Hom B) : (A.push f).Hom (B.push f) where
  app n := (a.app n).push f
  comm n := congrArg (fun b => b.push f) (a.comm n)

lemma SES.push {a : A.Hom B} {b : B.Hom C} (s : SES a b) : SES (a.push f) (b.push f) :=
  fun n _ u => s n (pb.fst f u)

lemma Descent.push (h : A.Descent S) : (A.push f).Descent S :=
  fun n => (h n).push f

def pushComp (A : ProCoeff ℓ X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (A.push (f ≫ g)).Hom ((A.push f).push g) where
  app n := (A.obj n).pushComp f g
  comm n := ((A.step n).pushComp f g).symm

lemma local_pushComp (A : ProCoeff ℓ X) (S : Site) : (A.pushComp f g).Local S :=
  fun n => Coeff.Hom.local_of fun _ u _ =>
    Cx.Hom.qi_of_bijective _ ((A.obj n).pushComp_bijective f g u)

/-- Hypercohomology pushforward. -/
@[instance_reducible]
def image (A : ProCoeff ℓ X) (S : Site) (f : X ⟶ Y) (i : ℕ) : Adic ℓ S Y :=
  ((A.derived S).push f).coh S i

def intoImage (A : ProCoeff ℓ X) (S : Site) (f : X ⟶ Y) (i) :
    ((A.push f).coh S i).Hom (A.image S f i) :=
  ((A.unit S).push f).coh S i

lemma Descent.intoImage (h : A.Descent S) (i) : (A.intoImage S f i).Bijective := by
  have l : ((A.unit S).push f).Local S :=
    fun n => Coeff.Hom.local_of fun _ u _ => ((h n).pull (pb.fst f u)).qi
  exact l.coh i

variable (S)

def Hom.image (a : A.Hom B) (i) : (A.image S f i).Hom (B.image S f i) :=
  ((a.derived S).push f).coh S i

lemma Hom.Local.image {S} {a : A.Hom B} (h : a.Local S) (i) :
    (a.image S f i).Bijective := by
  have l : ((a.derived S).push f).Local S :=
    fun n => Coeff.Hom.local_of fun _ _ hu => ((h n).pull (S.fst f hu)).qi
  exact l.coh i

namespace SES

variable {a : A.Hom B} {b : B.Hom C} (s : SES a b)
include s

def δimage (i) : (C.image S f i).Hom (A.image S f (i+1)) :=
  ((s.derived S).push f).δ S i

lemma image_injective : (a.image S f 0).Injective :=
  ((s.derived S).push f).injective S

lemma image_exact_middle (i) : Adic.Exact (a.image S f i) (b.image S f i) :=
  ((s.derived S).push f).exact_middle S i

lemma image_exact_right (i) : Adic.Exact (b.image S f i) (s.δimage S f i) :=
  ((s.derived S).push f).exact_right S i

lemma image_exact_left (i) : Adic.Exact (s.δimage S f i) (a.image S f _) :=
  ((s.derived S).push f).exact_left S i

end SES

/-! ## Compatibility with shifts -/

lemma image_acyclic (h : ∀ n, ∀ ⦃U⦄ (u : U ⟶ X), ((A.obj n).val u).Acyclic) (i) :
    (A.image S f i).Vanishes := by
  have d : A.Descent S := fun n _ u _ _ =>
    Coeff.desc_of_acyclic _ (fun _ v => h n (v ≫ u)) _
  apply Adic.Vanishes.iso _ ⟨_,d.intoImage f i⟩
  intro n p
  let F := ((A.obj n).push f).H i
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  generalize a-b = x
  obtain ⟨M,y,rfl⟩ := F.exists_germ (x := p.x) x
  rw [(h n (pb.fst f M.u) i).allEq y 0, map_zero]

lemma idFiber_vanishes (A : ProCoeff ℓ X) (i) :
    (A.id.fiber.image S f i).Vanishes :=
  image_acyclic S f (fun _ _ _ => (Cx.Hom.qi_fiber _).mp Cx.Hom.id_qi) i

lemma image_shift_zero (A : ProCoeff ℓ X) :
    (A.shift.image S f 0).Vanishes :=
  fun n p => ⟨fun _ _ => A.id.fiberSES.image_injective S f n p
    ((A.idFiber_vanishes S f 0 n p).allEq _ _)⟩

lemma image_shift (A : ProCoeff ℓ X) (i) :
    (A.image S f i).Iso (A.shift.image S f (i+1)) :=
  ⟨_, Adic.Hom.bijective
      ((A.id.fiberSES.image_exact_right S f i).injective (A.idFiber_vanishes S f i))
      ((A.id.fiberSES.image_exact_left S f i).surjective (A.idFiber_vanishes S f _))⟩

lemma image_comp (A : ProCoeff ℓ X) (i) :
    (A.image S (f ≫ g) i).Iso (((A.derived S).push f).image S g i) :=
  Adic.Iso.trans ⟨_,((A.derived S).local_pushComp f g S).coh i⟩
    ⟨_,((A.descent_derived S).push f).intoImage g i⟩

end ProCoeff

namespace Adic

@[instance_reducible]
def dp (A : Adic ℓ S X) (f : X ⟶ Y) : ProCoeff ℓ Y :=
  A.resolved.push f

variable (A : Adic ℓ S X) (f : X ⟶ Y)

lemma descent_dp : (A.dp f).Descent S :=
  A.descent_resolved.push f

lemma coh_dp (i) : (A.dp f).coh S i = A.image f i := rfl

lemma derived_one : A.one.derived S = A.resolved := rfl

lemma image_one (i) : A.one.image S f i = A.image f i := by
  rw [ProCoeff.image, derived_one]
  exact A.coh_dp f i

lemma image_dp (g : Y ⟶ Z) (i) :
    (A.image (f ≫ g) i).Iso ((A.dp f).image S g i) := by
  rw [← image_one, dp, ← derived_one]
  exact A.one.image_comp S f g i

end Adic
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
