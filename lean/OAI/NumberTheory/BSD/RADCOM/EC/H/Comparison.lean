module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Clear

/-!
# Comparison theorem

The comparison from Čech cohomology (for a basic cover) to intrinsic
cohomology. An isomorphism for atlases and more generally for acyclic covers.
Naturality for refinements, bundle morphisms, pullbacks and base change.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Cech

variable (V : Bundle X m) {T : ι → X.Sub} {S : κ → X.Sub} {n : ℕ}

lemma chart_meet (h : Atlas T) (w : Word ι (n+1)) : (meet T w).IsChart := by
  rw [meet_succ]
  exact (h.chart _).inf (basic_meet h.basic _)

lemma affine_meet (h : Atlas T) (w : Word ι (n+1)) : (meet T w).space.IsAffine :=
  (chart_meet h w).affine

lemma exactOn_of_affine (h : BasicCover T) {U : X.Sub} (hu : U.space.IsAffine) :
    ExactOn V T U :=
  exactCover_of_affine hu _ (basic_pull h _)

lemma ref_bijective_inl_atlas (h : BasicCover T) (k : Atlas S) :
    ∀ n, Bijective (cRef V (.inl T S) n) :=
  ref_bijective_inl V h k.toBasicCover
    (fun w => exactOn_of_affine V h (affine_meet k w))

lemma ref_bijective_inr_atlas (h : Atlas T) (k : BasicCover S) :
    ∀ n, Bijective (cRef V (.inr T S) n) :=
  ref_bijective_inr V h.toBasicCover k
    (fun w => exactOn_of_affine V k (affine_meet h w))

section

variable [X.Admissible]

lemma ref_bijective_aug (h : BasicCover T) :
    ∀ n, Bijective (cRef V (.inl T (fam X)) n) :=
  ref_bijective_inl_atlas V h (atlas_fam X)

variable {V}

lemma toH_aug (h : BasicCover T) (x : HC V (Sum.elim T (fam X)) n) :
    toH V T n (cRef V (.inl T (fam X)) n x) = cRef V (.inr T (fam X)) n x :=
  (comparison V T n).spec (ref_bijective_aug V h n) x

lemma toH_bijective_iff (h : BasicCover T) :
    Bijective (toH V T n) ↔ Bijective (cRef V (.inr T (fam X)) n) := by
  rw [← (ref_bijective_aug V h n).of_comp_iff (toH V T n)]
  exact iff_of_eq (congrArg Bijective (funext (toH_aug h)))

lemma toH_fam (x : V.H n) : toH V (fam X) n x = x := by
  let T := fam X
  let r := (Refines.refl T).elim (.refl T)
  have e := toH_aug (basic_fam X) (cRef V r n x)
  rw [ref_ref,ref_ref] at e
  exact (congrArg (toH V T n) (ref_id x).symm).trans (e.trans (ref_id x))

lemma toH_ref (h : BasicCover T) (k : BasicCover S)
    {g : κ → ι} (r : Refines S T g) (x : HC V T n) :
    toH V S n (cRef V r n x) = toH V T n x := by
  let r' := ((Refines.inl T (fam X)).comp r).elim (.inr T (fam X))
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  rw [toH_aug h,ref_ref]
  have e := toH_aug k (cRef V r' n x)
  rw [ref_ref,ref_ref] at e
  exact e

lemma toH_map (h : BasicCover T) {W : Bundle X p} {a : Matrix p m X.Fn}
    (ha : a ∈ V.hom W) (x : HC V T n) :
    toH W T n (cMap T ha n x) = Bundle.Hmap ha n (toH V T n x) := by
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  rw [map_ref,toH_aug h,toH_aug h,←map_ref]
  rfl

lemma toH_pull [Y.Admissible] (h : BasicCover T) (u : Y ⟶ X) (x : HC V T n) :
    toH _ _ _ (cPull V T u n x) = V.Hpull u n (toH V T n x) := by
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  have hh := basic_pull (basic_sum h (basic_fam X)) u
  rw [toH_aug h]
  refine Eq.trans ?_ ((V.pullModel u n).eqn _).symm
  rw [pull_ref,pull_ref,toH_ref hh (basic_pull h u),toH_ref hh (basic_pull (basic_fam X) u)]

lemma toH_base (h : BasicCover T) (φ : A →+* B) (x : HC V T n) :
    toH _ _ _ (cBase V T φ n x) = V.Hbase φ n (toH V T n x) := by
  obtain ⟨x,rfl⟩ := (ref_bijective_aug V h n).2 x
  have hh := basic_base (basic_sum h (basic_fam X)) φ
  rw [toH_aug h]
  refine Eq.trans ?_ ((V.baseModel φ n).eqn _).symm
  rw [base_ref,base_ref,toH_ref hh (basic_base h φ),toH_ref hh (basic_base (basic_fam X) φ)]

end

theorem toH_bijective (h : Atlas T) (n : ℕ) : Bijective (toH V T n) := by
  have := h.admissible
  exact (toH_bijective_iff h.toBasicCover).mpr
    (ref_bijective_inr_atlas V h (basic_fam X) n)

/-- The comparison is an isomorphism on every atlas. -/
def toHEquiv (h : Atlas T) (n : ℕ) : HC V T n ≃ₗ[A] V.H n :=
  LinearEquiv.ofBijective _ (toH_bijective V h n)

lemma toHEquiv_apply (h : Atlas T) (x : HC V T n) :
    toHEquiv V h n x = toH V T n x := rfl

variable {V}

lemma exactCover_iff (h : Atlas T) : ExactCover V T ↔ V.Acyclic :=
  forall_congr' fun n => forall_congr' fun _ => (toHEquiv V h n).toEquiv.subsingleton_congr

lemma exactOn_iff (h : Atlas T) {U : X.Sub} (hu : U.Basic) :
    ExactOn V T U ↔ (V.pull U.ι).Acyclic :=
  exactCover_iff (atlas_pull h hu.chartAffine)

/-- Acyclic-cover theorem: comparison is an isomorphism if there is
no positive (intrinsic) cohomology on the intersections. -/
theorem toH_bijective_of_acyclic [X.Admissible] (h : BasicCover T)
    (k : ∀ {d} (w : Word ι (d+1)), (V.pull (meet T w).ι).Acyclic)
    (n : ℕ) : Bijective (toH V T n) :=
  (toH_bijective_iff h).mpr <|
    ref_bijective_inr V h (basic_fam X)
      (fun w => (exactOn_iff (atlas_fam X) (basic_meet h.basic w)).mpr (k w)) n

end Cech
end OAI.NumberTheory.BSD.RADCOM.AG
