module

public import OAI.NumberTheory.Langlands.AG.BuildModel
public import OAI.NumberTheory.Langlands.AG.GPush
public import OAI.NumberTheory.Langlands.AG.SplitAPI

/-!
# Identifying Chow homology via models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace SplitGrading

variable {M N : Type*}
variable [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
variable {G : ℤ → Submodule ℚ M} {H : ℤ → Submodule ℚ N}

lemma reflects (s : SplitGrading G) (t : SplitGrading H) (f : M →ₗ[ℚ] N)
    (hf : ∀ ⦃i x⦄, x ∈ G i → f x ∈ H i) (hi : Function.Injective f)
    {i : ℤ} {x : M} (h : f x ∈ H i) : x ∈ G i := by
  have : gradeProj G i x = x := hi ((s.map_proj t f hf i x).trans (t.proj_self h))
  exact this ▸ s.proj_mem i x

end SplitGrading

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

omit [ChowField k] in
/-- Unrestricted support notation. -/
abbrev fwd (f : X ⟶ Y) : G.all X →ₗ[ℚ] G.all Y := G.push f _ _

omit [ChowField k] in
lemma fwd_id [GPushAPI k] [FTSep X] (x : G.all X) : fwd (𝟙 X) x = x := by
  rw [fwd, G.push_id (Set.Subset.refl _), G.incl_id]

omit [ChowField k] in
lemma fwd_comp [GPushAPI k] [FTSep X] [FTSep Y] [FTSep Z]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Proper f) (hg : Proper g) (x : G.all X) :
    fwd (f ≫ g) x = fwd g (fwd f x) :=
  G.push_comp (t := Set.univ) (u := Set.univ) hf hg (fun _ _ => trivial) (fun _ _ => trivial) x

variable (k) in
/-- G input. -/
class GModelAPI : Prop where
  bijective {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (h : PerfectEquiv p f) :
    Function.Bijective (fwd f)
  fwd_grade {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (h : Proper f) {i : ℤ} {x : G.all X} :
    x ∈ G.grading X i → fwd f x ∈ G.grading Y i

variable [BM (Space k)]

variable (k) in
/-- Identification of the BM theory with G via models. -/
class ModelBM where
  τ {X : Space k} (M : Model X) : G.all M.S →ₗ[ℚ] CH X
  split (X : Space k) [Good X] : SplitGrading (grade X)
  bijective {X : Space k} [Good X] (M : Model X) : Function.Bijective (τ M)
  mem {X : Space k} [Good X] (M : Model X) {i : ℤ} {x : G.all M.S} :
    τ M x ∈ grade X i ↔ x ∈ G.grading M.S i
  natural {X Y : Space k} [Good X] [Good Y] {M : Model X} {N : Model Y}
      {f : X ⟶ Y} {a : M.S ⟶ N.S}
      (s : ModelArrow M N f a) (hf : BProper f) (x : G.all M.S) :
    push f (τ M x) = τ N (fwd a x)

export ModelBM (τ)

namespace Model

variable [ModelBM k]

export ModelBM (τ bijective)

lemma τ_mem [Good X] (M : Model X) {i : ℤ} {x : G.all M.S} :
    τ M x ∈ grade X i ↔ x ∈ G.grading M.S i :=
  ModelBM.mem M

lemma τ_proj [GSplitAPI k] [Good X] (M : Model X) (i : ℤ) (x : G.all M.S) :
    τ M (gradeProj (G.grading M.S) i x) = gradeProj (grade X) i (τ M x) :=
  (G.split _).map_proj (ModelBM.split X) _ (fun _ _ => M.τ_mem.mpr) i x

lemma τ_refine [BMLaws (Space k)] [Good X] (M : Model X) [QP S] {a : S ⟶ M.S}
    (ha : PerfectEquiv p a) (x : G.all S) :
    τ (M.refine ha) x = τ M (fwd a x) :=
  (push_id _).symm.trans (ModelBM.natural
    (show ModelArrow (M.refine ha) M (𝟙 X) a from Category.comp_id _) (.id X) x)

end Model

lemma ModelArrow.push [ModelBM k] [Good X] [Good Y] {M : Model X} {N : Model Y}
    {f : X ⟶ Y} {a : M.S ⟶ N.S} (s : ModelArrow M N f a) (hf : BProper f) (x : G.all M.S) :
    push f (τ M x) = τ N (fwd a x) :=
  ModelBM.natural s hf x

variable [ChowModelAPI k]

lemma exists_model (X : Space k) [Good X] : Nonempty (Model X) := by
  obtain ⟨S,_,m,h⟩ := good_model p X
  exact ⟨S,inferInstance,m,h⟩

lemma arrow_exists [Refinement k] [Good X] [Good Y] (N : Model Y) (f : X ⟶ Y) :
    ∃ (M : Model X) (a : M.S ⟶ N.S), ModelArrow M N f a := by
  have := ChowModelAPI.zariski Y
  exact ModelArrow.exists_lift ⟨ChowModelAPI.zariski X, exists_model X⟩ N f

lemma Model.eqv [Good X] (M : Model X) : BEquiv M.m := bequiv_of_model M.pe

end ChowBuild
end OAI.NumberTheory.Langlands.AG
