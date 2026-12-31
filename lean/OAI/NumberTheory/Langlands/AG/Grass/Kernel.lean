module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.QuotientPoint.Kernel

/-!
# The tautological submodule
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k} {M : QC X} {r : ℕ}

namespace Grass

/-- The tautological kernel bundle (a bundle when `M` is). -/
def K (M : QC X) (r : ℕ) : QC (Grass M r) :=
  QC.mk'
    (fun x ↦ ModuleCat.of _ x.pt.kernel)
    (fun _ h ↦ (M.mapL _ (base_map_eq h)).restrict (kernel_le h))
    (fun _ v ↦ Subtype.ext (M.map_id _ v.1))
    (fun _ _ h h' v ↦ Subtype.ext (M.map_map _ _ (base_map_eq h) (base_map_eq h') v.1))
    (by
      rintro A B x _ φ rfl
      exact x.pt.isBC_kernel (M.isBC φ rfl))

/-- Tautological inclusion. -/
def ι (M : QC X) (r : ℕ) : K M r ⟶ (QC.pull (π M r)).obj M :=
  QC.Hom.mk' (fun x ↦ x.pt.kernel.subtype) (fun _ _ _ ↦ rfl)

lemma injective_ι (x : Grass M r A) : Function.Injective ((ι M r).app x) :=
  x.pt.kernel.injective_subtype

lemma exact_ι_q (x : Grass M r A) :
    Function.Exact ((ι M r).app x) ((q M r).app x) :=
  LinearMap.exact_subtype_mkQ x.pt.kernel

lemma isBundle_K (r : ℕ) (h : M.IsBundle) : (K M r).IsBundle :=
  fun _ x ↦ x.pt.finiteProjective_kernel (h _)

lemma hasRank_K (r : ℕ) {n : ℕ} (h : M.HasRank n) : (K M r).HasRank (n-r) :=
  fun _ x ↦ x.pt.hasRank_kernel (h _)

end Grass
end OAI.NumberTheory.Langlands.AG
