module

public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.QC.Secs
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.ExactAPI
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Acyclicity tools
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

namespace QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {M N T : QC X} {f : X ⟶ Y}
variable {A : CommAlgCat.{0} k}

lemma Acyclic.of_iso (h : M.Acyclic) (e : N ≅ M) : N.Acyclic :=
  fun i => (h i).of_iso ((coh X _).mapIso e)

lemma AcyclicOver.of_iso (h : M.AcyclicOver f) (e : N ≅ M) : N.AcyclicOver f :=
  fun i => (h i).of_iso ((rpush f _).mapIso e)

lemma pushSecEquiv_unit (f : X ⟶ Y) [HasPush f] {M : QC Y} (s : M.Sec) :
    pushSecEquiv f _ (s.map ((pullPushAdj f).unit.app M)) = s.pull f := by
  rw [pushSecEquiv_apply, Sec.pull_map, ← Sec.map_comp,pushCounit]
  erw [(pullPushAdj f).left_triangle_components M, Sec.map_id]

lemma unit_sections_surj (f : X ⟶ Y) [HasPush f] {M : QC Y}
    (h : Function.Surjective (Sec.pull f (M := M))) :
    Function.Surjective (Sec.map ((pullPushAdj f).unit.app M)) := by
  intro t
  obtain ⟨s,e⟩ := h (pushSecEquiv f _ t)
  exact ⟨s,(pushSecEquiv f _).injective ((pushSecEquiv_unit f s).trans e)⟩

lemma Sec.surj_of_iso {M N : QC Y} (e : N ≅ M)
    (h : Function.Surjective (Sec.pull f (M := M))) :
    Function.Surjective (Sec.pull f (M := N)) := by
  intro t
  obtain ⟨s,w⟩ := h (t.map ((QC.pull f).map e.hom))
  exact ⟨s.map e.inv, by rw [Sec.pull_map,w, ← Sec.map_comp, ← Functor.map_comp,
    Iso.hom_inv_id,(QC.pull f).map_id,Sec.map_id]⟩

lemma epi_coh_zero [HasPush (toPt X)] (a : M ⟶ N)
    (h : Function.Surjective (Sec.map a)) : Epi ((coh X 0).map a) := by
  rw [coh_zero,ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨s,e⟩ := h (secsEquiv N x)
  obtain ⟨y,rfl⟩ := (secsEquiv M).surjective s
  exact ⟨y,(secsEquiv N).injective ((secsEquiv_naturality ..).trans e)⟩

lemma isZero_of_sections {M : QC (Spec A)} (h : Subsingleton M.Sec) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).mpr (spec_hom_ext fun m => ?_)
  change m = 0
  exact (specMap_id m).symm.trans
    (congrArg (fun s => Sec.eval s (𝟙 A)) (h.elim (specSec m) 0))

lemma pushSpec_zero (f : X ⟶ Spec A) [HasPush f] (h : Subsingleton M.Sec) :
    IsZero ((push f).obj M) :=
  isZero_of_sections ⟨fun _ _ => (pushSecEquiv f _).injective (h.elim _ _)⟩

lemma epi_of_sections {M N : QC (Spec A)} (a : M ⟶ N) (h : Function.Surjective (Sec.map a)) :
    Epi a := by
  constructor
  intro _ f g e
  apply spec_hom_ext
  intro m
  obtain ⟨s,hs⟩ := h (specSec m)
  have he : a.app (𝟙 A) (s.eval (𝟙 A)) = m :=
    (congrArg (fun z => Sec.eval z (𝟙 A)) hs).trans (specMap_id m)
  rw [← he]
  exact congrArg (fun j => Hom.app j (𝟙 A) (s.eval (𝟙 A))) e

lemma epi_unit_spec (f : X ⟶ Spec A) [HasPush f] {M : QC (Spec A)}
    (h : Function.Surjective (Sec.pull f (M := M))) :
    Epi ((pullPushAdj f).unit.app M) :=
  epi_of_sections _ (unit_sections_surj f h)

variable [HigherAPI] [QcSepScheme X] [QcSepScheme Y]

lemma Acyclic.of_affine (ha : IsAffine X) (M : QC X) : M.Acyclic :=
  (HigherAPI.acyclic_iff _).mpr (HigherAPI.acyclicOver_affine (ha.affine .pt _) M)

lemma acyclicOver_push_affine [QcSepScheme Z]
    (hf : Affine f) (g : Y ⟶ Z) (M : QC X) :
    ((push f).obj M).AcyclicOver g ↔ M.AcyclicOver (f ≫ g) :=
  forall_congr' (fun i => by
    obtain ⟨e⟩ := HigherAPI.affine_comp hf g (i+1)
    exact ⟨(·.of_iso (e.app M)),(·.of_iso (e.app M).symm)⟩)

lemma acyclic_push_affine (hf : Affine f) (M : QC X) :
    ((push f).obj M).Acyclic ↔ M.Acyclic := by
  rw [HigherAPI.acyclic_iff, HigherAPI.acyclic_iff, acyclicOver_push_affine hf]
  rfl

lemma acyclicOver_spec (f : X ⟶ Spec A) (M : QC X) : M.AcyclicOver f ↔ M.Acyclic := by
  constructor
  · intro h i
    obtain ⟨e⟩ := HigherAPI.comp_affine f
      ((IsAffine.spec A).affine .pt (toPt _)) (i+1)
    exact (evalPt k).map_isZero (((push _).map_isZero (h i)).of_iso (e.app M))
  · intro h i
    obtain ⟨e⟩ := HigherAPI.comp_affine f
      ((IsAffine.spec A).affine .pt (toPt _)) (i+1)
    let N := (rpush f (i+1)).obj M
    have z : IsZero ((secs _).obj N) := (h i).of_iso ((evalPt k).mapIso (e.app M).symm)
    apply isZero_of_sections
    refine ⟨fun x y => (secsEquiv N).symm.injective ?_⟩
    have e (x : N.Sec) : (secsEquiv N).symm x = 0 :=
      ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).mp z) _
    exact (e x).trans (e y).symm

lemma mono_coh {a : M ⟶ N} {b : N ⟶ T} (h : SEPair a b)
    (hs : Function.Surjective (Sec.map b)) (ht : T.Acyclic) (i : ℕ) :
    Mono ((coh X (i+1)).map a) := by
  obtain ⟨d⟩ := HigherAPI.les_coh X
  cases i with
  | zero =>
    have := epi_coh_zero b hs
    exact (d.exact₁ h 0).mono ((cancel_epi ((coh X 0).map b)).mp (by
      rw [(d.exact₃ h 0).zero,comp_zero]))
  | succ i => exact (d.exact₁ h _).mono' (ht i)

lemma mono_coh_cut {i : Y ⟶ X} [HasPush i] (hi : Affine i)
    {a : M ⟶ N} (h : SEPair a ((pullPushAdj i).unit.app N))
    (e : N ≅ T)
    (hs : Function.Surjective (Sec.pull i (M := T)))
    (ht : ((pull i).obj T).Acyclic)
    (r : ℕ) :
    Mono ((coh X (r+1)).map a) :=
  mono_coh h (unit_sections_surj i (Sec.surj_of_iso e hs))
    ((acyclic_push_affine hi _).mpr (ht.of_iso ((pull i).mapIso e))) r

end QC
end OAI.NumberTheory.Langlands.AG
