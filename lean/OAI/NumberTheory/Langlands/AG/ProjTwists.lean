module

public import OAI.NumberTheory.Langlands.AG.ProjVanish
public import OAI.NumberTheory.Langlands.AG.QC.TensorExact
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.FlatProjection
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.NumberTheory.Langlands.AG.QC.Twist

/-!
# Cohomology of twists of an arbitrary module

First, a flat sheaf with vanishing over affine retains vanishing after
tensoring with the pullback of any module (when the map is flat).

Then for projective space over affine we prove acyclicity and negative
twist vanishing for arbitrary coefficient modules, and identify degree
zero via unit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k}

namespace QC

variable {X Y : Space k}

lemma flat_free (X : Space k) (ι : Type) : (free X ι).IsFlat :=
  fun A _ => inferInstanceAs (Module.Flat A (ι →₀ A))

lemma flat_cover (M : QC (Spec A)) : ∃ (N : QC (Spec A)) (p : N ⟶ M), N.IsFlat ∧ Epi p := by
  obtain ⟨_,p,h⟩ := free_quotient M
  exact ⟨_,p,flat_free ..,h.epi⟩

private lemma unit_tensor (f : X ⟶ Y) [HasPush f] (M N : QC Y) :
    (pullPushAdj f).unit.app (M.tensor N) =
      tensorHom ((pullPushAdj f).unit.app M) (𝟙 N) ≫
      projectionMap f ((pull f).obj M) N := by
  apply push_ext
  erw [Functor.map_comp,Category.assoc,projectionMap_counit,pull_tensorHom]
  erw [pushCounit, (pullPushAdj f).left_triangle_components,
    ← tensorHom_comp, pushCounit, (pullPushAdj f).left_triangle_components,
    (pull f).map_id, Category.id_comp, tensorHom_id]
  rfl

variable [QcSepScheme X]

lemma IsFlat.isIso_unit [QcSepScheme Y] {f : X ⟶ Y} [HasPush f] {N : QC Y}
    (h : N.IsFlat) (hu : IsIso ((pullPushAdj f).unit.app (unit Y))) :
    IsIso ((pullPushAdj f).unit.app N) := by
  rw [← NatTrans.isIso_app_iff_of_iso _ (tensorLid N), unit_tensor]
  have := h.isIso_projectionMap f ((QC.pull f).obj (unit Y))
  exact IsIso.comp_isIso' (inferInstanceAs
    (IsIso ((tensorRight N).map ((pullPushAdj f).unit.app (unit Y))))) this

/-- Descending induction on cohomological degree. -/
lemma descend {P : ℕ → Prop} {d : ℕ} (high : ∀ i ≥ d, P i)
    (step : ∀ i, P (i+1) → P i) (i : ℕ) : P i := by
  rcases le_total i d with h | h
  · exact Nat.decreasingInduction (motive := fun i _ => P i)
      (fun j _ => step j) (high d le_rfl) h
  · exact high i h

variable [HigherAPI]

lemma vanish_tensor {f : X ⟶ Spec A} (hf : Flat f) {M : QC X} (hm : M.IsFlat) {n : ℕ}
    (hv : ∀ i ≥ n, IsZero ((rpush f i).obj M)) :
    ∀ i ≥ n, ∀ N : QC (Spec A),
      IsZero ((rpush f i).obj (((pull f).obj N).tensor M)) := by
  have := hf.leftExact
  have := hm.tensorRight_leftExact
  obtain ⟨d,hd⟩ := HigherAPI.cd f
  obtain ⟨l⟩ := HigherAPI.les f
  refine descend (d := d) ?_ ?_
  · exact fun i hi _ _ => hd i hi _
  intro i ih hi N
  obtain ⟨F,p,hF,hp⟩ := flat_cover N
  have h := ((SEPair.kernel p).map (pull f)).map (tensorRight M)
  refine (l.exact₃ h i).isZero ?_ (ih (by omega) _)
  obtain ⟨e⟩ := HigherAPI.projection f F (fun y => hF y) i
  exact ((tensorRight F).map_isZero (hv i hi)).of_iso
    ((rpush f i).mapIso (tensorComm _ _) ≪≫ (e.app M).symm)

lemma epi_unit_of_acyclic {f : X ⟶ Spec A} [HasPush f] (hf : Flat f)
    (hu : IsIso ((pullPushAdj f).unit.app (unit _)))
    (hv : ∀ M, ((pull f).obj M).AcyclicOver f) (M) :
    Epi ((pullPushAdj f).unit.app M) := by
  have := hf.leftExact
  obtain ⟨l⟩ := HigherAPI.les f
  obtain ⟨F,p,hF,hp⟩ := flat_cover M
  have he := (l.exact₃ ((SEPair.kernel p).map (pull f)) 0).epi' (hv _ 0)
  rw [rpush_zero] at he
  have he' : Epi ((pull f ⋙ push f).map p) := he
  have hu' := hF.isIso_unit hu
  have : Epi ((𝟭 _).map p ≫ (pullPushAdj f).unit.app M) := by
    rw [(pullPushAdj f).unit.naturality]
    infer_instance
  exact epi_of_epi ((𝟭 _).map p) _

end QC

namespace ProjSpace

variable [Grass.API]

lemma flat_π (X : Space k) (ι : Type) [Finite ι] : Flat (π X ι) :=
  (Grass.smooth_π (free_hasRank X ι).isBundle 1).flat

variable (A) [HigherAPI] [ExtensionAPI]

lemma vanish_twist (r : ℕ) (d : ℤ) (hd : -(r : ℤ) < d)
    (i : ℕ) (hi : i = 0 → d < 0) (M : QC (Spec A)) :
    IsZero ((rpush (π (Spec A) (Fin r)) i).obj
      (((pull (π (Spec A) (Fin r))).obj M).twist (O1 (Spec A) (Fin r)) d)) := by
  have := qcs (Spec A) (Fin r)
  have hf : (O (Spec A) r d).IsFlat := (Line.isLine _).isBundle.isFlat
  refine vanish_tensor (flat_π ..) hf ?_ i le_rfl M
  rintro (_ | j) hj
  · rw [rpush_zero]
    exact push_zero_O A r d hd (hi (by omega))
  · exact acyclic_O A r d hd j

lemma unit_pull {r : ℕ} [HasPush (π (Spec A) (Fin r))] (hr : 0 < r) (M : QC (Spec A)) :
    IsIso ((pullPushAdj (π (Spec A) (Fin r))).unit.app M) := by
  have := qcs (Spec A) (Fin r)
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have := faithful_pull (Spec A) (Fin r)
  have := (pullPushAdj (π (Spec A) (Fin r))).unit_mono_of_L_faithful M
  suffices Epi ((pullPushAdj (π (Spec A) (Fin r))).unit.app M) from
    isIso_of_mono_of_epi _
  refine epi_unit_of_acyclic (flat_π ..) (unitStructure ..) (fun N i => ?_) M
  exact (vanish_twist A r 0 (by omega) (i+1) (by omega) N).of_iso
    ((rpush _ _).mapIso (twistZeroIso _ _).symm)

end ProjSpace
end OAI.NumberTheory.Langlands.AG
