module

public import OAI.NumberTheory.Langlands.AG.PBPushAPI.PBAPI
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
import OAI.NumberTheory.Langlands.AG.ProjTwists
import OAI.NumberTheory.Langlands.AG.QC.UnitBase
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.Grass.Pullback
import OAI.NumberTheory.Langlands.AG.QC.Twist

/-!
# Cohomology of projective bundles

Proof of `PBPushAPI` by the case of projective space over affine
and flat base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC

namespace ProjB

variable {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] {E : QC X} {r : ℕ}

private lemma chart (he : E.HasRank r) (p : X.Pt) :
    ∃ (A : CommAlgCat.{0} k) (j : Spec A ⟶ X),
      OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ Flat j ∧
      ∃ a, IsPullback a (ProjSpace.π (Spec A) (Fin r)) (Grass.π E 1) j ∧
        Nonempty (((O1 E).pull a).sheaf ≅ (ProjSpace.O1 (Spec A) (Fin r)).sheaf) := by
  obtain ⟨A,x,hx,hp,⟨b⟩⟩ := he.exists_chart_basis p
  obtain ⟨e⟩ := free_of_basis b
  let u := Grass.congr 1 e
  refine ⟨A,ofPoint x,hx,(range_ptMap_ofPoint x).ge hp,hx.flat,
    u.inv ≫ Grass.pullback _ E 1, ?_, ⟨Grass.preIso 1 (.of_isIso e.hom)⟩⟩
  exact (Grass.isPullback (ofPoint x) E 1).of_iso u (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) rfl (by simp) (by simp)

variable [Grass.API] [ExtensionAPI] [HigherAPI]

private lemma vanish (he : E.HasRank r) {d : ℤ} (hd : -(r : ℤ) < d)
    (i : ℕ) (hi : i = 0 → d < 0) (M : QC X) :
    IsZero ((rpush (Grass.π E 1) i).obj (((pull (Grass.π E 1)).obj M).twist (O1 E) d)) := by
  have := Grass.qcs (E := E) (fun _ x => (he x).finite) 1
  refine zero_open (fun p => ?_)
  obtain ⟨A,j,hj,hp,hf,a,sq,⟨e⟩⟩ := chart he p
  have := ProjSpace.qcs (Spec A) (Fin r)
  obtain ⟨u⟩ := HigherAPI.flat sq hf i
  exact ⟨_,j,hj,hp,(ProjSpace.vanish_twist A r d hd i hi ((pull j).obj M)).of_iso
    (u.app (((pull (Grass.π E 1)).obj M).twist (O1 E) d) ≪≫
      (rpush _ _).mapIso (tensorIso (pullComm sq.toCommSq M) (Line.powIso _ _ e d)))⟩

private lemma iso [HasPush (Grass.π E 1)]
    (he : E.HasRank r) (hr : 0 < r) (M : QC X) :
    IsIso ((pullPushAdj (Grass.π E 1)).unit.app M) := by
  have := Grass.qcs (E := E) (fun _ x => (he x).finite) 1
  refine iso_open _ (fun p => ?_)
  obtain ⟨A,j,hj,hp,hf,a,sq,_⟩ := chart he p
  have := ProjSpace.qcs (Spec A) (Fin r)
  exact ⟨_,j,hj,hp,iso_pull_unit sq hf (ProjSpace.unit_pull A hr _)⟩

end ProjB

lemma pbPushAPI [Grass.API] [ExtensionAPI] [HigherAPI] : PBPushAPI where
  acyclic he _ hd M i := ProjB.vanish he hd (i+1) (by omega) M
  zero he _ hd hn M := by rw [← rpush_zero]; exact ProjB.vanish he hd 0 (fun _ => hn) M
  pull_acyclic he hr M i := (ProjB.vanish he (d := 0) (by omega) (i+1) (by omega) M).of_iso
    ((rpush _ _).mapIso (twistZeroIso _ _).symm)
  unit he hr M := ProjB.iso he hr M

end OAI.NumberTheory.Langlands.AG
