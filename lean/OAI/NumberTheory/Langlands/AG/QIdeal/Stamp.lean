module

public import OAI.NumberTheory.Langlands.AG.QC.Image
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Presentation by a line (stamp)

Map from line to unit, inducing a locally principal ideal. Encodes an
effective Cartier divisor under a non-zero-divisor condition.
We do not impose that condition so stamps pull strictly to all spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace QIdeal
open QC

structure Stamp (X : Space k) where
  L : Line X
  e : L.sheaf ⟶ unit X

namespace Stamp

variable (s : Stamp X)

def pull (f : Y ⟶ X) : Stamp Y where
  L := s.L.pull f
  e := (QC.pull f).map s.e

@[simp] lemma L_pull (f : Y ⟶ X) : (s.pull f).L = s.L.pull f := rfl
lemma pull_id : s.pull (𝟙 _) = s := rfl
lemma pull_comp (f : Z ⟶ Y) (g : Y ⟶ X) : s.pull (f ≫ g) = (s.pull g).pull f := rfl

def ideal : QIdeal X := imageIdeal s.e
@[simp] lemma ideal_pull (f : Y ⟶ X) : (s.pull f).ideal = s.ideal.pull f := rfl

lemma fg : s.ideal.FG :=
  imageIdeal_fg _ (fun _ x => (s.L.isLine x).toFiniteProjective.finite)

lemma app_frame {x : X A} (b : s.L.Frame x) (m : s.L.sheaf.obj x) :
    (s.e.app x m : A) = b.coeff m * s.e.app x b.vec := by
  conv_lhs => rw [← b.coeff_smul_vec m]
  rw [QC.Hom.app_smul]
  rfl

lemma val_frame {x : X A} (b : s.L.Frame x) :
    s.ideal.val x = Ideal.span ({s.e.app x b.vec} : Set A) := by
  apply le_antisymm
  · rintro _ ⟨m,rfl⟩
    rw [QC.Hom.appL_apply, s.app_frame b m]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact ⟨b.vec,rfl⟩

lemma principal : s.ideal.Principal := by
  intro _ _ x
  obtain ⟨b⟩ := Line.Frame.nonempty s.L x
  exact ⟨_,s.val_frame b⟩

def sec : s.L.dual.sheaf.Sec where
  eval x := s.e.appL x
  naturality {A B x y} φ h := by
    change ((dual s.L.bund).map φ h (s.e.appL x) : _ →ₗ[B] _) = s.e.appL y
    apply (s.L.sheaf.isBC φ h).ext
    intro m
    exact (happ_map (E := s.L.bund) (N := unit X) φ h _ _).trans
      (s.e.naturality φ h m).symm

lemma sec_pull (f : Y ⟶ X) : (s.pull f).sec = s.sec.pull f := rfl

lemma coeff_sec {x : X A} (b : s.L.Frame x) :
    b.dual.coeff (s.sec.eval x) = s.e.app x b.vec := rfl

lemma nonvanishing_sec : s.sec.nonvanishing = s.ideal.good := by
  ext p
  induction p using Pt.inductionField with
  | point _ x =>
    obtain ⟨b⟩ := Line.Frame.nonempty s.L x
    rw [s.sec.point_mem_nonvanishing_frame b.dual, s.coeff_sec, mem_good,
      s.val_frame b, Ideal.span_singleton_le_iff_mem]

end Stamp
end QIdeal
end OAI.NumberTheory.Langlands.AG
