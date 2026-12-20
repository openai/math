module

public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Tensor
import OAI.NumberTheory.BSD.RADCOM.EC.H.Serre
import OAI.NumberTheory.BSD.RADCOM.EC.H.KoszulSections

/-! Lifting and extending bundle maps after a high twist. -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open Bundle Filter

variable {A : Type} [CommRing A] {X : Space A}
variable {a b c : Type} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  {U : Bundle X a} {V : Bundle X b}

namespace Line.Polar

variable {L : Line X} (h : L.Polar)
include h

lemma eventually_lift_sect {f} (hf : f ∈ U.hom V) (he : Mat.SplitEpi f) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ (V.twist (n • L)).sects,
      ∃ t ∈ (U.twist (n • L)).sects, f * t = s := by
  have := h.ample.admissible
  obtain ⟨_,K,i,hi,hs⟩ := exists_ker hf he
  exact (h.eventually_acyclic K).mono fun _ hK _ =>
    lift_sect (twist_mem _ hi) (twist_mem _ hf) hs (hK 1 (by decide))

lemma eventually_lift (W : Bundle X c) {f} (hf : f ∈ U.hom V) (he : Mat.SplitEpi f) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ (W.twist (-(n • L))).hom V,
      ∃ u ∈ (W.twist (-(n • L))).hom U, f * u = g := by
  simp only [twist_left, neg_neg]
  refine (h.eventually_lift_sect (kron_mem W.dual.one_mem hf)
    ((Mat.SplitEpi.of_unit isUnit_one).kron he)).mono fun n hn g hg => ?_
  have hm : Mat.vec g ∈ ((W.ihom V).twist (n • L)).sects := by
    rw [← ihom_twist, vec_mem]
    exact hg
  obtain ⟨t,ht,htg⟩ := hn _ hm
  refine ⟨Mat.unvec t, ?_, Mat.vec_injective ?_⟩
  · rw [← vec_mem, Mat.vec_unvec, ihom_twist]; exact ht
  · rw [Mat.vec_left, Mat.vec_unvec]; exact htg

lemma eventually_extend (W : Bundle X c) {f} (hf : f ∈ U.hom V) (he : Mat.SplitMono f) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ U.hom (W.twist (n • L)),
      ∃ v ∈ V.hom (W.twist (n • L)), v * f = g := by
  refine (h.eventually_lift W.dual (dual_mem hf) he.transpose).mono fun n hn g hg => ?_
  rw [← dual_twist] at hn
  obtain ⟨v,hv,hvg⟩ := hn _ (dual_mem hg)
  refine ⟨v.transpose, mem_dual.mp hv, Matrix.transpose_injective ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hvg]

end Line.Polar
end OAI.NumberTheory.BSD.RADCOM.AG
