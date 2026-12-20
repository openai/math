module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Fits
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Tensor

/-!
# Sandwich estimates for powers

Ample estimates for a linearly varying bundle, with linearly
growing twist.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
namespace AG.Bundle.Fits

variable {R : Type} [CommRing R] {X : Space R}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : Bundle X ι} {V : Bundle X κ} {lo hi lo' hi' : Line X}

lemma reindex (h : U.Fits lo hi) (e : ι ≃ κ) :
    (U.reindex e).Fits lo hi :=
  h.of_maps (perm_mem U e) ⟨_, Mat.perm_mul_symm _⟩
    (perm_symm_mem U e) ⟨_, Mat.perm_mul_symm _⟩

lemma tensor (h : U.Fits lo hi) (h' : V.Fits lo' hi') :
    (U.tensor V).Fits (lo + lo') (hi + hi') where
  lower := by
    obtain ⟨a,_,_,f,hf,ef⟩ := h.lower
    obtain ⟨b,_,_,g,hg,eg⟩ := h'.lower
    have z := kron_mem hf hg
    rw [tensor_twist, twist_tensor, tensor_free, twist_twist] at z
    exact ⟨a × b,inferInstance,inferInstance,_,z,ef.kron eg⟩
  upper := by
    obtain ⟨a,_,_,f,hf,mf⟩ := h.upper
    obtain ⟨b,_,_,g,hg,mg⟩ := h'.upper
    have z := kron_mem hf hg
    rw [tensor_twist, twist_tensor, tensor_free, twist_twist] at z
    exact ⟨a × b,inferInstance,inferInstance,_,z,mf.kron mg⟩

lemma twist_of_fits {L : Line X} (h : U.Fits lo hi) (h' : L.bundle.Fits lo' hi') :
    (U.twist L).Fits (lo + lo') (hi + hi') := by
  rw [← tensor_bundle_right]
  exact (h.tensor h').reindex _

end AG.Bundle.Fits

namespace C11EC
open AG Filter

variable [AmpleFacts]
  {I ι : Type} [Fintype I] [Fintype ι] [DecidableEq ι]
  (U : Bundle (mp I) ι)

lemma fits_box :
    ∀ᶠ a : ℕ in atTop, U.Fits (-(a • boxL axis)) (a • boxL axis) := by
  filter_upwards [AmpleFacts.mono axis U, AmpleFacts.epi axis U] with n ⟨d,hd⟩ ⟨e,he⟩
  exact ⟨⟨Fin e,inferInstance,inferInstance,he⟩, ⟨Fin d,inferInstance,inferInstance,hd⟩⟩

lemma fits_twists_box (L : Line (mp I)) :
    ∃ a : ℕ, ∀ n : ℕ, 1 ≤ n →
      (U.twist (n • L)).Fits (-(n • a • boxL axis)) (n • a • boxL axis) := by
  obtain ⟨a,ha,hb⟩ := ((fits_box (U.twist L)).and (fits_box L.bundle)).exists
  refine ⟨a, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simpa only [one_smul]
  | succ n hn ih =>
    simpa only [Bundle.twist_twist, add_smul, one_smul, neg_add] using ih.twist_of_fits hb

end C11EC
end OAI.NumberTheory.BSD.RADCOM
