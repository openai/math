module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split

/-!
# Bundle sandwiches

Bounds on a vector bundle by an epi from and a mono into
multiples of lines (in exact category of bundles).
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.AG.Bundle

variable {R : Type} [CommRing R] {X : Space R} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Fits (U : Bundle X ι) (lo hi : Line X) : Prop where
  lower : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ),
    ∃ f ∈ ((free X κ).twist lo).hom U, Mat.SplitEpi f
  upper : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ),
    ∃ f ∈ U.hom ((free X κ).twist hi), Mat.SplitMono f

namespace Fits
open CategoryTheory

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {U : Bundle X ι} {V : Bundle X κ} {lo hi : Line X}

lemma pull (h : U.Fits lo hi) {Y : Space R} (u : Y ⟶ X) :
    (U.pull u).Fits (lo.pull u) (hi.pull u) where
  lower := by
    obtain ⟨a,_,_,f,hf,ef⟩ := h.lower
    have z := comap_mem u hf
    rw [pull_twist, pull_free] at z
    exact ⟨a,inferInstance,inferInstance,_, z, ef.map u.comap⟩
  upper := by
    obtain ⟨a,_,_,f,hf,mf⟩ := h.upper
    have z := comap_mem u hf
    rw [pull_twist, pull_free] at z
    exact ⟨a,inferInstance,inferInstance,_, z, mf.map u.comap⟩

lemma of_maps (h : U.Fits lo hi) {f} (hf : f ∈ U.hom V) (ef : Mat.SplitEpi f)
    {g} (hg : g ∈ V.hom U) (mg : Mat.SplitMono g) : V.Fits lo hi where
  lower :=
    let ⟨a,_,_,_,hx,ex⟩ := h.lower
    ⟨a,inferInstance,inferInstance,_, mul_mem hf hx, ef.mul ex⟩
  upper :=
    let ⟨a,_,_,_,hx,mx⟩ := h.upper
    ⟨a,inferInstance,inferInstance,_, mul_mem hx hg, mx.mul mg⟩

lemma of_unit (h : U.Fits lo hi) {V : Bundle X ι} {g} (hg : g ∈ V.hom U)
    (eg : IsUnit g) : V.Fits lo hi := by
  obtain ⟨u,rfl⟩ := eg
  exact h.of_maps (inv_mem hg u.inv_val u.val_inv) ⟨_,u.inv_val⟩ hg ⟨_,u.inv_val⟩

lemma twist (h : U.Fits lo hi) (L : Line X) :
    (U.twist L).Fits (lo + L) (hi + L) where
  lower := by
    obtain ⟨a,_,_,f,hf,ef⟩ := h.lower
    exact ⟨a,inferInstance,inferInstance,f, by rw [← twist_twist]; exact twist_mem L hf, ef⟩
  upper := by
    obtain ⟨a,_,_,f,hf,mf⟩ := h.upper
    exact ⟨a,inferInstance,inferInstance,f, by rw [← twist_twist]; exact twist_mem L hf, mf⟩

end Fits
end OAI.NumberTheory.BSD.RADCOM.AG.Bundle
