module

public import OAI.NumberTheory.Langlands.BZ.Irr.Basic
public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs

/-!
# Cuspidality

Cuspidal means vanishing of Jacquet modules for all proper cuts.
We formulate this as having no nonzero invariant algebraic linear
functional under the corresponding unipotent radical. Thus no
normalization conventions enter and, for instance, transport along
field isomorphisms is transparent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

/-- For every proper two-block cut, no nonzero invariant functional
under the (upper) unipotent radical. Vacuous in rank zero or one. -/
def Cuspidal (π : SmRep (MGL n K)) : Prop :=
  ∀ (a b : ℕ) (h : a + b = n), 0 < a → 0 < b → ∀ L : π →ₗ[ℂ] ℂ,
    (∀ u ∈ (Blocks.bin a b h).unipotent K, ∀ v, L (π.ρ u v) = L v) → L = 0

lemma cuspidal_of_le_one (π : SmRep (MGL n K)) (hn : n ≤ 1) : Cuspidal π := by
  intro a b h ha hb
  omega

lemma Cuspidal.of_surjective {π σ : SmRep (MGL n K)} (hπ : Cuspidal π)
    (f : π.Hom σ) (hf : Function.Surjective f) : Cuspidal σ := by
  intro a b h ha hb L hL
  have H : L.comp f.toLinearMap = 0 := hπ a b h ha hb _ fun u hu v => by
    change L (f _) = L (f _)
    rw [f.comm, hL u hu]
  ext w
  obtain ⟨v, rfl⟩ := hf w
  exact DFunLike.congr_fun H v

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.bz_cuspidal_iff {π σ : SmRep (MGL n K)}
    (h : π.IsIso σ) : Cuspidal π ↔ Cuspidal σ := by
  obtain ⟨e⟩ := h
  exact ⟨fun h => h.of_surjective e.toHom e.surjective,
    fun h => h.of_surjective e.symm.toHom e.symm.surjective⟩

@[simp] lemma cuspidal_repAt (x : Irr K) (h : x.rank = n) :
    Cuspidal (x.repAt h) ↔ Cuspidal x.rep := by subst n; rfl

end OAI.NumberTheory.Langlands.BZ
