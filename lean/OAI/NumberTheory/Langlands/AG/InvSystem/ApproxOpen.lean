module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Open
public import OAI.NumberTheory.Langlands.AG.InvSystem.Approx

/-! # Approximation for open immersions -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

open Space

variable {L X Y : Space k} {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}

private lemma lift_landing {f : X ⟶ Y} (hf : OpenImm f)
    (g : L ⟶ Y) (hg : ∀ p, ptMap g p ∈ Set.range (ptMap f)) :
    ∃ h : L ⟶ X, h ≫ f = g := by
  choose h hh using fun A (x : L A) =>
    hf.exists_lift_point (g.app x) (fun p => hg (point x p))
  refine ⟨⟨fun x => h _ x, fun φ x =>
    ((mono_iff_injective f).mp hf.mono _) ?_⟩, hom_ext hh⟩
  rw [hh, f.naturality, hh, g.naturality]

lemma approx_openImm (h : s.IsLimit π) (detect : s.DetectOpen π)
    {f : X ⟶ Y} (hf : OpenImm f) : s.Approx π f := by
  have := hf.mono
  constructor
  · intro i x y e
    obtain ⟨j, a, hj⟩ := detect i _ (hf.isOpen.preimage (continuous_ptMap y)) (by
      intro p
      rw [Set.mem_preimage, ← ptMap_comp, ← e, ptMap_comp]
      exact Set.mem_range_self _)
    obtain ⟨z, hz⟩ := lift_landing hf (s.map a ≫ y) (fun p => by
      rw [ptMap_comp]
      exact hj p)
    refine ⟨j, a, z, (cancel_mono f).mp ?_, hz⟩
    rw [Category.assoc, hz, ← Category.assoc, h.comm, e]
  · intro i x x' e _
    exact ⟨i, le_rfl, by rw [(cancel_mono f).mp e]⟩

lemma affineApprox_openImm {f : X ⟶ Y} (hf : OpenImm f) : AffineApprox f :=
  fun h ha => approx_openImm h (h.detectOpen_affine ha) hf

end OAI.NumberTheory.Langlands.AG.InvSystem
