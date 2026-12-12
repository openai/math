module

public import OAI.AlgebraicGeometry.ZilberPink.AG.FiberComponent
import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance

/-!
# Bounding the source in terms of fibers and image
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {s u : Set X} {t : Set Y} {f : X → Y}

namespace Morph

/-- A dimension bound for arbitrary sets lying in a constructible set
whose fibers have bounded dimension (even just over this set). -/
lemma dimZ_le_add (hf : Morph f) {n : ℕ} (hu : ZK u) (hs : s ⊆ u)
    (h : ∀ y ∈ f '' s, dimZ (u ∩ f ⁻¹' {y}) ≤ n) :
    dimZ s ≤ dimZ (f '' s) + n := by
  rw [dimZ_le_iff_comp]
  intro v hv
  have m := hv.zi
  obtain ⟨o,ho,hn,k⟩ := (m.eta_mem_sch_iff hu).mp ((m.eta_mem_sch_iff_dense hu).mpr
    (by rw [inter_eq_self_of_subset_left (hv.subset.trans hs)]))
  have hn' := hn.mono (inter_subset_inter_left o subset_zcl)
  obtain ⟨x,hx,hxo⟩ := hn
  obtain ⟨_,hw,_⟩ := exists_mem_comp
    (show x ∈ (zcl v ∩ o) ∩ f ⁻¹' {f x} from ⟨⟨subset_zcl hx,hxo⟩,rfl⟩)
  have b := hf.dimZ_comp_lower (zc_zcl.zlc.inter ho.zlc) (m.zcl.inter ho hn') hw
  rw [m.zcl.dimZ_inter ho hn',dimZ_zcl] at b
  refine b.trans (Nat.add_le_add ?_ ?_)
  · exact dimZ_mono_zcl ((image_mono (inter_subset_left.trans (zcl_mono hv.subset))).trans
      (image_zcl_subset hf))
  · refine (dimZ_mono ?_).trans (h _ (mem_image_of_mem f (hv.subset hx)))
    exact hw.subset.trans (inter_subset_inter_left _ k)

lemma dimZ_image_countable (hf : Morph f) (hu : ZK u) (hs : s ⊆ u)
    (h : ∀ y ∈ f '' s, (u ∩ f ⁻¹' {y}).Countable) :
    dimZ (f '' s) = dimZ s :=
  le_antisymm (dimZ_image_le hf s)
    (hf.dimZ_le_add (n := 0) hu hs (fun y hy =>
      (dimZ_eq_zero.mpr ((hu.inter (zk_singleton.preimage hf)).finite_of_countable (h y hy))).le))

lemma dimZ_image_injOn (hf : Morph f) (hu : ZK u) (hi : InjOn f u) (hs : s ⊆ u) :
    dimZ (f '' s) = dimZ s :=
  hf.dimZ_image_countable hu hs fun _ _ => Set.Subsingleton.countable
    (fun _ h _ k => hi h.1 k.1 ((mem_singleton_iff.mp h.2).trans (mem_singleton_iff.mp k.2).symm))

lemma dimZ_image_injective (hf : Morph f) (hi : Function.Injective f) (s : Set X) :
    dimZ (f '' s) = dimZ s :=
  hf.dimZ_image_injOn zk_univ hi.injOn (subset_univ _)

end Morph

end OAI.AlgebraicGeometry.ZilberPink.AG
