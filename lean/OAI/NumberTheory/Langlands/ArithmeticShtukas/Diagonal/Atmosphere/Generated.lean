module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Inner
import OAI.NumberTheory.Langlands.StorageLiberate

/-!
# Horizontal handles imply generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H}
  {X Y Z : K}

theorem generated [H.Sound] (ht : t.Laws) (hand : t.Handles) : Generated t := by
  intro X Y f
  obtain ⟨r,hr,hf⟩ := G.stored.exists_tiny f
  obtain ⟨E,hE,s,hs⟩ := hand r hr
  have h : len H.C (H.F (tUnit K)) = len H.C (H.F E) := by
    rw [H.len_eq, H.len_eq, hE]
    exact H.port.rank_unit
  obtain ⟨e⟩ := Stock.Sound.rich h
  obtain ⟨v,hv⟩ := H.stored.exists_iso (S.bank_top.sdiff hr) e
  let u := ((inclusion t).iso v).trans hs.iso
  have hu : G.stored.Liberates r u :=
    hs.liberates (inc_supports ht hv) disjoint_sdiff_self_right
  refine ⟨_, _, H.F.map (tRUnit X).inv ≫ₐ H.port.active.wl X (v.hom ≫ₐ s),
    H.port.active.wl Y (s ≫ₐ v.inv) ≫ₐ H.F.map (tRUnit Y).hom, _, hu hf, ?_⟩
  simp only [Porthole.Emb.map_seq, Porthole.Emb.map_map, inc_wl]
  exact (G.A.closeR_openR u f).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
