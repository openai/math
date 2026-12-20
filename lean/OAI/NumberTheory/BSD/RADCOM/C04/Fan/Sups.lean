module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Family
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Bounds

/-!
# Stability under suprema and infima

Arbitrary (nonempty) suprema/infima of split cuts are split. They are
also computed componentwise, i.e. intersection with a side preserves
suprema, joining preserves infima. No continuity assumption needed.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L : Type*} [Lattice L] {lo hi x y z : L} {s : Set L}
  {Λ Λ' ι : Type*}
  {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L}

namespace SplitsAt

theorem of_lub (hn : s.Nonempty) (hs : ∀ z ∈ s, SplitsAt x y z) (h : IsLUB s z) :
    SplitsAt x y z := by
  obtain ⟨u,hu⟩ := hn
  refine mk' ((hs u hu).lower.trans (h.1 hu)) (h.2 (fun _ hv => ?_))
  exact (hs _ hv).sup.ge.trans
    (sup_le_sup (inf_le_inf (h.1 hv) le_rfl) (inf_le_inf (h.1 hv) le_rfl))

variable [IsModularLattice L]

theorem of_glb (hn : s.Nonempty) (hs : ∀ z ∈ s, SplitsAt x y z) (h : IsGLB s z) :
    SplitsAt x y z :=
  (of_lub (L := Lᵒᵈ) hn (fun u hu => (hs u hu).dual) h).dual

theorem lub_inf (hn : s.Nonempty) (hs : ∀ z ∈ s, SplitsAt x y z) (h : IsLUB s z) :
    IsLUB ((· ⊓ x) '' s) (z ⊓ x) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact inf_le_inf (h.1 hv) le_rfl
  · intro u hu
    have hb : z ≤ u ⊓ x ⊔ y :=
      h.2 (fun v hv => (hs v hv).le
        ((le_inf (hu (mem_image_of_mem _ hv)) inf_le_right).trans le_sup_left)
        (inf_le_right.trans le_sup_right))
    obtain ⟨v,hv⟩ := hn
    have low : x ⊓ y ≤ u :=
      (le_inf (hs v hv).lower inf_le_left).trans (hu (mem_image_of_mem _ hv))
    calc
      z ⊓ x ≤ (u ⊓ x ⊔ y) ⊓ x := inf_le_inf hb le_rfl
      _ = u ⊓ x ⊔ x ⊓ y := by rw [sup_inf_assoc_of_le _ inf_le_right, inf_comm y]
      _ ≤ u := sup_le inf_le_left low

theorem glb_sup (hn : s.Nonempty) (hs : ∀ z ∈ s, SplitsAt x y z) (h : IsGLB s z) :
    IsGLB ((· ⊔ x) '' s) (z ⊔ x) :=
  lub_inf (L := Lᵒᵈ) hn (fun v hv => (hs v hv).dual) h

end SplitsAt

namespace HasBoundsOn

variable [SupSet L] [InfSet L] (h : HasBoundsOn lo hi)
include h

theorem fanStable_sSup (hn : s.Nonempty) (hs : ∀ z ∈ s, FanStable lo hi a P z) :
    FanStable lo hi a P (sSup s) :=
  have hm : s ⊆ Icc lo hi := fun _ hx => (hs _ hx).mem
  ⟨h.sSup_mem hn hm, fun hp =>
    .of_lub hn (fun _ hx => (hs _ hx).splits hp) (h.lub hn hm)⟩

theorem famStable_sSup (hn : s.Nonempty) (hs : ∀ z ∈ s, FamStable lo hi C w F z) :
    FamStable lo hi C w F (sSup s) :=
  ⟨h.sSup_mem hn (fun _ hx => (hs _ hx).mem),
    fun hi => h.fanStable_sSup hn (fun _ hx => (hs _ hx).stable hi)⟩

variable [IsModularLattice L]

theorem fanStable_sInf (hn : s.Nonempty) (hs : ∀ z ∈ s, FanStable lo hi a P z) :
    FanStable lo hi a P (sInf s) :=
  have hm : s ⊆ Icc lo hi := fun _ hx => (hs _ hx).mem
  ⟨h.sInf_mem hn hm, fun hp =>
    .of_glb hn (fun _ hx => (hs _ hx).splits hp) (h.glb hn hm)⟩

theorem famStable_sInf (hn : s.Nonempty) (hs : ∀ z ∈ s, FamStable lo hi C w F z) :
    FamStable lo hi C w F (sInf s) :=
  ⟨h.sInf_mem hn (fun _ hx => (hs _ hx).mem),
    fun hi => h.fanStable_sInf hn (fun _ hx => (hs _ hx).stable hi)⟩

theorem sSup_inf (hn : s.Nonempty) (hs : s ⊆ Icc lo hi) (hx : x ∈ Icc lo hi)
    (hp : ∀ z ∈ s, SplitsAt x y z) :
    sSup s ⊓ x = sSup ((· ⊓ x) '' s) :=
  (SplitsAt.lub_inf hn hp (h.lub hn hs)).unique
    (h.lub (hn.image _) (image_subset_iff.mpr fun _ hz => inf_mem_Icc (hs hz) hx))

theorem sInf_sup (hn : s.Nonempty) (hs : s ⊆ Icc lo hi) (hx : x ∈ Icc lo hi)
    (hp : ∀ z ∈ s, SplitsAt x y z) :
    sInf s ⊔ x = sInf ((· ⊔ x) '' s) :=
  (SplitsAt.glb_sup hn hp (h.glb hn hs)).unique
    (h.glb (hn.image _) (image_subset_iff.mpr fun _ hz => sup_mem_Icc (hs hz) hx))

end HasBoundsOn
end OAI.NumberTheory.BSD.RADCOM
