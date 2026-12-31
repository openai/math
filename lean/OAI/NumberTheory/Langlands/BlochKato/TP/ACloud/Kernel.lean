module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Cuts
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank

/-! Joint annihilator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

theorem Cuts.H {A : ACloud E X} {p} (c : A.Cuts p) (r) :
    c.space.H r ≤ A.H r := by
  unfold ACloud.H
  refine le_trans ?_ (E.h_mono (show c.space.ball r ⊆ _ from inter_subset_left) .rfl)
  rw [← (c.space.stable r).h_local (A.ball _)]
  exact E.h_mono .rfl (fun _ w => ⟨w.2,w.1.2⟩)

theorem Cuts.rank {A : ACloud E X} {p} (c : A.Cuts p) :
    c.space.rank ≤ A.rank :=
  iInf_mono fun _ => iInf_mono fun _ => ENNReal.div_le_div (c.H _) le_rfl

variable (A : ACloud E X)
variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
variable (B : ∀ i, ACloud E (Y i)) (f : ∀ i, A.tame →ₗ[E.R] (B i).tame)

theorem cuts_annihilator :
    A.Cuts (fun x => ∀ i, ∃ h : x ∈ A.tame, (f i ⟨x,h⟩ : Y i) = 0) :=
  A.cuts_all _ fun _ => A.cuts_kernel _ _

def annihilator : ACloud E X := (A.cuts_annihilator B f).space

theorem annihilator_rank : (A.annihilator B f).rank ≤ A.rank :=
  (A.cuts_annihilator B f).rank

theorem annihilator_tame_le : (A.annihilator B f).tame ≤ A.tame :=
  fun _ h => ((A.cuts_annihilator B f).tame.mp h).1

theorem annihilator_tame (x : A.tame) :
    (x:X) ∈ (A.annihilator B f).tame ↔ ∀ i, f i x = 0 := by
  rw [annihilator, (A.cuts_annihilator B f).tame]
  constructor
  · rintro ⟨_,h⟩ i
    obtain ⟨_,e⟩ := h i
    exact Subtype.ext e
  · intro h
    exact ⟨x.property,fun i => ⟨x.property,congrArg Subtype.val (h i)⟩⟩

theorem annihilator_ball {x r} (h : x ∈ (A.annihilator B f).tame) :
    x ∈ (A.annihilator B f).ball r ↔ x ∈ A.ball r :=
  ⟨fun hx => hx.1,fun hx => ⟨hx,((A.cuts_annihilator B f).tame.mp h).2⟩⟩

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
