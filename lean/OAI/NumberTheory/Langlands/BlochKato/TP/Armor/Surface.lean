module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chromatic
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Split

/-!
# Paid color splits supply detections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric
variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)}
variable {p : ℕ} [Fact p.Prime] {x y : ℕ} {e : Seam K} {d : Paint K}

lemma prism (h : F.Chromatic) : Prism F where
  detect ne _ _ _ _ he L _ _ _ eq :=
    (h.split ne he L (maskCost_maskPin _ _ he.thick)).detect_op eq
  mask ne _ _ _ _ he L _ hg σ := by
    have a := h.split ne he L hg
    exact ⟨_, (a.one σ).restrict_ink, fun _ ne => a.restrict_ink_of_ne ne.symm⟩

private lemma cover_insert {a} {C : Set (Paint K)} (hc : F.Covers {a} C) :
    F.Covers (insert a C) C := by
  intro d
  apply F.den_le
  rintro _ (rfl|h) hp
  · exact (F.le_den (Set.mem_singleton _) hp d).trans (hc d)
  · exact F.le_den h hp d

lemma echo (h : F.Chromatic) : Echo F where
  listen {x y} ne {e} he {C} hv L hm := by
    obtain ⟨l,r,b,he⟩ := he.sash
    have a := h.split ne he L (maskCost_maskPin _ _ he.thick)
    constructor
    · rintro _ _ c ⟨σ,t⟩
      exact ⟨σ,t.trans c⟩
    refine ⟨_,hm b he.thick, ?_⟩
    intro D d G t f g test
    have i := F.covers_subset (Set.subset_insert (seam x y e) D)
    have eq := a.detect_op_cut (f := f.restrict i) (f' := g.restrict i) (fun σ => by
      rw [Op.restrict_restrict, Op.restrict_restrict]
      exact test _ ⟨σ,F.covers_single_insert _ _⟩)
    simpa only [Op.restrict_pay, Op.restrict_restrict, Op.restrict_refl] using
      congrArg (fun u => u.restrict (cover_insert (hv.trans d))) eq
