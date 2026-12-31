module

public import OAI.NumberTheory.Langlands.AG.Dormant.Fuel
public import OAI.NumberTheory.Langlands.AG.Dormant.Dawn
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-! # Preparation on a polarized integral base -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open _root_.CategoryTheory Space

variable {k : Type} [Field k]

/-- Any weak perfect over a polarized base has cohomology amenable to
the interval algorithm off a thin exceptional set. -/
class MistSprayAPI (k : Type) [Field k] : Prop where
  spray {X : Space k} [IrreducibleSpace X.Pt] (g : PerfectQP X)
    {L : ELine (GD.discrete X)} (a : Ample L.val)
    (P : WPerf X (GD.discrete X).steps) :
    ∃ d, IsClosed d ∧ d ≠ Set.univ ∧
      ∀ ⦃Y : Pane k⦄ ⦃f : Y.space ⟶ X⦄ (u : GD.Map Y.gd (GD.discrete X) f),
        Seen Y (L.pull u) → Y.Thin (ptMap f ⁻¹' d) →
        ∀ n, Splash Y (coho (P.pullF u.steps) n)

variable {X : Space k}
abbrev pile (X : Space k) := WK (Set.univ : Set X.Pt) (GD.discrete X).steps

universe r

def Ray (L : ELine (GD.discrete X)) (d : Set X.Pt) (x : pile X) :=
  ∀ {C : Clock.{r} k} [Flight C] {D : Dawn C}, D.Breaks →
    ∀ (i : C.I) (b : i.room.Full)
      ⦃f : i.room.space ⟶ X⦄ (u : GD.Map i.room.gd (GD.discrete X) f),
      Seen i.atAge (L.pull u) → i.room.Thin (ptMap f ⁻¹' d) →
        WK.pullG u b x ∈ D.early i

variable [CladAPI k] [DressAPI k] [EulerAPI k] [MistSprayAPI k]

lemma radiates [IrreducibleSpace X.Pt] (g : PerfectQP X)
    {L : ELine (GD.discrete X)} (a : Ample L.val) (x : pile X) :
    ∃ d, IsClosed d ∧ d ≠ Set.univ ∧ Ray.{r} L d x := by
  induction x using WK.inductionOn with
  | zero =>
    refine ⟨∅,isClosed_empty,Set.empty_ne_univ,?_⟩
    unfold Ray; intros; rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ r s =>
    obtain ⟨d,c,p,t⟩ := r
    obtain ⟨e,c',p',t'⟩ := s
    refine ⟨_,c.union c',?_,?_⟩
    · intro h
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp
        PreirreducibleSpace.isPreirreducible_univ _ _ c c' h.ge with z|z
      · exact p (Set.eq_univ_of_univ_subset z)
      · exact p' (Set.eq_univ_of_univ_subset z)
    intro C _ D k i b f u s w
    rw [map_add]; exact (D.early i).add_mem
      (t k i b u s (w.mono Set.subset_union_left))
      (t' k i b u s (w.mono Set.subset_union_right))
  | smul _ _ h =>
    obtain ⟨_,c,p,t⟩ := h
    refine ⟨_,c,p,?_⟩
    intro C _ D k i b f u s w
    rw [map_smul]; exact (D.early i).smul_mem _ (t k i b u s w)
  | of P h =>
    obtain ⟨d,c,p,z⟩ := MistSprayAPI.spray g a P
    refine ⟨d,c,p,?_⟩
    intro C _ D k i b f u s w
    erw [WK.pullG_of]
    let P' : i.room.Gen := ⟨_,h.pullF u.steps b⟩
    refine k.bright P' fun j v => unspool (v.gen P') ?_
    intro l a n e
    let r := v.follow a
    refine Flight.splash _ _ e.coat (z (r.gd.trans u) (r.seen s) ?_ n)
    exact (w.pull r.toArrow).mono fun y g => by
      rwa [Set.mem_preimage,ptMap_comp] at g

end OAI.NumberTheory.Langlands.AG.Dormant
