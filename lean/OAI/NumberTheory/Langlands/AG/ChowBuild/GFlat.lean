module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.GOp
public import OAI.NumberTheory.Langlands.AG.PullFlat

/-!
# Flat pull as a G operation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

def flatG (f : Y ⟶ X) : GOp f := fun _ _ _ _ i _ => G.pull i _ _

variable {f : Y ⟶ X} {g : S ⟶ Z}

lemma flatG_nat [GPushAPI k] (hf : Flat f) : (flatG f).Natural := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t _ _ hl _ _ sq x
  exact GPushAPI.pull_push (t := Set.univ) sq.flip hl (hf.base t)
    (fun _ _ => trivial) (Set.subset_univ _) (Set.subset_univ _) (fun _ _ => trivial) x

lemma pull_all_comp [GBasic k] [FTSep X] [FTSep Y] [FTSep Z] (hf : Flat f)
    {j : X ⟶ Z} (hj : Flat j) (x : G.all Z) :
    G.pull (f ≫ j) Set.univ _ x = G.pull f _ Set.univ (G.pull j _ _ x) :=
  G.pull_comp hf hj (hf.comp hj) (Set.subset_univ _) (Set.subset_univ _) x

lemma flatG_comm [GBasic k] (hf : Flat f) (hg : Flat g) :
    (flatG f).Commutes (flatG g) := by
  intro T U V W _ _ _ _ _ _ _ _ _ _ _ _ s t q x
  unfold flatG
  rw [← pull_all_comp ((hf.base s).base q) (hg.base t),
    ← pull_all_comp ((hg.base t).base q.flip) (hf.base s), q.w]

lemma Extends.flat_filt [ChowField k] [ChowBM k] [BMLibrary k]
    [Refinement k] [SoberAPI k] [GBasic k] [QP X] [QP Y]
    {d : ℕ} {α} (ha : Extends α (flatG f)) (hf : Flat f) (hd : FibersPureDim f d) :
    α.Filtered (-d) :=
  ha.filtered _ (fun _ _ _ _ _ _ _ s => G.filt_pull (hf.base s) (hd.base s))

end ChowBuild
end OAI.NumberTheory.Langlands.AG
