module

public import OAI.NumberTheory.Langlands.AG.Pearl.Gold
public import OAI.NumberTheory.Langlands.AG.Branch.Thicken.ByAmple
public import OAI.NumberTheory.Langlands.AG.ChowBuild.RootTower
public import OAI.NumberTheory.Langlands.AG.API

/-!
# Gold on ordinary envelope
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Space Orbit ChowBuild
variable {k : Type} [Field k]
  [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
  [OrdinaryAPI k] [ChartedAPI k] [QPFlatAPI k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

variable (k) in
lemma seed_pt : Seed p (pt k) := by
  have a : SmoothModel p (pt k) 0 :=
    BSmooth.smoothModel_pt p (show BSmooth (𝟙 _) 0 from .iso _)
  have := OrdinaryAPI.pt (k := k)
  have := (PerfectQP.pt p (k := k)).charted.isPerfect p
  obtain ⟨_,_,e,r⟩ := exists_affine_atlas (pt k)
  exact ⟨inferInstance,.pt p,⟨_,a⟩,_,_,e.smooth.flat,r,_,inferInstance,_,_,a,e.smooth⟩

variable [ChowCharge k]
variable [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k]
variable [SmoothModelAPI k] [MixedAPI k] [WK.EGAPI k] [RegSmoothAPI k]
variable [BranchAPI k] [BranchExcisionAPI k] [AffineEtaleAPI k] [AmpleAPI]
  [EulerAPI k] [AffineHomotopyAPI k]

lemma ordinary_gold {X Z E : Space k} [QP X] [QP Z]
    {d} (hx : BSmooth (toPt X) d)
    {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
    (a : IsEnvelope f i π) (r : LiveAtlas p E) :
    Gold (Set.range (ptMap i)) := by
  obtain ⟨_,L⟩ := QP.exists_ample X
  obtain ⟨_,_,j,u,m,c⟩ := Branch.Thicken.embed a.branch L
  have := u.bsmooth.qp
  have e := a.closedImm
  have hj : Setting j _ :=
    ⟨c,⟨OrdinaryAPI.lfp _,c.affine.quasiCompact,c.affine.separated.quasiSeparated⟩,rfl⟩
  have hi : Setting i _ :=
    ⟨e,⟨Diag.cancel _ (OrdinaryAPI.lfp (i ≫ π)) (a.diagonal.locally _),
      e.affine.quasiCompact,e.affine.separated.quasiSeparated⟩,rfl⟩
  obtain ⟨_,g,_,_,hy,hg,t⟩ := AffineHomotopyAPI.affine_cover X
  exact gold_transfer (seed_pt k p) hx hg ⟨hg.smooth,quasiCompact g,separated g⟩
    t.bhomotopy hy a r hi u.bsmooth hj (m.trans a.w.symm)

end Pearl
end OAI.NumberTheory.Langlands.AG
