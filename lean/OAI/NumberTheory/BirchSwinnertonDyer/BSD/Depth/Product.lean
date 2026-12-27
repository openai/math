module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.ProductImpl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] [T.RankComplete] {r : Regime}

theorem RWt.comp {I : Type} {u : I → ℝ} {l m : I → Label}
    {X Y Z : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    (h : RWt T r u l F) (k : RWt T r u m G)
    (hl : RRegular u l) (hm : RRegular u m) :
    RWt T r u (fun i => l i * m i) (fun i => (F i).comp (G i)) := by
  exact ProductImpl.comp h k hl hm

/-- In L, slopes only need to be moderate. -/
theorem RWt.comp_L {I : Type} {u : I → ℝ} {l m : I → Label}
    {X Y Z : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    (h : RWt T .L u l F) (k : RWt T .L u m G)
    (hl : Regular u l) (hm : Regular u m) :
    RWt T .L u (fun i => l i * m i) (fun i => (F i).comp (G i)) := by
  exact ProductImpl.comp_L h k hl hm

variable {X Y Z W : DSeq C} {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}

/-- Absolute convergence in rank. -/
theorem IsRMap.sum_pair (h : IsRMap T r F) (k : IsRMap T r G) :
    F.Pair G ∧ ∀ z x, Summable (fun y => RankCat.rk (F y x ≫ G z y)) := by
  exact ProductImpl.sum_pair h k

/-- Triple product summability. -/
theorem IsRMap.triple (h : IsRMap T r F) (k : IsRMap T r G) (t : IsRMap T r H) :
    F.Triple G H := by
  exact ProductImpl.triple h k t

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
