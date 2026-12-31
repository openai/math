module

public import OAI.GroupTheory.Langlands.GC.Compact
public import OAI.GroupTheory.Langlands.GC.Cx.Pair.RelPair
public import OAI.GroupTheory.Langlands.GC.GMod.Pair.Adj

/-!
# Compact support cup
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.GMod.Pair

variable {G : Type} [Group G] [TopologicalSpace G] {A B D : GMod G}
  (p : Pair A B D) (L : Loc G) {i j k : ℕ}

@[expose] def localPair : Cx.Pair (L.localCx A) (L.localCx B) (L.localCx D) :=
  Cx.Pair.pi fun v ↦ (p.res (L.r v)).cxPair

private theorem local_comm (h : i+j=k) (x y) :
    (L.loc D).f k (p.cxPair.mul h x y) =
      (p.localPair L).mul h ((L.loc A).f i x) ((L.loc B).f j y) :=
  funext fun v ↦ p.restrict_mul (L.r v) _ _ _

def compactPair : Cx.Pair A.cx (L.compact B) (L.compact D) :=
  p.cxPair.rel (p.localPair L) (L.loc A) (L.loc B) (L.loc D) (p.local_comm L)

/-- Pair ordinary and compact support into compact support. -/
abbrev cupCpt (h : i+j=k) : A.H i →+ L.Hc B j →+ L.Hc D k :=
  (p.compactPair L).cup h

theorem compact_mul (h : i+j=k) (x y) :
    (p.compactPair L).mul h x y =
      (p.cxPair.mul h x y.1, sign i ((p.localPair L).prevMul h ((L.loc A).f i x) y.2)) := by rfl

theorem cupCpt_bd (h : i+j=k) (x y) :
    p.cupCpt L (show i+(j+1)=k+1 by omega) x (L.bd B j y) =
      sign i (L.bd D k (fun v ↦ (p.res (L.r v)).cup h (A.resH (L.r v) i x) (y v))) := by
  obtain ⟨y,rfl⟩ := (L.piH B j).surjective y
  have e : (L.piH D k) ((p.localPair L).cup h ((L.loc A).h i x) y) =
      fun v ↦ (p.res (L.r v)).cup h (A.resH (L.r v) i x) (L.piH B j y v) := by
    funext v
    rw [← L.locH_val, ← L.piH_loc]
    exact Cx.Pair.pi_cup _ _ _ _ _
  rw [← e, L.bd_piH, L.bd_piH, ← map_sign]
  exact p.cxPair.rel_cup_bd (p.localPair L) (L.loc A) (L.loc B) (L.loc D) (p.local_comm L)
    h x y

variable {A' B' : GMod G} (q : Pair A' B' D) (f : Hom A A') (g : Hom B' B)

theorem compact_mul_adj (comm : ∀ x y, q.mul (f.f x) y = p.mul x (g.f y))
    (h : i+j=k) (x y) :
    (q.compactPair L).mul h (f.map.f i x) y =
      (p.compactPair L).mul h x ((g.mapCompact L).f j y) := by
  rw [compact_mul, compact_mul, Hom.mapCompact_f, Prod.mk.injEq]
  refine ⟨p.mul_adj q f g comm _ _ _, congrArg _ ?_⟩
  subst k
  cases j with
  | zero => rfl
  | succ j =>
    funext v
    exact mul_adj (p.res _) (q.res _) (f.res _) (g.res _) comm
      (show i+j=i+j from rfl) ((L.loc A).f i x v) (y.2 v)

theorem cupCpt_adj (comm : ∀ x y, q.mul (f.f x) y = p.mul x (g.f y))
    (h : i+j=k) (x y) :
    q.cupCpt L h (f.H i x) y = p.cupCpt L h x (g.Hc L j y) := by
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  obtain ⟨y,hy,rfl⟩ := (L.compact B').exists_cls y
  unfold cupCpt Hom.H Hom.Hc
  rw [f.map.h_cls hx, (g.mapCompact L).h_cls hy, (q.compactPair L).cup_cls h (f.map.cycle hx) hy,
    (p.compactPair L).cup_cls h hx ((g.mapCompact L).cycle hy), p.compact_mul_adj L q f g comm]

end OAI.GroupTheory.Langlands.GC.GMod.Pair
