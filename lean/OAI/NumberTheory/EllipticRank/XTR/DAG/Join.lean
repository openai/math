module
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.EllipticRank.XTR.Iter

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Sector

def pair (l r : V.Sub) : V.Sector :=
  ⟨l ⊓ r, r, inf_le_right⟩

@[legal] theorem legal_pair : Legal (@pair G κ C) := by unfold pair; legal

@[simp] theorem pair_eta (x : V.Sector) : pair x.lo x.hi = x :=
  Sector.ext (inf_eq_left.mpr x.le) rfl

variable {I : NSA.Obj.{0}} [G.Small I]

def join (x : I → V.Sector) : V.Sector :=
  pair (⋁ₕ i, (x i).lo) (⋁ₕ i, (x i).hi)

@[legal] theorem legal_join : Legal (@join G κ C) := by unfold join; legal

theorem le_join (x : I → V.Sector) (i : I) : x i ≤ join x :=
  ⟨le_inf (Sub.le_join (fun j => (x j).lo) i)
    ((x i).le.trans (Sub.le_join (fun j => (x j).hi) i)),
    Sub.le_join (fun j => (x j).hi) i⟩

variable {x : I → V.Sector} {w : V.Sector}

theorem join_le (h : ∀ i, x i ≤ w) (lx : Legal x := by legal) :
    join x ≤ w :=
  ⟨inf_le_left.trans (Sub.join_le (fun i => (h i).1)), Sub.join_le (fun i => (h i).2)⟩

theorem join_le_iff (lx : Legal x := by legal) :
    join x ≤ w ↔ ∀ i, x i ≤ w :=
  ⟨fun h i => (le_join _ _).trans h, fun h => join_le h⟩

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
