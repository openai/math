module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Diagonal wire bundles

For bundle normalization of MS corner packets. Helpers use real tags at integers.
(All real tags mapped into diagonal orbits; other tags do not matter, their
part of the symmetry may act trivially.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Bundle

def rootTag : Tag → Tag
  | .inl n => .inl n
  | .inr x => .inl ⌊x⌋₊

def root (w : Wire) : Wire := ⟨rootTag w.tag, w.copy⟩

def diagonal : Sym →* Sym where
  toFun g t := g (rootTag t)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem root_smul (g : Sym) (w : Wire) :
    root (diagonal g • w) = g • root w := rfl

variable (S : Space)

/-- Symmetry on bundles. -/
abbrev carrier : MobilePP ℝ where
  toUnitPP := S.toUnitPP
  rename g := S.rename (diagonal g)
  rename_one := S.rename_one
  rename_mul _ _ := S.rename_mul _ _
  len_rename _ := S.len_rename _

open scoped Pointwise

theorem hasLocal : (carrier S).HasLocal := by
  intro a X
  obtain ⟨s, ls, sx⟩ := S.exists_local X
  refine ⟨_, ls.image root, fun g fg => sx (diagonal g) (fun w m => ?_)⟩
  have e := congrArg Wire.copy (fg _ ⟨w, m, rfl⟩)
  exact Wire.ext rfl e

/-- Apart in the new symmetry implies apart in the old one: relocate old witnesses
of locality by two (different) name permutations on bundles. -/
theorem rect : (carrier S).HasRectLen := by
  intro a b X Y d
  let x : S.pred a := X
  let y : S.pred b := Y
  refine S.len_rect x y ?_
  obtain ⟨s, ls, sx⟩ := S.exists_local x
  obtain ⟨t, lt, ty⟩ := S.exists_local y
  obtain ⟨g, h, gx, hy, D⟩ := d.relocate (ls.image root) (lt.image root)
  change diagonal g • x = x at gx
  change diagonal h • y = y at hy
  rw [← gx, ← hy]
  refine ⟨_, _, ls.smul (diagonal g), lt.smul (diagonal h), sx.smul _, ty.smul _,
    Set.disjoint_left.mpr ?_⟩
  intro w m n
  refine Set.disjoint_left.mp D (show root w ∈ _ from ?_) ?_
  · obtain ⟨u, m, rfl⟩ := m
    exact ⟨_, ⟨u, m, rfl⟩, rfl⟩
  · obtain ⟨u, n, rfl⟩ := n
    exact ⟨_, ⟨u, n, rfl⟩, rfl⟩

/-- The same underlying array, with symmetry changed to diagonal on bundles. -/
abbrev space : Space where
  toMobilePP := carrier S
  exists_local := hasLocal S
  len_rect := rect S
  complete := S.complete

variable (p : Pack)

def helper : Wire := ⟨.inr p.level, p.copy⟩

theorem helper_smul (g : Sym) :
    helper (g • p) = diagonal g • helper p := by
  have e : rootTag (helper p).tag = p.wire.tag := by simp [helper, rootTag]
  exact Wire.ext rfl (congrArg (fun t => (g t) p.copy) e.symm)

theorem ne_helper (q : Pack) : p.wire ≠ helper q := fun e => by
  cases congrArg Wire.tag e

def duo : Set Wire := {p.wire, helper p}

theorem duo_smul (g : Sym) : duo (g • p) = diagonal g • duo p := by
  rw [duo, duo, helper_smul, Set.smul_set_insert, Set.smul_set_singleton]; rfl

theorem principal : {p.wire} ⊆ duo p :=
  Set.singleton_subset_iff.mpr (Set.mem_insert ..)
theorem other : {helper p} ⊆ duo p :=
  Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)

theorem root_of_mem {w : Wire} (m : w ∈ duo p) : root w = p.wire := by
  rcases m with e|e
  · rw [e]; rfl
  · rw [show w = helper p from e]
    exact Wire.ext (by simp [root, helper, rootTag]) rfl

theorem local_duo : Local (duo p) := (Local.singleton _).insert _

theorem disjoint_duo {p q : Pack} (ne : p ≠ q) : Disjoint (duo p) (duo q) := by
  refine Set.disjoint_left.mpr fun w m n => ne (Pack.wire_injective ?_)
  exact (root_of_mem p m).symm.trans (root_of_mem q n)

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
