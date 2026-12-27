module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

open P3.Stars

@[ext]
structure Branch where
  leaf : ℝ
  hook : ℝ
  edge : Spoke
  place : Place ℚ

namespace Branch

/-- Coverage geometry. `X` has the extra leaf; `Y` is retained. -/
structure Cover (b : Branch) (X Y : AStar) : Prop where
  fresh : b.leaf ∉ Y.face
  face : X.face = insert b.leaf Y.face
  root : X.root = Y.root
  spoke : ∀ i, Y.Leaf i → X.spoke i = Y.spoke i
  hook_mem : b.hook ∈ Y.face
  atCenter : b.hook = Y.root → b.edge ≤ X.spoke b.leaf
  atLeaf : b.hook ≠ Y.root → ∀ x y g h,
    0 < Y.spoke b.hook g x → 0 < b.edge h y →
    Real.exp (-y) * Y.spoke b.hook g x + b.edge h y ≤ X.spoke b.leaf (h*g) (x+y)


namespace Cover
variable {b : Branch} {X Y : AStar}

theorem le (h : b.Cover X Y) : Y ≤ X :=
  Aster.le_root (by rw [h.face]; exact Finset.subset_insert ..)
    h.root.symm fun i hi => (h.spoke i hi).le

theorem leaf_X (h : b.Cover X Y) : X.Leaf b.leaf := by
  constructor
  · simp [h.face]
  · rw [h.root]
    exact fun e => h.fresh (e.symm ▸ Y.root_mem)

theorem leaf_hook (h : b.Cover X Y) : b.leaf ≠ b.hook :=
  fun e => h.fresh (e.symm ▸ h.hook_mem)

theorem leaf_X_iff (h : b.Cover X Y) (i : ℝ) :
    X.Leaf i ↔ i = b.leaf ∨ Y.Leaf i := by
  by_cases e : i = b.leaf
  · simp [e, h.leaf_X]
  · simp [e, Aster.Leaf, h.root, h.face]

end Cover

/-- Ordinary case (unchanged bases, so removal retracts activation). -/
structure Applies (b : Branch) (X Y : Ribbon) : Prop extends b.Cover X.star Y.star where
  valid : b.edge.Valid
  width : X.width b.leaf < b.edge.mass
  coeff : X.coeff = Y.coeff
  base : X.base = Y.base

/-- General variant, base may increase at removed leaf (for critical recovery). -/
structure Fits (b : Branch) (X Y : Ribbon) : Prop extends b.Cover X.star Y.star where
  valid : b.edge.Valid
  width : X.width b.leaf < b.edge.mass
  coeff : X.coeff = Y.coeff
  base_away : ∀ i, i ≠ b.leaf → X.base i = Y.base i
  base_le : X.base b.leaf ≤ Y.base b.leaf


variable {b : Branch} {X Y : Ribbon}

theorem Applies.fits (h : b.Applies X Y) : b.Fits X Y where
  __ := h
  base_away := by simp [h.base]
  base_le := by simp [h.base]

namespace Fits

theorem le (h : b.Fits X Y) : Y.star ≤ X.star := h.toCover.le

theorem leaf_mem (h : b.Fits X Y) : b.leaf ∈ X.leaves := X.mem_leaves.mpr h.toCover.leaf_X

theorem leaves (h : b.Fits X Y) : X.leaves = insert b.leaf Y.leaves := by
  ext i; simp [h.toCover.leaf_X_iff]

theorem base (h : b.Fits X Y) : X.base ≤ Y.base := by
  intro i
  by_cases hi : i = b.leaf
  · subst i; exact h.base_le
  · exact (h.base_away i hi).le

theorem width_away (h : b.Fits X Y) (i) (hi : i ≠ b.leaf) : X.width i = Y.width i := by
  rw [Ribbon.width, Ribbon.width, h.base_away i hi]

theorem leaf_nonneg (h : b.Fits X Y) {d : Pole} {s : Set ℝ} (hy : Y.Good d s) :
    0 ≤ Y.width b.leaf :=
  hy.spectator _ h.fresh

theorem live (h : b.Fits X Y) (d : Pole) : Y.live d ⊆ X.live d := by
  intro i hi
  by_cases e : i = b.leaf
  · subst i; exact Or.inl h.toCover.leaf_X.1
  simp only [Ribbon.mem_live, h.base_away _ e, h.face, Finset.mem_insert] at *
  exact hi.imp_left Or.inr

theorem word (h : b.Fits X Y) : X.word = Y.word := by
  simp [Ribbon.word, h.coeff, h.root]


theorem applies (h : b.Fits X Y) (e : X.base b.leaf = Y.base b.leaf) :
    b.Applies X Y where
  __ := h
  base := funext fun i => if hi : i = b.leaf then hi ▸ e else h.base_away _ hi

/-- May change other bases arbitrarily if leaf data held fixed. -/
theorem rebase (h : b.Fits X Y) (x y : ℝ → Pole) (away : ∀ i, i ≠ b.leaf → x i = y i)
    (hx : x b.leaf = X.base b.leaf) (hy : y b.leaf = Y.base b.leaf) :
    b.Fits {X with base := x} {Y with base := y} where
  toCover := h.toCover
  valid := h.valid
  coeff := h.coeff
  width := by simpa [Ribbon.width,hx] using h.width
  base_away := away
  base_le := by simpa [hx,hy] using h.base_le

theorem keep (h : b.Fits X Y) (s : Set ℝ) (hl : b.leaf ∈ s)
    (hk : b.hook ≠ Y.star.root → b.hook ∈ s) :
    b.Fits (X.keep s) (Y.keep s) where
  valid := h.valid
  coeff := h.coeff
  width := h.width
  base_away := h.base_away
  base_le := h.base_le
  root := h.root
  spoke i hi := h.spoke i ((Y.leaf_keep _).mp hi).1
  atCenter := h.atCenter
  atLeaf := h.atLeaf
  fresh := by simp [h.fresh]
  face := by
    ext i; by_cases e : i = b.leaf <;> simp [e, h.face, h.root, hl]
  hook_mem := by
    simp [h.hook_mem]
    exact or_iff_not_imp_left.mpr hk
end Fits


/-- If `b` removes `X → Y` and also `X' → Y'`, for removal naturality we normally
assume that the bases at the removed leaf are unchanged (`X` to `X'`, `Y` to `Y'`).
The construction then uses identical padding and identical leaf pin duration. -/
structure MatchLeaf (b : Branch) (X Y X' Y' : Ribbon) : Prop where
  x : X.base b.leaf = X'.base b.leaf
  y : Y.base b.leaf = Y'.base b.leaf

/-- Direct removal (hook the center, edge is the active spoke). -/
abbrev direct (X : Ribbon) (i : ℝ) (v : Place ℚ) : Branch :=
  ⟨i, X.star.root, X.star.spoke i, v⟩

theorem applies_direct {d : Pole} {s : Set ℝ} (hx : X.Good d s)
    {i : ℝ} (hi : i ∈ X.leaves) (g : X.width i < (X.star.spoke i).mass)
    (v : Place ℚ) :
    (direct X i v).Applies X (X.omitLeaf i) where
  valid := hx.spoke hi
  width := g
  coeff := rfl
  base := rfl
  fresh := by
    change i ∉ (X.omitLeaf i).star.face; simp [(X.mem_leaves.mp hi).2]
  face := by
    ext j
    change _ ↔ j ∈ insert i _
    by_cases e : j = i <;> simp [e, (X.mem_leaves.mp hi).1]
  root := rfl
  spoke _ _ := rfl
  hook_mem := (X.omitLeaf i).star.root_mem
  atCenter _ := le_rfl
  atLeaf h := (h rfl).elim


/-- The square for commuting removals:
`X —b→ Y —c→ W` vs. `X —c→ Z —b→ W`. -/
structure Square (b c : Branch) (X Y Z W : Ribbon) : Prop where
  xy : b.Fits X Y
  xz : c.Fits X Z
  yw : c.Fits Y W
  zw : b.Fits Z W

namespace Square
variable {c : Branch} {Z W : Ribbon}

theorem symm (h : Square b c X Y Z W) : Square c b X Z Y W :=
  ⟨h.xz,h.xy,h.zw,h.yw⟩

theorem ne (h : Square b c X Y Z W) : b.leaf ≠ c.leaf :=
  fun e => h.xy.fresh (e.symm ▸ h.yw.toCover.leaf_X.1)

theorem matchLeaf (h : Square b c X Y Z W) : b.MatchLeaf X Y Z W :=
  ⟨h.xz.base_away _ h.ne, h.yw.base_away _ h.ne⟩

theorem leaf_ne_hook (h : Square b c X Y Z W) : b.leaf ≠ c.hook :=
  fun e => h.zw.fresh (e.symm ▸ h.yw.hook_mem)

/-- If the hook is a leaf, its spoke is unchanged in the square. -/
theorem spoke (h : Square b c X Y Z W) (hk : b.hook ≠ W.star.root) :
    Y.star.spoke b.hook = W.star.spoke b.hook :=
  h.yw.spoke _ ⟨h.zw.hook_mem, hk⟩

end Square

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
