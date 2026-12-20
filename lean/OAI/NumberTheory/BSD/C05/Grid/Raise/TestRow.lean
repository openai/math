module
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Defect
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Sq

/-!
# Three-term rows as test targets

We encapsulate two composable arrows that form a complex when certain
identities are assumed of the input. Thus these expressions are well-defined
on *all* diagrams; for the length calculations under the identities we
have all the quantitative exactness results of `Row`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage

structure TestRow (C : Stage) where
  X : C.Obj
  Y : C.Obj
  Z : C.Obj
  f : X ⟶ₒ Y
  g : Y ⟶ₒ Z

namespace TestRow

variable {C : Stage} (R : TestRow C)

abbrev Valid := R.g ∘ₒ R.f = 0
abbrev Lex := R.f.LExact R.g
abbrev Short := R.f.Short R.g

/-- Fill to a complex. -/
@[implicit_reducible] def fill (h : R.Valid) : Row C :=
  ⟨R.X, R.Y, R.Z, R.f, R.g, h⟩

/-- Euler characteristic of the terms. -/
def euler : ℝ := R.X.vol - R.Y.vol + R.Z.vol

/-- Left exactness defect (meaningful here only for complexes). -/
def ldefect : ℝ := R.X.vol - R.f.rk + (R.Y.vol - R.g.rk - R.f.rk)

/-- Short exactness defect (again meaningful for complexes). -/
def defect : ℝ := R.ldefect + (R.Z.vol - R.g.rk)

variable {R}

theorem Lex.valid (h : R.Lex) : R.Valid := h.exact.comp_zero
theorem Short.lex (h : R.Short) : R.Lex := h.lexact
theorem Short.valid (h : R.Short) : R.Valid := h.lex.valid

theorem Valid.ldefect_nonneg (h : R.Valid) : 0 ≤ R.ldefect := (R.fill h).ldefect_nonneg
theorem Valid.defect_nonneg (h : R.Valid) : 0 ≤ R.defect := (R.fill h).defect_nonneg
theorem Valid.ldefect_le_defect (h : R.Valid) : R.ldefect ≤ R.defect :=
  (R.fill h).ldefect_le_defect

theorem Lex.ldefect_eq (h : R.Lex) : R.ldefect = 0 :=
  (R.fill h.valid).ldefect_zero h

theorem Lex.defect_eq_euler (h : R.Lex) : R.defect = R.euler :=
  (R.fill h.valid).defect_eq_euler h

theorem Short.defect_eq (h : R.Short) : R.defect = 0 :=
  (R.fill h.valid).defect_zero h

theorem Valid.ldefect_eq_zero [C.Strict] (h : R.Valid) : R.ldefect = 0 ↔ R.Lex :=
  (R.fill h).ldefect_eq_zero

theorem Valid.defect_eq_zero [C.Strict] (h : R.Valid) : R.defect = 0 ↔ R.Short :=
  (R.fill h).defect_eq_zero

/-- Morphism of rows. -/
structure Vert (R S : TestRow C) where
  x : R.X ⟶ₒ S.X
  y : R.Y ⟶ₒ S.Y
  z : R.Z ⟶ₒ S.Z
  left : y ∘ₒ R.f = S.f ∘ₒ x
  right : z ∘ₒ R.g = S.g ∘ₒ y

variable {S T : TestRow C}

namespace Vert

variable (α : R.Vert S)

theorem left_apply (x : R.X) : α.y (R.f x) = S.f (α.x x) :=
  DFunLike.congr_fun α.left x

theorem right_apply (y : R.Y) : α.z (R.g y) = S.g (α.y y) :=
  DFunLike.congr_fun α.right y

@[implicit_reducible] def fill (hR : R.Valid) (hS : S.Valid) :
    (R.fill hR).Vert (S.fill hS) :=
  ⟨α.x, α.y, α.z, α.left, α.right⟩

theorem valid_of_injective (hz : Function.Injective α.z) (hS : S.Valid) : R.Valid := by
  ext x
  apply hz
  simpa [α.right_apply, α.left_apply] using (DFunLike.congr_fun hS (α.x x))

theorem valid_of_surjective (hx : Function.Surjective α.x) (hR : R.Valid) : S.Valid := by
  ext x
  obtain ⟨x, rfl⟩ := hx x
  have h : R.g (R.f x) = 0 := DFunLike.congr_fun hR x
  simp [← α.left_apply, ← α.right_apply, h]

structure Iso : Prop where
  x : Function.Bijective α.x
  y : Function.Bijective α.y
  z : Function.Bijective α.z

variable {α}

theorem Iso.valid_iff (h : α.Iso) : R.Valid ↔ S.Valid :=
  ⟨α.valid_of_surjective h.x.2, α.valid_of_injective h.z.1⟩

-- Invariance of numbers need not assume validity.
theorem Iso.euler (h : α.Iso) : R.euler = S.euler := by
  rw [TestRow.euler, TestRow.euler, Obj.Hom.vol_eq h.x, Obj.Hom.vol_eq h.y, Obj.Hom.vol_eq h.z]

theorem Iso.rk_f (h : α.Iso) : R.f.rk = S.f.rk := by
  rw [← Obj.Hom.rk_comp_of_injective h.y.1, α.left, Obj.Hom.rk_comp_of_surjective _ h.x.2]

theorem Iso.rk_g (h : α.Iso) : R.g.rk = S.g.rk := by
  rw [← Obj.Hom.rk_comp_of_injective h.z.1, α.right, Obj.Hom.rk_comp_of_surjective _ h.y.2]

theorem Iso.ldefect (h : α.Iso) : R.ldefect = S.ldefect := by
  rw [TestRow.ldefect, TestRow.ldefect, h.rk_f, h.rk_g, Obj.Hom.vol_eq h.x, Obj.Hom.vol_eq h.y]

theorem Iso.defect (h : α.Iso) : R.defect = S.defect := by
  rw [TestRow.defect, TestRow.defect, h.ldefect, h.rk_g, Obj.Hom.vol_eq h.z]

theorem Iso.lex_iff (h : α.Iso) : R.Lex ↔ S.Lex := by
  let x : R.X ≅ₒ S.X := ⟨_, h.x⟩
  let y : R.Y ≅ₒ S.Y := ⟨_, h.y⟩
  let z : R.Z ≅ₒ S.Z := ⟨_, h.z⟩
  have h₁ : Sq R.f S.f x.hom y.hom := ⟨α.left.symm⟩
  have h₂ : Sq R.g S.g y.hom z.hom := ⟨α.right.symm⟩
  exact ⟨h₁.lexact h₂, h₁.hinv.lexact h₂.hinv⟩

variable (α) (β : S.Vert T)

/-- Columns left exact. -/
structure LExact : Prop where
  x : α.x.LExact β.x
  y : α.y.LExact β.y
  z : α.z.LExact β.z

/-- Columns short exact. -/
structure Short : Prop where
  x : α.x.Short β.x
  y : α.y.Short β.y
  z : α.z.Short β.z

variable {α β}

theorem Short.lexact (h : α.Short β) : α.LExact β :=
  ⟨h.x.lexact, h.y.lexact, h.z.lexact⟩

theorem LExact.ldefect_le (h : α.LExact β) (hS : S.Valid) (hT : T.Valid) :
    R.ldefect ≤ S.ldefect + T.ldefect :=
  have hR := α.valid_of_injective h.z.1 hS
  have q : Row.LExact (α.fill hR hS) (β.fill hS hT) := ⟨h.x, h.y, h.z⟩
  q.ldefect_le

theorem Short.defect_le (h : α.Short β) (hR : R.Valid) (hS : S.Valid) :
    T.defect ≤ R.defect + S.defect :=
  have hT := β.valid_of_surjective h.x.surjective hS
  have q : Row.Short (α.fill hR hS) (β.fill hS hT) := ⟨h.x, h.y, h.z⟩
  q.defect_le

theorem Short.quot_short [C.Strict] (h : α.Short β) (hR : R.Short) (hS : S.Short) : T.Short :=
  have hT := β.valid_of_surjective h.x.surjective hS.valid
  have q : Row.Short (α.fill hR.valid hS.valid) (β.fill hS.valid hT) := ⟨h.x, h.y, h.z⟩
  q.quot_short hR hS

theorem LExact.ker_lex_of_inj (h : α.LExact β) (hS : S.Lex) (hT : Function.Injective T.f) :
    R.Lex := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · intro x y e
    apply h.x.1
    apply hS.1
    rw [← α.left_apply, ← α.left_apply, e]
  · exact Obj.Hom.range_le_ker.mpr (α.valid_of_injective h.z.1 hS.valid)
  · intro y hy
    have : S.g (α.y y) = 0 := by
      rw [← α.right_apply, Obj.Hom.mem_ker.mp hy, map_zero]
    obtain ⟨x, hx⟩ := hS.exact.exists_eq this
    have : β.x x = 0 := by
      apply hT
      rw [← β.left_apply, hx, h.y.exact.apply_eq_zero, map_zero]
    obtain ⟨z, rfl⟩ := h.x.exact.exists_eq this
    exact Obj.Hom.mem_range.mpr ⟨z, h.y.1 ((α.left_apply z).trans hx)⟩

theorem LExact.ker_lex (h : α.LExact β) (hS : S.Lex) (hT : T.Lex) : R.Lex :=
  h.ker_lex_of_inj hS hT.1

end Vert

/-! ### Sums -/

/-- A family of projections detects left exactness when jointly injective
and with arbitrary simultaneous preimages in degree X. -/
theorem lex_of_family {ι : Type*} {A : ι → TestRow C}
    (α : ∀ i, R.Vert (A i))
    (hx : Function.Bijective fun x => fun i => (α i).x x)
    (hy : Function.Injective fun y => fun i => (α i).y y)
    (hz : Function.Injective fun z => fun i => (α i).z z)
    (h : ∀ i, (A i).Lex) : R.Lex := by
  refine ⟨?_, Obj.Hom.exact_iff.mpr fun y => ⟨?_, ?_⟩⟩
  · intro x x' e
    refine hx.1 <| funext fun i => (h i).1 ?_
    rw [← (α i).left_apply, ← (α i).left_apply, e]
  · rintro ⟨x, rfl⟩
    refine hz <| funext fun i => ?_
    beta_reduce
    rw [(α i).right_apply, (α i).left_apply, (h i).exact.apply_eq_zero, map_zero]
  · intro e
    have ok i : (A i).g ((α i).y y) = 0 := by
      rw [← (α i).right_apply, e, map_zero]
    choose x hx' using fun i => (h i).exact.exists_eq (ok i)
    obtain ⟨x, rfl⟩ := hx.2 x
    exact ⟨x, hy <| funext fun i => ((α i).left_apply x).trans (hx' i)⟩

theorem lexact_prodMap
    {X Y Z X' Y' Z' : C.Obj}
    {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {f' : X' ⟶ₒ Y'} {g' : Y' ⟶ₒ Z'}
    (h : f.LExact g) (h' : f'.LExact g') :
    (f.prodMap f').LExact (g.prodMap g') := by
  refine ⟨?_, Obj.Hom.exact_iff.mpr fun y => ⟨?_, ?_⟩⟩
  · intro x y e
    exact Prod.ext (h.1 (congrArg Prod.fst e)) (h'.1 (congrArg Prod.snd e))
  · rintro ⟨x, rfl⟩
    exact Prod.ext (h.exact.apply_eq_zero x.1) (h'.exact.apply_eq_zero x.2)
  · intro e
    obtain ⟨x, hx⟩ := h.exact.exists_eq (y := y.1) (congrArg Prod.fst e)
    obtain ⟨x', hx'⟩ := h'.exact.exists_eq (y := y.2) (congrArg Prod.snd e)
    exact ⟨(x, x'), Prod.ext hx hx'⟩

theorem short_prodMap
    {X Y Z X' Y' Z' : C.Obj}
    {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {f' : X' ⟶ₒ Y'} {g' : Y' ⟶ₒ Z'}
    (h : f.Short g) (h' : f'.Short g') :
    (f.prodMap f').Short (g.prodMap g') := by
  have l := lexact_prodMap h.lexact h'.lexact
  exact ⟨l.1, l.2, h.surjective.prodMap h'.surjective⟩

@[implicit_reducible] def prod (R S : TestRow C) : TestRow C :=
  ⟨_, _, _, R.f.prodMap S.f, R.g.prodMap S.g⟩

theorem Lex.prod (hR : R.Lex) (hS : S.Lex) : (R.prod S).Lex :=
  lexact_prodMap hR hS

theorem ldefect_prod : (R.prod S).ldefect = R.ldefect + S.ldefect := by
  simp only [ldefect, prod, Obj.vol_prod, Obj.Hom.rk_prodMap]
  abel

@[implicit_reducible] def Vert.prod (α : R.Vert S) (β : R.Vert T) : R.Vert (S.prod T) where
  x := α.x.prod β.x
  y := α.y.prod β.y
  z := α.z.prod β.z
  left := Obj.Hom.ext fun x => Prod.ext (α.left_apply x) (β.left_apply x)
  right := Obj.Hom.ext fun y => Prod.ext (α.right_apply y) (β.right_apply y)

/-- A variant of reflection of Lex: no condition on the final column
is needed if we already have complexes. -/
theorem Vert.reflect_lex (α : R.Vert S) (hR : R.Valid) (hS : S.Lex)
    (hx : Function.Bijective α.x) (hy : Function.Injective α.y) : R.Lex := by
  refine ⟨?_, le_antisymm (Obj.Hom.range_le_ker.mpr hR) ?_⟩
  · intro x y e
    exact hx.1 (hS.1 (by rw [← α.left_apply, ← α.left_apply, e]))
  · intro y gy
    have : S.g (α.y y) = 0 := by
      rw [← α.right_apply, Obj.Hom.mem_ker.mp gy, map_zero]
    obtain ⟨x, e⟩ := hS.exact.exists_eq this
    obtain ⟨x, rfl⟩ := hx.2 x
    exact Obj.Hom.mem_range.mpr ⟨x, hy ((α.left_apply x).trans e)⟩

/-- Application with both sources of zero length (used for non-positive widths). -/
theorem Vert.reflect_lex_zero [C.Strict] (α : R.Vert S) (hR : R.Valid) (hS : S.Lex)
    (h0 : R.X.vol = 0) (h1 : S.X.vol = 0) (hy : Function.Injective α.y) : R.Lex := by
  apply α.reflect_lex hR hS _ hy
  exact ⟨Obj.Hom.rk_eq_src.mp (α.x.rk_le_src.antisymm (h0 ▸ α.x.rk_nonneg)),
    Obj.Hom.rk_eq_tgt.mp (α.x.rk_le_tgt.antisymm (h1 ▸ α.x.rk_nonneg))⟩

end TestRow
end OAI.NumberTheory.ShaFiniteness.Stage
