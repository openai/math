module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PreservesSite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl

/-!
# Guard sites for concrete geometry

Use existential witnesses from ordinary poles for propagation rules
involving pins or anchors; those poles can also be used as-is in
refinements of the unary system.

In controlled families edge status uses the linear budget. The tests
themselves only need to hold pointwise: in particular `Guards` uses
the cost test at some level (the level needn't be uniformly chosen).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {P Q : Type*}
variable [AddCommGroup P] [PartialOrder P] [HasOrdinary P]
variable [AddCommGroup Q] [PartialOrder Q] [HasOrdinary Q]

instance : Edges Seam where
  edge x :=
    x.Compact

instance : Triangles Seam where
  triangle x y z :=
    x.Triangle y.toProfile z.toProfile

instance : GuardSite P Seam where
  costPin x y z :=
    ∃ y' z', ordinary P y' = y ∧ ordinary P z' = z ∧ 0 ≤ y' ∧ y'.IsPin ∧ Guards (.ofSeam x.toProfile) (.ofX y') z'
  costEdges x y z :=
    ∃ z', ordinary P z' = z ∧ Guards (.ofSeam x.toProfile) (.ofSeam y.toProfile) z'
  covers x y z :=
    ∃ x' y', ordinary P x' = x ∧ ordinary P y' = y ∧ 0 ≤ x' ∧ 0 ≤ y' ∧ z.Covers x' y'
  side x y z :=
    ∃ y' z', ordinary P y' = y ∧ ordinary P z' = z ∧ 0 ≤ y' ∧ 0 ≤ z' ∧ x.Side y' z'

namespace Seam

theorem edge_iff (x : Seam) : edge x ↔
    x.Compact := Iff.rfl

theorem triangle_iff (x : Seam) (y : Seam) (z : Seam) : Triangles.triangle x y z ↔
    x.Triangle y.toProfile z.toProfile := Iff.rfl

theorem costPin_iff (x : Seam) (y : P) (z : P) : costPin x y z ↔
    ∃ y' z', ordinary P y' = y ∧ ordinary P z' = z ∧ 0 ≤ y' ∧ y'.IsPin ∧ Guards (.ofSeam x.toProfile) (.ofX y') z' := Iff.rfl

theorem costEdges_iff (x : Seam) (y : Seam) (z : P) : costEdges x y z ↔
    ∃ z', ordinary P z' = z ∧ Guards (.ofSeam x.toProfile) (.ofSeam y.toProfile) z' := Iff.rfl

theorem covers_iff (x : P) (y : P) (z : Seam) : covers x y z ↔
    ∃ x' y', ordinary P x' = x ∧ ordinary P y' = y ∧ 0 ≤ x' ∧ 0 ≤ y' ∧ z.Covers x' y' := Iff.rfl

theorem side_iff (x : Seam) (y : P) (z : P) : side x y z ↔
    ∃ y' z', ordinary P y' = y ∧ ordinary P z' = z ∧ 0 ≤ y' ∧ 0 ≤ z' ∧ x.Side y' z' := Iff.rfl


theorem costPin_pole (x : Seam) (y : Pole) (z : Pole) : costPin x y z ↔
    0 ≤ y ∧ y.IsPin ∧ Guards (.ofSeam x.toProfile) (.ofX y) z := by
  simp [costPin_iff]

theorem costEdges_pole (x : Seam) (y : Seam) (z : Pole) : costEdges x y z ↔
    Guards (.ofSeam x.toProfile) (.ofSeam y.toProfile) z := by
  simp [costEdges_iff]

theorem covers_pole (x : Pole) (y : Pole) (z : Seam) : covers x y z ↔
    0 ≤ x ∧ 0 ≤ y ∧ z.Covers x y := by
  simp [covers_iff]

theorem side_pole (x : Seam) (y : Pole) (z : Pole) : side x y z ↔
    0 ≤ y ∧ 0 ≤ z ∧ x.Side y z := by
  simp [side_iff]


end Seam

lemma PreservesSite.of_ordinary {f : P → Q}
    (h : ∀ p, f (ordinary P p) = ordinary Q p) :
    PreservesSite f (_root_.id : Seam → Seam) where
  edge _ e := e
  triangle _ _ _ t := t
  costPin := by
    rintro _ _ _ ⟨y,z,rfl,rfl,a⟩
    rw [h,h]
    exact ⟨y,z,rfl,rfl,a⟩
  costEdges := by
    rintro _ _ _ ⟨z,rfl,a⟩
    rw [h]
    exact ⟨z,rfl,a⟩
  covers := by
    rintro _ _ _ ⟨x,y,rfl,rfl,a⟩
    rw [h,h]
    exact ⟨x,y,rfl,rfl,a⟩
  side := by
    rintro _ _ _ ⟨y,z,rfl,rfl,a⟩
    rw [h,h]
    exact ⟨y,z,rfl,rfl,a⟩

variable (P) in
lemma PreservesSite.ordinary : PreservesSite (ordinary P) (_root_.id : Seam → Seam) :=
  .of_ordinary fun _ => rfl

variable {ι κ : Type} {u : ι → ℝ} {v : κ → ℝ}
variable [Controls P] [Controls Q]

instance : Edges (Ctrl u Seam) where
  edge x := Seam.Short u x

instance : Triangles (Ctrl u Seam) where
  triangle x y z := ∀ i, Triangles.triangle (x i) (y i) (z i)

instance : GuardSite (Ctrl u P) (Ctrl u Seam) where
  costPin x y z := ∀ i, costPin (x i) (y i) (z i)
  costEdges x y z := ∀ i, costEdges (x i) (y i) (z i)
  covers x y z := ∀ i, covers (x i) (y i) (z i)
  side x y z := ∀ i, side (x i) (y i) (z i)

lemma Ctrl.edge_iff (x : Ctrl u Seam) :
    edge x ↔ Seam.Short u x := Iff.rfl

lemma Ctrl.triangle_iff (x : Ctrl u Seam) (y : Ctrl u Seam) (z : Ctrl u Seam) :
    Triangles.triangle x y z ↔ ∀ i, Triangles.triangle (x i) (y i) (z i) := Iff.rfl

lemma Ctrl.costPin_iff (x : Ctrl u Seam) (y : Ctrl u P) (z : Ctrl u P) :
    costPin x y z ↔ ∀ i, costPin (x i) (y i) (z i) := Iff.rfl

lemma Ctrl.costEdges_iff (x : Ctrl u Seam) (y : Ctrl u Seam) (z : Ctrl u P) :
    costEdges x y z ↔ ∀ i, costEdges (x i) (y i) (z i) := Iff.rfl

lemma Ctrl.covers_iff (x : Ctrl u P) (y : Ctrl u P) (z : Ctrl u Seam) :
    covers x y z ↔ ∀ i, covers (x i) (y i) (z i) := Iff.rfl

lemma Ctrl.side_iff (x : Ctrl u Seam) (y : Ctrl u P) (z : Ctrl u P) :
    side x y z ↔ ∀ i, side (x i) (y i) (z i) := Iff.rfl


namespace PreservesSite

variable (P u)

lemma const : PreservesSite (Ctrl.const (P := P) u) (Ctrl.const (P := Seam) u) where
  edge _ h := Seam.Short.const u h
  triangle _ _ _ h _ := h
  costPin _ _ _ h _ := h
  costEdges _ _ _ h _ := h
  covers _ _ _ h _ := h
  side _ _ _ h _ := h

lemma eval (i : ι) : PreservesSite (Ctrl.eval (P := P) u i) (Ctrl.eval (P := Seam) u i) where
  edge _ h := Seam.Short.compact h i
  triangle _ _ _ h := h i
  costPin _ _ _ h := h i
  costEdges _ _ _ h := h i
  covers _ _ _ h := h i
  side _ _ _ h := h i

variable {u}
lemma reindex (r : κ → ι) (hr : Bound.Lin v (u ∘ r)) :
    PreservesSite (Ctrl.reindex (P := P) r hr) (Ctrl.reindex (P := Seam) r hr) where
  edge _ h := Seam.Short.reindex h r hr
  triangle _ _ _ h i := h (r i)
  costPin _ _ _ h i := h (r i)
  costEdges _ _ _ h i := h (r i)
  covers _ _ _ h i := h (r i)
  side _ _ _ h i := h (r i)

variable {P}
lemma ctrl {f : P → Q} (hf : PreservesSite f (_root_.id : Seam → Seam))
    (F : Ctrl u P → Ctrl u Q) (hF : ∀ p i, F p i = f (p i)) :
    PreservesSite F (_root_.id : Ctrl u Seam → Ctrl u Seam) where
  edge _ h := h
  triangle _ _ _ h := h
  costPin _ _ _ h i := by
    simp only [hF]
    exact hf.costPin (h i)
  costEdges _ _ _ h i := by
    simp only [hF]
    exact hf.costEdges (h i)
  covers _ _ _ h i := by
    simp only [hF]
    exact hf.covers (h i)
  side _ _ _ h i := by
    simp only [hF]
    exact hf.side (h i)

end PreservesSite
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
