import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
An extra degeneracy on an augmented simplicial object induces a deformation retraction.
-/

/-! Simplicial homotopy in interval form. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory Opposite Simplicial

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {X Y : SimplexCategoryᵒᵖ ⥤ C}

/-- Simplicial homotopy in interval form. -/
structure IntervalHomotopy (X Y : SimplexCategoryᵒᵖ ⥤ C) where
  atTime : ∀ {i}, (i ⟶ ⦋1⦌) → (X.obj (op i) ⟶ Y.obj (op i))
  nat : ∀ {i j} (g : i ⟶ j) (t : j ⟶ ⦋1⦌),
    atTime t ≫ Y.map g.op = X.map g.op ≫ atTime (g ≫ t)

/-- A constant time. -/
def constantEndpoint (i : SimplexCategory) (b : Fin 2) : i ⟶ ⦋1⦌ :=
  SimplexCategory.const _ _ b

def IntervalHomotopy.endpoint (s : IntervalHomotopy X Y) (b : Fin 2) : X ⟶ Y where
  app _ := s.atTime (constantEndpoint _ b)
  naturality _ _ g := (s.nat g.unop (constantEndpoint _ b)).symm

def IntervalHomotopy.map {D : Type*} [Category* D] (s : IntervalHomotopy X Y) (F : C ⥤ D) :
    IntervalHomotopy (X ⋙ F) (Y ⋙ F) where
  atTime t := F.map (s.atTime t)
  nat g t := by simp [← Functor.map_comp,s.nat]

def DeformationRetract (f : X ⟶ Y) : Prop :=
  ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y ∧
    ∃ (s : IntervalHomotopy X X) (a b : Fin 2), s.endpoint a = f ≫ r ∧ s.endpoint b = 𝟙 _

lemma DeformationRetract.map {f : X ⟶ Y} (h : DeformationRetract f) {D : Type*} [Category* D]
    (F : C ⥤ D) :
    DeformationRetract (Functor.whiskerRight f F) := by
  obtain ⟨r, u, s, a, b, start, last⟩ := h
  have t (i) : (s.map F).endpoint i = Functor.whiskerRight (s.endpoint i) F := rfl
  refine ⟨Functor.whiskerRight r F, by rw [← Functor.whiskerRight_comp,u]; simp,
    s.map F,a,b,by rw [t,start,Functor.whiskerRight_comp], by rw [t,last]; simp⟩

variable [MonoidalCategory C]

def IntervalHomotopy.whisker (s : IntervalHomotopy X Y) (Z : SimplexCategoryᵒᵖ ⥤ C) :
    IntervalHomotopy (X ⊗ Z) (Y ⊗ Z) where
  atTime t := s.atTime t ⊗ₘ 𝟙 _
  nat g t := by
    rw [Monoidal.tensorObj_map, Monoidal.tensorObj_map,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, comp_id, id_comp, s.nat]

lemma DeformationRetract.whisker {f : X ⟶ Y} (h : DeformationRetract f)
    (Z : SimplexCategoryᵒᵖ ⥤ C) :
    DeformationRetract (f ▷ Z) := by
  obtain ⟨r, u, s, a, b, start, last⟩ := h
  have t (i) : (s.whisker Z).endpoint i = s.endpoint i ▷ Z := by rw [← tensorHom_id]; rfl
  exact ⟨r ▷ Z, by rw [← comp_whiskerRight,u,id_whiskerRight], s.whisker Z,a,b,
    by rw [t,start,comp_whiskerRight],
    by rw [t,last,id_whiskerRight]⟩

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Extra degeneracy induces a fold. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory Category Opposite Simplicial SimplexCategory

set_option backward.isDefEq.respectTransparency false

namespace Extra

abbrev prependVertex (i : SimplexCategory) := ⦋i.len+1⦌

variable {i j k : SimplexCategory}

def add (g : i ⟶ j) : prependVertex i ⟶ prependVertex j :=
  Hom.mk ⟨Fin.cases 0 (fun x => (g x).succ), by
    intro x y h
    cases x using Fin.cases
    · exact Fin.zero_le _
    cases y using Fin.cases
    · simp at h
    exact Fin.succ_le_succ_iff.mpr (g.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

lemma add_id (i) : add (𝟙 i) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro x; cases x using Fin.cases <;> rfl

lemma add_comp (g : i ⟶ j) (h : j ⟶ k) : add (g ≫ h) = add g ≫ add h := by
  apply ConcreteCategory.hom_ext
  intro x; cases x using Fin.cases <;> rfl

lemma add_δ {n} (r : Fin (n+2)) : add (δ r) = δ r.succ := by
  apply ConcreteCategory.hom_ext
  intro x; cases x using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero r).symm
  | succ x => exact (Fin.succ_succAbove_succ _ _).symm

lemma add_σ {n} (r : Fin (n+1)) : add (σ r) = σ r.succ := by
  apply ConcreteCategory.hom_ext
  intro x; cases x using Fin.cases with
  | zero =>
    change 0 = r.succ.predAbove 0
    simp
  | succ x => exact (Fin.succ_predAbove_succ _ _).symm

/-- Coordinate at switch time. -/
def switch (t : i ⟶ ⦋1⦌) : i ⟶ prependVertex i :=
  Hom.mk ⟨fun x => if t x = 0 then 0 else x.succ, by
    intro x y h
    dsimp only
    split
    · exact Fin.zero_le _
    rename_i hx
    have hy : t y ≠ 0 := ((Fin.pos_of_ne_zero hx).trans_le (t.toOrderHom.monotone h)).ne'
    rw [ite_eq_right hy]
    exact Fin.succ_le_succ_iff.mpr h⟩

lemma switch_nat (g : i ⟶ j) (t : j ⟶ ⦋1⦌) :
    g ≫ switch t = switch (g ≫ t) ≫ add g := by
  apply ConcreteCategory.hom_ext
  intro x
  change (if t (g x) = 0 then 0 else (g x).succ) =
    add g (if t (g x) = 0 then 0 else x.succ)
  split <;> rfl

lemma switch_zero (i) : switch (constantEndpoint i 0) = SimplexCategory.const _ _ 0 := rfl

lemma switch_one (i) : switch (constantEndpoint i 1) = δ (n := i.len) 0 := rfl

open SimplicialObject.Augmented

variable {C : Type*} [Category* C] {X : SimplicialObject.Augmented C}
    (d : ExtraDegeneracy X)

def Comm : MorphismProperty SimplexCategory :=
  fun i j g => d.s j.len ≫ X.left.map (add g).op = X.left.map g.op ≫ d.s i.len

instance : (Comm d).IsMultiplicative where
  id_mem _ := by
    dsimp only [Comm]
    erw [add_id, op_id, op_id, X.left.map_id, X.left.map_id, id_comp, comp_id]
  comp_mem g h u v := by
    dsimp only [Comm] at *
    rw [add_comp, op_comp, op_comp, X.left.map_comp, X.left.map_comp,
      ← assoc, v, assoc, u, assoc]

lemma comm_all : Comm d = ⊤ :=
  morphismProperty_eq_top _ (fun r => by
    dsimp only [Comm]; rw [add_δ]; exact d.s_comp_δ _ r)
    (fun r => by dsimp only [Comm]; rw [add_σ]; exact d.s_comp_σ _ r)

lemma sq (g : i ⟶ j) :
    d.s j.len ≫ X.left.map (add g).op = X.left.map g.op ≫ d.s i.len := by
  change Comm d _
  rw [comm_all]
  trivial

def intervalHomotopy : IntervalHomotopy X.left X.left where
  atTime {i} t := d.s i.len ≫ X.left.map (switch t).op
  nat g t := by
    rw [assoc, ← X.left.map_comp, ← op_comp, switch_nat, op_comp,
      X.left.map_comp, ← assoc, sq, assoc]

lemma intervalHomotopy_one : (intervalHomotopy d).endpoint 1 = 𝟙 _ := by
  apply NatTrans.ext; funext i
  dsimp only [IntervalHomotopy.endpoint, intervalHomotopy]
  rw [switch_one]
  exact d.s_comp_δ₀ _

lemma switch_zero' (i : SimplexCategory) (r : i ⟶ ⦋0⦌) (q : ⦋0⦌ ⟶ i) :
    switch (constantEndpoint i 0) = r ≫ δ (n := 0) 1 ≫ add q := by
  rw [switch_zero]
  apply ConcreteCategory.hom_ext
  intro x
  change 0 = add q ((δ _ : ⦋0⦌ ⟶ ⦋1⦌) (r x))
  rw [show r x = 0 from Subsingleton.elim (α := Fin 1) _ _]
  rfl

lemma intervalHomotopy_zero : (intervalHomotopy d).endpoint 0 = X.hom ≫ d.section_ := by
  apply NatTrans.ext; funext i
  dsimp only [IntervalHomotopy.endpoint, intervalHomotopy]
  let r := isTerminalZero.from i.unop
  let q : ⦋0⦌ ⟶ i.unop := SimplexCategory.const _ _ 0
  have b : X.left.map q.op ≫ X.hom.app _ = X.hom.app i :=
    (X.hom.naturality q.op).trans (comp_id _)
  have z : d.s _ ≫ X.left.map (δ (n := 0) 1).op = _ := d.s₀_comp_δ₁
  rw [switch_zero' _ r q, op_comp, op_comp, X.left.map_comp, X.left.map_comp,
    assoc, ← assoc, sq, assoc, ← assoc (d.s _), z,
    assoc, ← assoc, b]
  rfl

end Extra

lemma deformationRetract_extra {C : Type*} [Category* C] {X : SimplicialObject.Augmented C}
    (d : X.ExtraDegeneracy) : DeformationRetract X.hom :=
  ⟨d.section_, d.section_comp_hom, Extra.intervalHomotopy d, 0, 1, Extra.intervalHomotopy_zero d,
      Extra.intervalHomotopy_one d⟩

end

end OAI.CategoryTheory.DG.SimplicialTotal
