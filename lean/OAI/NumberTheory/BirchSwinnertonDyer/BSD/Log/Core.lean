module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnsSubspace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Opposite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# More on columns: passing to opposites and split steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Columns
open _root_.CategoryTheory CategoryTheory Module Limits

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C] {S X T Y : C}

section
variable [Module.Finite K V]

/-- Regard columns for a dual vector space as columns for the vector
space itself, by switching to the opposite category. -/
def op (b : Columns K (Dual K V) S X) :
    Columns K V (Opposite.op S) (Opposite.op X) where
  col v := (b.row (Dual.eval K V v)).op
  row u := (b.col u).op
  col_row v u := Quiver.Hom.unop_inj (b.col_row _ _)
  span := by
    classical
    let a := finBasis K V
    refine ⟨_, inferInstance, a, ?_⟩
    apply Quiver.Hom.unop_inj
    rw [unop_sum]
    have t := b.total a.dualBasis
    have k (i) : a.dualBasis.coord i = Dual.eval K V (a i) := by
      apply a.dualBasis.ext
      intro j
      simp
    simp_rw [k] at t
    rw [Basis.coe_dualBasis] at t
    exact t

lemma Lands.ann {b : Columns K (Dual K V) S X} {U : Submodule K V} {f : Y ⟶ X}
    (h : ∀ v ∈ U, f ≫ b.row (Dual.eval K V v) = 0) :
    b.Lands U.dualAnnihilator f := by
  intro u hu
  have m : u ∈ U.map (Dual.eval K V) := by
    rw [← Subspace.dualAnnihilator_dualAnnihilator_eq_map, Submodule.mem_dualAnnihilator]
    exact hu
  obtain ⟨v,hv,rfl⟩ := m
  exact h v hv

variable {U : Submodule K V} {b : Columns K (Dual K V) S X}

theorem Crop.unop {e : Opposite.op X ⟶ Opposite.op X}
    (h : b.op.Crop U e) :
    b.Crop U.dualAnnihilator (𝟙 _ - e.unop) where
  left l hl := by
    have z : b.col l ≫ e.unop = 0 :=
      congrArg Quiver.Hom.unop (h.lands l ((U.mem_dualAnnihilator _).mp hl))
    rw [Preadditive.comp_sub, Category.comp_id, z, sub_zero]
  lands := .ann fun v hv => by
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero]
    exact congrArg Quiver.Hom.unop (h.left v hv).symm

theorem Carries.unop [Module.Finite K W]
    {R : Submodule K W} {d : Columns K (Dual K W) T Y}
    {f : Opposite.op X ⟶ Opposite.op Y}
    (h : b.op.Carries d.op U R f) :
    d.Carries b R.dualAnnihilator U.dualAnnihilator f.unop := fun u hu => .ann fun v hv => by
      rw [Category.assoc]
      exact congrArg Quiver.Hom.unop (h v hv u ((R.mem_dualAnnihilator _).mp hu))

end

/-- Taking columns for a subspace as coordinates on a split summand. -/
lemma Crop.exists_columns [Module.Finite K W]
    {b : Columns K V S X} {i : Y ⟶ X} {r : X ⟶ Y}
    {j : W →ₗ[K] V} (crop : b.Crop j.range (r ≫ i))
    (split : i ≫ r = 𝟙 _) (hj : Function.Injective j) :
    ∃ d : Columns K W S Y, ∀ w, d.col w ≫ i = b.col (j w) := by
  obtain ⟨s,hs⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have h (w) : b.col (j w) ≫ r ≫ i = b.col (j w) := crop.left _ ⟨_,rfl⟩
  have e (w) : s (j w) = w := LinearMap.congr_fun hs w
  refine ⟨⟨fun w => b.col (j w) ≫ r, fun u => i ≫ b.row (u.comp s), ?_, ?_⟩, fun w =>
    (Category.assoc ..).trans (h _)⟩
  · intros; rw [Category.assoc, reassoc_of% h, col_row, LinearMap.comp_apply, e]
  let a := finBasis K W
  refine ⟨_, inferInstance, a, ?_⟩
  simp_rw [Category.assoc, ← Category.assoc (b.row _), ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  have ii : b.Lands j.range i := by
    simpa [← Category.assoc, split] using crop.lands.pre i
  rw [← split]
  apply ii.app_eq
  rintro _ ⟨w,rfl⟩
  rw [← Category.assoc, Preadditive.comp_sum]
  simp only [col_row_assoc, Linear.smul_comp, Category.id_comp, LinearMap.comp_apply, e,
    Basis.coord_apply, ← col_smul, ← col_sum, ← map_smul, ← map_sum, a.sum_repr]

variable {C' : Type*} [Category* C'] [Preadditive C'] [Linear K C']

lemma Crop.push {b : Columns K V S X} {U : Submodule K V} {e : X ⟶ X} (h : b.Crop U e)
    (F : C ⥤ C') [F.Additive] [F.Linear K] :
    (b.push F).Crop U (F.map e) :=
  ⟨fun v hv => (F.map_comp _ _).symm.trans (congrArg F.map (h.left v hv)),
    fun u hu => (F.map_comp _ _).symm.trans (by rw [h.lands u hu, F.map_zero])⟩

lemma Carries.push {b : Columns K V S X} {d : Columns K W T Y}
    {U : Submodule K V} {R : Submodule K W} {f : X ⟶ Y} (h : b.Carries d U R f)
    (F : C ⥤ C') [F.Additive] [F.Linear K] :
    (b.push F).Carries (d.push F) U R (F.map f) := fun v hv u hu => by
      change (F.map _ ≫ _) ≫ F.map _ = 0
      rw [← F.map_comp, ← F.map_comp, h v hv u hu, F.map_zero]

end BSD.Log.Columns

namespace BSD.Log.Raw
open _root_.CategoryTheory CategoryTheory

variable {R : Type*} [Ring R] {X : Raw R} {e : X ⟶ X} (h : e ≫ e = e)

/-- The raw projective literally given by a projecting arrow. -/
@[instance_reducible] def slice : Raw R :=
  .mk _ e.matrix (congrArg Proj.Hom.matrix h)

def sliceInc : slice h ⟶ X :=
  hom e.matrix (congrArg Proj.Hom.matrix h) e.left_matrix

def sliceOut : X ⟶ slice h :=
  hom e.matrix e.right_matrix (congrArg Proj.Hom.matrix h)

lemma sliceInc_out : sliceInc h ≫ sliceOut h = 𝟙 _ :=
  let t := congrArg Proj.Hom.matrix h
  Proj.Hom.ext_matrix t

lemma sliceOut_inc : sliceOut h ≫ sliceInc h = e :=
  Proj.Hom.ext_matrix (congrArg Proj.Hom.matrix h)

end BSD.Log.Raw

namespace BSD.Log.Plot
open _root_.CategoryTheory CategoryTheory Module

variable {R K : Type*} [Ring R] [Field K] [Algebra K R]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {I : Type} {S X Y : I → Raw R}
    {c : ∀ i, Columns K V (S i) (X i)}
    {d : ∀ i, Columns K W (S i) (Y i)}
    {L : Plot R} {b : Budget I} {P : I → Subring R}

theorem ShowsColumns.summand
    {f : ∀ i, Y i ⟶ X i} {r : ∀ i, X i ⟶ Y i}
    (h : L.ShowsColumns b P c)
    (hf : L.Shows b P f) (hr : L.Shows b P r)
    (fr : ∀ i, f i ≫ r i = 𝟙 _)
    (j : W →ₗ[K] V) (hj : Function.Injective j)
    (formula : ∀ i w, (d i).col w ≫ f i = (c i).col (j w)) :
    L.ShowsColumns b P d where
  col w := ((h.col (j w)).comp hr).congr fun i => by
    rw [← formula, Category.assoc, fr, Category.comp_id]
  row t := by
    obtain ⟨a,ha⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
    exact (hf.comp (h.row (t.comp a))).congr fun i => (d i).col_ext fun w => by
      rw [← Category.assoc, formula, Columns.col_row, Columns.col_row, LinearMap.comp_apply,
        ← LinearMap.comp_apply a j, ha]; rfl

end BSD.Log.Plot

end OAI.NumberTheory.BirchSwinnertonDyer
