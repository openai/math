module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoLens
public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.GrassChart
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Vertex in a projective cone -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

namespace Peak

open NumberTheory.Langlands
open QC
variable {U : Space ℤ} {A : CommAlgCat.{0} ℤ}

section
variable {M : QC U} {L : Line U} (f : M ⟶ L.sheaf)

def test : (L.dual.sheaf.tensor M) ⟶ unit U :=
  tensorHom (𝟙 _) f ≫ L.eval

open scoped TensorProduct in
lemma test_tmul (x : U A) (t : L.dual.sheaf.obj x) (m : M.obj x) :
    (test f).appL x (t ⊗ₜ m) = (show Module.Dual A (L.sheaf.obj x) from t) (f.app x m) := rfl

lemma test_zero (x : U A) :
    (imageIdeal (test f)).val x = ⊥ ↔ ∀ m, f.app x m = 0 := by
  change LinearMap.range ((test f).appL x) = ⊥ ↔ _
  rw [LinearMap.range_eq_bot]
  constructor
  · intro h m
    have := (L.isLine x).finite
    have := (L.isLine x).projective
    apply (Module.bijective_dual_eval A _).injective
    ext t
    change t (f.app x m) = t 0
    rw [← test_tmul, h, LinearMap.zero_apply, map_zero]
  · intro h
    exact TensorProduct.ext' (fun t m => by rw [test_tmul, h, map_zero]; rfl)
end

/-- Base of cone. -/
abbrev Plus (M : QC U) := M.prod (unit _)

variable (M : QC U)
abbrev Head := ProjB (Plus M)
abbrev down : Head M ⟶ U := Grass.π _ 1
abbrev H := ProjB.O1 (Plus M)
abbrev all := Grass.q (Plus M) 1

def v : U ⟶ Head M :=
  Grass.lift (𝟙 _) _ (Line.one U).isLine (snd _ _) (fun _ _ x => ⟨(0, x), rfl⟩)

def first : (QC.pull (down M)).obj M ⟶ (H M).sheaf :=
  inl _ (unit _) ≫ all M

def ideal := imageIdeal (test (first M))

variable {M}

def Null (x : Head M A) : Prop :=
  ∀ m : M.obj x.base, (m, 0) ∈ x.pt.kernel

lemma v_null (u : U A) : Null ((v M).app u) := fun _ => rfl

lemma of_null {x : Head M A} (h : Null x) : (v M).app x.base = x := by
  apply congrArg (Grass.Point.mk x.base)
  apply QuotientPoint.eq_of_le
  rintro ⟨m, a⟩ (e : a = 0)
  subst a
  exact h m

lemma val_zero (x : Head M A) : (ideal M).val x = ⊥ ↔ Null x := by
  rw [ideal, test_zero, Null, ← Grass.ker_q]
  rfl

lemma defines (M : QC U) : (ideal M).Defines (v M) where
  mono := by
    have : Mono (v M ≫ down M) := inferInstanceAs (Mono (𝟙 U))
    exact mono_of_mono _ (down M)
  mem x := by
    rw [val_zero]
    exact ⟨by rintro ⟨u, rfl⟩; exact v_null _, fun h => ⟨_, of_null h⟩⟩

lemma surjective (x : Head M A) (hx : ∀ p, Space.point x p ∈ (ideal M).good) :
    Function.Surjective ((first M).appL x) := by
  refine ((H M).isLine.isBundle.isFinite.surj_iff (first M) x).mpr fun p => ?_
  suffices (ideal M).good ⊆ surjLocus (first M) from this (hx p)
  intro t
  induction t using Pt.inductionField with
  | point K y =>
    rw [surjLocus_field, mem_good, ideal]
    change ¬ _ ≤ ⊥ → _
    rw [le_bot_iff, test_zero, not_forall]
    rintro ⟨m, h⟩
    let : Field (CommAlgCat.of ℤ K) := inferInstanceAs (Field K)
    change Function.Surjective ((first M).appL y)
    apply LinearMap.range_eq_top.mp
    refine top_unique ?_
    rw [← (finrank_eq_one_iff_of_nonzero _ h).mp ((H M).isLine y).finrank]
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨_, rfl⟩

def stamp (L : Line U) : Stamp (Head L.sheaf) where
  L := (H L.sheaf).dual.mul (L.pull (down _))
  e := test (first _)

lemma stamp_cls (L : Line U) :
    (stamp L).L.cls = Pic.pull (down _) L.cls - (H L.sheaf).cls := by
  unfold stamp
  simp [sub_eq_neg_add]

lemma stamp_defines (L : Line U) : (stamp L).ideal.Defines (v L.sheaf) :=
  defines L.sheaf

end Peak
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo
