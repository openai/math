module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPoint
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AdaptedBases
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Integral
import Mathlib.Algebra.Polynomial.FieldDivision
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.ColumnOperations

/-!
# Spread split matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Filter Plain.Generics

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

section
variable {A R : Type} [CommRing A] [CommRing R] {φ : A →+* R}

omit [Fintype n] [DecidableEq n] in
lemma poly_inj (inj : Function.Injective φ) :
    Function.Injective (fun M : Matrix n n A[X] => M.map (mapRingHom φ)) :=
  fun _ _ e => Matrix.ext fun i j => Polynomial.map_injective _ inj (congrFun (congrFun e i) j)

lemma Split.reflect (inj : Function.Injective φ) {u : A[X]} {B D : Matrix n n A[X]}
    {d ω δ}
    (s : Split (u.map φ) d ω δ (B.map (mapRingHom φ)) (D.map (mapRingHom φ))) :
    Split u d ω δ B D := by
  refine ⟨fun i j => Deg.of_map (s.deg i j) inj, fun i j => Deg.of_map (s.inv i j) inj, ?_,?_⟩
  all_goals
    apply poly_inj inj
    dsimp only
    rw [Matrix.map_mul, mat_map_smul, map_pow, Matrix.map_one]
    case h₀ => exact map_zero _
    case h₁ => exact map_one _
  · exact s.mul
  · exact s.inv_mul
end

lemma spread_poly (f : (K E ι)[X]) : ∀ᶠ P in shrinking E ι, ∃ g, mapRingHom (toK P) g = f := by
  induction f using Polynomial.induction_on' with
  | add _ _ h k =>
    filter_upwards [h,k]
    rintro _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_,map_add ..⟩
  | monomial d x =>
    filter_upwards [spread x]
    rintro _ ⟨y,rfl⟩
    exact ⟨_,Polynomial.map_monomial ..⟩

omit [DecidableEq n] in
lemma spread_mat (B : Matrix n n (K E ι)[X]) :
    ∀ᶠ P in shrinking E ι, ∃ C : Matrix n n P.A[X], C.map (mapRingHom (toK P)) = B := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => spread_poly (B i j)]
    with P h
  choose x hx using h
  exact ⟨Matrix.of x,Matrix.ext hx⟩

lemma spread_GL (S : GL n (K E ι)[X]) :
    ∀ᶠ P in shrinking E ι, ∃ T, rebase (toK P) T = S := by
  filter_upwards [spread_mat S.val,spread_mat (S⁻¹).val]
  rintro P ⟨B,h⟩ ⟨D,k⟩
  refine ⟨⟨B,D,?_,?_⟩,Units.ext h⟩ <;> apply poly_inj (toK_injective P) <;>
    simp only [Matrix.map_mul,h,k] <;> simp

open scoped Matrix.Norms.Operator

theorem spread_split (g u : (K E ι)[X]) (i : K E ι →+* ℂ)
    (D : ℂ → ℂ → GL n ℂ)
    (l : Line i g) (clr : Clearing i g u D) (hu : u.eval 0 ≠ 0) (ω κ : n → ℤ) :
    ∀ᶠ P in shrinking E ι, ∀ a b : P.A[X], a.map (toK P) = g → b.map (toK P) = u →
      ∃ δ B H S T F, Split b b.natDegree ω δ B H ∧ MatchGrades κ δ S T ∧
        ShiftGE κ κ 0 (B * (S⁻¹).val) ∧
        (∀ c, ev (i.comp (toK P)) c a = 0 →
          Reg (twist (i.comp (toK P)) b D B c) (F c)) ∧
        Sat (i.comp (toK P)) a F := by
  obtain ⟨δ,B,H,F,s,reg,sat⟩ := integral_split l clr hu ω
  obtain ⟨U,t⟩ := euclid κ B
  obtain ⟨T,m⟩ := exists_match κ δ U⁻¹
  filter_upwards [spread_mat B,spread_mat H,spread_GL U,spread_GL T]
  rintro P ⟨B,rfl⟩ ⟨H,rfl⟩ ⟨U,rfl⟩ ⟨T,rfl⟩ a b rfl rfl
  have inj := toK_injective P
  rw [natDegree_map_eq_of_injective inj] at s
  refine ⟨δ,B,H,U⁻¹,T,F,s.reflect inj,m _ inj _ _ (map_inv ..) rfl,?_,?_,sat.reflect _⟩
  · rw [inv_inv]
    change ShiftGE _ _ _ (_ * U.val.map (mapRingHom (toK P))) at t
    rw [← Matrix.map_mul] at t
    exact fun i j hij => (Polynomial.map_eq_zero_iff inj).mp (t hij)
  · simp only [ev_map,twist_map] at reg
    exact reg
