module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import OAI.LinearAlgebra.Unitriangular.CoefficientReduction
public import OAI.LinearAlgebra.Unitriangular.Congruence
public import OAI.LinearAlgebra.Unitriangular.Degree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Triangular actions of the unitriangular group

`FrameAction` describes a triangular polynomial action on affine space.
`WoundStabilizer` rules out nonconstant based polynomial paths in the
stabilizer of a point. `WoundReduction` requires integral coordinates and
a wound stabilizer after reduction.

For finitely many coordinates, `FrameAction.degree_act` bounds the degree
of the transformed coordinates in terms of the degrees of the inputs.
We also show that the action commutes with reduction of bounded series
and give a power series criterion for a wound stabilizer.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Nonarchimedean Reduction

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.LinearAlgebra

universe u

/-- A natural action of unitriangular matrices on tuples over commutative rings.
Triangularity means that the displacement of each coordinate depends only
on coordinates of smaller rank. -/
structure FrameAction (n : ℕ) (ι : Type) where
  /-- Order used to express triangularity. -/
  rank : ι → ℕ
  act {R : Type u} [CommRing R] (g : Unitriangular n R) (x : ι → R) : ι → R
  one_act {R : Type u} [CommRing R] (x : ι → R) : act 1 x = x
  mul_act {R : Type u} [CommRing R] (g h : Unitriangular n R) (x : ι → R) :
    act (g * h) x = act g (act h x)
  map_act {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
      (g : Unitriangular n R) (x : ι → R) :
    f ∘ act g x = act (Unitriangular.map f g) (f ∘ x)
  triangular {R : Type u} [CommRing R] (g : Unitriangular n R) (x y : ι → R) (i : ι)
    (h : ∀ j, rank j < rank i → x j = y j) :
    act g x i - x i = act g y i - y i

namespace FrameAction

section Basic

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) {R S : Type u}

section Ring

variable [CommRing R] [CommRing S]

attribute [simp] one_act

@[simp] theorem act_inv_act (g : Unitriangular n R) (x : ι → R) :
    U.act g (U.act g⁻¹ x) = x := by
  rw [← U.mul_act, mul_inv_cancel, U.one_act]

@[simp] theorem inv_act_act (g : Unitriangular n R) (x : ι → R) :
    U.act g⁻¹ (U.act g x) = x := by
  rw [← U.mul_act, inv_mul_cancel, U.one_act]

theorem div_act_act (g h : Unitriangular n R) (x : ι → R) :
    U.act (g / h) (U.act h x) = U.act g x := by
  rw [← U.mul_act, div_mul_cancel]

theorem map_act_apply (f : R →+* S) (g : Unitriangular n R) (x : ι → R) (i : ι) :
    f (U.act g x i) = U.act (Unitriangular.map f g) (f ∘ x) i :=
  congr_fun (U.map_act f g x) i

theorem act_mem {σ : Type*} [SetLike σ R] [SubringClass σ R] (s : σ)
    {g : Unitriangular n R} {x : ι → R} (hg : ∀ i j, g i j ∈ s) (hx : ∀ i, x i ∈ s) :
    ∀ i, U.act g x i ∈ s := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_subtype s hg
  let y : ι → s := fun i => ⟨x i, hx i⟩
  rw [show x = SubringClass.subtype s ∘ y from rfl, ← U.map_act]
  exact fun i => (U.act g y i).property

open Polynomial

/-- Triviality of based polynomial paths in the stabilizer. -/
def WoundStabilizer (x : ι → R) : Prop :=
  ∀ g : Unitriangular n R[X], Unitriangular.map (evalRingHom 0) g = 1 →
    U.act g (C ∘ x) = C ∘ x → g = 1

variable {U}

theorem WoundStabilizer.act {x : ι → R} (hx : U.WoundStabilizer x) (g : Unitriangular n R) :
    U.WoundStabilizer (U.act g x) := by
  intro h h0 he
  let g' := Unitriangular.map C g
  rw [U.map_act] at he
  have H : g'⁻¹ * h * g' = 1 := by
    apply hx
    · rw [map_mul, map_mul, h0, map_inv, mul_one, inv_mul_cancel]
    · rw [U.mul_act, U.mul_act, he, inv_act_act]
  simpa only [mul_inv_cancel_left, mul_assoc, mul_inv_cancel, mul_one]
    using congrArg (fun z => g' * z * g'⁻¹) H

/-- A wound stabilizer after injective change of scalars is already wound over the base. -/
theorem WoundStabilizer.of_map {x : ι → R} (f : R →+* S) (hf : Function.Injective f)
    (hx : U.WoundStabilizer (f ∘ x)) : U.WoundStabilizer x := by
  intro g h0 he
  let φ := mapRingHom f
  have inj : Function.Injective φ := map_injective f hf
  have hX : C ∘ f ∘ x = φ ∘ C ∘ x := by
    funext i
    exact (map_C f).symm
  apply Unitriangular.map_injective inj
  rw [map_one]
  apply hx
  · have hc : (evalRingHom 0).comp φ = f.comp (evalRingHom 0) := by
      exact RingHom.ext fun p => eval_zero_map f p
    rw [← Unitriangular.map_comp, hc, Unitriangular.map_comp, h0, map_one]
  · rw [hX, ← U.map_act, he]

end Ring

variable [Fintype ι]
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {g : Unitriangular n R} {x : ι → R}

/-- Integral with wound reduction. -/
def WoundReduction (x : ι → R) : Prop :=
  ‖x‖ ≤ 1 ∧ U.WoundStabilizer (residue ∘ x)

theorem norm_act_le (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖U.act g x‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_ball hg
  obtain ⟨x, rfl⟩ := exists_ball_comp hx
  rw [← map_act]
  exact norm_ball_comp _

theorem residue_act (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    residue ∘ U.act g x = U.act g.reduction (residue ∘ x) := by
  obtain ⟨g, rfl⟩ := Unitriangular.exists_ball hg
  obtain ⟨x, rfl⟩ := exists_ball_comp hx
  rw [← map_act, residue_comp_ball, Unitriangular.reduction_ball, residue_comp_ball, map_act]

variable {U}

theorem WoundReduction.act (hx : U.WoundReduction x) (hg : ‖g‖ ≤ 1) :
    U.WoundReduction (U.act g x) := by
  refine ⟨U.norm_act_le hg hx.1, ?_⟩
  rw [U.residue_act hg hx.1]
  exact hx.2.act _

theorem WoundReduction.of_map (f : R →+*₁ S) (hf : Isometry f) (hx : U.WoundReduction (f ∘ x)) :
    U.WoundReduction x := by
  have hx' : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [← hf.norm_map_of_map_zero (map_zero _)]
    exact (norm_le_pi_norm (f ∘ x) i).trans hx.1
  refine ⟨hx', WoundStabilizer.of_map (ResidueRing.map f)
    (Reduction.map_injective zero_lt_one hf) ?_⟩
  rw [← residue_comp_map f hx']
  exact hx.2

end Basic

/-!
## Degree growth under a frame change

A triangular action on finitely many coordinates is polynomial in the matrix
entries and the coordinates. Evaluating at independent indeterminates gives
a uniform bound on the degree growth over any coefficient ring.
-/

section Degree

open Polynomial

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) [Fintype ι]

private theorem mv_bound {σ : Type u} (Q : MvPolynomial σ ℤ) :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] {d : ℕ} (s : σ → R[X]),
      (∀ i, (s i).natDegree ≤ d) →
      (MvPolynomial.eval₂Hom (Int.castRingHom _) s Q).natDegree ≤ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C z =>
    exact ⟨0, fun _ _ => by simp⟩
  | add P Q ihP ihQ =>
    obtain ⟨M, hP⟩ := ihP
    obtain ⟨N, hQ⟩ := ihQ
    refine ⟨max M N, fun {R} _ {d} s hs => ?_⟩
    rw [map_add]
    exact (natDegree_add_le ..).trans (max_le
      ((hP s hs).trans (Nat.mul_le_mul_right d (le_max_left ..)))
      ((hQ s hs).trans (Nat.mul_le_mul_right d (le_max_right ..))))
  | mul_X P i ih =>
    obtain ⟨M, hP⟩ := ih
    refine ⟨M + 1, fun s hs => ?_⟩
    rw [map_mul, MvPolynomial.eval₂Hom_X', Nat.succ_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (hP s hs) (hs i))

private theorem exists_bound :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] {d : ℕ} {g : Unitriangular n R[X]} {x : ι → R[X]},
      g.WeightedDegreeLE d → (∀ i, (x i).natDegree ≤ d) →
        ∀ i, (U.act g x i).natDegree ≤ N * d := by
  -- Evaluate the action at universal entries.
  let σ := ULift.{u} (Unitriangular.UpperIndex n ⊕ ι)
  let A := MvPolynomial σ ℤ
  let G : Unitriangular n A := Unitriangular.ofUpper fun i => MvPolynomial.X ⟨.inl i⟩
  let Y : ι → A := fun i => MvPolynomial.X ⟨.inr i⟩
  choose N hN using fun i => mv_bound (U.act G Y i)
  refine ⟨(Finset.univ.sup N) * (n+1), ?_⟩
  intro R _ d g x hg hx i
  let s (i : σ) := i.down.elim (Unitriangular.upperEquiv g) x
  let f := MvPolynomial.eval₂Hom (Int.castRingHom _) s
  have eg : Unitriangular.map f G = g := Unitriangular.ext_lt fun i j h => by
    simp [G, f, Unitriangular.ofUpper_apply _ h, s]
  have ex : f ∘ Y = x := funext fun i => by simp [f, Y, s]
  rw [← eg, ← ex, ← U.map_act_apply, Nat.mul_assoc]
  refine (hN i s ?_).trans (Nat.mul_le_mul_right _ (Finset.le_sup (Finset.mem_univ i)))
  rintro ⟨i | i⟩
  · exact (hg.entry i.1.1 i.1.2).trans (Nat.mul_le_mul_right d (Nat.le_succ n))
  · exact (hx i).trans (Nat.le_mul_of_pos_left d (Nat.succ_pos n))

/-- Multiplicative degree bound for this action, independent of the coefficient ring. -/
@[no_expose] def degree : ℕ :=
  (exists_bound U).choose

/-- Acting by a matrix of weighted degree at most `d` takes polynomials of
degree at most `d` to polynomials of degree at most `U.degree * d`. -/
theorem degree_act {R : Type u} [CommRing R] {d : ℕ} {g : Unitriangular n R[X]} {x : ι → R[X]}
    (hg : g.WeightedDegreeLE d) (hx : ∀ i, (x i).natDegree ≤ d) (i : ι) :
    (U.act g x i).natDegree ≤ U.degree * d :=
  (exists_bound U).choose_spec hg hx i

end Degree

/-!
## Frame changes over power series

For an integral bounded series frame and an integral change of basis,
coefficientwise reduction commutes with the action. The polynomial path
test for a wound stabilizer can also be made in the power series ring.
-/

open OAI.RingTheory

variable {n : ℕ} {ι : Type} (U : FrameAction.{u} n ι) {R : Type u}

theorem reduceCoeff_act [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
    [Fintype ι] {g : Unitriangular n (BoundedSeries R)} {x : ι → BoundedSeries R}
    (hg : ‖g‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    BoundedSeries.reduceCoeff ∘ U.act g x =
      U.act g.reduceCoeff (BoundedSeries.reduceCoeff ∘ x) := by
  change BoundedSeries.residueSeries ∘ residue ∘ _ =
    U.act g.reduceCoeff (BoundedSeries.residueSeries ∘ residue ∘ x)
  rw [U.residue_act hg hx, U.map_act]; rfl

/-- Polynomial paths based at the identity can be tested inside the
power series ring by requiring every matrix entry to be polynomial. -/
theorem woundStabilizer_iff_polynomial_series [CommRing R] (x : ι → R) :
    U.WoundStabilizer x ↔
    ∀ g : Unitriangular n (PowerSeries R), (∀ i j, PowerSeries.IsPolynomial (g i j)) →
      Unitriangular.map PowerSeries.constantCoeff g = 1 →
      U.act g (PowerSeries.C ∘ x) = PowerSeries.C ∘ x → g = 1 := by
  let f : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hf : Function.Injective f := Polynomial.coe_injective _
  have hf₀ : PowerSeries.constantCoeff.comp f = Polynomial.evalRingHom 0 := by
    apply Polynomial.ringHom_ext <;> simp [f]
  have hc : PowerSeries.C ∘ x = f ∘ Polynomial.C ∘ x :=
    funext fun _ => (Polynomial.coe_C _).symm
  rw [hc]
  constructor
  · intro h g hg h₀ ha
    obtain ⟨g, rfl⟩ := Unitriangular.exists_map f hg
    rw [← Unitriangular.map_comp, hf₀] at h₀
    rw [← U.map_act] at ha
    have hg1 := h g h₀ (funext fun i => hf (congrFun ha i))
    rw [hg1, map_one]
  · intro h g h₀ ha
    apply Unitriangular.map_injective hf
    rw [map_one]
    exact h _ (fun i j => ⟨g i j, rfl⟩) (by rw [← Unitriangular.map_comp, hf₀, h₀])
      (by rw [← U.map_act, ha])

end FrameAction

end OAI.AlgebraicGeometry.Resolution.Arcs
