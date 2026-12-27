module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Markings and the Tate lattice
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
open Common P6.Higher Module TensorProduct CategoryTheory
open scoped _root_.Matrix _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Dyadic

@[expose] public def gild {n : Type} (x : n → ℤ_[little]) : n → ℂ := glide ∘ x

public theorem gild_int {n : Type} (v : n → ℤ) :
    gild (fun i => v i) = fun i => (v i : ℂ) :=
  funext (fun i => map_intCast glide (v i))

section

variable {G : GS ℚ} {a : Shape} (M : OneMotive G a)

public theorem hands_gild (g : GalAbs ℚ) (x : M.shape → ℤ_[little]) :
    hands M g (gild x) = gild (M.cof.act little g *ᵥ x) :=
  funext fun i => (glide.map_mulVec (M.cof.act little g) x i).symm

theorem incl_gild (x : G.cofShape → ℤ_[little]) :
    M.incl (gild x) = gild (M.incl x) := by
  funext i
  cases i
  · rfl
  · exact (map_zero glide).symm

variable (G) [G.IsSemiAV]

private lemma step {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {n : Type} [Fintype n] [DecidableEq n] (x : n → R) :
    (piScalarRight R S S n).symm (algebraMap R S ∘ x) = 1 ⊗ₜ x :=
  piScalarRight_symm_algebraMap (N := S) R S n x

theorem crossT_base (x : G.cofShape → ℤ_[little]) :
    crossT G (algebraMap ℤ_[little] ℚ_[little] ∘ x) =
      1 ⊗ₜ G.tateCofEquiv little x := by
  rw [crossT, LinearEquiv.trans_apply, step]
  rfl

theorem crossV_base (x : G.cofShape → ℚ_[little]) :
    crossV G (algebraMap ℚ_[little] ℂ ∘ x) =
      1 ⊗ₜ crossT G x := by
  rw [crossV, LinearEquiv.trans_apply, step]
  rfl

theorem crossV_gild (x : G.cofShape → ℤ_[little]) :
    crossV G (gild x) =
      1 ⊗ₜ ((1 : ℚ_[little]) ⊗ₜ[ℤ_[little]] G.tateCofEquiv little x) := by
  rw [← crossT_base, ← crossV_base]; rfl

theorem rho_crossV (g : GalAbs ℚ) (x : G.cofShape → ℤ_[little]) :
    G.ρVC little g (crossV G (gild x)) =
      crossV G (gild (G.cof.act little g *ᵥ x)) := by
  simp [crossV_gild, G.tateCofEquiv_act]

end

private theorem induction {n : Type} [Fintype n]
    {p : (n → ℂ) → Prop} (u : n → ℂ)
    (gilded : ∀ x, p (gild x))
    (smul : ∀ (a : ℂ) u, p u → p (a • u))
    (add : ∀ u v, p u → p v → p (u+v)) :
    p u := by
  classical
  rw [← (Pi.basisFun ℂ n).sum_repr u]
  refine Finset.sum_induction _ p add ?_ (fun i _ => smul _ _ ?_)
  · simpa using smul 0 _ (gilded 0)
  · convert gilded (Pi.single i 1)
    ext j
    simp [gild, Pi.single_apply]

variable (A : AV ℚ) [A.BlochSetup]

theorem into_crossV (x : A.G.cofShape → ℂ) :
    into A (crossV A.G x) = (pendulum A).incl x := by
  simp [into]

public theorem into_rhoW (g : GalAbs ℚ) (w) : into A (ρW A g w) = ρU A g (into A w) := by
  obtain ⟨x, rfl⟩ := (crossV A.G).surjective w
  induction x using induction with
  | smul | add => simp [*]
  | gilded x =>
    rw [ρW, rho_crossV, into_crossV, into_crossV,
      incl_gild, incl_gild, ρU, hands_gild, OneMotive.act_incl]

public theorem slot_rhoU (g : GalAbs ℚ) (u) : slot A (ρU A g u) = slot A u := by
  induction u using induction with
  | smul | add => simp [*]
  | gilded x =>
    rw [ρU, hands_gild]
    exact congrArg gild ((pendulum A).proj_act g x)

public theorem column_kummer (i : Fin A.rank) :
    ∃ z, A.IsKummer little (2 • A.blochP i) z ∧
      ∀ g, ∃ w, into A w = ρU A g (column A (.inr i)) - column A (.inr i) ∧
        proj A w = (1 : ℂ) ⊗ₜ ((1 : ℚ_[little]) ⊗ₜ[ℤ_[little]] z g) := by
  have h := ((pendulum A).diff_isKummer_int little (columnZ A (.inr i))).map A.projG
  have e : (pendulum A).point i = 2 • A.liftP i := rfl
  rw [proj_columnZ_inr, OneMotive.points_single, one_smul, e, map_nsmul, A.projG_liftP] at h
  refine ⟨_, h, fun g => ?_⟩
  let x : (pendulum A).shape → ℤ_[little] := fun j => columnZ A (.inr i) j
  refine ⟨crossV A.G (gild ((pendulum A).diff little x g)), ?_, ?_⟩
  · have hx : column A (.inr i) = gild x := (gild_int (columnZ A (.inr i))).symm
    rw [hx, into_crossV, incl_gild, OneMotive.incl_diff, ρU, hands_gild]
    exact funext fun i => map_sub glide _ _
  · rw [crossV_gild]; rfl

open GS.Gm

public theorem row_tor (i : A.MarkIdx) (j : Fin A.rank) :
    row A i (into A (tor A j)) = if i = .inr j then BSDSpec.Periods.tau else 0 := by
  let v : A.G.cofShape → ℤ := (A.torG j).cof.matrix *ᵥ cofGen
  have t : A.G.tpCof little v =
      (A.torG j).onTp little (bettiGen little) := by
    rw [← tpCof_cofGen]
    exact Tate.ext fun _ => (A.torG j).endpoint_cof _ _
  have x : crossV A.G (fun k => (v k : ℂ)) = tor A j := by
    rw [← gild_int v, crossV_gild, GS.tateCofEquiv_int, t, tor, tateBasis_apply]
    rfl
  have y : A.G.per (fun k => (v k : ℂ)) =
      BSDSpec.Periods.tau • A.basisGOver ℂ (.inr j) := by
    rw [A.basisGOver_inr, ← map_smul]
    refine (A.G.emptyMotive.perZ_eq v).symm.trans (((A.torG j).perZ_cof _).trans ?_)
    congr 1
    apply (dlog ℂ).injective
    rw [dlog_cofGen, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  rw [← x, into_crossV, row, LinearMap.comp_apply, OneMotive.per_incl, y]
  simp [Finsupp.single_apply, eq_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
