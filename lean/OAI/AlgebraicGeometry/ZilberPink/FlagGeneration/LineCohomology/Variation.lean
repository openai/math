module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodConditions
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Polarization

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The periodVariation from first cohomology

Goodness (up to the boundary residue calculation) and primitive comparison.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
open HodgeMetric

def cohomologyVariation : PeriodVariation B (G.Index n) where
  toArithmeticSystem := L.X
  P := h.light
  Fd p := (L.page p).F
  w := L.V.w+1
  pairing := h.day
  J := L.laurentComplex.J
  ω := L.gaussManinMatrix

lemma cohomologyVariation_good_of
    (nil : ∀ y, IsNilpotent (h.cohomologyVariation.res y)) :
    h.cohomologyVariation.Good where
  integral := h.integral
  bettiIntegral := h.bettiIntegral
  anti _ := h.flag_day
  sign := h.sky_sign _
  P_eq _ _ e := h.light_step e
  pol := ⟨L.V.c, fun b => by
    change (h.light b).valᵀ * h.day.Q * (h.light b).val =
      _ • L.laurentComplex.J.map (place B b).toRingHom
    rw [LaurentComplex.map_J,map_laurentComplex,h.day_eq b,h.sky_pol]⟩
  cont := h.light_cont
  fits g := h.light_der g
  nil := nil
  cover p := by
    obtain ⟨_,_,-,u,a⟩ := h.horizon p
    exact ⟨_,_,a,u⟩
  griff g := h.flag_horiz g

def primitiveMatrix (s : G.U.Mark) : Matrix n (G.Index n) ℂ :=
  .of fun i j => topV (h.normalizedPrimitive (M.openBase.lift s) ⟨s,rfl⟩ (low j)) i

lemma primitiveMatrix_col (u : M.Fiber b) (j) :
    (h.primitiveMatrix u).col j = topV (h.normalizedPrimitive b u (low j)) := by
  obtain ⟨u,e⟩ := u; change _ = b at e; subst b; rfl

lemma light_col (b) (j) : (h.light b).val.col j = h.fiberPeriod b (low j) := by
  rw [← h.sun_low j, sectionPeriod,low,specializeColumn,wash,carry_peg]

lemma primitiveMatrix_pair (s : G.U.Mark) (j) :
    ((h.primitiveMatrix s).fromRows (h.cohomologyVariation.P (M.openBase.lift s)).val).col j =
      h.normalizedPrimitive (M.openBase.lift s) ⟨s,rfl⟩ (low j) := by
  apply extV
  · rfl
  · rw [spark_base,← h.light_col]; rfl

lemma note_low (u : M.Fiber b) (j) :
    L.note (h.lens b) u (low j) = (L.differential (M.lift.lift u)).col j := by
  let V := h.lens b
  have e : evalColumn (V.z u) (low j) = Pi.single j.2 (V.z u ^ j.1.val) := by
    funext i; simp [evalColumn_apply,low,peg_apply,apply_ite (laurentEval _),laurentEval_T (V.nz u),Pi.single_apply]
  change _ = (L.differential (V.see u)).col j
  rw [note_eq,bell_eq,e,mulVec_single]
  ext i
  change _ * ((L.split.P (V.see u)).val i j.2 * _) = _
  rw [differential,col_apply,of_apply]
  dsimp only
  rw [V.base,V.coord,div_eq_inv_mul,mul_comm ((V.z u)^_)]
  rfl

lemma primitive : L.Primitive M h.cohomologyVariation h.primitiveMatrix where
  shift s t e := by
    ext i j
    change ((h.primitiveMatrix t).fromRows _).col j i = (stepMat L.L e *ᵥ
      ((h.primitiveMatrix s).fromRows _).col j) i
    rw [h.primitiveMatrix_pair,h.primitiveMatrix_pair]
    exact congrFun (h.spark_step (b := M.openBase.lift s) (c := M.openBase.lift t) ⟨s,rfl⟩ ⟨t,rfl⟩ e (low j)).symm i
  dz b y z c e := by
    classical
    let f r : M.Fiber b := if m : y r ∈ M.Fiber b then ⟨_,m⟩ else (h.lens b).ne.some
    have eq : y =ᶠ[𝓝 z] (fun r => (f r).val) :=
      e.mono fun r k => by simp [f,k.1]
    have a : Branch (h.lens b).z f z := by
      refine ⟨tendsto_subtype_rng.mpr (c.congr eq), ?_⟩
      filter_upwards [e,eq] with r k m
      rw [m] at k; exact k.2
    rw [eq.self_of_nhds]
    refine der_mat.mpr (fun i j => ?_)
    have d := h.spark_top_der (low j) a
    rw [h.note_low] at d
    refine (hasDerivAt_pi.mp d i).congr_of_eventuallyEq (eq.mono fun r m => ?_)
    change h.primitiveMatrix (y r) i j = _
    rw [m]
    exact congrFun (h.primitiveMatrix_col (f r) j) i
