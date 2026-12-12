module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.HodgeSteps
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ResidueBracket

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# DigitBand identities

Product rule via the bell and note.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma antipodal_step {n : Type} [DecidableEq n] [Fintype n]
    {B : Pairing n} {F w} (s : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal B w F) {i j} (e : i+j = w+1)
    {x} : x ∈ F i ↔ ∀ y ∈ F j, x ⬝ᵥ B.Q *ᵥ y = 0 := by
  have a := s.2 j (star x)
  rw [star_star, show w-j+1 = i by omega] at a
  rw [a]; exact forall₂_congr fun y _ => by
    rw [← star_eq_zero]
    change (starRingEnd ℂ) (B.model.h y (star x)) = 0 ↔ _
    rw [B.model.symm.eq, B.model_h, star_star]

lemma transpose_dot {n : Type} [Fintype n] (x : n → ℂ) (A : Matrix n n ℂ) (y) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Aᵀ *ᵥ y := by
  rw [dotProduct_mulVec,vecMul_transpose]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma bell_pair (y x t) :
    L.bell V y x ⬝ᵥ L.V.B.Q *ᵥ L.bell V y t =
      L.V.c.val * laurentEval (V.z y) ((L.page p).g * (L.page p).ribbon x t) := by
  have pol := h.split_pol _ (V.base y) (V.coord y)
  change ((L.fiberVariation V).P y).valᵀ * _ * ((L.fiberVariation V).P y).val = _ at pol
  have q : (L.page p).Q.val.map (laurentEval (V.z y)) = (L.rack p).Q.val.map (·.eval (V.z y)) :=
    Matrix.ext fun _ _ => laurentEval_poly (V.nz y) _
  rw [bell_eq,bell_eq,transpose_dot,mulVec_mulVec,mulVec_mulVec,
    pol,smul_mulVec,smul_mulVec,dotProduct_smul,dotProduct_smul,
    map_mul,laurentEval_g,LaurentComplex.ribbon_eq,laurentEval_dot,evalColumn_mat,q]; rfl

lemma note_bell (y x t) :
    L.note V y x ⬝ᵥ L.V.B.Q *ᵥ L.bell V y t =
      L.V.c.val * laurentEval (V.z y) ((L.page p).ribbon x t) := by
  rw [note_eq,smul_dotProduct,h.bell_pair,map_mul,laurentEval_g, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ (V.mem y)]

lemma bell_note (y x t) :
    L.bell V y x ⬝ᵥ L.V.B.Q *ᵥ L.note V y t =
      L.V.c.val * laurentEval (V.z y) ((L.page p).ribbon x t) := by
  rw [note_eq,mulVec_smul,dotProduct_smul, ← smul_dotProduct, ← note_eq, h.note_bell]

include V

lemma step_exact {i j} (e : i+j = L.V.w+1) {x} :
    x ∈ (L.page p).step i ↔ ∀ t ∈ (L.page p).step j, (L.page p).ribbon x t = 0 := by
  have m y : L.note V y x ∈ (L.fiberVariation V).F y i ↔
      ∀ u ∈ (L.fiberVariation V).F y j, L.note V y x ⬝ᵥ L.V.B.Q *ᵥ u = 0 :=
    antipodal_step (h.coeff.anti _) e
  rw [L.note_step V]
  simp_rw [m]
  constructor
  · intro a t ht
    refine V.ext_z fun y => ?_
    apply mul_left_cancel₀ (L.V.c.ne_zero)
    rw [← h.note_bell V, map_zero, mul_zero]
    exact a y _ ((L.bell_step V).mp ht y)
  · intro a y u hu
    obtain ⟨t,ht,rfl⟩ := L.bell_step_surj V hu
    rw [h.note_bell, a _ ht, map_zero, mul_zero]

lemma chord_swap (x t) :
    (L.page p).chord t x = (-1:ℂ)^L.V.w * (L.page p).chord x t := by
  have r : (L.page p).ribbon t x = ((-1:ℂ)^L.V.w) • (L.page p).ribbon x t := by
    refine V.ext_z fun y => ?_
    apply mul_left_cancel₀ L.V.c.ne_zero
    rw [map_smul, smul_eq_mul, mul_left_comm, ← h.note_bell V, ← h.bell_note V,
      dotProduct_comm, transpose_dot, h.coeff.sign, smul_mulVec,dotProduct_smul]
    rfl
  rw [LaurentComplex.chord_eq,LaurentComplex.chord_eq,r,map_smul,mul_neg]; rfl

omit h V [DecidableEq n] in
lemma dp {f g : ℂ → n → ℂ} {x y z} (a : HasDerivAt f x z) (b : HasDerivAt g y z)
    (Q : Matrix n n ℂ) :
    HasDerivAt (fun s => f s ⬝ᵥ Q *ᵥ g s) (x ⬝ᵥ Q *ᵥ g z + f z ⬝ᵥ Q *ᵥ y) z := by
  have d := der_mulVec (hasDerivAt_const z Q) b
  rw [zero_mulVec,zero_add] at d
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp d i)

lemma by_parts (x t) :
    (L.page p).chord ((L.page p).D x) t = -(L.page p).chord x ((L.page p).D t) := by
  let U := L.page p
  have r : U.ribbon (U.D x) t + U.ribbon x (U.D t) = dz (U.g * U.ribbon x t) := by
    refine V.ext_z fun y => ?_
    apply mul_left_cancel₀ L.V.c.ne_zero
    rw [map_add,mul_add, ← h.note_bell V, ← h.bell_note V]
    obtain ⟨b,e,ey⟩ := V.branch y
    have a := dp (h.der_bell V e x) (h.der_bell V e t) L.V.B.Q
    rw [ey] at a
    refine a.unique (((laurentEval_der (V.nz y) _).const_mul L.V.c.val).congr_of_eventuallyEq ?_)
    filter_upwards [e.2] with z hz
    change V.z (b z) = z at hz
    rw [h.bell_pair,hz]
  rw [eq_neg_iff_add_eq_zero, LaurentComplex.chord_eq,LaurentComplex.chord_eq, ← neg_add, ← map_add,r,cf_dz]
  simp
