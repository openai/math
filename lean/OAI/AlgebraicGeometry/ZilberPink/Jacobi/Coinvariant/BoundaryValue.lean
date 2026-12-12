module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.FilteredQuotient
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.HodgeStructure
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RepresentationSum
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag

/-!
# Boundary recital at one point

Realizing de Rham coordinates for a coinvariant. `Play` is data
like that obtained at a marked point of the boundary, before
choosing a coinvariant.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

open Pink PeriodBounds.FlagInterpolation

variable {J S B : PointedDomain} (d : Score J S B)

/-- Input boundary period, residue and Hodge comparison at one point. -/
structure Play (grade : B.P.n → ℤ) where
  x : J.dom
  P : GL B.P.n ℂ
  A : Matrix B.P.n B.P.n ℂ
  flag : ((J.h x).map d.I).F = push P.val (std grade)
  residue : d.E.N * P.val = tatePeriod • (P.val * A)

section
variable {n : Type} [DecidableEq n]

def tone (grade : n → ℤ) : n × n → ℤ :=
  fun i => -grade i.1 + grade i.2

/-- Double rate differential. -/
def twin (A : Matrix n n ℂ) := paddle A ((2:ℂ) • A)
end

variable {d} {grade : B.P.n → ℤ}

namespace Play

variable (y : Play d grade)

abbrev R := boat (y.P,y.P)

lemma tensor_flag [HodgeRealization] :
    (d.sound d.diag y.x).F = push y.R.val (std (tone grade)) := by
  let r := B.P.taut.comp d.I
  let h := d.sound r y.x
  have hf : h.F = push y.P.val (std grade) := (d.sound_F _ _).trans y.flag
  have e : d.sound d.diag y.x = h.dual.tens h := by
    refine MHS.action_injective (MonoidHom.ext fun t => ?_)
    unfold h
    rw [d.sound_action,MHS.tens_action,MHS.dual_action,d.sound_action]
    rfl
  rw [e]
  have e' := Period.tens_F_push (Period.dual_F_push hf) hf
  exact e'

lemma residue_scaled (z : ℂ) :
    paddle d.E.N (z • d.E.N) * y.R.val =
      tatePeriod • (y.R.val * paddle y.A (z • y.A)) := by
  rw [← Matrix.mul_smul,← paddle_smul]
  refine paddle_boat _ _ _ _ _ _ ?_ ?_
  · rw [y.residue,Matrix.mul_smul]
  · rw [Matrix.smul_mul,y.residue,Matrix.mul_smul,Matrix.mul_smul,smul_comm]

lemma convert :
    d.U.N * ((tatePeriodUnit⁻¹ • y.R) : GL (space B) ℂ).val =
      y.R.val * twin y.A := by
  change _ * (tatePeriod⁻¹ • y.R.val) = _
  rw [Matrix.mul_smul,d.U_N,y.residue_scaled,inv_smul_smul₀ tatePeriod_ne_zero]
  rfl

variable (c : RateQuotient d)

abbrev F := c.β * y.R.val

lemma surj : Function.Surjective (y.F c).mulVec :=
  msurj_mul c.surj (msurj_gl _)

lemma ker : (y.F c).mulVecLin.ker = (twin y.A).mulVecLin.range := by
  apply (glSub y.R).injective
  rw [msq_glSub_range y.convert,← c.ker]
  apply msq_glSub_ker (b:=1)
  rw [Units.val_one,Matrix.one_mul]

lemma zero : y.F c * twin y.A = 0 := (mat_range_le_ker ..).mp (y.ker c).ge

lemma flag_F [HodgeRealization] :
    (c.fiber y.x).F = push (y.F c) (std (tone grade)) := by
  rw [F,push_mul,← y.tensor_flag]
  exact (funext (c.map_F y.x)).symm

end Play

namespace Cut
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  (k : Cut (n×n) m)

/-- Project de Rham to output. -/
abbrev out (A) := k.proj (twin A)

/-- Compress a connection coefficient (or residue). -/
def echo (A D) := k.out A * paddle D D * k.incl

end Cut

abbrev RateQuotient.Stencil (c : RateQuotient d) := Cut (space B) c.t

namespace Play

variable (y : Play d grade) (c : RateQuotient d) (k : c.Stencil)

/-- Output period. -/
def period := k.plate (y.F c)

abbrev Good := k.Open (tone grade) (twin y.A)

variable (ok : y.Good c k)
include ok

lemma cmp : y.period c k * k.out y.A = y.F c := k.project ok.unit (y.zero c)

lemma unit : IsUnit (y.period c k) := k.plate_unit ok.unit (y.zero c) (y.surj c)

lemma adapted [HodgeRealization] : (c.fiber y.x).F = push (y.period c k) (std (tone grade ∘ k.f)) := by
  rw [y.flag_F]
  apply le_antisymm
  · rw [← y.cmp _ _ ok,push_mul]
    exact (push_gc _).monotone_l (push_le.mpr (maps_std.mpr ok.shift))
  · rw [period,Cut.plate,push_mul]
    exact (push_gc _).monotone_l (push_le.mpr (maps_std.mpr (pluck_filtered ..)))

lemma echo (D) :
    y.period c k * k.echo y.A D = y.F c * paddle D D * k.incl := by
  rw [Cut.echo,← Matrix.mul_assoc,← Matrix.mul_assoc,y.cmp _ _ ok]

lemma inverse : (y.period c k)⁻¹ = k.out y.A * y.R⁻¹.val * c.α := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,y.cmp _ _ ok,F,Matrix.mul_assoc c.β,
    Units.mul_inv,Matrix.mul_one,c.split]

lemma unit_vector :
    y.period c k *ᵥ (k.out y.A *ᵥ ((1 : Matrix B.P.n B.P.n ℂ).vec)) = c.unit := by
  rw [mulVec_mulVec,y.cmp _ _ ok,F,← mulVec_mulVec,R,
    boat_vec,mul_one,Units.mul_inv,RateQuotient.unit]

lemma pitch : c.N * y.period c k =
    tatePeriod • (y.period c k * k.echo y.A y.A) := by
  have eq := y.residue_scaled 1
  rw [one_smul,one_smul] at eq
  rw [y.echo _ _ ok,period,Cut.plate,F,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← c.act_N,Matrix.mul_assoc c.β,eq,
    Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc c.β]

omit ok in
lemma deriv (family : ℂ → Play d grade) (good : (family 0).Good c k)
    {D} (h : HasDerivAt (fun z => (family z).P.val) ((family 0).P.val * D) 0) :
    HasDerivAt (fun z => (family z).period c k)
      ((family 0).period c k * k.echo (family 0).A D) 0 := by
  rw [echo _ _ _ good,F,Matrix.mul_assoc c.β]
  exact deriv_right k.incl (deriv_left c.β (deriv_boat h h))

omit ok in
lemma equivariance (z : Play d grade) {g : J.P} (h : z.P = d.I.rep g * y.P) :
    z.period c k = (c.T.rep g).val * y.period c k := by
  have e : z.R = d.diag.rep g * y.R := by
    rw [d.diag_eq,R,h,R,← map_mul]
    rfl
  rw [period,Cut.plate,F,e,Units.val_mul,
    ← Matrix.mul_assoc,c.act,Matrix.mul_assoc _ c.β y.R.val,
    Matrix.mul_assoc]
  rfl

end Play

theorem RateQuotient.stencil (c : RateQuotient d) {Y : Type} [Nonempty Y] (r : Y → Play d grade) :
    ∃ k : c.Stencil, (∃ y, IsUnit (k.gate (twin (r y).A))) ∧
      ∀ y, IsUnit (k.gate (twin (r y).A)) → (r y).Good c k :=
  Cut.exist _ _ _ (fun y => (r y).surj c) (fun y => (r y).ker c)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
