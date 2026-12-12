module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsDiscriminants
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MobiusBoundary

/-!
# The line denominator
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

open Polynomial

variable {P : Plain E (Option (J ι))} {b c : ℚ}

namespace SeparatedDivisors
variable (H : SeparatedDivisors Y P b c)

lemma mon : H.F.Monic := H.eqF.symm ▸ H.R.mon.map _
lemma deg : 2 ≤ H.F.natDegree := by rw [H.eqF,H.R.mon.natDegree_map]; exact H.R.deg
lemma sepF : H.F.Separable := by rw [H.eqF]; exact H.R.sep.map

lemma safe (s : P.H.Pt) (z : ℂ) (hz : ev s z H.F ≠ 0) :
    H.R.W.Safe (P.coord s ∘ some) z := by
  rw [H.eqF,ev_map] at hz
  rw [← H.coord]
  exact H.R.safe _ _ hz

include H in
lemma tne (s i) : P.coord s (some (ti i)) ≠ 0 := by
  have h := H.R.tne (H.proj.pt s) i
  rw [H.coord] at h; exact h

lemma zero (s : P.H.Pt) : ev s 0 H.F ≠ 0 := by rw [H.eqF,ev_map]; exact H.R.zero _

def fresh (s : P.H.Pt) (z : ℂ) : ℂ :=
  b + P.coord s none * z / ev s z H.F

lemma fresh_zero (s) : H.fresh s 0 = b := by simp [fresh]

def patch (k : ℚ) : P.A[X] := bend H.F (P.X none) b k

lemma mon_patch (k) : (H.patch k).Monic := bend_monic H.mon H.deg ..

lemma patch_eval (s : P.H.Pt) (z) (k) :
    ev s z (H.patch k) =
      ev s z H.F + (P.coord s none * ((b:ℂ)-k)⁻¹)*z := by
  rw [patch,bend,map_add,map_mul,ev_C,ev_X,map_mul,cast_q,Rat.cast_inv,Rat.cast_sub]
  rfl

lemma sub_fresh (s : P.H.Pt) (z) (hz : ev s z H.F ≠ 0) (k : ℚ) (hk : b ≠ k) :
    H.fresh s z - k = ((b:ℂ)-k)* ev s z (H.patch k) / ev s z H.F := by
  have : (b:ℂ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
  rw [fresh,H.patch_eval]
  field_simp
  ring

lemma patch_F (s : P.H.Pt) (z) (k : ℚ) (hk : b ≠ k)
    (e : ev s z H.F = 0) : ev s z (H.patch k) ≠ 0 := by
  have hz : z ≠ 0 := by rintro rfl; exact H.zero s e
  rw [H.patch_eval,e,zero_add]
  exact mul_ne_zero (mul_ne_zero (H.u s) (inv_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk)))) hz

lemma patch_iff (s : P.H.Pt) (z) (hz : ev s z H.F ≠ 0) (k : ℚ) (hk : b ≠ k) :
    ev s z (H.patch k) = 0 ↔ H.fresh s z = k := by
  have : (b:ℂ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
  rw [← sub_eq_zero (a := H.fresh s z),H.sub_fresh s z hz k hk,
    div_eq_zero_iff,mul_eq_zero,or_iff_right this,or_iff_left hz]

def g := H.F * (H.patch 0 * H.patch c)
lemma mon_g : H.g.Monic := H.mon.mul ((H.mon_patch _).mul (H.mon_patch _))

lemma sep_g : H.g.Separable := by
  refine sep_mul (S := P.H) H.sepF (sep_mul (S := P.H) (p := H.patch 0) (q := H.patch c)
    (H.sep _ (.inl rfl)) (H.sep _ (.inr rfl)) ?_) ?_
  · intro s z h k
    have u : ev s z H.F ≠ 0 := fun e => H.patch_F _ _ _ H.b_ne e h
    rw [H.patch_iff s z u _ H.b_ne] at h
    rw [H.patch_iff s z u _ H.ne,h] at k
    exact H.c_ne (by exact_mod_cast k.symm)
  · intro s z e
    rw [map_mul]
    exact mul_ne_zero (H.patch_F _ _ _ H.b_ne e) (H.patch_F _ _ _ H.ne e)

lemma good_g (s : P.H.Pt) (z) :
    ev s z H.g ≠ 0 ↔ ev s z H.F ≠ 0 ∧ H.fresh s z ≠ 0 ∧ H.fresh s z ≠ c := by
  rw [g,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff]
  by_cases u : ev s z H.F ≠ 0
  · simp only [ne_eq,H.patch_iff s z u _ H.b_ne,H.patch_iff s z u _ H.ne,Rat.cast_zero]
  · exact ⟨fun h => (u h.1).elim,fun h => (u h.1).elim⟩

end SeparatedDivisors

structure CoverCosts (D : MobiusBoundary P) (H : SeparatedDivisors Y P b c) : Prop where
  eq : D.full.poly = H.g
  slope : D.b = H.R.W.b

lemma lineDivisor_exists (H : SeparatedDivisors Y P b c) : ∃ D, CoverCosts D H := by
  let T : P.Strip := ⟨H.g,H.mon_g.ne_zero⟩
  let U : P.Strip := ⟨X*H.g,(monic_X.mul H.mon_g).ne_zero⟩
  refine ⟨⟨T,U,rfl, fun s => (H.good_g ..).mpr ?_,?_,_,H.R.W.ne⟩, rfl,rfl⟩
  · rw [H.fresh_zero]
    exact ⟨H.zero s,by exact_mod_cast H.b_ne, by exact_mod_cast H.ne⟩
  · refine (Plain.unit_hall T.total.H _).mpr fun t => ?_
    rw [map_add,map_one]
    exact (H.safe _ _ ((H.good_g _ _).mp (T.good_coord t)).1).denom

namespace CoverCosts

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c} (s : CoverCosts D H)
include s

lemma good (p z) :
    D.full.Good p z ↔ ev p z H.F ≠ 0 ∧ H.fresh p z ≠ 0 ∧ H.fresh p z ≠ c := by
  change ev p z D.full.poly ≠ 0 ↔ _
  rw [s.eq,H.good_g]

lemma mon : D.full.poly.Monic := by rw [s.eq]; exact H.mon_g

lemma sep : D.out.poly.Separable := by
  rw [D.poly]
  refine sep_mul (S := P.H) separable_X (by rw [s.eq]; exact H.sep_g) ?_
  intro p z e
  rw [ev_X] at e; rw [e]
  exact D.zero p

lemma safe (p z) (h : D.full.Good p z) :
    H.R.W.Safe (P.coord p ∘ some) z :=
  H.safe _ _ ((s.good ..).mp h).1

lemma safe_pt (t : D.full.total.H.Pt) :
    H.R.W.Safe (P.coord (D.full.base.pt t) ∘ some) (t D.full.z) :=
  s.safe _ _ (D.full.good_coord t)
