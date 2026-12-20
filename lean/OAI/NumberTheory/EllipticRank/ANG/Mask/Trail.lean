module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Takeoff
public import OAI.NumberTheory.EllipticRank.ANG.DyeTheorem

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

open Real

lemma side (t : Theater) :
    len t * (exp 0 * exp (t.N/2)) ≤ exp (room t) := by
  rw [Real.exp_zero, one_mul]
  have e : (0 : ℝ) < len t := by exact_mod_cast NeZero.pos _
  rw [←Real.log_le_log_iff (by positivity) (exp_pos _), Real.log_mul e.ne' (exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  have m := Real.log_le_log e (Huge.l_upper _)
  rw [Real.log_mul (by positivity) (by have := t.eps_pos; positivity), Real.log_pow] at m
  have h : log 2 ≤ 1 := by lcash
  have q : log t.eps⁻¹ ≤ (t.N:ℝ) := by gpay t [t.eps_N]
  have v : 10000 * (t.N:ℝ) ≤ room t := by gpay t unfold [room]
  linarith only [h,m,q,v,t.N_large]

lemma narrow (i) :
    exp 0 * exp (A.sku.width i) ≤ exp t.eps⁻¹ := by
  rw [Real.exp_zero, one_mul, Real.exp_le_exp]
  gpay both t [A.width i, show t.width ≤ (t.I.G : ℝ) from t.width_le]

def fog (t : Theater) := len t * t.eps^100000

namespace Flight
variable (F : Flight t)

open Drum

open LEX LEX.Env LEX.Env.Trace

variable {r : Shard} {P : Source A r}

variable (P) (j : (F.shards r).label)

abbrev bit (x : Fin (len t)) (u : (space t).Ω) : ℤ :=
  ((F.tank r).sym u j.1 (j.2,x)).val

abbrev strokeAt (x) := stroke F.Z (2^t.k) (letter P j.1 x) (F.bit j x)

private lemma applySum {I M N : Type} [Finite I] [AddCommMonoid N] (f : I → M → N) (x : M) :
    (∑ᶠ i, f i) x = ∑ᶠ i, f i x := by
  have := Fintype.ofFinite I
  simp [finsum_eq_sum_of_fintype, Finset.sum_apply]

lemma out_eq : (fun u => F.out P u j) = ∑ᶠ x, F.strokeAt P j x := by
  funext u i
  unfold out out0 output Problem.slot
  rw [applySum (F.strokeAt P j), applySum (fun x => F.strokeAt P j x u), applySum]
  apply finsum_congr
  intro x
  rw [finsum_eq_single _ (show F.problem.Y from (j.2,x)), ite_eq_left (by rfl)]
  · simp only [strokeAt,stroke,bit,Int.cast_natCast]
    rfl
  · exact fun _ h => ite_eq_right h

lemma trail [WAPI] [PrismAPI] (h : t.House) :
    Shaded (F.τ P) (F.test P) F.Z A.sku (cut t) (exp (room t)) (fog t)
      (fun u => F.out P u j) := by
  have q := Shaded.finsum (F.good_test P) (F.strokeAt P j) (fun x =>
    dye (d := t.toDial) h.estate (F.good_test P)
      (x := letter P j.1 x) (y := F.bit j x)
      ((F.left P).map fun u => P.x (u x) j.1)
      ((F.right P).map fun u => ((u j.1 (j.2,x)).val : ℤ))
      (clear P h j.1 x) (fuel_flake h.estate (F.tank r) j.1 (j.2,x))
      F.rect F.grazes (by gpay geometry t [lanes t]) (exp_pos _).le
      (narrow (A := A)) _)
  rw [Nat.card_fin, show (space t).D / (space t).Z = 1 by change (1:ℝ)/1 = 1; norm_num, mul_one] at q
  rw [out_eq]
  exact q.mono (by gpay geometry t unfold [cut]) (side t) le_rfl

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
