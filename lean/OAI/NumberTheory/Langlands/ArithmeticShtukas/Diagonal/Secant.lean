module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing two image cost measurements by finite secants

Paper 5 FFV proof around lines 1615–1655.
Instead of differentiating we work with a finite mesh of equal-width
increments and send the mesh width to zero at the end.

* Measure F, image length of a given matrix f of source size n.
* Calibrations U (vanish up to t, high image at t+h).
* Factor f=A;X, u=A;Y through a rank r ≤ n ≤ rank of calibration source
  (after possibly normalizing by spectator weight). Require the sum
  of initial image rates of X,Y at least r (e.g. residue pair injective).
* In each measurement, the h-increment of F is between the increment
  of A and that minus (hr−X(h)), likewise U. This "grade" estimate
  comes from computing increments as images intersected with the
  bottom h layer; see elsewhere.
* Therefore near activation of U, this sandwiches adjacent increments
  of F relative to a number common to both measurements.

Numeric criterion here.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Secant

open Filter
open scoped Topology

def delta (F : ℝ → ℝ) (a b : ℝ) := F (a+b) - F a

structure Bound (F : ℝ → ℝ) (n : ℝ) : Prop where
  zero : F 0 = 0
  nonneg {a} : 0 ≤ a → 0 ≤ F a
  slope {a b} : 0 ≤ a → 0 ≤ b → delta F a b ≤ b*n

/-- Grade inequality for a factorization: F is image cost of f, which
factors with respective costs A, X through rank r. -/
structure Factor (r : ℝ) (F A X : ℝ → ℝ) : Prop where
  lower {a b} : 0 ≤ a → 0 ≤ b → delta A a b - (b*r - X b) ≤ delta F a b
  upper {a b} : 0 ≤ a → 0 ≤ b → delta F a b ≤ delta A a b

def Seed (X : ℝ → ℝ) (x : ℝ) : Prop := ∀ d > 0, d*x ≤ X d

/-- Common activation: U calibrates at t, and these stack-factor
estimates with F hold in this measurement. The parameters shared between
measurements are just r,x,y. -/
def Fires (F : ℝ → ℝ) (t h ε r x y : ℝ) : Prop :=
  ∃ (U A X Y : ℝ → ℝ),
    (∀ s, 0 ≤ s → s ≤ t → U s = 0) ∧ h*r - ε ≤ U (t+h) ∧
    Factor r F A X ∧ Factor r U A Y ∧ Seed X x ∧ Seed Y y

def Ignite (F G : ℝ → ℝ) : Prop :=
  ∀ t h ε : ℝ, 0 < t → 0 < h → 0 < ε →
  ∃ r x y, r ≤ x+y ∧ Fires F t h ε r x y ∧ Fires G t h ε r x y

variable {F G : ℝ → ℝ} {r x y n k a h ε : ℝ}

theorem Fires.left (p : Fires F (a+h) h ε r x y) (ha : 0 ≤ a) (hh : 0 < h) :
    delta F a h ≤ h*r - h*y := by
  obtain ⟨U,A,X,Y,z,-,pf,pu,-,sy⟩ := p
  have e : delta U a h = 0 := by
    rw [delta, z _ ha (le_add_of_nonneg_right hh.le),
        z _ (add_nonneg ha hh.le) le_rfl, sub_self]
  have d := pu.lower ha hh.le
  rw [e] at d
  linarith only [pf.upper ha hh.le, d, sy h hh]

theorem Fires.right (p : Fires F a h ε r x y) (ha : 0 ≤ a) (hh : 0 < h) :
    h*x - ε ≤ delta F a h := by
  obtain ⟨U,A,X,Y,z,l,pf,pu,sx,-⟩ := p
  have d : h*r - ε ≤ delta U a h := by rwa [delta, z _ ha le_rfl, sub_zero]
  linarith only [pu.upper ha hh.le, d, pf.lower ha hh.le, sx h hh]

theorem Ignite.secant (p : Ignite F G) (ha : 0 ≤ a) (hh : 0 < h) :
    delta F a h ≤ delta G (a+h) h := by
  refine le_of_forall_pos_le_add fun ε hp => ?_
  have k := add_pos_of_nonneg_of_pos ha hh
  obtain ⟨r,x,y,s,pf,pg⟩ := p (a+h) h ε k hh hp
  linarith only [pf.left ha hh, pg.right k.le hh, mul_le_mul_of_nonneg_left s hh.le]

theorem Ignite.symm (p : Ignite F G) : Ignite G F := by
  intro t h ε ht hh he
  obtain ⟨r,x,y,s,pf,pg⟩ := p t h ε ht hh he
  exact ⟨r,x,y,s,pg,pf⟩

theorem Ignite.le (p : Ignite F G) (bf : Bound F n) (bg : Bound G k)
    (ha : 0 ≤ a) : F a ≤ G a := by
  rcases ha.eq_or_lt with e|ha
  · rw [← e,bf.zero,bg.zero]
  rw [← add_zero (G a), ← zero_mul k]
  refine ge_of_tendsto (tendsto_const_nhds.add
    ((tendsto_const_div_atTop_nhds_zero_nat a).mul tendsto_const_nhds)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let h := a / n
  have npos := (Nat.cast_pos (α := ℝ)).mpr hn
  have hh : 0 < h := div_pos ha npos
  have s (i : ℕ) : F (h*i) ≤ G (h*i+h) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,mul_zero,bf.zero,zero_add]
      exact bg.nonneg hh.le
    | succ i ih =>
      rw [Nat.cast_succ,mul_add,mul_one]
      have d := p.secant (mul_nonneg hh.le (Nat.cast_nonneg i)) hh
      unfold delta at d
      linarith only [d, ih]
  have e := s n
  rw [show h*n = a from div_mul_cancel₀ _ npos.ne'] at e
  exact e.trans (sub_le_iff_le_add'.mp (bg.slope ha.le hh.le))

theorem Ignite.eq (p : Ignite F G) (bf : Bound F n) (bg : Bound G k)
    (ha : 0 ≤ a) : F a = G a :=
  (p.le bf bg ha).antisymm (p.symm.le bg bf ha)

/-- Superadditivity plus tangent supplies the seed bound. -/
theorem seed_of (h : Tendsto (fun s => F s / s) (𝓝[>] 0) (𝓝 x))
    (plus : ∀ a b, 0 ≤ a → 0 ≤ b → F a + F b ≤ F (a+b)) : Seed F x := by
  intro d hd
  have k : Tendsto (fun i : ℕ => d / i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat d,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using div_pos hd (Nat.cast_pos.mpr hn)
  refine le_of_tendsto (tendsto_const_nhds.mul (h.comp k)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let c := d / n
  have npos := (Nat.cast_pos (α := ℝ)).mpr hn
  have hc : 0 < c := div_pos hd npos
  have l (i : ℕ) (hi : i ≥ 1) : F c * i ≤ F (c * i) := by
    induction i, hi using Nat.le_induction with
    | base => rw [Nat.cast_one,mul_one,mul_one]
    | succ i _ ih =>
      rw [Nat.cast_succ,mul_add,mul_add,mul_one,mul_one]
      exact (add_le_add ih le_rfl).trans
        (plus _ _ (mul_nonneg hc.le (Nat.cast_nonneg _)) hc.le)
  change d * (F c / c) ≤ F d
  rw [← show c*n = d from div_mul_cancel₀ _ npos.ne',
      mul_right_comm, mul_comm c, div_mul_cancel₀ _ hc.ne']
  exact l n hn

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Secant
