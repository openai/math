module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rate

/-!
# A plate's aspect data

We work with two kinds of rectangles:
* homogeneous (conceptually either ray or pulse);
* on positive-band ribbons.

Both support axis variation on an active subset. In the
first case, all axes. In the second, axes of plateau (width
constant in frequency).

On any axis, width is affine. On any finite subset of active
axes, volume separates off the product of their widths (+ part).

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Numerical data of one kind of plate. -/
structure Aspect (A : Chart P) where
  active : Axis → Prop
  wide : Axis → Cost P → ℝ
  rest : Finset Axis → Cost P → ℝ

namespace Aspect

variable {A : Chart P}

/-- Volume of the rectangle. -/
abbrev vol (v : Aspect A) : Cost P → ℝ := v.rest ∅

/-- Width on an arithmetic axis. -/
abbrev side (v : Aspect A) (i : ℕ) : Cost P → ℝ := v.wide (.inl i)

/-- All axes of a given set active. -/
def Has (v : Aspect A) (s : Finset Axis) : Prop := ∀ i ∈ s, v.active i

/-- Effective width zero on a set. -/
def Zeroed (v : Aspect A) (s : Finset Axis) (p : Cost P) : Prop :=
  ∀ i ∈ s, v.wide i p = 0

/-- Aspect laws. -/
structure Valid (v : Aspect A) : Prop where
  wide_add (i : Axis) (p c : Cost P) : v.wide i (p + c) = v.wide i p + A.gw i c
  nonneg (s : Finset Axis) (p : Cost P) : 0 ≤ v.rest s p
  add {s : Finset Axis} {c : Cost P} (hc : On s c) (p : Cost P) :
    v.rest s (p + c) = v.rest s p
  insert {s : Finset Axis} {i : Axis} (h : v.active i) (hi : i ∉ s) (p : Cost P) :
    v.rest (insert i s) p * max (v.wide i p) 0 = v.rest s p

variable (A) (w : Widths)

/-- Aspect for normalized contexts (rays or pulses). -/
def standard (f : ℝ) : Aspect A where
  active _ := True
  wide := A.wide w
  rest s p := A.rest w s p * f

theorem standard_valid {f : ℝ} (hf : 0 ≤ f) : (standard A w f).Valid where
  wide_add := A.wide_add w
  nonneg s p := mul_nonneg (A.rest_nonneg w s p) hf
  add hc p := congrArg (· * f) (A.rest_add w hc p)
  insert _ hi p := by simp only [standard]; rw [mul_right_comm, A.rest_mul_insert w hi]

theorem standard_vol (f : ℝ) (p : Cost P) :
    (standard A w f).vol p = A.vol w p * f := by simp [vol, standard]

/-- Aspect for ribbons, with plateau axes active. -/
def ribbon (I : Band) (s : Cost P) : Aspect A where
  active i := A.wide w i s = 0
  wide i := A.gw i
  rest S := A.rate w I S s

theorem ribbon_valid {I : Band} (hi : I.Pos) (s : Cost P) : (ribbon A w I s).Valid where
  wide_add i := map_add (A.gw i)
  nonneg _ _ := A.rate_nonneg w hi ..
  add hc _ := A.rate_add w hc _ _ _
  insert h hj p := A.rate_insert w hi hj h p

theorem ribbon_vol (I : Band) (s p : Cost P) :
    (ribbon A w I s).vol p = I.integral (A.density w s p) := A.rate_empty ..

namespace Valid

variable {A} {v : Aspect A} (h : v.Valid)
variable {S : Finset Axis} {p c : Cost P}
include h

theorem wide_sub (i : Axis) (p c : Cost P) :
    v.wide i (p - c) = v.wide i p - A.gw i c := by
  rw [sub_eq_add_neg, h.wide_add, map_neg, ← sub_eq_add_neg]

theorem sub (hc : On S c) (p : Cost P) : v.rest S (p-c) = v.rest S p := by
  rw [sub_eq_add_neg, h.add hc.neg]

theorem wide_poi_add (i : Axis) (p : Cost P) (j : ℕ) (a : P) :
    v.wide i (p + poi j a) = v.wide i p + (if i = .inl j then A.width a else 0) := by
  rw [h.wide_add, A.gw_poi]

theorem side_add (i : ℕ) (p : Cost P) (a : P) :
    v.side i (p + poi i a) = v.side i p + A.width a := by
  rw [side, h.wide_poi_add, ite_eq_left rfl]

theorem side_sub (i : ℕ) (p : Cost P) (a : P) :
    v.side i (p - poi i a) = v.side i p - A.width a := by
  rw [side, h.wide_sub, A.gw_poi, ite_eq_left rfl]

theorem side_add_of_ne {i j : ℕ} (ne : i ≠ j) (p : Cost P) (a : P) :
    v.side i (p + poi j a) = v.side i p := by
  rw [side, h.wide_poi_add, ite_eq_right (by simpa), add_zero]

theorem side_sub_of_ne {i j : ℕ} (ne : i ≠ j) (p : Cost P) (a : P) :
    v.side i (p - poi j a) = v.side i p := by
  rw [side, h.wide_sub, A.gw_poi, ite_eq_right (by simpa), sub_zero]

theorem vol_eq (hs : v.Has S) (p : Cost P) :
    v.vol p = v.rest S p * ∏ i ∈ S, max (v.wide i p) 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, mul_one]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc, h.insert (hs i (Finset.mem_insert_self ..)) hi]
    exact ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))

theorem vol_one {i : ℕ} (hi : v.active (.inl i)) (p : Cost P) :
    v.vol p = v.rest {.inl i} p * max (v.side i p) 0 :=
  (h.insert hi (Finset.notMem_empty _) p).symm

theorem vol_pair {i j : ℕ} (hi : v.active (.inl i)) (hj : v.active (.inl j))
    (ne : i ≠ j) (p : Cost P) :
    v.vol p = v.rest {.inl i, .inl j} p * max (v.side i p) 0 * max (v.side j p) 0 := by
  rw [h.vol_one hj, ← h.insert hi (by simpa)]

theorem seat_one (i : ℕ) (p : Cost P) :
    ∃ (s : Cost P) (a : P), v.side i s = 0 ∧ p = s + poi i a := by
  refine ⟨_, (v.side i p) • A.H, ?_, (sub_add_cancel ..).symm⟩
  rw [h.side_sub, map_smul, A.width_H, smul_eq_mul, mul_one, sub_self]

variable {ι : Type} [Fintype ι] {i : ι ↪ ℕ}

theorem seat_row (i : ι ↪ ℕ) (p : Cost P) :
    ∃ (s : Cost P) (c : ι → P), v.Zeroed (row i) s ∧ p = s + seat i c := by
  refine ⟨_, fun j => (v.side (i j) p) • A.H, ?_, (sub_add_cancel ..).symm⟩
  rintro t ht
  obtain ⟨j,rfl⟩ := (mem_row i).mp ht
  rw [h.wide_sub, gw_seat, map_smul, A.width_H, smul_eq_mul, mul_one, side, sub_self]

theorem side_eq (hp : v.Zeroed (row i) p) (c : ι → P) (j) :
    v.side (i j) (p + seat i c) = A.width (c j) := by
  rw [side, h.wide_add, hp _ (seat_mem_row ..), zero_add, gw_seat]

theorem vol_row (hs : v.Has (row i)) (hp : v.Zeroed (row i) p) (c : ι → P) :
    v.vol (p + seat i c) = v.rest (row i) p * ∏ j, max (A.width (c j)) 0 := by
  rw [h.vol_eq hs, h.add (on_seat _ _), row, Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl fun j _ => congrArg (max · 0) (h.side_eq hp c j)

end Valid
end Aspect

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
