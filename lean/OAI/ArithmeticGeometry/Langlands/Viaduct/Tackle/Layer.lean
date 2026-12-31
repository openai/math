module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Local modification gain on cuts

For an integral flag scaled by layer duration t, the transported lattice is the
sup of the specialized rung strips in the corresponding prefixes (via `Prism`).
As in Manuscripts 05 ret:additive, take gain from intersection length over all layers.
Here: layer estimates by prefix differences. See
`OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.TiltLayer` for a
related coarser estimate. Here we need the sharp (> rather than ≥) upper estimate.

We need just crude lower bounds (and sensitivity among cuts with close specializations);
no totaling of short-vs-long deficits is needed for this application.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle

open NumberTheory.Langlands

open ArithmeticIntersections Arith

section Band

variable {L X : Type*} [CompleteLattice L] [Ranked L]
  [Lattice X] [Ranked X] [BT X] {o : X} (R : Prism L o) (m : X)

/-- Prefix intersection length (when origin has rank zero). -/
def J (x : L) (u : ℝ) := rk (R.strip 0 u x ⊓ m)

/-- A single layer [a,b], rung y. -/
lemma band [RankCC X] {F : Score L} (send : R.Sends F m) (low : o ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (x y : L)
    (hy : y ≤ F.ge b) (hy' : F.gt a ≤ y) :
    (b - a) * rk (y ⊓ x) ≤ J R m x b - J R m x a ∧
    J R m x b - J R m x a ≤ rk (R.strip a b y ⊓ R.strip a b x) - rk (shift o a) := by
  let p := R.strip 0 b x ⊓ m
  have prefix_eq : J R m x a = rk (p ⊓ shift o a) := by
    unfold J p
    rw [inf_right_comm, R.inf_strip_right ha hb]
  rw [prefix_eq]
  change _ ≤ gap p (shift o a) ∧ gap p (shift o a) ≤ _
  rw [gap_eq]

  have lower : R.strip a b (y ⊓ x) ≤ p ⊔ shift o a := by
    have h := send.strip_le 0 b
    rw [shift_zero, sup_eq_left.mpr low] at h
    rw [← R.sup_strip_left ha]
    exact sup_le_sup (le_inf (R.strip_mono _ _ inf_le_right)
      ((R.strip_mono _ _ (inf_le_left.trans hy)).trans h)) le_rfl

  have upper : p ⊔ shift o a ≤ R.strip a b y ⊓ R.strip a b x := by
    apply le_inf
    · refine le_trans ?_ ((send.clip_le hb).trans (R.strip_mono _ _ hy'))
      exact le_inf (sup_le_sup inf_le_right le_rfl)
        (sup_le (inf_le_left.trans (R.strip_le (ha.trans hb) x)) (shift_mono le_rfl hb))
    · rw [← R.sup_strip_left ha]
      exact sup_le_sup inf_le_left le_rfl

  refine ⟨?_, sub_le_sub (rk_mono upper) le_rfl⟩
  rw [le_sub_iff_add_le', ← R.rk_strip hb]
  exact rk_mono lower

lemma J_zero (low : o ≤ m) (x : L) : J R m x 0 = rk o := by simp [J, inf_eq_left.mpr low]

/-- Gain after subtracting rank times half the full duration. -/
def centered (u : ℝ) (x : L) := J R m x u - u / 2 * rk x

private lemma centered_eq {u : ℝ} (hu : 0 ≤ u) (x : L) :
    centered R m u x = (rk o + rk m - rdist (R.strip 0 u x) m) / 2 := by
  unfold centered J rdist gap
  rw [inf_comm m, R.rk_strip hu, sub_zero, shift_zero]
  ring

lemma centered_sub {u : ℝ} (hu : 0 ≤ u) (x y : L) :
    |centered R m u x - centered R m u y| ≤
      rdist (R.strip 0 u x) (R.strip 0 u y) / 2 := by
  rw [centered_eq R m hu, centered_eq R m hu, abs_le]
  have h := rdist_triangle (R.strip 0 u x) (R.strip 0 u y) m
  have h' := rdist_triangle (R.strip 0 u y) (R.strip 0 u x) m
  rw [rdist_comm _ (R.strip 0 u x)] at h'
  constructor <;> linarith only [h,h']

end Band

section Window

variable {R : Arith} [LengthComplete R.G] {v : R.Place}
  (s : Specialization v) [s.Good] (V : R.Bundle) {d a b : ℝ}

private lemma strip_shift (hd : 0 ≤ d) (he : b - a = d) (x : V.Cut) :
    (s.prism V).strip a b x = shift (v.grow (-d) 0 V (s.sp (-d) 0 V x)) b := by
  rw [← Specialization.strip, ← s.strip_prism V (neg_nonpos.mpr hd),
    Prism.shift_strip, zero_add, show -d+b = a by rw [← he]; ring]

variable (hw : v.weight = 1)
include hw

lemma strip_overlap (hd : 0 ≤ d) (he : b - a = d) (x y : V.Cut) :
    rk ((s.prism V).strip a b x ⊓ (s.prism V).strip a b y) - rk (shift (0 : v.Lat V) a) =
      rk (s.sp (-d) 0 V x ⊓ s.sp (-d) 0 V y) := by
  rw [strip_shift s V hd he, strip_shift s V hd he, ← shift_inf, rk_shift, rk_shift,
    Place.Lat.rank_zero, ← Place.grow_inf, Place.rank_grow, min_eq_left (neg_nonpos.mpr hd),
    Place.len, hw, Place.Lat.mass, ← rk_sb]
  subst d
  ring

lemma strip_distance (hd : 0 ≤ d) (x y : V.Cut) :
    rdist ((s.prism V).strip 0 d x) ((s.prism V).strip 0 d y) =
      dist (s.sp (-d) 0 V x) (s.sp (-d) 0 V y) := by
  rw [strip_shift s V hd (sub_zero d), strip_shift s V hd (sub_zero d), rdist_shift_shift,
    Place.rdist_grow, hw, div_one, dist_eq_rdist]

end Window

end OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle
