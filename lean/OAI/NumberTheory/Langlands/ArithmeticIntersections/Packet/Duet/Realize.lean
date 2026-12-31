module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Squeeze
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.CutMetric
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# The two-packet witnesses, in raw cap terms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
open scoped ENNReal

namespace Duet
variable {K : WordKit} {u v : Word} {h : K.Height}
variable {T : K.Stabilization} {i : u.Placement} {j : v.Placement}

def value (T : K.Stabilization) (h : K.Height) (i : u.Placement) (n : ℝ)
    (x : Row K u) : ℝ≥0∞ :=
  ENNReal.ofReal n * (T.gauge h).cut (dot T i x)

def price (T : K.Stabilization) (h : K.Height) (i : u.Placement) (n : ℝ)
    (lo x : Row K u) (d : ℝ) : ℝ :=
  n * ((T.gauge h).bid d (dot T i x) - d * size lo)

namespace Cap
variable (C : Cap h v)
variable {X : Cut T.space} {n d : ℝ} {lo x : Row K u}

private theorem move (w : Disjoint i.range j.range)
    (s : Supports i.range X) (y : Row K (u.pair v))
    (p : (u.pair v).Placement) (same : p.pull (u.inl v) = i) :
    dist (dot T p y) (X ⊓ dot T (p.pull (u.inr v)) C.cell) =
      dist (dot T (i.pair j w) y) (X ⊓ dot T j C.cell) := by
  obtain ⟨g, rfl⟩ := (i.pair j w).exists_smul p
  have fixed : g • X = X := s g (by
    rintro _ ⟨k, rfl⟩
    exact congrArg (fun z => z.wire k) same)
  rw [← Cut.dist_smul g (dot T (i.pair j w) y), dot_smul, Cut.smul_inf, fixed, dot_smul]
  rfl

theorem defect_le (w : Disjoint i.range j.range)
    (s : Supports i.range X) (y : Row K (u.pair v)) :
    C.defect y ≤ 2 * dist (dot T (i.pair j w) y) (X ⊓ dot T j C.cell) := by
  obtain ⟨p, hp⟩ := i.extend (u.inl (v.pair v))
  let a := fun f : v.Ar (v.pair v) => dot T (p.pull (f.seq (u.inr _))) C.cell
  have each (f g) :
      dist (dot T p (C.across f g y)) (X ⊓ a f ⊓ a g) ≤
        dist (dot T (i.pair j w) y) (X ⊓ dot T j C.cell) := by
    rw [across, dot_meet, dot_cyl, dot_cyl]
    refine (Cut.dist_inf_le ..).trans_eq ?_
    unfold a
    rw [dist_self, add_zero]
    exact C.move w s y (p.pull ((Word.refl u).pair f)) hp
  have left := each (v.inl v) (v.inr v)
  have right := each (v.inr v) (v.inl v)
  rw [inf_right_comm X] at right
  rw [defect, ← dot_dist T p, two_mul]
  exact (dist_triangle_right ..).trans (add_le_add left right)

theorem recovers (w : Disjoint i.range j.range)
    (flo : h u lo = 0) (le : lo ≤ x) (hn : 0 < n)
    (pr : Press T h (i.pair j w) (dot T i x)) :
    C.Recovery n lo x (value T h i n x) := by
  intro finite ε he
  have p : (T.gauge h).Paid (dot T i x) := by
    intro f
    exact finite (by rw [value, f, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hn).ne'])
  obtain ⟨δ, hd, lt⟩ := exists_between (lt_min he (div_pos he hn))
  obtain ⟨small, sm⟩ := lt_min_iff.mp lt
  obtain ⟨y, good, near, pay⟩ := C.print w flo (dot_support T i x) (dot_le ..)
    (dot_mono T i le) p pr δ hd
  refine ⟨_, _, good, pay, ?_, ?_⟩
  · rw [value, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn.le, ← Space.Gauge.cash]
    linear_combination ((lt_div_iff₀' hn).mp sm).le
  · rw [dist_comm, ← dot_dist T (i.pair j w), C.dot_pad]
    exact near.trans small.le

theorem attains (w : Disjoint i.range j.range)
    (flo : h u lo = 0) (le : lo ≤ x) (hn : 0 < n) (hd : 0 ≤ d)
    (best : (T.gauge h).Best d (dot T i x) X)
    (pr : Press T h (i.pair j w) X) :
    C.Attains n lo x d (price T h i n lo x d) := by
  have s := best.supports (dot_support T i x)
  have b := best.bound (T.gauge h).flat_unit (dot_le ..)
  let p := i.pair j w
  let Z := X ⊓ dot T j C.cell
  refine ⟨fun ε y => dist (dot T p y) Z ≤ ε, ?_, ?_⟩
  · intro ε he
    have t : 0 < n * (1 + d) := by positivity
    obtain ⟨δ, pos, lt⟩ := exists_between (lt_min (half_pos he) (div_pos he t))
    obtain ⟨sm, money⟩ := lt_min_iff.mp lt
    have small := sm.trans (half_lt_self he)
    obtain ⟨y, good, near, pay⟩ :=
      C.print w flo s b ((dot_mono T i le).trans best.le) best.paid pr δ pos
    refine ⟨y, _, good, pay, ?_, ?_, ?_, near.trans small.le⟩
    · have r := (le_abs_self _).trans ((Cut.abs_rk_sub_le_dist ..).trans near)
      rw [C.pad_rk w s b] at r
      rw [price, score, ← best.cash_eq hd, C.size_pad T i, size, ← dot_rk T (i.pair j w)]
      linear_combination ((lt_div_iff₀' t).mp money).le + n*d * r
    · rw [← dot_miss (T := T) (i := i.pair j w), C.dot_pad]
      refine (Cut.gap_mono (inf_le_inf best.le le_rfl) le_rfl).trans ((Cut.gap_le_dist ..).trans ?_)
      rw [dist_comm]
      exact near.trans small.le
    · apply (C.defect_le w s y).trans
      linear_combination 2 * near + 2 * sm.le
  · intro ε ε' y y' a b
    rw [← dot_dist T p]
    exact (dist_triangle_right ..).trans (add_le_add a b)

end Cap
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
