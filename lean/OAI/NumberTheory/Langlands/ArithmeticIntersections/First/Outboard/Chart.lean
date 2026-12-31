module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Indexing offset charts -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

variable {K : GField} {u v w : ℝ} {i j : Ix}
/-- Label of evaluation. -/
structure Piece (K : GField) where
  f : Profile K.G
  step : f.Step

/-- A choice of offset on the indicated width. -/
structure Chart (K : GField) where
  p : Piece K
  w : ℝ
  a : ℝ
  nn : 0 ≤ a
  fits : p.f.mass < w + a

structure Rise (u v : ℝ) (i : Ix) : Prop where
  nn : 0 ≤ i
  le : v + i.degree ≤ u

/-- Radix of degree at most the width change (including zoom), with possible
box enlargement and/or offset decrease. -/
structure Move (c d : Chart K) (i : Ix) : Prop extends Rise c.w d.w i where
  sub : c.p.f ≤ d.p.f
  decrease : d.a ≤ c.a

lemma Rise.zero (h : v ≤ u) : Rise u v 0 := ⟨le_rfl, by simpa⟩

lemma Rise.add (h : Rise u v i) (g : Rise v w j) : Rise u w (i+j) :=
  ⟨add_nonneg h.nn g.nn, by rw [map_add]; linarith [h.le,g.le]⟩

variable {c d e : Chart K}

lemma Move.id (c : Chart K) : Move c c 0 := ⟨.zero le_rfl, le_rfl, le_rfl⟩

lemma Move.comp (h : Move c d i) (g : Move d e j) : Move c e (i+j) :=
  ⟨h.toRise.add g.toRise,h.sub.trans g.sub,g.decrease.trans h.decrease⟩

lemma abundant (p : Piece K) (w : ℝ) (t : ℝ) :
    Nonempty {c : Chart K // c.p = p ∧ c.w = w ∧ t ≤ c.a} := by
  obtain ⟨a,ha⟩ := exists_gt (max (max t 0) (p.f.mass - w))
  obtain ⟨ht,hp⟩ := max_lt_iff.mp ha
  obtain ⟨ht,h0⟩ := max_lt_iff.mp ht
  exact ⟨⟨⟨p,w,a,h0.le, by linarith⟩,rfl,rfl,ht.le⟩⟩

namespace Chart
variable (o : OrdFrame) (c : Chart K)

def B : o.Width := o.width (c.w+c.a)
def A : o.Width := o.width (c.w+c.a+c.a)

lemma bw : (c.B o).w = c.w+c.a := width_w (c.p.f.mass_nonneg.trans c.fits.le)
lemma aw : (c.A o).w = (c.B o).w+c.a := by
  rw [c.bw]
  exact width_w (add_nonneg (c.p.f.mass_nonneg.trans c.fits.le) c.nn)

lemma bfit : c.p.f.mass < (c.B o).w := by rw [c.bw]; exact c.fits
lemma afit : c.p.f.mass < (c.A o).w := by
  rw [c.aw]; exact (c.bfit o).trans_le (le_add_of_nonneg_right c.nn)

/-- Cost datum of one chart leg. -/
def leg (p : Nat.Primes) : Ix := Finsupp.single p c.a

lemma ab (p : Nat.Primes) : Rise (c.A o).w (c.B o).w (c.leg p) :=
  ⟨Finsupp.single_nonneg.mpr c.nn, by simp [c.aw,leg]⟩

lemma base {W : o.Width} (h : W.w = c.w) (p : Nat.Primes) :
    Rise (c.B o).w W.w (c.leg p) :=
  ⟨Finsupp.single_nonneg.mpr c.nn, by simp [c.bw,leg,h]⟩

end Chart

def diff (c d : Chart K) (p : Nat.Primes) : Ix :=
  c.leg p - d.leg p

lemma diff_nonneg (h : d.a ≤ c.a) (p : Nat.Primes) : 0 ≤ diff c d p := by
  rw [diff,Chart.leg,Chart.leg,← Finsupp.single_sub]
  exact Finsupp.single_nonneg.mpr (sub_nonneg.mpr h)

lemma diff_off {p q : Nat.Primes} (h : q ≠ p) : diff c d p q = 0 := by
  simp [diff, Chart.leg,h]

lemma diff_fee (p : Nat.Primes) : (diff c d p).degree = c.a - d.a := by
  simp [diff,Chart.leg]

lemma Move.bb (h : Move c d i) (o : OrdFrame) (p : Nat.Primes) :
    Rise (c.B o).w (d.B o).w (i + diff c d p) :=
  ⟨add_nonneg h.nn (diff_nonneg h.decrease _),
    by rw [c.bw,d.bw,map_add,diff_fee]; linarith [h.le]⟩

lemma Move.aa (h : Move c d i) (o : OrdFrame) (p q : Nat.Primes) :
    Rise (c.A o).w (d.A o).w (i + diff c d p + diff c d q) :=
  ⟨add_nonneg (h.bb o p).nn (diff_nonneg h.decrease _),
    by rw [c.aw,d.aw,map_add,diff_fee]; linarith [(h.bb o p).le]⟩

lemma diff_path (c d e : Chart K) (i j : Ix) (p : Nat.Primes) :
    i + diff c d p + (j + diff d e p) = i+j + diff c e p := by
  unfold diff
  abel

lemma diff_leg (c d : Chart K) (i : Ix) (p : Nat.Primes) :
    i + diff c d p + d.leg p = c.leg p + i := by unfold diff; abel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
