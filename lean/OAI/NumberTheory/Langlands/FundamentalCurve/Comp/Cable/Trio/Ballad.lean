module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Rondo

/-! Passing through the age steps. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)

variable {r} {I : Box L} {V : (r.t'.S I 0).Cut}
  {y : (t.S I 0).Cut} {K : ι → U.Cut} {pct : ℝ}

variable [Fintype ι] {x : (t.S I 0).Cut} {c d : ℝ}
def margin (r : Trio k E U) (m share a : ℝ) :=
  m * (r.frac * (rate (play r.main) a - level r.main a) + r.noiseRate a)
    + (share - m*r.frac)*(rate (play r.heavy) a - level r.light a)

structure Stanza (r : Trio k E U) (I) (V : (r.t'.S I 0).Cut) (x y : (t.S I 0).Cut)
    (m share : ℝ) : Prop where
  count : share*r.t'.c ≤ diff (r.up I x) (r.up I y) V
  bound a : diff (r.up I x) (r.up I y) (r.loud I a ⊓ V) -
      diff (r.up I x) (r.up I y) (r.dry I a ⊓ V) ≤
    r.margin m share a + (diff (r.up I x) (r.up I y) V - share*r.t'.c)

lemma stanza (j : r.Fitting) (v : r.Verse I V y K pct)
    (f : r.Prelude I x c) (g : r.Prelude I y d) (xy : x ≤ y) :
    r.Stanza I V x y (d-c) ((d-c)*pct) where
  count := by rw [mul_assoc]; exact v.count f g xy
  bound a := by
    unfold margin
    linear_combination v.rises f g xy j a + v.falls f g xy j a

variable {m m' n n' : ℝ}

lemma Stanza.trans {w}
    (h : r.Stanza I V x y m n) (g : r.Stanza I V y w m' n') :
    r.Stanza I V x w (m+m') (n+n') where
  count := by
    have a := h.count
    have b := g.count
    unfold diff at *
    linarith only [a,b]
  bound a := by
    have b := h.bound a
    have c := g.bound a
    unfold diff margin at *
    linear_combination b+c

lemma chain {N : ℕ} (y : ℕ → (t.S I 0).Cut) (c d : ℕ → ℝ)
    (h : ∀ i < N, r.Stanza I V (y i) (y (i+1)) (c i) (d i)) :
    r.Stanza I V (y 0) (y N) (∑ i ∈ Finset.range N, c i) (∑ i ∈ Finset.range N, d i) := by
  induction N with
  | zero => constructor <;> simp [diff,margin]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih fun i l => h i (by omega)).trans (h N (by omega))

def Done (r : Trio k E U) (I) (V : (r.t'.S I 0).Cut) (kbar : ℝ) :=
  r.Stanza I V ⊥ ⊤ (t.mass I) (t.mass I * kbar)

variable {kbar : ℝ}

lemma Done.size (h : r.Done I V kbar) :
    t.mass I * kbar * r.t'.c ≤ rk V := by simpa [diff,up] using h.count

lemma Done.flow (h : r.Done I V kbar) (a) :
    rk (V ⊓ r.loud I a) - rk (V ⊓ r.dry I a) ≤
      r.margin (t.mass I) (t.mass I*kbar) a + (rk V - t.mass I*kbar*r.t'.c) := by
  rw [inf_comm V (r.loud ..),inf_comm V (r.dry ..)]
  simpa [diff,up] using h.bound a

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
