module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Verse

/-! Accounting step while passing through one verse. -/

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

structure Next (r : Trio k E U) (I) (y p q : (t.S I 0).Cut) (i : ι) : Prop where
  done (x) : r.boost I y i x ≤ p
  step : q = p ⊔ r.beat I y i

namespace Verse

variable (v : r.Verse I V y K pct) {p q : (t.S I 0).Cut} {i}
  (n : r.Next I y p q i)

abbrev gr (_n : r.Next I y p q i) := grCut (r.up I p) (r.up I q)

include n in
lemma le : r.up I p ≤ r.up I q :=
  (r.up I).monotone (by rw [n.step]; exact le_sup_left)

include v n

omit v in
lemma second {a x M} (h : r.Drops I V y i x M) (w)
    (f : w ≤ r.tip i a r.mark) (g : w ≤ (x a).tensor M) :
    (r.beat I y i).tensor w ≤ gr n (r.dry I a ⊓ V) := by
  apply via (le n) _ _ ((Sb.tensor_mono le_rfl g).trans (h _)) (r.boost_dry ..)
  · exact (Sb.tensor_mono (n.done x) le_top).trans (ambL_eq ..).ge
  · exact (Sb.tensor_mono (by rw [n.step]; exact le_sup_right) le_top).trans (ambL_eq ..).ge
  · exact (Sb.tensor_mono inf_le_right f).trans (r.soft ..)

lemma base :
    gr n (ambR _ _ (ambR E U (K i))) ≤ gr n V := by
  have h : (r.beat I y i).tensor (ambR E U (K i)) ≤ gr n V := by
    refine Terrace.clip (le n) ((Sb.tensor_mono (show r.beat I y i ≤ q by rw [n.step]; exact le_sup_right)
      le_top).trans (ambL_eq ..).ge) ?_
    rw [ambR_eq]
    exact (v.weak i ⊤).trans (sup_le_sup le_rfl
      ((Sb.tensor_mono (n.done _) le_top).trans (ambL_eq ..).ge))
  unfold gr
  conv_lhs => rw [n.step]
  exact covers _ _ h le_grCut

lemma gain_bound (f : r.Fitting) (a) :
    (rk q - rk p) *
      (r.frac*rk (r.part i a) + (pct-r.frac)*rk (r.quiet i a) - r.noise i a) ≤
        diff (r.up I p) (r.up I q) (r.dry I a ⊓ V) := by
  have h :
      (r.beat I y i).tensor (r.echo i a ⊔ (r.pale i a).tensor (K i)) ≤
        gr n (r.dry I a ⊓ V) := by
    rw [Sb.tensor_sup]
    refine sup_le (second n (v.strong i) _ inf_le_right (r.echo_alt ..))
      (second n (v.weak i) _ ?_ le_rfl)
    exact ((Sb.tensor_mono le_rfl le_top).trans (ambL_eq ..).ge).trans (r.pale_tip ..)
  rw [gr,n.step] at h
  rw [n.step]
  exact le_trans (mul_le_mul_of_nonneg_left (r.front f i a (v.size i))
    (sub_nonneg.mpr (rk_mono le_sup_left))) (gain _ _ h)

lemma stock :
    (rk q-rk p) * (pct * (E.tensor U).rank) ≤ diff (r.up I p) (r.up I q) V := by
  rw [← part_r E U (v.size i),←area (t.S I 0)]
  unfold diff
  rw [←rk_grCut_sub (le n),←rk_grCut_sub (le n)]
  exact sub_le_sub_right (rk_mono (v.base n)) _

variable [Fintype ι]

lemma debit (f : r.Fitting) (a) :
    diff (r.up I p) (r.up I q) (r.loud I a ⊓ V) ≤
      r.frac * diff (r.up I p) (r.up I q) (r.loud I a) +
      (pct-r.frac)*diff (r.up I p) (r.up I q) (r.lift I a) +
      (diff (r.up I p) (r.up I q) V - (rk q-rk p)*(pct*(E.tensor U).rank)) := by
  have o : p ≤ q := by rw [n.step]; exact le_sup_left
  rw [← part_r E U (v.size i),←area (t.S I 0)]
  obtain ⟨x,l⟩ := r.factor I a
  refine upper (le n) ?_ (r.louder I a) (v.base n) (f.keeps I i a o) ?_ ?_
  · exact (ambR ..).monotone ((ambR ..).monotone (v.sub i))
  · rw [l]; exact Tile.external _ _ _ o x (f.portion i)
  · rw [l]; exact Tile.external _ _ _ o x (v.size i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Verse
