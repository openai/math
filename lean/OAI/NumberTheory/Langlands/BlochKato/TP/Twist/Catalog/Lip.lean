module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Catalog.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.SplitSpec.Ribbon

/-!
# Telescoping along a ribbon
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Binomial Grid

variable {F : Frame g mass}
namespace Catalog
variable (L : Catalog F) {f k : Poly μ} {r s : ℚ}

open Finset

variable (q : SplitSpec μ)

def lip (i : ℕ) : L.house.r :=
  if i = 0 then 0
  else if h : i ≤ q.d then L.op (.dial q ⟨i, by omega⟩)
  else L.ink.write q.x q.r

lemma lip_cut {i} (hi : i ≤ q.d + 1) :
    Cut F q i (L.ink.write q.x q.r : g.Actor) (L.lip q i : g.Actor) := by
  have w := L.witness q.hx q.pos.le
  unfold lip
  split
  · subst i
    refine ⟨?_, ?_, fun u => ?_⟩
    · intro e x _
      rw [ZeroMemClass.coe_zero, Actor.zero_apply]
      exact AddSubgroup.zero_mem _
    · exact fun _ => Actor.image_le_iff.mpr fun x _ => by
        rw [ZeroMemClass.coe_zero, Actor.zero_apply]
        exact Slice.zero_mem _
    · rw [ZeroMemClass.coe_zero, sub_zero, w.box]
      exact (q.mesh F u).trans (q.span_mono F u (by
        intro j hj; simp only [mem_range, mem_Icc] at *; omega))
  split
  · simp only [ink, dite_eq_left q.pos, dite_eq_left q.hx]
    exact L.cut q ⟨_, _⟩
  · refine ⟨w.keeps, fun u => ?_, ?_⟩
    · rw [w.box, show i + 1 = q.d + 2 by omega]
      exact q.mesh F _
    · exact fun _ => Actor.image_le_iff.mpr fun x _ => by
        rw [sub_self, Actor.zero_apply]
        exact Slice.zero_mem _

omit [Measured C] in
private lemma apart {x y : g.Actor} {B D : g.Slice}
    (hx : x.image B ≤ D) (hy : y.image B ≤ D) : (x - y).image B ≤ D :=
  Actor.image_le_iff.mpr fun z hz => by
    rw [Actor.sub_apply]
    exact Slice.sub_mem _ (hx (x.image_mem hz)) (hy (y.image_mem hz))

lemma diff (i : Fin (q.d + 1)) :
    Fit F (↑(L.lip q (i.val + 1)) - ↑(L.lip q i))
      (dye q.u (q.r * front i) + dye q.v (q.r * back i) + tag (tail q.u q.v q.r q.d)) := by
  have a := L.lip_cut q i.isLt.le
  have b := L.lip_cut q (i := i.val + 1) i.isLt
  refine ⟨?_, fun u => ?_⟩
  · intro e z hz
    rw [Actor.sub_apply]
    exact (wall g e).sub_mem (b.keeps e hz) (a.keeps e hz)
  · obtain ⟨v, w⟩ := q.pair i
    refine le_trans ?_ (sup_le (F.atMono (add_le_add le_rfl v))
      (F.atMono (add_le_add le_rfl w)))
    refine le_trans (le_inf ?_ ?_) (q.overlap F u i (Nat.lt_succ_iff.mp i.isLt))
    · exact apart (b.left u)
        ((a.left u).trans (q.span_mono _ _ (range_mono (Nat.le_succ _))))
    · rw [← sub_sub_sub_cancel_left _ _ (L.ink.write q.x q.r : g.Actor)]
      exact apart (a.right u) ((b.right u).trans
        (q.span_mono _ _ (Icc_subset_Icc (Nat.le_succ _) le_rfl)))

lemma positive_split :
    L.ink.Split q.u q.v q.r q.d (tailFee q.u q.v q.r q.d) := by
  have each (i : Fin (q.d + 1)) : ∃ z, L.ink.ok z (tailFee q.u q.v q.r q.d)
      (tailWidth q.u q.v q.r q.d) ∧
      L.ink.write q.u (q.r * front i) * L.ink.write q.v (q.r * back i) * z =
        L.lip q (i.val + 1) - L.lip q i := by
    have f := L.witness q.hu (mul_nonneg q.pos.le (front_nonneg i))
    have k := L.witness q.hv (mul_nonneg q.pos.le (back_nonneg i))
    obtain ⟨z, e, h⟩ := L.house.div_fit
      (x := _ * _) (y := _ - _) (f.mul k) (L.diff q i)
    exact ⟨z, h.shift, e⟩
  choose z a e using each
  refine ⟨z, a, ?_⟩
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => L.lip q (i + 1) - L.lip q i), sum_range_sub]
  simp [lip, SplitSpec.x]

end Catalog
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
