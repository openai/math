module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Geometric
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# The one-row one-tap system

Evaluate via the geometric partition sum. Each contributing sector
is exactly a shared word-label between the two sites.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)

private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)

private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same

variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)

include hcoeff

omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (ite_eq_right h)
  exact ⟨hd, by simp [map_sum, hd]⟩

private theorem cost_wire {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.cost p n (diag x i k) = ↑(‖a.tap i - a.row x‖ * Real.log (Nat.card (Word n k))) := by
  classical
  let F (u : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.ofNonempty, ⟨fun j => diag x i (u j), by rw [← map_sum, u.sum_eq]⟩)
  have fx (u) (j) : ((F u).2 j).1 x = u j := diag_fst x i _
  have fi (u) (j) : ((F u).2 j).2 i = u j := diag_snd x i _
  have inj : Function.Injective F :=
    fun u w h => Word.ext (fun j => by rw [← fx u, ← fx w, h])
  have he : a.sector n (diag x i k) = View.push F 1 := by
    funext z
    by_cases hr : z ∈ Set.range F
    · obtain ⟨u, rfl⟩ := hr
      rw [View.push_injective _ inj]
      simp [sector, hcoeff, fx, fi]
    · rw [View.push_of_notMem _ _ hr]
      by_contra hz
      obtain ⟨hd, ht⟩ := on_diag a x i hcoeff hz
      have hk : ∑ j, (z.2 j).1 x = k := by rw [← diag_fst x i (∑ j, (z.2 j).1 x), ht, diag_fst]
      exact hr ⟨⟨_, hk⟩, Prod.ext (Subsingleton.elim ..) (Word.ext hd)⟩
  have hv : (a.sectorView n (diag x i k)).comap F = View.copies {a.tap i, a.row x} id := by
    ext s u w
    rw [View.rel_copies, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h hmem
      apply Word.ext
      intro j
      rcases hmem with ht | hr
      · exact (fi _ _).symm.trans (((h.2 j).2 i ht).trans (fi _ _))
      · exact (fx _ _).symm.trans (((h.2 j).1 x hr).trans (fx _ _))
    · intro h
      change (_ → u = w) at h
      refine ⟨fun _ => View.refl .., fun _ => ⟨fun y he => ?_, fun l he => ?_⟩⟩
      · rw [Subsingleton.elim y x] at he
        rw [h (.inr he)]
      · rw [Subsingleton.elim l i] at he
        rw [h (.inl he)]
  have : Nonempty (Word n k) := (Nat.card_pos_iff.mp (Word.card_pos hn k)).1
  rw [cost, he, ← p.cost_comap, hv, p.cost_copies (by simp), Flat.Cap.width_pair, dist_eq_norm]

theorem pressure_wire {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ) := by
  let r := ‖a.tap i - a.row x‖
  have hr : 0 ≤ r := norm_nonneg _
  have rate_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
      a.rate p n (diag x i k) = (r * Real.log (Nat.card (Word n k)) + b * k) / n := by
    rw [rate, cost_wire p a x i hcoeff hn, WithBot.unbotD_coe,
      hscore _ (by rw [diag_fst, diag_snd]), diag_fst]
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hs
    rw [← (on_diag a x i hcoeff hz).2, rate_eq hn]
    exact EReal.coe_le_coe ((Word.wire_le_iff hr hb).mp le_rfl n hn _)
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := EReal.exists_between_coe_real h
    refine hz'.not_ge (EReal.coe_le_coe ((Word.wire_le_iff hr hb).mpr (fun n hn k => ?_)))
    rw [← rate_eq hn, ← EReal.coe_le_coe_iff]
    refine (a.rate_le_pressure p hn ?_).trans hz.le
    rw [ne_eq, ← a.cost_eq_bot p, cost_wire p a x i hcoeff hn]
    exact WithBot.coe_ne_bot

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
