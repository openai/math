module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Legal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply

/-!
# Menu expansion step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC
open scoped NNRat

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Demand

variable (point : Bool)

private def throughNat (n : ℕ) : Exponents point ℕ where
  I := Fin (n + 1)
  ask i := i.val
  zero _ := ⟨0, rfl⟩

private def throughRat (q : ℚ≥0) (n : ℕ) : Exponents point ℚ≥0 where
  I := Fin (n + 1)
  ask i := q * i.val
  zero _ := ⟨0, by simp⟩

private lemma span_covers (f : Frame s) (x : Book N) (Z : Signal p L)
    (b : ℝ) (q : ℚ≥0) (n : ℕ) :
    ((span x Z b).tray f (point := point) (throughRat point q n)).Covers
      (Tray.powers (q * b) (power f q Z) n) := by
  intro (i : Fin (n + 1))
  refine ⟨i, ?_, fun l => ?_⟩
  · change (i.val : ℝ) * _ ≤ ((q * i.val : ℚ≥0) : ℝ) * b
    push_cast
    exact le_of_eq (by ring)
  · exact (power_len_mul_natCast f q Z i.val).mono fun _ e => (e l).symm

variable [Finite L] [Process] [Helpers]
variable {c : LocalScene p N} {K : Kit c.s p N L}
variable {d : Demand c.s p N L} {T : Stamp c.s p N L}

lemma tray_available (hK : K.Good) (inc : d.stock c.frame ⊆ K.stock)
    (m : d.Menu point) (i) :
    Available c 1 K ((d.tray c.frame m).item d.site i) := by
  cases d with
  | whole x v b =>
    change Exponents point ℕ at m
    have h : Available c 1 K ⟨x, b, v⟩ := .of_mem hK (inc rfl)
    exact h.pow (m.ask i)
  | span x Z b =>
    change Exponents point ℚ≥0 at m
    exact .of_mem hK (inc ⟨m.ask i, rfl⟩)

private lemma stamp_le (hK : K.Good) (inc : d.stock c.frame ⊆ K.stock)
    (m : d.Menu point) (ht : T.Legal K.osc) :
    bill c K ((d.stamp c.frame m).pair T) ≤ bill c K T := by
  rw [← total_one_bg, ← total_one_bg]
  exact total_tray_le hK ht (tray_available point hK inc m)

/-- Instead of stocking the demand, we can take the supremum
introducing one menu leg. -/
lemma expansion (hK : K.Good) (hd : d.Legit K.osc)
    (ht : T.Legal K.osc) :
    bill c (K.add (d.stock c.frame)) T =
      ⨆ m : d.Menu point, bill c K ((d.stamp c.frame m).pair T) := by
  apply le_antisymm _ (iSup_le fun m => ?_)
  · cases d with
    | whole x v b =>
      obtain ⟨_, h⟩ := hd
      rw [stock, bill_add_singleton hK h.proper ht]
      exact iSup_le fun n => le_iSup_of_le (throughNat point n) le_rfl
    | span x Z b =>
      have ho : K.Open Z := hd
      rw [stock, bill_add_full hK ho ht]
      refine iSup_le fun j => ?_
      have hp := ho.power c.frame (fine j)
      rw [bill_add_singleton hK hp ht]
      refine iSup_le fun n => ?_
      let m : (span (s := c.s) x Z b).Menu point := throughRat point (fine j) n
      apply le_iSup_of_le m
      rw [← total_one_bg, ← total_one_bg, Offer.powers_tray]
      exact total_covers hK (hd.tray _ m) (Tray.legal_powers hp) ht
        (span_covers point _ _ _ _ _ _)
  · have h := hK.add (hd.legal c.frame)
    exact (stamp_le point h Set.subset_union_right m ht).trans'
      (bill_mono rfl Set.subset_union_left)

end Demand

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
