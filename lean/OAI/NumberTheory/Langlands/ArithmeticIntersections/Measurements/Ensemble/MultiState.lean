module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Box patterns: state
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Finite X]
variable {b : Pack p ι X} {s : Finset Plane} {P Q : Pattern p ι} {t : ℝ}

variable {N : Type} {c : LocalScene p N} {a : Apt N}
variable {z : State c.D.data X}

lemma recs_mono {s'} (h : s ⊆ s') : recs c a s ≤ (recs c a s' : State _ X) :=
  iSup_mono fun _ => iSup_le fun hv => le_iSup_of_le (h hv) le_rfl

lemma held (h : recs c a s ≤ z) {v} (hv : v ∈ s) :
    c.Held z (a.site v) id :=
  c.held_iff.mpr (le_trans (le_iSup₂_of_le v hv le_rfl) h)

lemma held_center (h : recs c a s ≤ z) (ht : axis t ∈ s) :
    c.Held z (0,t) id := by
  simpa [site_axis] using held h ht

lemma recs_insert (v) :
    recs c a (insert v s) = (c.D.record (a.site v) id : State _ X) ⊔ recs c a s := by
  rw [recs,recs,← Finset.sup_eq_iSup,← Finset.sup_eq_iSup,Finset.sup_insert]

lemma recs_price [Nonempty X] (hs : s.Nonempty) :
    (recs c a s : State _ X).val.price = (meanWidth s * Real.log (Nat.card X) : ℝ) := by
  have e : (recs c a s : State _ X) = c.D.records (s.image a.site) id := by
    unfold recs
    change _ = (s.image a.site).sup (fun x => c.D.record x id)
    rw [Finset.sup_image,Finset.sup_eq_iSup]
    rfl
  rw [e,c.D.price_records_id _ (hs.image _),c.bookLaw.width_apt]

variable [Nontrivial N] [VerticalSystem]

lemma g_le_profile [ProfileAPI] [Nonempty X] (h : recs c a s ≤ z) (ht : axis t ∈ s)
    {r : Reading p X} (hr : r.Valid) (q) :
    ENNReal.ofReal (g s t q) ≤ (c.spectrum z).profile a t id r q := by
  obtain ⟨v,hv,e⟩ := g_attain ⟨_,ht⟩ t q
  rw [e]
  exact ((c.spectrum z).baseline (held_center h ht)
    (by rw [atTime_sub]; exact held h hv) q).le_depth hr

namespace Pattern

lemma state_mono (h : P ≤ Q) : P.state b c a ≤ Q.state b c a :=
  sup_le_sup (recs_mono h.1) (iSup_mono fun _ => iSup_le fun hl =>
    le_iSup_of_le (h.2 hl) le_rfl)

lemma recs_le : recs c a P.sites ≤ P.state b c a :=
  le_sup_left

lemma test_le {l} (hl : l ∈ P.rows) : l.test b c a ≤ P.state b c a :=
  le_trans (le_iSup₂_of_le l hl le_rfl) le_sup_right

end Pattern

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
