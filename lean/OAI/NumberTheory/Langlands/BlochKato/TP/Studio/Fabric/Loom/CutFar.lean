module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Detection on unpaid axes

On a legal route's slot, at fixed twist, sections inject when cutting
by any mark of sufficiently high cost on one unpaid axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B]
  {R : Type} [Ring R] {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}

lemma Loom.route_head (h : F.Loom t a) {l : Route P S} {c} (hl : (l.cons c).Legal a) :
    F.Monic l.cuts c.val := by
  by_cases hc : c.val = 0
  · rw [hc, F.monic_iff le_rfl]; simp
  exact (show F.Reg (insert c.val l.cuts) from h.reg hl.forest).monic
    (Job.notMem_cuts hc hl.2.1)

lemma Loom.route_mark (h : F.Loom t a) {l : Route P S} (hl : l.Legal a)
    {i : ℕ} (hi : i ∉ l.pay) {p : P} (hp : 0 ≤ p) :
    F.Monic l.cuts (mark i p) := by
  by_cases hc : mark (S := S) i p = 0
  · rw [hc, F.monic_iff le_rfl]; simp
  exact (h.reg (hl.forest_insert_mark hi hp)).monic (Route.notMem_mark hi hc)

/-- Detection bound at a fixed twist. -/
lemma Loom.cut_far [IsOrderedAddMonoid B] (h : F.Loom t a) (hb : F.Bounds t a)
    {l : Route P S} (hl : l.Legal a) {i : ℕ} (hi : i ∉ l.pay) (d : Twist P S) :
    ∃ b : B, ∀ ⦃p : P⦄, 0 ≤ p → b ≤ t.pole p →
      Function.Injective ((F.cut l.cuts (mark i p) d).H 0) := by
  obtain ⟨σ,hσ⟩ := h.ok.pays ({i} ∪ (l.pay : Set ℕ)) d.2
  obtain ⟨r,hr⟩ := hb.threshold hl d.2 (fun j => t.due σ j + t.w d j)
  refine ⟨t.due σ i + r i + t.w d i, fun p hp hp' => ?_⟩
  have vanish : (F.slot l.cuts (d - mark i p)).Van 0 := by
    refine hr.lower (by simp) {i} (by simp [hi]) (σ := σ) (by simpa) ?_ ?_ 0 (by simp)
    · intro j hj
      simp [t.w_sub, (ne_of_mem_of_not_mem hj hi).symm]
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      rw [t.w_sub, t.shift_mark, Finsupp.single_eq_same,
        sub_le_iff_le_add, le_neg_add_iff_add_le]
      exact hp'
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (((h.route_mark hl hi hp).short d).exact_H 0 x).mp hx
  rw [vanish.elim y 0, map_zero]

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
