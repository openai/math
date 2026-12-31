module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Waiving a cut once its paying guard is waived
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio Function
variable {R : Type} [Ring R] {D : Type} [AddCommGroup D] [PartialOrder D]
  [IsOrderedAddMonoid D] {F G : Fabric R D} {J K : Set D} {a b : D}

lemma waive_relay {f : F.Op F J (b-a)}
    (nn : 0 ≤ a) (h : f.Relay b) (w : F.Waive J b) :
    F.Waive J a := by
  obtain ⟨g,hg⟩ := (w.pay_bij (r := -a) (s := b-a)
    (by simpa [sub_eq_add_neg] using w.nonneg)
    (by simp [sub_eq_add_neg, add_comm])).2 f
  change g.pay _ = f at hg
  subst f
  have r : g.Relay 0 := by
    refine ⟨le_rfl, neg_nonpos.mpr nn, ?_⟩
    apply (w.pay_bij w.nonneg (zero_add _).symm.le).1
    exact h.pay
  exact r.waive nn le_rfl

lemma waive_via (m : F.Monic J a) (g : F.Guard (insert a J) b)
    (cov : F.Covers J K) (w : F.Waive K b) :
    F.Waive K a :=
  waive_relay m.nonneg ((m.relay_ok g).restrict cov) w

lemma waive_disjoint (g : F.Guard J b) (d : F.CRT a b) :
    F.Waive J a :=
  d.waive.restrict (.singleton g)

omit [IsOrderedAddMonoid D] in
lemma covers_insert (g : F.Guard J a) : F.Covers (insert a J) J := by
  apply Fabric.Covers.ofGuards
  rintro c (rfl | m) nn
  · exact g
  · exact F.guard_mem m nn

lemma eq_via_guard (g : G.Guard J a) {f h : F.Op G J b}
    (eq : f.cut (Set.subset_insert a J) = h.cut (Set.subset_insert a J)) : f = h := by
  simpa [Fabric.Op.cut] using congrArg (fun w => w.restrict (covers_insert g)) eq

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
