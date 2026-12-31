module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bunch

/-!
# Raft threshold from bare frame bounds

For any cut forest using only root and payers, and not paying
root, we get raft depth estimates directly from threshold theory;
the rug can be bumped on all these axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


variable {R : Type} [Ring R]
  {F : Fabric R (Paint K)} {t : Bed (Pole K) (Seam K) ℝ}

/-- Allows beds bumped on the active axes. -/
lemma salt (loom : F.Loom t (shortRoad K)) (bounds : F.Bounds t (shortRoad K))
    (pole : ∀ p, t.pole p = Pole.width p)
    {i L k} (root : i ∉ L) (arbor : Arbor k L (insert i L))
    (con : ∀ j ∉ insert i L, t.rug j ≤ t.b j) :
    ∃ T, Raft.Bounds (U := Hold F k i) T := by
  obtain ⟨l,hl,rfl,rfl,used⟩ := arbor
  let M j := t.rug j + |t.b j|
  obtain ⟨r,th⟩ := bounds.threshold hl 0 M
  have rect (d) : (-drip K i d).2 = 0 := neg_zero
  have pays (d U) : t.Pays U (-drip K i d).2 0 := by
    rw [rect]
    exact ⟨le_rfl,fun _ _ => loom.ok.free⟩
  have w (d j) : t.w (-drip K i d) j = t.b j - if i = j then charge d else 0 := by
    change t.w (-mark i (Pole.pin K (jet d))) j = _
    simp [Bed.w, Finsupp.single_apply, pole, sub_eq_add_neg]
  have ne j (hj : j ∈ l.pay) : i ≠ j := (ne_of_mem_of_not_mem hj root).symm
  refine ⟨M i + r i, fun d hd => ?_, fun d hd => ?_⟩
  · have van : (Hold F l.cuts i d).Van 0 := by
      refine th.lower (rect d) {i} (by simpa) (pays _ _) ?_ ?_ 0 (by simp)
      · intro j hj
        simpa [M, w, ne j hj, Bed.due_zero] using le_abs_self (t.b j)
      · rintro j hj
        obtain rfl : i = j := by simpa [eq_comm] using hj
        rw [w, ite_eq_left rfl, Bed.due_zero]
        unfold M at hd
        linarith [le_abs_self (t.b i)]
    apply le_bot_iff.mp
    intro x hx
    exact congrArg Subtype.val ((loom.pos.slot _ _).cycle_zero van ⟨x,hx⟩)
  · refine th.upper (rect d) ∅ (pays _ _) ?_ ?_ 1 (by simp)
    · intro j hj
      simpa [M, w, ne j hj, Bed.due_zero, sub_eq_add_neg] using neg_le_abs (t.b j)
    intro j _ hj
    rw [w, Bed.due_zero]
    split
    · subst j
      unfold M at hd
      linarith [neg_le_abs (t.b i)]
    · rename_i n
      have nj : j ∉ insert i l.pay := by simp [Ne.symm n,hj]
      rw [th.support _ (fun u => nj (used u)), add_zero, sub_zero]
      exact con _ nj

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
