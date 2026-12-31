module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.Increment
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.LocalMoves

/-! Face slide and translation with a spare row. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

variable {i : R} {Z : Zone A R}

theorem crest {F : Table Ω I} {u v : I → Signal A R} {m} {s}
    (loc : F.fmt.LocalSum m) (h : ∀ j, Crest i s (m j) (u j) (v j)) :
    w.cost F v ≤ w.cost F u := by
  let d (z : I × Mono R) := m z.1 + (-(s * z.2 i))
  have ld : (F.prod w.row).fmt.LocalSum d :=
    loc.prod (.single w.x (fun k : Mono R => -(s * k i)))
  have eq : (fun z : I × Mono R => (v z.1).coeff z.2) =
      {z | d z = 0}.indicator (fun z => (u z.1).coeff z.2) := by
    funext z
    have eq : d z = 0 ↔ s * z.2 i = m z.1 := by unfold d; constructor <;> intro <;> linarith
    simp only [(h z.1).part, Set.indicator, Set.mem_ofPred_eq,eq]
  unfold cost
  rw [eq]
  apply w.rates.face _ _ ld
  intro z ne
  exact sub_nonneg.mpr ((h _).bound _ ne)

theorem slide (hs : Z.OK S) (hi : Fresh S i) (hg : Z.good g)
    (B : Book ι) (d : Offer ι) {s k} (h : Crest i s k f g) :
    w.P (insert (g,d) (S ∪ B.taps (X i))) ≤ w.P (insert (f,d) (S ∪ B.taps (X i))) := by
  obtain ⟨I,F,u,c⟩ := w.chart hs.fin
  have c' := c.union (w.book B (X i))
  rw [(c'.insert _).eq (((hs.book B (Z.var i)).insert d hg).legal)]
  refine le_trans ?_ (c'.insert _).lower
  have z : F.fmt.LocalSum (fun _ => 0) := .const _
  refine w.crest (i := i) (s := s) ((z.prod ((w.deg_local B).mul s)).prod
    (.single (w.loc d.1) (fun n : ℕ => k * n))) ?_
  intro j
  exact ((Crest.avoid (c.avoid hi j.1.1)).mul (Crest.var.pow _)).mul (h.pow _)

private theorem saturate (hs : Z.OK S) (ht : Z.OK T)
    (h : ∀ U, S ⊆ U → ∀ a ∈ T, w.Cheap U a.1 a.2) :
    w.P (S ∪ T) ≤ w.P S := by
  have fin := ht.fin
  induction T, fin using Set.Finite.induction_on with
  | empty => rw [Set.union_empty]
  | @insert t T _ _ ih =>
    have ht' := ht.subset (Set.subset_insert t T)
    have hu := hs.union ht'
    rw [Set.union_insert]
    refine le_trans ?_ (ih ht' fun U hu a ha => h U hu a (.inr ha))
    exact (h _ Set.subset_union_left _ (.inl rfl)).free hu.fin
      (hu.insert t.2 (ht.mem (Set.mem_insert _ _))).legal

theorem sub_taps (hs : Z.OK S) (B : Book ι) (good : Z.good (f-g))
    (hf : B.taps f ⊆ S) (hg : B.taps g ⊆ S) :
    w.P (S ∪ B.taps (f-g)) ≤ w.P S := by
  apply w.saturate hs (.taps B good)
  rintro U hu _ ⟨j,rfl⟩
  exact .sub (.tap (hu (hf (B.mem _ j)))) (.tap (hu (hg (B.mem _ j))))

theorem sign (hs : Z.OK S) (hf : Z.good f) (d : Offer ι) :
    w.P (insert (f,d) S) ≤ w.P (insert (-f,d) S) := by
  have c : w.Cheap (insert (-f,d) S) f d := by
    simpa only [neg_neg] using (Cheap.tap (w := w) (Set.mem_insert (-f,d) S)).neg
  have ht := hs.insert d (Z.neg hf)
  exact le_trans (w.mono (Set.insert_subset_insert (Set.subset_insert _ _)))
    (c.free ht.fin (ht.insert d hf).legal)

theorem translate_fresh (hs : Z.OK S) (hf : Z.good f) (B : Book ι)
    (old : B.taps f ⊆ S) (hi : Fresh S i) (avoid : Avoid i f) (d : Offer ι) :
    w.P (insert (f,d) S) + w.premium B ≤ w.P S + w.premium (B.cons d) := by
  have fr : Fresh (insert (f,d) S) i := by
    rw [fresh_iff]; rintro _ (rfl|h)
    · exact avoid
    · exact fresh_iff.mp hi _ h
  rw [← w.independent (hs.insert d hf) B fr, Set.insert_union]
  refine (w.slide hs hi hf B d (Crest.low avoid)).trans ?_
  have good := Z.sub hf (Z.var i)
  refine le_trans ?_ (w.premium_bound hs _ good)
  rw [Book.cons_taps,Set.union_insert]
  let U := insert (f - X i,d) (S ∪ B.taps (f - X i))
  have hu : Z.OK U := (hs.book B good).insert d good
  have le : w.P (U ∪ B.taps (X i)) ≤ w.P U := by
    have h := w.sub_taps hu B (Z.sub hf good) (fun _ a => .inr (.inl (old a)))
      (fun _ a => .inr (.inr a))
    rwa [sub_sub_cancel] at h
  apply le_trans (w.mono ?_) le
  rintro _ (h|h|h)
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr h

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
