module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Filter

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

/-- Stability along a filter of small shifts propagates from sufficiently high
twists to all twists. -/
lemma Seed.still (s : t.Seed X) (f : Filter B) (Q : B → D → Prop)
    (L : Finset ℕ) (c : B)
    (high : ∀ d, t.High d → (∀ i ∈ L, c ≤ t.bed.w d i) →
      ∀ᶠ ε in f, ∀ v, Q ε v →
        t.sat X (d+v) = t.sat X d ∧ t.sat X (d-v) = t.sat X d) :
    ∀ d, ∀ᶠ ε in f, ∀ v, Q ε v →
      t.sat X (d+v) = t.sat X d ∧ t.sat X (d-v) = t.sat X d := by
  let M (d) := ∀ᶠ ε in f, ∀ v, Q ε v →
    t.sat X (d+v) = t.sat X d ∧ t.sat X (d-v) = t.sat X d
  have fold (d a b) (meet : ∀ d, t.sat X d = t.sat X (d+a) ⊓ t.sat X (d+b))
      (h : M (d+a)) (k : M (d+b)) : M d := by
    filter_upwards [h,k] with ε h k v hv
    obtain ⟨ha,ha'⟩ := h v hv
    obtain ⟨hb,hb'⟩ := k v hv
    constructor
    · rw [meet (d+v),meet d,add_right_comm d v a,add_right_comm d v b,ha,hb]
    · rw [meet (d-v),meet d,sub_add_eq_add_sub d v a,sub_add_eq_add_sub d v b,ha',hb']
  refine s.ok.induct M ?_ ?_ ?_
  · intro d hd
    refine s.ok.bed.liftWide M ?_ d L (fun _ => c ⊔ 0) ?_ ?_
    · exact fun d i _ _ ha hb e h k _ => fold d _ _ (s.sat_mark i ha hb e) h k
    · exact L.finite_toSet.subset fun _ h => h.1
    intro y hy out wid
    refine high y ⟨fun i => hy.symm ▸ hd.1 i,fun i => ?_⟩ (fun i hi => le_sup_left.trans (wid i hi))
    by_cases hi : i ∈ L
    · exact le_sup_right.trans (wid i hi)
    · rw [out i hi]; exact hd.2 i
  · exact fun d i _ _ ha hb e => fold d _ _ (s.sat_mark i ha hb e)
  · exact fun d r _ _ _ _ pq ha ap hb bq => fold d _ _ (s.sat_stitch r pq ha ap hb bq)

lemma Fueled.still {g : t.Wind} (s : t.Fueled X g) (d : D) (i : ℕ) :
    ∀ᶠ ε in g.tiny, ε ≤ g.cap → ∀ a, 0 ≤ a → t.bed.pole a ≤ ε →
      t.sat X (d + mark i a) = t.sat X d ∧ t.sat X (d - mark i a) = t.sat X d := by
  let Q (ε) (v : D) := ε ≤ g.cap ∧ ∃ a, 0 ≤ a ∧ t.bed.pole a ≤ ε ∧ v = mark i a
  refine (s.toSeed.still g.tiny Q {i} g.cap ?_ d).mono
    (fun ε h cap a ha l => h _ ⟨cap,a,ha,l,rfl⟩)
  intro e he hw
  filter_upwards [s.steady i e he] with ε h
  rintro _ ⟨cap,a,ha,l,rfl⟩
  have lo : t.High (e - mark i a) := by
    refine ⟨he.1.sub (t.null_mark _ _),fun j => ?_⟩
    rw [Bed.w_sub,Bed.shift_mark,sub_nonneg]
    by_cases k : j = i
    · simpa [k] using l.trans (cap.trans (hw i (by simp)))
    · simpa [k] using he.2 j
  rw [s.toSeed.sat_eq he,s.toSeed.sat_eq (he.mark s.ok ha),s.toSeed.sat_eq lo]
  exact ⟨(h a ha l).1,(h a ha l).2 lo⟩

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
