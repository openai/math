module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Split

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Filter

/-- Sign of the temperature test. -/
inductive Temp where
| cold | hot

/-- Score against bills (`cold`: negative width). -/
def Temp.score {A : Type} [Neg A] : Temp → A → A
| .cold => fun a => -a
| .hot => fun a => a

/-- Favorable motion for temperature. -/
def Temp.bonus {A : Type} [AddCommGroup A] : Temp → A → A → A
| .cold => (· - ·)
| .hot => (· + ·)

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]

variable (t : Bar P S B) (g : t.Wind) (z : Temp)
local notation "D" => Twist P S

def score (d : D) (i : ℕ) := z.score (t.bed.w d i)

/-- Raw test: pay all bills. -/
def Raw (U : Set ℕ) (d : D) : Prop :=
  ∃ σ, t.bed.Pays Set.univ d.2 σ ∧ ∀ i ∈ U, t.bed.due σ i ≤ t.score z d i

def Temp.test (t : Bar P S B) : Temp → Set ℕ → D → Prop
| .cold => t.bed.Cold
| .hot => t.bed.Hot

section
omit [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

omit [Lattice B] [IsOrderedAddMonoid B] in
lemma score_bonus (d c : D) (i : ℕ) :
    t.score z (z.bonus d c) i = t.score z d i + t.bed.shift c i := by
  cases z <;> simp [score, Temp.bonus, Temp.score, Bed.w_add,
    sub_eq_add_neg, add_comm]

lemma test_iff (U : Set ℕ) (d : D) :
    z.test t U d ↔ ∃ σ, t.bed.Pays U d.2 σ ∧ ∀ i ∈ U, t.bed.due σ i ≤ t.score z d i := by
  cases z
  · simp [Temp.test, Bed.Cold, score, Temp.score, le_neg]
  · exact Iff.rfl

end

section
variable {t z}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

lemma Raw.scores_nonneg {U : Set ℕ} {d : D} (h : t.Raw z U d) (ok : t.OK)
    {i : ℕ} (hi : i ∈ U) : 0 ≤ t.score z d i := by
  obtain ⟨σ,pay,w⟩ := h
  refine le_trans ?_ (w i hi)
  simpa [Bed.due, ok.rug] using Bills.total_nonneg pay.1 i

/-- Buy an arm switch; moving to a null seam releases its cost. -/
lemma Raw.buy {U : Set ℕ} {d : D} (h : t.Raw z U d) (ok : t.OK) (r : Pair) :
    ∃ p q u v, t.Arms p q ∧ t.Piece (d.2 r) p u ∧ t.Piece (d.2 r) q v ∧
      ∀ e, t.Older d r e →
        (∀ i, t.score z d i ≤ t.score z e i + t.bed.shift (stitch r (p+q)) i) →
        t.Raw z U e := by
  obtain ⟨σ,pay,w⟩ := h
  obtain ⟨p,q,u,v,pq,hu,hv,m⟩ := ok.exchange (pay.1 r) (pay.2 r (by simp))
  refine ⟨p,q,u,v,pq,hu,hv, fun e old we => ⟨σ.erase r, ⟨?_,?_⟩, ?_⟩⟩
  · intro s
    by_cases hs : s = r
    · simp [hs]
    · simpa [hs] using pay.1 s
  · intro s ins
    by_cases hs : s = r
    · rw [hs,Finsupp.erase_same]
      exact ok.gratis old.1
    · rw [Finsupp.erase_ne hs, old.2 s hs]
      exact pay.2 s ins
  · intro i hi
    apply le_of_add_le_add_right
    refine le_trans ?_ ((w i hi).trans (we i))
    simp only [Bed.due, ok.rug, zero_add]
    have k : σ.erase r + Finsupp.single r (t.bed.charges (p+q)) ≤ σ := by
      rw [← Finsupp.update_eq_erase_add_single]
      intro s
      by_cases hs : s = r
      · simpa [hs] using m
      · simp [hs, Finsupp.update_apply]
    simpa using Bills.total_mono k i

end

variable {t}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
  [PartialOrder S] [Turn S] [IsOrderedAddMonoid B] in
lemma Wind.cheap (U : Set ℕ) (r : Pair) (hr : r ∉ Pair.within U) (x : S) :
    ∃ i, ∃ᶠ ε in g.tiny, 0 ≤ ε ∧ ε ≤ g.cap ∧
      ∃ b, 0 ≤ b ∧ t.bed.ask x b ∧ ∀ k ∈ U,
        Bills.total (Finsupp.single r b) k ≤ Finsupp.single i ε k := by
  by_cases hj : r.j ∈ U
  · have hi : r.i ∉ U := fun h => hr ⟨h,hj⟩
    refine ⟨r.j,(g.right x).mono ?_⟩
    rintro ε ⟨hc,b,b0,ax,le⟩
    refine ⟨b0.2.trans le,hc,b,b0,ax, fun k hk => ?_⟩
    have ki : k ≠ r.i := by rintro rfl; contradiction
    by_cases kj : k = r.j
    · simpa [kj,r.ne.symm]
    · simp [ki,kj]
  · refine ⟨r.i,(g.left x).mono ?_⟩
    rintro ε ⟨hc,b,b0,ax,le⟩
    refine ⟨b0.1.trans le,hc,b,b0,ax, fun k hk => ?_⟩
    have kj : k ≠ r.j := by rintro rfl; contradiction
    by_cases ki : k = r.i
    · simpa [ki,r.ne]
    · simp [ki,kj]

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
/-- Remove bills outside the counting set by buying each in turn cheaply on its
inside endpoint, moving width slightly each time. -/
lemma Wind.slack (ok : t.OK) (U : Set ℕ) (M : D → Prop)
    (done : ∀ d, t.Raw z U d → M d)
    (stable : ∀ d i, ∀ᶠ ε in g.tiny, ε ≤ g.cap → ∀ p : P, 0 ≤ p → t.bed.pole p ≤ ε →
      M (z.bonus d (mark i p)) → M d) :
    ∀ d, z.test t U d → M d := by
  suffices H : ∀ s : Finset Pair, ∀ (d : D) (σ : Bills B), 0 ≤ σ →
      (∀ r, ¬t.bed.ask (d.2 r) (σ r) → r ∈ s ∧ r ∉ Pair.within U) →
      (∀ i ∈ U, t.bed.due σ i ≤ t.score z d i) → M d by
    intro d h
    obtain ⟨σ,pay,w⟩ := (t.test_iff z U d).mp h
    refine H (d.2.support ∪ σ.support) d σ pay.1 (fun r h => ⟨?_, fun k => h (pay.2 r k)⟩) w
    contrapose! h
    simp at h
    simpa [h.1,h.2] using ok.bed.free
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro d σ hσ hr w
    simp at hr
    exact done d ⟨σ, ⟨hσ,fun r _ => hr r⟩, w⟩
  | @insert r s _ ih =>
    intro d σ hσ hr w
    have k (r') (ne : r' ≠ r) : ¬t.bed.ask (d.2 r') (σ r') → _ :=
      fun h => (hr r' h).imp_left fun hr' => (Finset.mem_insert.mp hr').resolve_left ne
    by_cases ask : t.bed.ask (d.2 r) (σ r)
    · refine ih d σ hσ (fun r' h => k r' ?_ h) w
      rintro rfl; exact h ask
    obtain ⟨i,hi⟩ := g.cheap U r (hr r ask).2 (d.2 r)
    obtain ⟨ε,⟨ε0,cap,b,b0,ba,bw⟩,st⟩ := (hi.and_eventually (stable d i)).exists
    obtain ⟨p,_,p0,-,-,mp,-⟩ := ok.bed.split ε0
    apply st cap p p0 mp.le
    refine ih _ (σ.update r b) ?_ ?_ ?_
    · intro r'
      rw [Finsupp.update_apply]
      split
      · exact b0
      · exact hσ r'
    · have he : (z.bonus d (mark i p)).2 = d.2 := by cases z <;> simp [Temp.bonus]
      rw [he]
      intro r'
      rw [Finsupp.update_apply]
      by_cases ne : r' = r
      · simp [ne,ba]
      · simpa [ne] using k r' ne
    intro j hj
    rw [score_bonus,Bed.shift_mark,mp]
    refine le_trans ?_ (add_le_add (w j hj) (bw j hj))
    simp only [Bed.due, ok.rug, zero_add]
    rw [Finsupp.update_eq_erase_add_single,map_add,Finsupp.add_apply]
    refine add_le_add (Bills.total_mono ?_ j) le_rfl
    intro r'
    by_cases eq : r' = r
    · simpa [eq] using hσ r
    · simp [eq]

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
