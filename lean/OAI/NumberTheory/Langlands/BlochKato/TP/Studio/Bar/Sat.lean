module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Split

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

section
variable {D L : Type} [AddCommGroup D] [SemilatticeInf L]

/-- Contact meet at all twists. -/
def Meet (f : D → L) (a b : D) : Prop := ∀ d, f (d+a) ⊓ f (d+b) ≤ f d

variable {f : D → L} {a b : D}

lemma Meet.symm (h : Meet f a b) : Meet f b a := by
  intro d; rw [inf_comm]; exact h d

variable [PartialOrder D] [IsOrderedAddMonoid D]

lemma Meet.shrink (h : Meet f a b) (mono : Monotone f) {u v : D}
    (hu : u ≤ a) (hv : v ≤ b) : Meet f u v :=
  fun _ => (inf_le_inf (mono (by gcongr)) (mono (by gcongr))).trans (h _)

lemma Meet.eq (h : Meet f a b) (mono : Monotone f) (ha : 0 ≤ a) (hb : 0 ≤ b) (d : D) :
    f d = f (d+a) ⊓ f (d+b) :=
  le_antisymm (le_inf (mono (le_add_of_nonneg_right ha)) (mono (le_add_of_nonneg_right hb))) (h d)

end

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

section
omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B]

lemma sat_le {d e : D} (de : d ≤ e) (he : t.High e) : t.sat X d ≤ X e :=
  iInf_le_of_le e (iInf_le_of_le he (iInf_le _ de))

lemma le_sat {d : D} {Z : Submodule R E}
    (h : ∀ e, d ≤ e → t.High e → Z ≤ X e) : Z ≤ t.sat X d :=
  le_iInf fun e => le_iInf fun he => le_iInf fun de => h e de he

lemma sat_mono : Monotone (t.sat X) :=
  fun _ _ de => le_sat fun _ eu hu => sat_le (de.trans eu) hu

lemma mem_sat {d : D} {x : E} :
    x ∈ t.sat X d ↔ ∀ e, t.High e → d ≤ e → x ∈ X e := by
  simp [sat, Submodule.mem_iInf]

lemma Seed.sat_eq (h : t.Seed X) {d : D} (hd : t.High d) : t.sat X d = X d :=
  le_antisymm (sat_le le_rfl hd) (le_sat fun _ de he => h.mono hd he de)

end

namespace Seed

lemma sat_meet (h : t.Seed X) {a b : D} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (na : t.Null a) (nb : t.Null b) (k : t.Touch X a b) : Meet (t.sat X) a b := by
  intro d
  refine le_sat fun e de he => le_trans (inf_le_inf ?_ ?_) (k e he)
  · exact sat_le (add_le_add de le_rfl) (he.add h.ok ha na)
  · exact sat_le (add_le_add de le_rfl) (he.add h.ok hb nb)

lemma sat_mark_meet (h : t.Seed X) (i : ℕ) {a b : P} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ⊓ b = 0) : Meet (t.sat X) (mark i a) (mark i b) :=
  h.sat_meet (mark_nonneg.mpr ha) (mark_nonneg.mpr hb) (t.null_mark _ _) (t.null_mark _ _)
    (h.unary i ha hb hab)

lemma sat_mark (h : t.Seed X) (i : ℕ) {a b : P} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ⊓ b = 0) (d : D) :
    t.sat X d = t.sat X (d + mark i a) ⊓ t.sat X (d + mark i b) :=
  (h.sat_mark_meet i ha hb hab).eq sat_mono (mark_nonneg.mpr ha) (mark_nonneg.mpr hb) d

lemma sat_stitch_meet (h : t.Seed X) (r : Pair) {p q} (pq : t.Arms p q) :
    Meet (t.sat X) (stitch r p) (stitch r q) :=
  h.sat_meet (stitch_nonneg.mpr pq.lp) (stitch_nonneg.mpr pq.lq)
    ((t.null_stitch ..).mpr pq.np) ((t.null_stitch ..).mpr pq.nq) (h.arms r pq)

lemma sat_stitch (h : t.Seed X) (r : Pair) {p q u v} (pq : t.Arms p q)
    (hu : 0 ≤ u) (up : u ≤ p) (hv : 0 ≤ v) (vq : v ≤ q) (d : D) :
    t.sat X d = t.sat X (d + stitch r u) ⊓ t.sat X (d + stitch r v) :=
  ((h.sat_stitch_meet r pq).shrink sat_mono
    (stitch_le_stitch.mpr up) (stitch_le_stitch.mpr vq)).eq sat_mono
      (stitch_nonneg.mpr hu) (stitch_nonneg.mpr hv) d

/-- A finite recipe for saturated sections. -/
lemma finite_sat (h : t.Seed X) :
    ∀ d, ∃ s : Finset D, s.Nonempty ∧ (∀ e ∈ s, d ≤ e ∧ t.High e) ∧
      t.sat X d = ⨅ e ∈ s, X e := by
  classical
  let M (d : D) := ∃ s : Finset D, s.Nonempty ∧ (∀ e ∈ s, d ≤ e ∧ t.High e) ∧
      t.sat X d = ⨅ e ∈ s, X e
  have step {d a b : D} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (eq : t.sat X d = t.sat X (d+a) ⊓ t.sat X (d+b)) : M (d+a) → M (d+b) → M d := by
    rintro ⟨s,hs,ls,es⟩ ⟨u,-,lu,eu⟩
    refine ⟨s ∪ u, hs.mono Finset.subset_union_left, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he|he
      · exact (ls e he).imp_left (le_trans (le_add_of_nonneg_right ha))
      · exact (lu e he).imp_left (le_trans (le_add_of_nonneg_right hb))
    · rw [eq, es, eu, Finset.iInf_union]
  refine h.ok.induct M ?_ ?_ ?_
  · exact fun d hd => ⟨{d}, by simp [hd,h.sat_eq hd]⟩
  · exact fun d i _ _ ha hb hab => step (mark_nonneg.mpr ha) (mark_nonneg.mpr hb)
      (h.sat_mark i ha hb hab d)
  · exact fun d r _ _ _ _ pq hu up hv vq => step (stitch_nonneg.mpr hu) (stitch_nonneg.mpr hv)
      (h.sat_stitch r pq hu up hv vq d)

end Seed

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
