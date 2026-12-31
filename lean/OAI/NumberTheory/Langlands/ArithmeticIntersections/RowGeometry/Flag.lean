module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Time

/-!
# Flags and triangles

An age-duration rectangle flag `E`. Time is duration (in the dual
orientation). `E.cap D a v` is the downward-closed triangle with
equation age + duration/D ≤ v, capped at age a.

Use rectangles and caps only for nonnegative ages and durations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

structure Flag (α : Type*) [Lattice α] [OrderBot α] [Ranked α] [Flow α] where
  rect : ℝ → ℝ → α
  rate : ℝ
  mono {a b d e} : 0 ≤ a → 0 ≤ d → a ≤ b → d ≤ e → rect a d ≤ rect b e
  rank {a d} : 0 ≤ a → 0 ≤ d → rk (rect a d) = rate * a * d
  skip_short {a d e} : 0 ≤ a → 0 ≤ d → d ≤ e → skip d (rect a e) = rect a (e-d)

namespace Flag
variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]
variable (E : Flag α) {a b d e D v : ℝ} {x y : α}

lemma nonneg : 0 ≤ E.rate := by
  simpa only [E.rank zero_le_one zero_le_one, mul_one] using rk_ge (E.rect 1 1)

lemma age_zero (d0 : 0 ≤ d) : E.rect 0 d = ⊥ :=
  eq_bot (by rw [E.rank le_rfl d0]; simp)

lemma duration_zero (a0 : 0 ≤ a) : E.rect a 0 = ⊥ :=
  eq_bot (by rw [E.rank a0 le_rfl]; simp)

lemma skip_self (a0 : 0 ≤ a) (d0 : 0 ≤ d) : skip d (E.rect a d) = ⊥ := by
  rw [E.skip_short a0 d0 le_rfl, sub_self, E.duration_zero a0]

lemma skip_long (a0 : 0 ≤ a) (e0 : 0 ≤ e) (le : e ≤ d) : skip d (E.rect a e) = ⊥ :=
  killed_mono e0 le (E.skip_self a0 e0)

lemma front_short (a0 : 0 ≤ a) (d0 : 0 ≤ d) (de : d ≤ e) :
    front d (E.rect a e) = E.rect a d := by
  symm
  refine eq_of_le_of_rk_ge
    (le_front d0 (E.mono a0 d0 le_rfl de) (E.skip_self a0 d0)) ?_
  rw [rk_front d0, E.skip_short a0 d0 de, E.rank a0 (d0.trans de),
      E.rank a0 (sub_nonneg.mpr de), E.rank a0 d0]
  exact le_of_eq (by ring)

/-- Age bound for some duration. -/
def At (a : ℝ) (x : α) : Prop := 0 ≤ a ∧ ∃ d, 0 ≤ d ∧ x ≤ E.rect a d

lemma at_rect (a0 : 0 ≤ a) (d0 : 0 ≤ d) : E.At a (E.rect a d) := ⟨a0,_,d0,le_rfl⟩

namespace At
variable {E}

lemma mono (h : E.At a x) (ab : a ≤ b) : E.At b x := by
  obtain ⟨a0,d,d0,le⟩ := h
  exact ⟨a0.trans ab,d,d0,le.trans (E.mono a0 d0 ab le_rfl)⟩

lemma of_le (h : E.At a y) (xy : x ≤ y) : E.At a x := by
  obtain ⟨a0,d,d0,le⟩ := h
  exact ⟨a0,d,d0,xy.trans le⟩

lemma min (h : E.At a x) (k : E.At b x) : E.At (min a b) x := by
  rcases le_total a b with u|u
  · rwa [min_eq_left u]
  · rwa [min_eq_right u]

lemma sup (h : E.At a x) (k : E.At a y) : E.At a (x ⊔ y) := by
  obtain ⟨a0,d,d0,l⟩ := h
  obtain ⟨-,e,e0,m⟩ := k
  exact ⟨a0,max d e,d0.trans (le_max_left ..),
    sup_le (l.trans (E.mono a0 d0 le_rfl (le_max_left ..)))
           (m.trans (E.mono a0 e0 le_rfl (le_max_right ..)))⟩

lemma zero (h : E.At 0 x) : x = ⊥ := by
  obtain ⟨-,d,d0,le⟩ := h
  exact bot_unique (le.trans_eq (E.age_zero d0))

lemma front_bound (h : E.At a x) (d0 : 0 ≤ d) : front d x ≤ E.rect a d := by
  obtain ⟨a0,e,e0,le⟩ := h
  rcases le_total d e with de|ed
  · rw [← E.front_short a0 d0 de]
    exact front_mono d0 le_rfl le
  · exact (front_le d0 x).trans (le.trans (E.mono a0 e0 le_rfl ed))

lemma bound (h : E.At a x) (d0 : 0 ≤ d) (k : skip d x = ⊥) : x ≤ E.rect a d :=
  (le_front d0 le_rfl k).trans (h.front_bound d0)

lemma after (h : E.At a x) (d0 : 0 ≤ d) : E.At a (skip d x) := by
  obtain ⟨a0,e,e0,le⟩ := h
  have k := (sends d0).mono (le.trans (E.mono a0 e0 le_rfl (le_add_of_nonneg_right d0)))
  rw [E.skip_short a0 d0 (le_add_of_nonneg_left e0), add_sub_cancel_right] at k
  exact ⟨a0,_,e0,k⟩

end At

def pieces (D a v : ℝ) : Set α :=
  {x | ∃ b d, 0 ≤ b ∧ 0 ≤ d ∧ b ≤ a ∧ d ≤ D * (v-b) ∧ E.rect b d = x}

def cap (D a v : ℝ) : α := Classical.epsilon (IsLUB (E.pieces D a v))

lemma lub (pos : 0 < D) (a v) : IsLUB (E.pieces D a v) (E.cap D a v) := by
  apply Classical.epsilon_spec
  rcases (E.pieces D a v).eq_empty_or_nonempty with h|h
  · rw [h]; exact ⟨⊥,isLUB_empty⟩
  refine Ranked.exists_isLUB _ h ⟨E.rect a (D*v), ?_⟩
  rintro _ ⟨b,d,b0,d0,ba,le,rfl⟩
  exact E.mono b0 d0 ba (le.trans (mul_le_mul_of_nonneg_left (sub_le_self v b0) pos.le))

lemma into (pos : 0 < D) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (ba : b ≤ a) (le : d ≤ D * (v-b)) :
    E.rect b d ≤ E.cap D a v :=
  (E.lub pos a v).1 ⟨b,d,b0,d0,ba,le,rfl⟩

lemma cap_le (pos : 0 < D)
    (h : ∀ b d, 0 ≤ b → 0 ≤ d → b ≤ a → b ≤ v → d ≤ D * (v-b) → E.rect b d ≤ x) :
    E.cap D a v ≤ x := by
  apply (E.lub pos a v).2
  rintro _ ⟨b,d,b0,d0,ba,le,rfl⟩
  exact h b d b0 d0 ba
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right (d0.trans le) pos)) le

lemma map_cap_le {β : Type*} [Lattice β] [OrderBot β] [Ranked β]
    (pos : 0 < D) {f : α → β} (hf : Sends f) {z : β}
    (h : ∀ b d, 0 ≤ b → 0 ≤ d → b ≤ a → b ≤ v → d ≤ D * (v-b) → f (E.rect b d) ≤ z) :
    f (E.cap D a v) ≤ z := by
  apply hf.le_lub (E.lub pos a v)
  rintro _ ⟨b,d,b0,d0,ba,le,rfl⟩
  exact h b d b0 d0 ba
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right (d0.trans le) pos)) le

lemma cap_mono {D' v'} (pos : 0 < D) (den : D ≤ D') (age : a ≤ b) (level : v ≤ v') :
    E.cap D a v ≤ E.cap D' b v' :=
  E.cap_le pos fun x _ x0 d0 xa xv le =>
    E.into (pos.trans_le den) x0 d0 (xa.trans age)
      (le.trans (mul_le_mul den (by gcongr) (sub_nonneg.mpr xv) (pos.trans_le den).le))

lemma at_cap (pos : 0 < D) (a0 : 0 ≤ a) (v) : E.At a (E.cap D a v) :=
  ⟨a0,max (D*v) 0, le_max_right .., E.cap_le pos fun _ _ b0 d0 ba _ le =>
    E.mono b0 d0 ba ((le.trans (mul_le_mul_of_nonneg_left
      (sub_le_self v b0) pos.le)).trans (le_max_left ..))⟩

lemma skip_cap (pos : 0 < D) (a v) {s} (s0 : 0 ≤ s) :
    skip (D * s) (E.cap D a v) = E.cap D a (v-s) := by
  have e0 := mul_nonneg pos.le s0
  apply le_antisymm
  · refine E.map_cap_le pos (sends e0) fun b d b0 d0 ba bv le => ?_
    rcases le_total d (D*s) with de|ed
    · rw [E.skip_long b0 d0 de]
      exact bot_le
    · rw [E.skip_short b0 e0 ed]
      exact E.into pos b0 (sub_nonneg.mpr ed) ba (by linarith)
  · refine E.cap_le pos fun b d b0 d0 ba _ le => ?_
    have inc : E.rect b (d+D*s) ≤ E.cap D a v :=
      E.into pos b0 (add_nonneg d0 e0) ba (by linarith)
    have h := (sends e0).mono inc
    rwa [E.skip_short b0 e0 (le_add_of_nonneg_left d0), add_sub_cancel_right] at h

def tri (D v : ℝ) : α := E.cap D v v

lemma cap_tri (pos : 0 < D) (a v) : E.cap D a v ≤ E.tri D v :=
  E.cap_le pos fun _ _ b0 d0 _ bv => E.into pos b0 d0 bv

lemma into_tri (pos : 0 < D) (a0 : 0 ≤ a) (d0 : 0 ≤ d) (le : d ≤ D * (v-a)) :
    E.rect a d ≤ E.tri D v :=
  (E.into pos a0 d0 le_rfl le).trans (E.cap_tri pos ..)

lemma tri_mono {D' v'} (pos : 0 < D) (den : D ≤ D') (level : v ≤ v') :
    E.tri D v ≤ E.tri D' v' :=
  E.cap_mono pos den level level

lemma at_tri (pos : 0 < D) (v0 : 0 ≤ v) : E.At v (E.tri D v) :=
  E.at_cap pos v0 v

lemma tri_nonpos (pos : 0 < D) (v0 : v ≤ 0) : E.tri D v = ⊥ :=
  bot_unique ((E.tri_mono pos le_rfl v0).trans_eq (E.at_tri pos le_rfl).zero)

lemma cap_nonpos (pos : 0 < D) (a) (v0 : v ≤ 0) : E.cap D a v = ⊥ :=
  bot_unique ((E.cap_tri pos ..).trans_eq (E.tri_nonpos pos v0))

lemma killed_cap (pos : 0 < D) (a) (v0 : 0 ≤ v) : skip (D*v) (E.cap D a v) = ⊥ := by
  rw [E.skip_cap pos _ _ v0, sub_self, E.cap_nonpos pos a le_rfl]

lemma skip_tri (pos : 0 < D) (v) {s} (s0 : 0 ≤ s) :
    skip (D * s) (E.tri D v) = E.tri D (v-s) := by
  rw [tri,E.skip_cap pos _ _ s0]
  exact le_antisymm (E.cap_tri pos ..) (E.cap_mono pos le_rfl (sub_le_self v s0) le_rfl)

end Flag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
