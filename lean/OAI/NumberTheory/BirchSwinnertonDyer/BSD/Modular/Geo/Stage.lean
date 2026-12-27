module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.LevelAPI

/-!
# Levels for geometry at a finite place

`Stage q` fixes a sufficiently deep principal level away from `q`.
The levels `G`, `I`, `F` are respectively spherical, upper Iwahori, and
first principal congruence level at `q`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

/-- A sufficiently marked auxiliary level away from `q`. -/
structure Stage (q : Nat.Primes) where
  N : ℕ
  pos : 0 < N
  cop : ¬ q.val ∣ N
  four : q.val ≠ 2 → 4 ∣ N
  five : q.val = 2 → 5 ∣ N

namespace Stage

variable {q : Nat.Primes} (s : Stage q)

instance : NeZero s.N := ⟨s.pos.ne'⟩

def G : Level := Level.principal s.N
def I : Level := s.G.update q (iw q)
def F : Level := Level.principal (s.N * q.val)

instance : s.G.compact.Normal := inferInstanceAs (Level.principal s.N).compact.Normal
instance : s.F.compact.Normal := inferInstanceAs (Level.principal (s.N * q.val)).compact.Normal

@[simp] lemma G_self : s.G q = ⊤ := Level.principal_at s.cop
@[simp] lemma I_self : s.I q = iw q := Level.update_self ..
@[simp] lemma I_ne {r : Nat.Primes} (h : r ≠ q) : s.I r = s.G r := Level.update_ne _ _ h

@[simp] lemma F_self : s.F q = LocalLevel.ball q 1 := by
  unfold F
  rw [Level.principal_apply, Nat.factorization_mul s.pos.ne' (NeZero.ne _),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd s.cop, zero_add,
    q.prop.factorization_self]

@[simp] lemma F_ne {r : Nat.Primes} (h : r ≠ q) : s.F r = s.G r := by
  have hn : ¬ r.val ∣ q.val := fun d =>
    h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.prop q.prop).mp d))
  unfold G F
  rw [Level.principal_apply, Level.principal_apply, Nat.factorization_mul s.pos.ne' (NeZero.ne _),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]

lemma F_update : s.F = s.G.update q (LocalLevel.ball q 1) := by
  refine Level.ext fun r => ?_
  rcases eq_or_ne r q with rfl|h <;> simp [*]

lemma IG : s.I ≤ s.G := by
  intro r
  rcases eq_or_ne r q with rfl|h <;> simp [*]

lemma FI : s.F ≤ s.I := by
  rw [s.F_update]
  exact Level.update_mono le_rfl (LocalLevel.ball_le_borel 1)

lemma FG : s.F ≤ s.G := s.FI.trans s.IG

lemma normalG (k : Khat) : includeG k ∈ Subgroup.normalizer s.G.sub :=
  s.G.top_le_normalizer (by rw [Level.sub_top]; exact ⟨_,rfl⟩)

lemma normalF (k : Khat) : includeG k ∈ Subgroup.normalizer s.F.sub :=
  s.F.top_le_normalizer (by rw [Level.sub_top]; exact ⟨_,rfl⟩)

lemma normalI (k : Khat) (h : k q = 1) : includeG k ∈ Subgroup.normalizer s.I.sub :=
  Level.mem_normalizer_update (s.normalG k) (iw q) (by simp [h])

lemma exists_dvd {m : ℕ} (hm : ¬ q.val ∣ m) : ∃ s : Stage q, m ∣ s.N := by
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))
  by_cases h2 : q.val = 2
  · have h : ¬ q.val ∣ 5 * m := by
      simpa [q.prop.dvd_mul, hm] using (show ¬ q.val ∣ 5 by rw [h2]; decide)
    exact ⟨⟨5*m, by positivity, h, fun h => (h h2).elim, fun _ => dvd_mul_right ..⟩, dvd_mul_left ..⟩
  · have h4 : ¬ q.val ∣ 4 := by
      rw [show 4=2*2 from rfl, q.prop.dvd_mul, Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
      simp [h2]
    have h : ¬ q.val ∣ 4*m := by rw [q.prop.dvd_mul]; simp [h4, hm]
    exact ⟨⟨4*m, by positivity, h, fun _ => dvd_mul_right .., fun h => (h2 h).elim⟩, dvd_mul_left ..⟩

lemma cofinal {U : Level} (h : U q = ⊤) : ∃ s : Stage q, s.G ≤ U := by
  obtain ⟨m, hm, hmU⟩ := U.exists_principal_le
  obtain ⟨s, hs⟩ := exists_dvd (Nat.not_dvd_ordCompl q.prop hm)
  refine ⟨s, (Level.principal_le s.pos.ne' hs).trans fun r => ?_⟩
  rcases eq_or_ne r q with rfl|hr
  · simp [h]
  · have hn : r.val ≠ q.val := fun e => hr (Subtype.ext e)
    simpa [Level.principal_apply, Nat.factorization_ordCompl, hn] using hmU r

end Stage

/-- A level with a full marking. We restrict our Kummer dictionary to
these levels so there's no orbifold ramification. -/
def Marked (U : Level) : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ U ≤ Level.principal N

lemma Marked.mono {U V : Level} (h : Marked U) (le : V ≤ U) : Marked V := by
  obtain ⟨N, hN, hU⟩ := h
  exact ⟨N, hN, le.trans hU⟩

lemma marked_principal {N : ℕ} (h : 2 ≤ N) : Marked (Level.principal N) :=
  ⟨N, h, le_rfl⟩

lemma marked_cofinal (U : Level) : ∃ V ≤ U, Marked V :=
  ⟨U ⊓ Level.principal 2, inf_le_left, (marked_principal le_rfl).mono inf_le_right⟩

namespace Stage

variable {q : Nat.Primes} (s : Stage q)

lemma markedG : Marked s.G := by
  apply marked_principal
  by_cases h : q.val = 2
  · exact (by decide : 2 ≤ 5).trans (Nat.le_of_dvd s.pos (s.five h))
  · exact (by decide : 2 ≤ 4).trans (Nat.le_of_dvd s.pos (s.four h))

lemma markedI : Marked s.I := s.markedG.mono s.IG
lemma markedF : Marked s.F := s.markedG.mono s.FG

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage
