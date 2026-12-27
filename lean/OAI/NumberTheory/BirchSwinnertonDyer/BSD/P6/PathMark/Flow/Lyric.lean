module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Filtration

/-!
# Building bar frames

A Score is inductive data on the total-space DG. A Stair is the
hypotheses for advancing it one step, extracted later from the cone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open BSD.Plate

variable {X : Type} [TopologicalSpace X]

/-- Base log de Rham complex. -/
structure Scale (M : Stage X) where
  f : ℕ → M.dR.Sub
  anti : Antitone f
  mul (p q r : ℕ) (h : r ≤ p + q) : ∀ u ∈ f p, ∀ v ∈ f q, u*v ∈ f r
  adapted (p) : (f p).Adapted
  van (x) : M.dR.Deg 2 x → M.dR.Cycle x → M.dR.Boundary x

/-- Total space structure. -/
structure Beat {M : Stage X} (R : Scale M) (A : DG) where
  f : ℕ → A.Sub
  r : M.dR.Pair A A
  assoc (u v a) : r (u*v) a = r u (r v a)
  mul (p q t : ℕ) (h : t ≤ p + q) : ∀ u ∈ R.f p, ∀ v ∈ f q, r u v ∈ f t

variable {M : Stage X} {R : Scale M} {A B Z : DG}

section
variable {ι : Type} [Fintype ι] {t : Tag ι}

structure Wire.Note (W : Wire t M) (R : Scale M) (p : ℕ) where
  u : ι → M.dR
  deg (i) : M.dR.Deg 1 (u i)
  flag (i) : u i ∈ R.f (p - t.fuel i)
  dip (i) : p < t.fuel i → u i = 0
  chain (i) : M.dR.d (u i) = W.bend u i

def Wire.Flag (W : Wire t M) (R : Scale M) : Prop :=
  ∀ i j, W.w i j ∈ R.f (t.fuel i - t.fuel j)

lemma Scale.solve (R : Scale M) (p) (y) :
    ∃ x, (y = 0 → x = 0) ∧ (M.dR.Deg 2 y → M.dR.Cycle y → y ∈ R.f p →
      x ∈ R.f p ∧ M.dR.Deg 1 x ∧ M.dR.d x = y) := by
  by_cases e : y = 0
  · subst y
    exact ⟨0, fun _ => rfl, fun _ _ _ => ⟨zero_mem _, DG.deg_zero .., map_zero _⟩⟩
  simp only [e, false_implies, true_and]
  by_cases h : M.dR.Deg 2 y ∧ M.dR.Cycle y ∧ y ∈ R.f p
  · obtain ⟨x, e⟩ := (R.adapted p).lift_deg h.2.2 (R.van _ h.1 h.2.1) h.1
    exact ⟨x, fun _ _ _ => e⟩
  exact ⟨0, fun d c m => False.elim (h ⟨d, c, m⟩)⟩

def Scale.primitive (R : Scale M) (p) (y) := (R.solve p y).choose

structure Letter (R : Scale M) where
  fuel : ℕ
  x : M.dR
  deg : M.dR.Deg 1 x
  cycle : M.dR.Cycle x
  mem : x ∈ R.f fuel

def Letter.class (L : Letter R) := M.dR.cl _ L.cycle

namespace Wire

open Classical in
def Rule (t : Tag ι) (k : ι) (L : Letter R) (i : ι) (x : M.dR) :=
  x = if t.level i = t.level k then (if i = k then L.x else 0)
    else R.primitive (t.fuel k + L.fuel - t.fuel i) (M.dR.d x)

theorem Flag.note_top {W : Wire t M} (h : W.Flag R)
    (k) (top : ∀ i, t.level i ≤ t.level k)
    (L : Letter R) :
    ∃ n : W.Note R (t.fuel k + L.fuel), ∀ i, Rule t k L i (n.u i) := by
  classical
  let p := t.fuel k + L.fuel
  let P i u := u ∈ R.f (p - t.fuel i) ∧ (p < t.fuel i → u = 0) ∧ Rule t k L i u
  have step (u : ι → M.dR) (j)
      (g : ∀ i, t.level j < t.level i → M.dR.Deg 1 (u i) ∧ P i (u i))
      (d' : M.dR.Deg 2 (W.bend u j)) (c : M.dR.Cycle (W.bend u j)) :
      ∃ x, M.dR.Deg 1 x ∧ P j x ∧ M.dR.d x = W.bend u j := by
    by_cases e : t.level j = t.level k
    · have b : W.bend u j = 0 := by
        rw [bend, Finset.sum_eq_zero, neg_zero]
        intro i _
        rw [W.low i j ((top i).trans_eq e.symm), mul_zero]
      by_cases l : j = k
      · subst j
        exact ⟨L.x, L.deg, ⟨by simpa [p] using L.mem, by omega, by simp [Rule]⟩,
          L.cycle.eq.trans b.symm⟩
      exact ⟨0, DG.deg_zero .., ⟨zero_mem _, fun _ => rfl, by simp [Rule, e, l]⟩,
        (map_zero _).trans b.symm⟩
    have m : W.bend u j ∈ R.f (p - t.fuel j) := by
      refine neg_mem (sum_mem fun i _ => ?_)
      rcases le_or_gt (t.level i) (t.level j) with l|l
      · rw [W.low i j l, mul_zero]; exact zero_mem _
      exact R.mul _ _ _ (by omega) _ (DG.Sub.odd_mem _ (g i l).2.1) _ (h i j)
    have ⟨f, d', ed⟩ := (R.solve _ _).choose_spec.2 d' c m
    refine ⟨_, d', ⟨f, fun low => (R.solve _ _).choose_spec.1 ?_,
      by rw [Rule, _root_.ite_eq_right e, ed]; rfl⟩, ed⟩
    rw [bend, Finset.sum_eq_zero, neg_zero]
    intro i _
    rcases le_or_gt (t.level i) (t.level j) with l|l
    · rw [W.low i j l, mul_zero]
    rcases lt_or_ge (t.fuel i) (t.fuel j) with s|s
    · rw [W.dip i j s, mul_zero]
    rw [(g i l).2.2.1 (low.trans_le s), map_zero, zero_mul]
  obtain ⟨u, hu⟩ := W.solve 1 P step
  exact ⟨⟨u, fun i => (hu i).1, fun i => (hu i).2.1.1, fun i => (hu i).2.1.2.1,
    fun i => (hu i).2.2⟩,
    fun i => (hu i).2.1.2.2⟩

end Wire

variable {J : Type} [Fintype J]

def Tag.next (t : Tag ι) (d : ℕ) (fuel : J → ℕ) : Tag (ι ⊕ J) where
  level := Sum.elim t.level (fun _ => d+1)
  fuel := Sum.elim t.fuel fuel

def Wire.next (W : Wire t M) (d) (top : ∀ i, t.level i ≤ d)
    {fuel : J → ℕ} (n : ∀ j, W.Note R (fuel j)) :
    Wire (t.next d fuel) M where
  w i := Sum.elim (Sum.elim W.w (fun j => (n j).u) i) (fun _ => 0)
  deg := by
    rintro (i|i) (j|j)
    · exact W.deg ..
    · exact DG.deg_zero ..
    · exact (n i).deg ..
    · exact DG.deg_zero ..
  low := by
    rintro (i|i) (j|j) h
    · exact W.low i j h
    · rfl
    · exact False.elim (not_lt_of_ge (top j) h)
    · rfl
  dip := by
    rintro (i|i) (j|j) h
    · exact W.dip i j h
    · rfl
    · exact (n i).dip j h
    · rfl
  mc := by
    rintro (i|i) (j|j) <;> simp [W.mc]
    simp [(n i).chain, bend, ((n i).deg ..).odd]

end

/-- Flagged connection frames on a total. -/
structure Score (T : Beat R A) (d : ℕ) where
  I : Type
  [fin : Fintype I]
  tag : Tag I
  top (i) : tag.level i ≤ d
  W : Wire tag M
  flag : W.Flag R
  e : I → A
  song : W.Song T.r e
  mark (i) : e i ∈ T.f (tag.fuel i)

attribute [instance] Score.fin

variable {T : Beat R A} {U : Beat R B} {d : ℕ} {p : ℕ}

/-- Vanishes under endpoint restrictions. -/
def Beat.Tail (T : Beat R A) (x : A) : Prop :=
  ∀ (D : DG) (f : A →+ D),
    (∀ u, M.dR.Deg 1 u → ∀ y, f (T.r u y) = 0) → f x = 0

namespace Score
variable (s : Score T d) (n : s.W.Note R p)

def word := ∑ i, T.r (n.u i) (s.e i)

lemma deg : A.Deg 1 (s.word n) :=
  DG.deg_sum (fun i _ => T.r.deg (n.deg i) (s.song.deg i))

lemma cycle : A.Cycle (s.word n) :=
  s.song.cycle _ T.assoc n.chain

lemma mem : s.word n ∈ T.f p :=
  sum_mem fun i _ => T.mul _ _ _ (by omega) _ (n.flag i) _ (s.mark i)

lemma tail : T.Tail (s.word n) := by
  intro D f h
  rw [word, map_sum]
  exact Finset.sum_eq_zero fun i _ => h _ (n.deg i) _

end Score

/-- Cone step data. -/
structure Stair (T : Beat R A) (U : Beat R B) (Z : DG) where
  i : A.Hom B
  i_mem (p : ℕ) : ∀ x ∈ T.f p, i x ∈ U.f p
  i_act (u x) : i (T.r u x) = U.r u (i x)
  j : B.Hom Z 1
  π : A.Hom Z
  ji (x) : j (i x) = 0
  cup : M.dR.Pair A Z
  j_act (u) : M.dR.Deg 1 u → ∀ x a, j x = π a → j (U.r u x) = -(cup u a)
  k : A → B
  rise (p : ℕ) (x) : A.Deg 1 x → A.Cycle x → x ∈ T.f p → T.Tail x →
    B.Deg 0 (k x) ∧ k x ∈ U.f p ∧ B.d (k x) = i x ∧ j (k x) = π x

/-- New rows, prepared as notes for this stage. -/
structure Bud (T : Beat R A) (d : ℕ) where
  s : Score T d
  J : Type
  [fin : Fintype J]
  fuel : J → ℕ
  n : ∀ k, s.W.Note R (fuel k)

attribute [instance] Bud.fin

namespace Bud
variable (b : Bud T d) (S : Stair T U Z)

def label (k) := A.cl _ (b.s.cycle (b.n k))

def y (k) := S.k (b.s.word (b.n k))

lemma y_spec (k) :
    B.Deg 0 (b.y S k) ∧ b.y S k ∈ U.f (b.fuel k) ∧
      B.d (b.y S k) = S.i (b.s.word (b.n k)) ∧
      S.j (b.y S k) = S.π (b.s.word (b.n k)) :=
  S.rise _ _ (b.s.deg _) (b.s.cycle _) (b.s.mem _) (b.s.tail _)

abbrev next : Score U (d+1) where
  I := b.s.I ⊕ b.J
  tag := b.s.tag.next d b.fuel
  top := by
    rintro (i|k)
    · exact (b.s.top i).trans (Nat.le_succ _)
    · exact le_rfl
  W := b.s.W.next d b.s.top b.n
  flag := by
    rintro (i|k) (j|l)
    · exact b.s.flag i j
    · exact zero_mem _
    · exact (b.n k).flag j
    · exact zero_mem _
  e := Sum.elim (fun i => S.i (b.s.e i)) (b.y S)
  song := by
    constructor
    · rintro (i|k)
      · exact S.i.deg₀ (b.s.song.deg i)
      · exact (b.y_spec S k).1
    · rintro (i|k)
      · simp [Wire.next, b.s.song.sing, S.i_act]
      · simp [Wire.next, (b.y_spec S k).2.2.1, Score.word, S.i_act]
  mark := by
    rintro (i|k)
    · exact S.i_mem _ _ (b.s.mark i)
    · exact (b.y_spec S k).2.1

lemma proj (q : (b.next S).W.Note R p) :
    S.j ((b.next S).word q) = -(∑ k, S.cup (q.u (.inr k)) (b.s.word (b.n k))) := by
  rw [Score.word, map_sum, Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero, zero_add, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun k _ => S.j_act _ (q.deg _) _ _ (b.y_spec S k).2.2.2
  · intro i _
    change S.j (U.r _ (S.i (b.s.e i))) = _
    rw [← S.i_act, S.ji]

variable {P : Type} [Fintype P] (α : P → Letter R)

abbrev bloom : Bud U (d+1) where
  s := b.next S
  J := b.J × P
  fuel k := b.fuel k.1 + (α k.2).fuel
  n k := ((b.next S).flag.note_top (.inr k.1) (b.next S).top (α k.2)).choose

lemma bloom_rule (k : b.J) (l : P) (i) :
    Wire.Rule (b.next S).tag (.inr k) (α l) i (((b.bloom S α).n (k, l)).u i) :=
  ((b.next S).flag.note_top (.inr k) (b.next S).top (α l)).choose_spec _

lemma bloom_label (k : b.J) (l : P) :
    -S.j.H ((b.bloom S α).label (k, l)) = S.cup.H (α l).class (b.label k) := by
  rw [label, DG.Hom.H_cl, ← DG.cl_neg, Letter.class, label, DG.Pair.H_cl]
  refine DG.cl_congr ?_
  classical
  have e (h) :
      ((b.bloom S α).n (k, l)).u (.inr h) = if h = k then (α l).x else 0 := by
    simpa [Wire.Rule, next, Tag.next] using b.bloom_rule S α k l (.inr h)
  refine (congrArg Neg.neg (b.proj S ((b.bloom S α).n (k, l)))).trans ?_
  rw [neg_neg, Finset.sum_eq_single k]
  · rw [e, _root_.ite_eq_left rfl]
  · intro j _ h; rw [e, _root_.ite_eq_right h]; simp
  · simp

end Bud

structure Prelude (T : Beat R A) where
  u : A
  deg : A.Deg 0 u
  cycle : A.Cycle u
  mem : u ∈ T.f 0

abbrev Prelude.start (P : Prelude T) : Score T 0 where
  I := Unit
  tag := ⟨fun _ => 0, fun _ => 0⟩
  top _ := le_rfl
  W := {
    w := fun _ _ => 0
    deg := fun _ _ => DG.deg_zero ..
    low := fun _ _ _ => rfl
    dip := fun _ _ _ => rfl
    mc := by simp }
  flag _ _ := zero_mem _
  e _ := P.u
  song := ⟨fun _ => P.deg, by simp [P.cycle.eq]⟩
  mark _ := P.mem

abbrev Prelude.bud {I : Type} [Fintype I] (P : Prelude T) (α : I → Letter R) : Bud T 0 where
  s := P.start
  J := I
  fuel i := (α i).fuel
  n i := {
    u := fun _ => (α i).x
    deg := fun _ => (α i).deg
    flag := fun _ => by simpa [Prelude.start] using (α i).mem
    dip := by simp [Prelude.start]
    chain := by simp [(α i).cycle.eq, Wire.bend, Prelude.start]
  }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
