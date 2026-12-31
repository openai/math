module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (X : Twist P S → Submodule R E)

local notation "D" => Twist P S

/-- The two-cut denominator catches the increase by `c` on sufficiently high twists. -/
def Hit (a b c : D) (v : ℕ →₀ B) : Prop :=
  ∀ d, t.High d → (∀ i, v i ≤ t.bed.w d i) →
    X d ≤ t.sat X (d+c-a) ⊔ t.sat X (d+c-b)

/-- Seal criterion: all null enlargements hit, at a uniform threshold. -/
def Seal (a b c : D) : Prop :=
  ∃ v, ∀ c', c ≤ c' → t.Null c' → t.Hit X a b c' v

variable {t X}

omit [IsOrderedAddMonoid B]

lemma Hit.mono {a b c c' : D} {v} (h : t.Hit X a b c v) (l : c ≤ c') :
    t.Hit X a b c' v :=
  fun d hd hw =>
    (h d hd hw).trans (sup_le_sup (sat_mono (by gcongr)) (sat_mono (by gcongr)))

lemma Hit.seal {a b c : D} {v} (h : t.Hit X a b c v) : t.Seal X a b c :=
  ⟨v, fun _ l _ => h.mono l⟩

lemma Seal.stitch {a b : D} {r : Pair} {p : S} (v)
    (h : ∀ q, p ≤ q → q ∈ t.null → t.Hit X a b (stitch r q) v) :
    t.Seal X a b (stitch r p) := by
  refine ⟨v, fun c l n => ?_⟩
  refine (h _ (by simpa using l.2 r) (n r)).mono ⟨l.1,?_⟩
  intro s
  by_cases e : s = r
  · simp [e]
  · simpa [e] using l.2 s

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
