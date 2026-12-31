module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Pebbles

/-!
# Light: small spaces

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

open Studio.RR

variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
    {N M : Submodule E.R A}

/-- Length of a small space. -/
def spanLen (N : Submodule E.R A) : ℝ := (E.length N).toReal

@[simp] lemma spanLen_bot : spanLen (⊥ : Submodule E.R A) = 0 := by
  rw [spanLen,E.length_bot,ENNReal.toReal_zero]

namespace Peb

def obj (h : Peb N) : Pebble E A := ⟨N,h.stone,h.finite⟩

lemma ofObj (x : Pebble E A) : Peb x.sub := ⟨x.stone,x.finite⟩

lemma bot : Peb (⊥ : Submodule E.R A) := ofObj ⊥

variable [Clear E A] {ι : Sort*} {f : ι → Submodule E.R A}

lemma sup (h : Peb N) (k : Peb M) : Peb (N ⊔ M) := ofObj (h.obj ⊔ k.obj)

lemma inf (h : Peb N) (k : Peb M) : Peb (N ⊓ M) := ofObj (h.obj ⊓ k.obj)

lemma iInf [Nonempty ι] (h : ∀ i, Peb (f i)) : Peb (⨅ i, f i) := by
  change Peb (⨅ i, (h i).obj.sub)
  rw [← Pebble.sub_meet]
  exact ofObj _

lemma inf_iInf (h : Peb N) (k : ∀ i, Peb (f i)) : Peb (N ⊓ ⨅ i, f i) := by
  cases isEmpty_or_nonempty ι
  · simpa using h
  · exact h.inf (Peb.iInf k)


lemma strict (h : Peb N) (k : Peb M) (lt : N < M) : spanLen N < spanLen M :=
  rk_strictMono (show h.obj < k.obj from lt)

lemma mono (h : Peb N) (k : Peb M) (le : N ≤ M) : spanLen N ≤ spanLen M :=
  rk_mono (show h.obj ≤ k.obj from le)

lemma eq (h : Peb N) (k : Peb M) (le : N ≤ M) (u : spanLen M ≤ spanLen N) : N = M :=
  le.eq_or_lt.resolve_right fun lt => (h.strict k lt).not_ge u

lemma eq_bot (h : Peb N) (u : spanLen N ≤ 0) : N = ⊥ :=
  (Peb.bot.eq h bot_le (by rwa [spanLen_bot])).symm

lemma val (h : Peb N) (k : Peb M) :
    spanLen (N ⊔ M) + spanLen (N ⊓ M) = spanLen N + spanLen M :=
  rk_sup_add_rk_inf h.obj k.obj

end Peb
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
