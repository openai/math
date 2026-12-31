module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags
public import OAI.NumberTheory.Langlands.UFrame.Branch

/-!
# Lag policy

At any year, specify a lag family via a branch. Thus extra
parameters can come after the lag. We often require escape only
for typical years (see Exposure). For the independence
criterion (`Trial`), we use policies escaping after **every** year.

Freshness includes mutual separation of different packets on
the absolute scale (not necessarily ordered).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter

namespace Lags

variable {α I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}

/-- Escapes after any base year. -/
def Fresh (b : U.Branch V) (k : J → α → ℤ) : Prop :=
  ∀ i, Escapes (b.over i) k

variable {b : U.Branch V} {k : J → α → ℤ}

lemma Fresh.escapes (h : Fresh b k) : Escapes V k where
  high x := b.limits (.of_forall fun i => (h i).high x)
  sep _ _ hne := b.limits (.of_forall fun i => (h i).sep hne)

lemma Fresh.trans (h : Fresh b k) (c : V.Branch W) :
    Fresh (b.trans c) (k ∘ c.base) :=
  fun i => (h i).reindex ⟨_, c.tendsto_after _⟩

lemma Fresh.bridges {I' : Type} {U' : UFrame I'} {b' : U'.Branch W}
    {f : I' → I} {g : K → J} (h : Fresh b k) (e : b.Bridges b' f g) :
    Fresh b' (k ∘ g) :=
  fun i => (h _).reindex ⟨_, e.traces i⟩

lemma Fresh.before {c : W.Branch U} (h : Fresh b k) :
    Fresh (c.trans b) k := by
  intro j
  exact ⟨fun x _ s => b.eventually_after_iff.mpr (.of_forall fun i => (h i).high x s),
    fun _ _ hne _ s => b.eventually_after_iff.mpr (.of_forall fun i => (h i).sep hne s)⟩

lemma fresh_left (U : UFrame I) {M : I → Type} {w : ∀ i, UFrame (M i)}
    {l : ∀ i, M i → α → ℤ} (h : ∀ i, Escapes (w i) (l i)) :
    Fresh (.left U w) (fun x => l x.1 x.2) :=
  fun i => ⟨fun x _ s => (h i).high x s,
    fun _ _ hne _ s => (h i).sep hne s⟩

/-- Fresh family policy. -/
abbrev schedule (U : UFrame I) (l : I → Lags α) :=
  UFrame.Branch.left U fun i => (l i).u

lemma schedule_fresh (U : UFrame I) (l : I → Lags α) :
    Fresh (schedule U l) Sigma.snd :=
  fresh_left U (l := fun _ => id) (fun i => (l i).escapes)

def Fresh.family (h : Fresh b k) (i : I) : Lags α :=
  ofMap _ _ (h i)

/-- Bridge to the pure policy with no extra parameters. -/
lemma Fresh.bridges_family (h : Fresh b k) :
    (schedule U h.family).Bridges b id (fun j => ⟨b.base j,k j⟩) where
  base _ := rfl
  traces i := by
    intro s hs
    change ∀ᶠ j in (b.over i).f, ⟨i,k j⟩ ∈ s at hs
    change ∀ᶠ j in (b.over i).f, ⟨b.base j,k j⟩ ∈ s
    filter_upwards [hs, b.back i] with j hj e
    rwa [e]

end Lags
end OAI.NumberTheory.Langlands.ArithmeticShtukas
