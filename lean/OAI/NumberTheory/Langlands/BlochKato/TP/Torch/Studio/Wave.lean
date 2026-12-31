module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Chorus

/-!
Range size bounds and list attainment criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool} {X Y : ℕ → Type} {d : ℝ}

def Wave (g : ℕ) (X : ℕ → Type) (d : ℝ) :=
  Tendsto (fun n => logCard (X n) / (dialScale g).R n) U.f (𝓝 d)

def Ceiling (g : ℕ) (X : ℕ → Type) (d : ℝ) :=
  ∀ c > d, ∀ᶠ n in U.f, logCard (X n) / (dialScale g).R n ≤ c

lemma Wave.ceiling (h : Wave g X d) : Ceiling g X d :=
  fun _ hc => h.eventually (ge_mem_nhds hc)

lemma Ceiling.mono (h : Ceiling g X d)
    (hle : ∀ᶠ n in U.f, logCard (Y n) ≤ logCard (X n)) : Ceiling g Y d := by
  intro c hc
  filter_upwards [h c hc, hle] with n h1 h2
  exact (div_le_div_of_nonneg_right h2 ((dialScale g).pos n).le).trans h1

lemma Ceiling.wave (h : Ceiling g X d)
    (hge : ∀ c < d, ∀ᶠ n in U.f, c ≤ logCard (X n) / (dialScale g).R n) : Wave g X d :=
  tendsto_order.mpr ⟨fun _ hc => by
    obtain ⟨_,h₁,h₂⟩ := exists_between hc
    exact (hge _ h₂).mono fun _ => h₁.trans_le,
    fun _ hc => by
    obtain ⟨_,h₁,h₂⟩ := exists_between hc
    exact (h _ h₁).mono fun _ hn => hn.trans_lt h₂⟩
lemma Ceiling.tiny (h : Ceiling g X 0) : (dialScale g).Tiny X :=
  h.wave fun _ hc => .of_forall fun n =>
    hc.le.trans (div_nonneg (logCard_nonneg _) ((dialScale g).pos n).le)

lemma Ceiling.add_tiny (h : Ceiling g X d) (k : (dialScale g).Tiny Y)
    {Z : ℕ → Type} (hle : ∀ᶠ n in U.f, logCard (Z n) ≤ logCard (X n) + logCard (Y n)) :
    Ceiling g Z d := by
  intro c hc
  obtain ⟨e,he,he'⟩ := exists_between hc
  filter_upwards [h e he, Wave.ceiling (d := 0) k _ (sub_pos.mpr he'), hle]
    with n h1 h2 h3
  apply (div_le_div_of_nonneg_right h3 ((dialScale g).pos n).le).trans
  rw [add_div]; linarith

lemma Ceiling.remove (h : Ceiling g X d) (k : Wave g Y d)
    {Z : ℕ → Type} (hle : ∀ᶠ n in U.f, logCard (Z n) + logCard (Y n) ≤ logCard (X n)) :
    (dialScale g).Tiny Z := by
  refine Ceiling.tiny (fun c hc => ?_)
  obtain ⟨e,he,he'⟩ := exists_between (show d < c + d by linarith)
  filter_upwards [h e he, k.eventually (le_mem_nhds (sub_lt_iff_lt_add'.mpr he')), hle]
    with n h1 h2 h3
  have := (div_le_div_of_nonneg_right h3 ((dialScale g).pos n).le).trans h1
  rw [add_div] at this
  change _ ≤ _ at h2
  linarith

abbrev ran (x : Run i X) (n : ℕ) := Set.range (x n)

lemma Wave.inject {x : Run i X} (h : Wave g i.seq d)
    (he : ∀ᶠ n in U.f, Function.Injective (x n)) :
    Wave g (fun n => ran x n) d := by
  apply h.congr'
  filter_upwards [he] with n hn
  exact congrArg (· / _) (logCard_congr (Equiv.ofInjective _ hn))

variable [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]

def Thrift (g : ℕ) (d : ℝ) (x : Run i X) := Ceiling g (fun n => ran x n) d

lemma Thrift.congr {x y : Run i X} (h : Thrift g d x) (e : sing g x = sing g y) :
    Thrift g d y := by
  apply Ceiling.add_tiny h (sing_eq.mp e)
  refine .of_forall (fun n => ?_)
  rw [← logCard_prod]
  let z := x - y
  choose r hr using (Set.rangeFactorization_surjective (f := y n))
  refine logCard_le_of_injective (f := fun a =>
    (Set.rangeFactorization (x n) (r a), Set.rangeFactorization (z n) (r a))) ?_
  intro a b he
  have he₁ : x n (r a) = x n (r b) := congrArg Subtype.val (congrArg Prod.fst he)
  have he₂ : x n (r a) - y n (r a) = x n (r b) - y n (r b) :=
    congrArg Subtype.val (congrArg Prod.snd he)
  rw [he₁] at he₂
  exact (hr a).symm.trans ((Subtype.ext (by simpa using he₂)).trans (hr b))


structure Shield {A : Bass} (a : Tune A (chorus g X)) (d : ℝ) : Prop where
  mono : a.Mono
  thrift {i : Pool} (u : A i) {x : Run i X} : sing g x = a.atI u → Thrift g d x

lemma Shield.of_ceiling [∀ n, Finite (X n)] (h : Ceiling g X d) :
    Shield (.id (chorus g X)) d where
  mono _ := fun _ _ e => e
  thrift {_} _ {_} _ := h.mono (.of_forall fun _ =>
    logCard_le_of_injective Subtype.val_injective)

/-- List in image with a representative of full range. -/
def Hits {A : Bass} (a : Tune A (chorus g X)) (d : ℝ) : Prop :=
  ∃ (i : Pool) (x : Run i X), Wave g i.seq d ∧
    (∀ᶠ n in U.f, Function.Injective (x n)) ∧
    ∃ u : A i, sing g x = a.atI u

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
