module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Near.Defs

/-!
# Prefix-preserving encodings

Interleave the front digits layer by layer, then attach tail digits.
Triangular changes of variables on the front words preserve
all prefix partitions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert

variable {p : Radix} {d L m₀ : ℕ} (G : p.Gen m₀)

lemma dvd_of_digits {x y : p.W L} {m : ℕ} (hm : m ≤ L) (h : ∀ j < m, G.digit x j = G.digit y j) :
    p.t L ^ m ∣ x-y := by
  induction m with
  | zero => simp
  | succ m ih =>
    exact (G.digit_iff hm (ih (by omega) (fun j hj => h j (by omega)))).mp (h m (by omega))

abbrev Front (p : Radix) (d L : ℕ) := Fin d → p.W L

/-- Time of digit j of word i. -/
def tick (i : Fin d) (j : ℕ) := j * d + i.val

lemma tick_lt (i : Fin d) {j : ℕ} (hj : j < L) : tick i j < L * d :=
  lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right d (show j+1 ≤ L from hj))

lemma tick_inj {i i' : Fin d} {j j' : ℕ} (h : tick i j = tick i' j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · have := tick_lt i hj; unfold tick at *; omega
  · unfold tick at *; omega
  · have := tick_lt i' hj; unfold tick at *; omega

/-- Prefix agreement on times < t. -/
def Same (t : ℕ) (v w : Front p d L) : Prop :=
  ∀ i j, j < L → tick i j < t → G.digit (v i) j = G.digit (w i) j

/-- Unitriangular transformation on digit layers: if inputs agree up to layer m
(exclusive), differences mod `p.t L ^ (m+1)` are preserved. -/
def Tri (f : Front p d L → Front p d L) : Prop :=
  ∀ v w m, (∀ i, p.t L ^ m ∣ v i - w i) →
    ∀ i, p.t L ^ (m+1) ∣ (f v i - f w i) - (v i - w i)

lemma Tri.step {f : Front p d L → Front p d L} (hf : Tri f)
    {v w : Front p d L} (i : Fin d) {j t : ℕ} (hj : j < L) (ht : tick i j ≤ t)
    (h : Same G t v w) :
    G.digit (f v i) j = G.digit (f w i) j ↔ G.digit (v i) j = G.digit (w i) j := by
  have hv (k : Fin d) : p.t L ^ j ∣ v k - w k :=
    dvd_of_digits G hj.le (fun a ha => h _ _ (ha.trans hj) ((tick_lt k ha).trans_le (by
      unfold tick at ht; omega)))
  have hdiff := hf v w j hv i
  have hv' := (dvd_sub_left (hv i)).mp ((pow_dvd_pow _ (Nat.le_succ _)).trans hdiff)
  rw [G.digit_iff hj hv', G.digit_iff hj (hv i)]
  exact ⟨fun h => (dvd_sub_right h).mp hdiff, fun h => (dvd_sub_left h).mp hdiff⟩

lemma Tri.same {f : Front p d L → Front p d L} (hf : Tri f) (t : ℕ) (v w : Front p d L) :
    Same G t (f v) (f w) ↔ Same G t v w := by
  induction t with
  | zero => simp [Same]
  | succ t ih =>
    constructor
    · intro h i j hj ht
      have h' : Same G t v w := ih.mp (fun _ _ h₁ h₂ => h _ _ h₁ (by omega))
      exact (hf.step G i hj (by omega) h').mp (h i j hj ht)
    · intro h i j hj ht
      exact (hf.step G i hj ht.le h).mpr (h i j hj ht)

lemma Tri.injective {f : Front p d L → Front p d L} (hf : Tri f) : Function.Injective f := by
  intro v w h
  let G := p.standard 0
  have hs := (hf.same G (L*d) v w).mp (by simp [Same,h])
  exact funext fun i => G.eq_of_digit (fun _ hj => hs _ _ hj (tick_lt i hj))

abbrev Slot (d L : ℕ) (τ : Type) := (Fin d × Fin L) ⊕ τ

variable {τ α : Type}

/-- Interleave `d` front words, then append tail blocks with order parameter `s`
(same time = same block; block boundaries matter for prefix agreement). -/
def time (s : τ → ℕ) : Slot d L τ → ℕ :=
  Sum.elim (fun ij => tick ij.1 ij.2.val) (fun k => L*d + s k)

lemma time_front (s : τ → ℕ) (i : Fin d) (j : Fin L) (k : Slot d L τ)
    (h : time s (.inl (i,j)) = time s k) : k = .inl (i,j) := by
  rcases k with ⟨⟨i',j'⟩⟩ | ⟨k⟩
  · obtain ⟨rfl,hj⟩ := tick_inj (i := i) (i' := i') (j := j.val) (j' := j'.val) h
    rw [Fin.ext hj]
  · have := tick_lt i j.isLt
    change tick i j.val = L*d + s k at h
    omega

/-- Bundle for a lossless encoding, with `d` front words and a tail (used with τ finite). -/
structure Frame (p : Radix) (α : Type) (d L : ℕ) (τ : Type) where
  front : α → Front p d L
  tail : α → τ → Fin p.q
  inj : ∀ a b, front a = front b → tail a = tail b → a = b
  card : Nat.card α = p.q ^ (d * L + Nat.card τ)

namespace Frame

variable (F : Frame p α d L τ)

def string (a : α) : Slot d L τ → Fin p.q :=
  Sum.elim (fun ij => G.digit (F.front a ij.1) ij.2.val) (F.tail a)

variable [Fintype τ]

def code : Obs.DigitCode α (Slot d L τ) p.q :=
  Equiv.ofBijective (F.string G) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun a b h => F.inj a b ?_ ?_, ?_⟩
    · exact funext fun i => G.eq_of_digit (fun j hj => congrFun h (.inl (i,⟨j,hj⟩)))
    · exact funext fun k => congrFun h (.inr k)
    · simp [F.card, Slot, Nat.card_fun])

lemma code_inl (a : α) (i : Fin d) (j : Fin L) :
    F.code G a (.inl (i,j)) = G.digit (F.front a i) j.val := rfl

lemma code_inr (a : α) (k : τ) : F.code G a (.inr k) = F.tail a k := rfl

lemma prefix_iff (s : τ → ℕ) (t : ℕ) (a b : α) :
    (∀ i, time s i < t → F.code G a i = F.code G b i) ↔
      Same G t (F.front a) (F.front b) ∧ ∀ k, L*d + s k < t → F.tail a k = F.tail b k := by
  constructor
  · intro h
    exact ⟨fun i j hj => h (.inl (i,⟨j,hj⟩)), fun k => h (.inr k)⟩
  · rintro ⟨hf,ht⟩ (⟨⟨i,j⟩⟩|⟨k⟩)
    · exact hf i j.val j.isLt
    · exact ht k

/-- Prefix partitions at block boundaries depend only on front encoding up to
triangular changes, provided the tail is unchanged (or is a single block). -/
lemma prefix_tri (F' : Frame p α d L τ) {f : Front p d L → Front p d L} (hf : Tri f)
    (he : ∀ a, F'.front a = f (F.front a))
    (s : τ → ℕ) (hs : F'.tail = F.tail ∨ s = 0)
    (t : ℕ) (a b : α) :
    (∀ i, time s i < t → F'.code G a i = F'.code G b i) ↔
      ∀ i, time s i < t → F.code G a i = F.code G b i := by
  rcases hs with hs | rfl
  · rw [prefix_iff, prefix_iff, he, he, hf.same, hs]
  by_cases ht : L*d < t
  · have h (i : Slot d L τ) : time 0 i < t := by
      rcases i with ⟨⟨i,j⟩⟩|⟨k⟩
      · exact (tick_lt i j.isLt).trans ht
      · simpa [time]
    simp [h, ← funext_iff]
  · rw [prefix_iff, prefix_iff]
    simp [he, hf.same, ht]

end Frame

/-- Slots consisting of the digits of word i from index m up. -/
def slots (m : ℕ) (i : Fin d) : Finset (Slot d L τ) :=
  (Finset.univ.filter (fun j : Fin L => m ≤ j.val)).map
    ⟨fun j => Sum.inl (i,j), by intro j k h; simpa using h⟩

lemma mem_slots {m : ℕ} {i : Fin d} {k : Slot d L τ} :
    k ∈ slots m i ↔ ∃ j : Fin L, m ≤ j.val ∧ Sum.inl (i,j) = k := by simp [slots]

lemma card_slots (m : ℕ) (i : Fin d) :
    (slots m i : Finset (Slot d L τ)).card = L - m := by
  rw [slots, Finset.card_map, ← Nat.card_Ico m L]
  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
  · exact fun _ _ _ _ => Fin.ext
  · intro n hn
    obtain ⟨hle,hlt⟩ := Finset.mem_Ico.mp hn
    exact ⟨⟨n,hlt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,rfl⟩

lemma disjoint_slots (m : ℕ) :
    Pairwise (fun i j : Fin d =>
      Disjoint (slots m i : Finset (Slot d L τ)) (slots m j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro k hi hj
  obtain ⟨_,_,rfl⟩ := mem_slots.mp hi
  obtain ⟨_,_,he⟩ := mem_slots.mp hj
  exact hij (congrArg Prod.fst (Sum.inl.inj he.symm))

lemma time_slots (s : τ → ℕ) {m : ℕ} {i : Fin d} (j k : Slot d L τ)
    (h : time s j = time s k) (hj : j ∈ slots m i) : k ∈ slots m i := by
  obtain ⟨_,_,rfl⟩ := mem_slots.mp hj
  rwa [time_front _ _ _ _ h]

lemma Frame.slots_iff [Fintype τ] (F : Frame p α d L τ) (i : Fin d) (a b : α) :
    (∀ k ∈ slots m₀ i, F.code G a k = F.code G b k) ↔
      G.high (L-m₀) (F.front a i) = G.high (L-m₀) (F.front b i) := by
  rw [G.high_eq_iff]
  constructor
  · intro h j hj hj'
    exact h _ (mem_slots.mpr ⟨⟨j,hj'⟩,hj,rfl⟩)
  · intro h k hk
    obtain ⟨j,hj,rfl⟩ := mem_slots.mp hk
    exact h _ hj j.isLt

lemma Frame.compl_slots_iff [Fintype τ] [DecidableEq τ]
    (F : Frame p α d L τ) (i : Fin d) (a b : α) :
    (∀ k ∈ (slots 0 i)ᶜ, F.code G a k = F.code G b k) ↔
      (∀ j, j ≠ i → F.front a j = F.front b j) ∧ F.tail a = F.tail b := by
  constructor
  · intro h
    constructor
    · intro j hj
      refine G.eq_of_digit (fun m hm => h (.inl (j,⟨m,hm⟩)) ?_)
      simp [mem_slots, Ne.symm hj]
    · exact funext fun k => h (.inr k) (by simp [mem_slots])
  · rintro ⟨hf,ht⟩ (⟨⟨j,m⟩⟩|⟨k⟩) hk
    · have hj : j ≠ i := by
        rintro rfl
        exact (Finset.mem_compl.mp hk) (mem_slots.mpr ⟨m,Nat.zero_le _,rfl⟩)
      rw [F.code_inl, F.code_inl, hf j hj]
    · exact congrFun ht k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert
