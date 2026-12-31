module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Twist

/-!
# Widths and allowance tests

P9 Frame API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-- A law of widths, pair allowances and inertia margins.
We separate laws from axioms (`Bed.OK`) to allow clean translations. -/
structure Bed (P S B : Type) [AddCommGroup P] [AddCommGroup S] [AddCommGroup B] where
  pole : P →+ B
  mass : S →+ B
  /-- Background widths. -/
  b : ℕ → B
  /-- Margin for both upper and lower inertia tests. -/
  rug : ℕ → B
  /-- An admissible allowance (at the two ends respectively). -/
  ask : S → B × B → Prop

abbrev Bills (B : Type) [Zero B] := Pair →₀ B × B

variable {P S B : Type} [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]

namespace Bills

/-- Totaling one bill posts its amounts at its two endpoints. -/
def post (r : Pair) : B × B →+ ℕ →₀ B :=
  (Finsupp.singleAddHom r.i).comp (AddMonoidHom.fst _ _) +
    (Finsupp.singleAddHom r.j).comp (AddMonoidHom.snd _ _)

def total : Bills B →+ ℕ →₀ B := Finsupp.liftAddHom post

@[simp]
lemma total_single (r : Pair) (a : B × B) :
    total (Finsupp.single r a) = Finsupp.single r.i a.1 + Finsupp.single r.j a.2 := by
  simp [total, post]

end Bills

namespace Bed

variable (t : Bed P S B)

def due (σ : Bills B) (i : ℕ) : B := t.rug i + Bills.total σ i

variable [PartialOrder S] [Turn S]

def charges : S →+ B × B := t.mass.prod (t.mass.comp turn)

/-- Widths before adding the background. -/
def shift : Twist P S →+ ℕ →₀ B :=
  (Finsupp.mapRange.addMonoidHom t.pole).comp (.fst _ _) +
    Bills.total.comp ((Finsupp.mapRange.addMonoidHom t.charges).comp (.snd _ _))

def w (d : Twist P S) (i : ℕ) : B := t.b i + t.shift d i

variable [Lattice B]

/-- Nonnegative bills paying every allowance required *internally* to `U`. -/
def Pays (U : Set ℕ) (s : Pair →₀ S) (σ : Bills B) : Prop :=
  0 ≤ σ ∧ ∀ r ∈ Pair.within U, t.ask (s r) (σ r)

/-- Cold widths, for counting axes toward **lower** inertia. -/
def Cold (U : Set ℕ) (d : Twist P S) : Prop :=
  ∃ σ, t.Pays U d.2 σ ∧ ∀ i ∈ U, t.w d i ≤ - t.due σ i

/-- Hot widths, for counting axes toward **upper** inertia. -/
def Hot (U : Set ℕ) (d : Twist P S) : Prop :=
  ∃ σ, t.Pays U d.2 σ ∧ ∀ i ∈ U, t.due σ i ≤ t.w d i

abbrev Wide (d : Twist P S) : Prop := t.Hot Set.univ d

/-- Axioms for the law of widths. -/
structure OK [Lattice P] : Prop where
  pole_mono : Monotone t.pole
  mass_mono : Monotone t.mass
  rug_nonneg (i : ℕ) : 0 ≤ t.rug i
  calm : {i | ¬ t.rug i ≤ t.b i}.Finite
  free : t.ask 0 0
  cover (x : S) : ∃ a, 0 ≤ a ∧ t.ask x a
  fresh (p : P) (b : B) : 0 ≤ p → 0 ≤ b → ∃ q : P, 0 ≤ q ∧ q ⊓ p = 0 ∧ t.pole q = b

end Bed

/-! ### Elementary arithmetic -/

namespace Bills

variable [Lattice B] [IsOrderedAddMonoid B]

lemma post_nonneg (r : Pair) {a : B × B} (ha : 0 ≤ a) : 0 ≤ post r a :=
  add_nonneg (Finsupp.single_nonneg.mpr ha.1) (Finsupp.single_nonneg.mpr ha.2)

lemma total_nonneg {σ : Bills B} (hσ : 0 ≤ σ) : 0 ≤ total σ :=
  Finsupp.sum_nonneg (fun r _ => post_nonneg r (hσ r))

lemma total_mono : Monotone (total (B := B)) := by
  intro x y h
  simpa using total_nonneg (sub_nonneg.mpr h)

end Bills

namespace Bed

variable (t : Bed P S B)

@[simp]
lemma due_zero (i : ℕ) : t.due 0 i = t.rug i := by simp [due]

variable [PartialOrder S] [Turn S]

@[simp] lemma charges_fst (x : S) : (t.charges x).1 = t.mass x := rfl
@[simp] lemma charges_snd (x : S) : (t.charges x).2 = t.mass (turn x) := rfl

lemma shift_rect (a : ℕ →₀ P) :
    t.shift (rect a) = Finsupp.mapRange.addMonoidHom t.pole a := by simp [shift]

@[simp]
lemma shift_rect_apply (a : ℕ →₀ P) (i : ℕ) : t.shift (rect a) i = t.pole (a i) := by
  rw [shift_rect]; rfl

@[simp]
lemma shift_mark (i : ℕ) (a : P) : t.shift (mark i a) = Finsupp.single i (t.pole a) := by
  rw [← rect_single, shift_rect]
  simp

@[simp]
lemma shift_stitch (r : Pair) (x : S) :
    t.shift (stitch r x) =
      Finsupp.single r.i (t.mass x) + Finsupp.single r.j (t.mass (turn x)) := by
  simp [shift]

lemma shift_seam {i j : ℕ} (h : i ≠ j) (x : S) :
    t.shift (seam i j x) = Finsupp.single i (t.mass x) + Finsupp.single j (t.mass (turn x)) := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [seam_of_lt h]
  · simp [seam_of_gt h, add_comm]

@[simp] lemma w_zero (i : ℕ) : t.w 0 i = t.b i := by simp [w]

@[simp]
lemma w_rect (a : ℕ →₀ P) (i : ℕ) : t.w (rect a) i = t.b i + t.pole (a i) := by simp [w]

lemma w_add (d c : Twist P S) (i : ℕ) : t.w (d+c) i = t.w d i + t.shift c i := by
  simp [w, add_assoc]

lemma w_sub (d c : Twist P S) (i : ℕ) : t.w (d-c) i = t.w d i - t.shift c i := by
  simp [sub_eq_add_neg, w_add]

variable [Lattice B]

variable {t} {U V : Set ℕ} {s : Pair →₀ S} {σ : Bills B} {d e : Twist P S}

omit [PartialOrder S] [Turn S] in
lemma Pays.subset (h : t.Pays V s σ) (hu : U ⊆ V) : t.Pays U s σ :=
  ⟨h.1, fun r hr => h.2 r (Pair.within_mono hu hr)⟩

lemma Cold.of_le (h : t.Cold U d) (hs : e.2 = d.2) (hw : ∀ i ∈ U, t.w e i ≤ t.w d i) :
    t.Cold U e := by
  obtain ⟨σ,hσ,hw'⟩ := h
  exact ⟨σ, by rwa [hs], fun i hi => le_trans (hw i hi) (hw' i hi)⟩

lemma Hot.of_le (h : t.Hot U d) (hs : e.2 = d.2) (hw : ∀ i ∈ U, t.w d i ≤ t.w e i) :
    t.Hot U e := by
  obtain ⟨σ,hσ,hw'⟩ := h
  exact ⟨σ, by rwa [hs], fun i hi => le_trans (hw' i hi) (hw i hi)⟩

lemma Cold.subset (h : t.Cold V d) (hu : U ⊆ V) : t.Cold U d := by
  obtain ⟨σ,hσ,hw⟩ := h
  exact ⟨σ, hσ.subset hu, fun i hi => hw i (hu hi)⟩

lemma Hot.subset (h : t.Hot V d) (hu : U ⊆ V) : t.Hot U d := by
  obtain ⟨σ,hσ,hw⟩ := h
  exact ⟨σ, hσ.subset hu, fun i hi => hw i (hu hi)⟩

variable [Lattice P]

omit [Turn S] in
lemma OK.pays (ht : t.OK) (U : Set ℕ) (s : Pair →₀ S) : ∃ σ, t.Pays U s σ := by
  classical
  have h (x : S) : ∃ a, 0 ≤ a ∧ t.ask x a ∧ (x = 0 → a = 0) := by
    by_cases hx : x = 0
    · exact ⟨0, le_rfl, hx ▸ ht.free, fun _ => rfl⟩
    obtain ⟨a,ha,hax⟩ := ht.cover x
    exact ⟨a, ha, hax, by simp [hx]⟩
  choose f hf hfa hf0 using h
  exact ⟨s.mapRange f (hf0 0 rfl), fun r => hf _, fun r _ => hfa _⟩

variable [IsOrderedAddMonoid B]

omit [IsOrderedAddMonoid B] in
lemma OK.charges_mono (ht : t.OK) : Monotone t.charges :=
  fun _ _ h => ⟨ht.mass_mono h, ht.mass_mono (turn_mono h)⟩

lemma OK.shift_mono (ht : t.OK) : Monotone t.shift :=
  fun _ _ h => add_le_add
    (fun i => ht.pole_mono (h.1 i))
    (Bills.total_mono (fun r => ht.charges_mono (h.2 r)))

lemma OK.w_mono (ht : t.OK) : Monotone t.w :=
  fun _ _ h i => add_le_add le_rfl (ht.shift_mono h i)

/-- Only finitely much is needed in addition to the current widths. -/
lemma OK.supplement (ht : t.OK) (d : Twist P S) (σ : Bills B) :
    ∃ v : ℕ →₀ B, 0 ≤ v ∧ ∀ i, t.due σ i ≤ t.w d i + v i := by
  classical
  let T := ht.calm.toFinset ∪ (t.shift d).support ∪ (Bills.total σ).support
  let w (i : ℕ) := (t.due σ i - t.w d i) ⊔ 0
  have h (i : ℕ) : w i ≠ 0 → i ∈ T := by
    contrapose!
    simp [T]
    intro hb hs hσ
    apply sup_eq_right.mpr
    simpa [due, Bed.w, hs, hσ] using sub_nonpos.mpr hb
  refine ⟨.onFinset T w h, fun i => le_sup_right (a := t.due σ i - t.w d i), fun i => ?_⟩
  rw [Finsupp.onFinset_apply, add_comm, ← sub_le_iff_le_add]
  exact le_sup_left

lemma OK.hot_after (ht : t.OK) (d : Twist P S) :
    ∃ v : ℕ →₀ B, 0 ≤ v ∧ ∀ (e : Twist P S), e.2 = d.2 →
      (∀ i, t.w d i + v i ≤ t.w e i) → t.Wide e := by
  obtain ⟨σ,hσ⟩ := ht.pays Set.univ d.2
  obtain ⟨v,hv,h⟩ := ht.supplement d σ
  exact ⟨v, hv, fun _ he hk => ⟨σ, by rwa [he], fun i _ => (h i).trans (hk i)⟩⟩

end Bed

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
