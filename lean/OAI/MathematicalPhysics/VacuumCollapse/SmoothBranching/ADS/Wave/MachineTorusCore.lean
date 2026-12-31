module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# The station phase torus

See Loom; we work with liftable arrays of phase angles, the site count
allowed to be hyperfinite. In addition to Fourier labels and coefficients
we use a notion of order (`Phase.Order`) to control spectral sparsity,
without dimension-dependent Fourier tails.

This file freezes the vocabulary and proves some elementary algebra.
See the torus API for main results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

@[expose] def EvenWord (w : Word) : Prop := IntK ((∑ c, w c) / 2)

@[expose] def OddWord (w : Word) : Prop := IntK (((∑ c, w c) - 1) / 2)

theorem cartInt_word {w : Word} : CartInt w ↔ IntWord w :=
  ⟨fun h c => h ⟨c,()⟩, fun h i => h i.1⟩

theorem word_mem_gridZ {w : Word} : w ∈ gridZ.set ↔ IntWord w := cartInt_word

theorem word_gridZ_set : gridZ.set = {w : Word | IntWord w} :=
  Set.ext fun _ => word_mem_gridZ

namespace Phase

/-! ## Label, period, cube -/

/-- Fourier label. -/
@[expose] def Label (k : Phase) : Prop := ∀ i, IntWord (k i)

/-- Periodicity, with shifts by 2π times any label. -/
@[expose] def Per {A : Type} (f : Phase → A) : Prop :=
  ∀ θ k, Label k → f (θ + (2 * K.pi) • k) = f θ

/-- At most `n` active sites in this phase or label. -/
@[expose] def AtMost (n : ℕ) (k : Phase) : Prop :=
  ∃ s : Finset Site, s.card ≤ n ∧ ∀ i, k i ≠ 0 → i ∈ s

/-- Closed phase cube: all entries between 0 and 2π. -/
@[expose] def cube : Set Phase := {θ | ∀ i c, θ i c ∈ Set.Icc 0 (2 * K.pi)}

@[expose] def deck : Phase := K.pi • const (fun _ => 1)

namespace Label

variable {k l : Phase}

@[simp] theorem zero : Label 0 := fun _ => .zero

theorem add (hk : Label k) (hl : Label l) : Label (k+l) :=
  fun i => (hk i).add (hl i)

theorem neg (hk : Label k) : Label (-k) := fun i => (hk i).neg

theorem sub (hk : Label k) (hl : Label l) : Label (k-l) :=
  fun i => (hk i).sub (hl i)

theorem single (i : Site) {w : Word} (hw : IntWord w) : Label (single i w) := by
  intro j
  rw [single_apply]
  split
  · exact hw
  · exact .zero

theorem const {w : Word} (hw : IntWord w) : Label (const w) := fun _ => hw

end Label

theorem label_single {i : Site} {w : Word} : Label (single i w) ↔ IntWord w :=
  ⟨fun h => (single_same i w) ▸ h i, Label.single i⟩

namespace Per

variable {A B : Type} {f : Phase → A}

theorem const (a : A) : Per (fun _ => a) := fun _ _ _ => rfl

theorem comp (h : Per f) (b : A → B) : Per (fun θ => b (f θ)) :=
  fun _ _ hk => congrArg b (h _ _ hk)

theorem pair (h : Per f) {g : Phase → B} (h' : Per g) : Per (fun θ => (f θ, g θ)) :=
  fun _ _ hk => Prod.ext (h _ _ hk) (h' _ _ hk)

theorem translate (h : Per f) (φ : Phase) : Per (fun θ => f (θ + φ)) := by
  intro θ k hk
  change f (_ + _ + _) = _
  rw [add_right_comm]
  exact h _ _ hk

theorem deck_twice (h : Per f) (θ : Phase) : f (θ + deck + deck) = f θ := by
  rw [add_assoc, deck, ← add_smul, ← two_mul]
  exact h _ _ (.const fun _ => .one)

theorem pi {ι : Type} {C : ι → Type} {g : Phase → ∀ i, C i}
    (h : ∀ i, Per (fun θ => g θ i)) : Per g :=
  fun _ _ hk => funext fun i => h i _ _ hk

theorem add [Add A] {g : Phase → A} (h : Per f) (h' : Per g) :
    Per (fun θ => f θ + g θ) :=
  (h.pair h').comp (fun x => x.1 + x.2)

theorem neg [Neg A] (h : Per f) : Per (fun θ => -f θ) :=
  h.comp (fun x => -x)

theorem sub [Sub A] {g : Phase → A} (h : Per f) (h' : Per g) :
    Per (fun θ => f θ - g θ) :=
  (h.pair h').comp (fun x => x.1 - x.2)

theorem mul [Mul A] {g : Phase → A} (h : Per f) (h' : Per g) :
    Per (fun θ => f θ * g θ) :=
  (h.pair h').comp (fun x => x.1 * x.2)

theorem smul [SMul A B] {g : Phase → B} (h : Per f) (h' : Per g) :
    Per (fun θ => f θ • g θ) :=
  (h.pair h').comp (fun x => x.1 • x.2)

end Per

namespace AtMost

variable {m n : ℕ} {k l : Phase}

theorem mono (h : AtMost m k) (mn : m ≤ n) : AtMost n k :=
  let ⟨s, hs, hs'⟩ := h
  ⟨s, hs.trans mn, hs'⟩

theorem zero (n : ℕ) : AtMost n 0 :=
  ⟨∅, by simp, fun _ h => (h rfl).elim⟩

theorem single (i : Site) (w : Word) : AtMost 1 (single i w) := by
  refine ⟨{i}, by simp, fun j h => Finset.mem_singleton.mpr ?_⟩
  exact not_ne_iff.mp (fun e => h (single_ne e _))

theorem add (hk : AtMost m k) (hl : AtMost n l) : AtMost (m+n) (k+l) := by
  obtain ⟨s, hs, hs'⟩ := hk
  obtain ⟨t, ht, ht'⟩ := hl
  refine ⟨s ∪ t, (Finset.card_union_le ..).trans (Nat.add_le_add hs ht), fun i h => ?_⟩
  by_cases e : k i = 0
  · rw [add_apply, e, zero_add] at h
    exact Finset.mem_union_right _ (ht' i h)
  · exact Finset.mem_union_left _ (hs' i e)

theorem neg (hk : AtMost n k) : AtMost n (-k) :=
  let ⟨s, hs, hs'⟩ := hk
  ⟨s, hs, fun i h => hs' i (fun e => h (by rw [neg_apply, e, neg_zero]))⟩

theorem sub (hk : AtMost m k) (hl : AtMost n l) : AtMost (m+n) (k-l) := by
  rw [sub_eq_add_neg]
  exact hk.add hl.neg

end AtMost

theorem atMost_zero_iff {k : Phase} : AtMost 0 k ↔ k = 0 := by
  constructor
  · rintro ⟨s, hs, hs'⟩
    have : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    exact ext fun i => not_ne_iff.mp (fun h => Finset.notMem_empty i (hs' i h))
  · rintro rfl
    exact .zero _

/-! ## Difference order -/

section

variable {A B : Type}

/-- Mixed site difference. -/
@[expose] def diff [Sub A] : List (Site × Word) → (Phase → A) → Phase → A
  | [], f, θ => f θ
  | s :: l, f, θ => diff l f (θ + single s.1 s.2) - diff l f θ

/-- Vanishing mixed differences when more than `n` distinct sites are used
(one increment each). For example, an arbitrary sum or integral of
two-site contributions has order 2. -/
@[expose] def Order [Zero A] [Sub A] (n : ℕ) (f : Phase → A) : Prop :=
  ∀ l : List (Site × Word), (l.map Prod.fst).Nodup → n < l.length → ∀ θ, diff l f θ = 0

/-- Has some finite order. -/
@[expose] def Spectral [Zero A] [Sub A] (f : Phase → A) : Prop := ∃ n, Order n f

theorem diff_translate [Sub A] (l) (f : Phase → A) (φ θ : Phase) :
    diff l (fun θ => f (θ + φ)) θ = diff l f (θ + φ) := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih =>
    rw [diff, diff, ih, ih, add_right_comm]

theorem diff_pair [Sub A] [Sub B] (l) (f : Phase → A) (g : Phase → B) (θ) :
    diff l (fun θ => (f θ, g θ)) θ = (diff l f θ, diff l g θ) := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih =>
    rw [diff, ih, ih]
    rfl

theorem diff_map [AddGroup A] [AddGroup B] {F : Type} [FunLike F A B]
    [AddMonoidHomClass F A B] (l) (e : F) (f : Phase → A) (θ) :
    diff l (fun θ => e (f θ)) θ = e (diff l f θ) := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih =>
    rw [diff, diff, ih, ih, map_sub]

section
variable [AddCommGroup A] (l : List (Site × Word)) (f g : Phase → A) (θ : Phase)

theorem diff_add : diff l (fun θ => f θ + g θ) θ = diff l f θ + diff l g θ := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih =>
    rw [diff, ih, ih, add_sub_add_comm]
    rfl

theorem diff_neg : diff l (fun θ => -f θ) θ = -diff l f θ := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih =>
    rw [diff, diff, ih, ih, neg_sub_neg, neg_sub]

theorem diff_sub : diff l (fun θ => f θ - g θ) θ = diff l f θ - diff l g θ := by
  simp only [sub_eq_add_neg, diff_add, diff_neg]

/-- Commute the outermost difference through. -/
theorem diff_cons_right (s : Site × Word) :
    diff (s :: l) f θ = diff l (fun θ => f (θ + single s.1 s.2) - f θ) θ := by
  rw [diff_sub, diff_translate, diff]

end

theorem diff_zero [AddGroup A] (l) (θ) : diff l (fun _ => (0 : A)) θ = 0 := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih => rw [diff, ih, ih, sub_self]

namespace Order

variable {m n : ℕ} {f : Phase → A}

theorem spectral [Zero A] [Sub A] (h : Order n f) : Spectral f := ⟨_, h⟩

theorem mono [Zero A] [Sub A] (h : Order m f) (mn : m ≤ n) : Order n f :=
  fun l hd hn => h l hd (mn.trans_lt hn)

theorem translate [Zero A] [Sub A] (h : Order n f) (φ : Phase) :
    Order n (fun θ => f (θ + φ)) := by
  intro l hd hn θ
  rw [diff_translate]
  exact h l hd hn _

theorem pair [Zero A] [Sub A] [Zero B] [Sub B] {g : Phase → B}
    (h : Order n f) (h' : Order n g) :
    Order n (fun θ => (f θ, g θ)) := by
  intro l hd hn θ
  rw [diff_pair, h l hd hn, h' l hd hn]
  rfl

theorem map [AddGroup A] [AddGroup B] {F : Type} [FunLike F A B]
    [AddMonoidHomClass F A B] (h : Order n f) (e : F) :
    Order n (fun θ => e (f θ)) := by
  intro l hd hn θ
  rw [diff_map, h l hd hn, map_zero]

variable [AddCommGroup A] {g : Phase → A}

theorem add (h : Order n f) (h' : Order n g) : Order n (fun θ => f θ + g θ) := by
  intro l hd hn θ
  rw [diff_add, h l hd hn, h' l hd hn, zero_add]

theorem neg (h : Order n f) : Order n (fun θ => -f θ) := by
  intro l hd hn θ
  rw [diff_neg, h l hd hn, neg_zero]

theorem sub (h : Order n f) (h' : Order n g) : Order n (fun θ => f θ - g θ) := by
  intro l hd hn θ
  rw [diff_sub, h l hd hn, h' l hd hn, sub_self]

end Order

theorem diff_eq_zero [AddCommGroup A] {f : Phase → A}
    {l : List (Site × Word)} {i : Site} (hi : i ∈ l.map Prod.fst)
    (hf : ∀ θ w, f (θ + single i w) = f θ) (θ : Phase) : diff l f θ = 0 := by
  induction l generalizing θ with
  | nil => simp at hi
  | cons s l ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · rw [diff_cons_right]
      simp only [hf, sub_self, diff_zero]
    · rw [diff, ih h, ih h, sub_self]

namespace Order

variable [AddCommGroup A] {n : ℕ} {f : Phase → A}

theorem of_updates {s : Finset Site} (hs : s.card ≤ n)
    (hf : ∀ i ∉ s, ∀ θ w, f (θ + single i w) = f θ) : Order n f := by
  intro l hd hn θ
  let t := (l.map Prod.fst).toFinset
  have ht : n < t.card := by
    unfold t
    rw [List.toFinset_card_of_nodup hd, List.length_map]
    exact hn
  have h : ¬ t ⊆ s := fun h => ht.not_ge ((Finset.card_le_card h).trans hs)
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
  exact diff_eq_zero (List.mem_toFinset.mp hi) (hf i hi') θ

theorem of_depends {s : Finset Site} (hs : s.card ≤ n)
    (hf : ∀ θ φ : Phase, (∀ i ∈ s, θ i = φ i) → f θ = f φ) : Order n f := by
  apply of_updates hs
  intro i hi θ w
  apply hf
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  rw [add_apply, single_ne h, add_zero]

theorem const (n : ℕ) (a : A) : Order n (fun _ => a) :=
  of_updates (s := ∅) (by simp) fun _ _ _ _ => rfl

theorem zero (n : ℕ) : Order n (fun _ => (0 : A)) := .const n _

theorem site (i : Site) (f : Word → A) : Order 1 (fun θ => f (θ i)) :=
  of_depends (s := {i}) (by simp) fun _ _ h => congrArg f (h i (by simp))

theorem sum {ι : Type} {s : Finset ι} {g : ι → Phase → A}
    (h : ∀ i ∈ s, Order n (g i)) : Order n (fun θ => ∑ i ∈ s, g i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Order

section

variable [AddCommGroup A] [AddCommGroup B] {C : Type} [AddCommGroup C]
variable {f : Phase → A} {g : Phase → B}

/-- Difference rule for bi-additive maps along an arbitrary list.
Use signed order so the induction also handles order −1 (zero). -/
private theorem diff_bi_zero (e : A → B → C)
    (h₁ : ∀ a a' b, e (a-a') b = e a b - e a' b)
    (h₂ : ∀ a b b', e a (b-b') = e a b - e a b')
    (l : List (Site × Word)) (m n : ℤ) (h : m + n < l.length)
    (hf : ∀ l', List.Sublist l' l → m < l'.length → ∀ θ, diff l' f θ = 0)
    (hg : ∀ l', List.Sublist l' l → n < l'.length → ∀ θ, diff l' g θ = 0)
    (θ : Phase) : diff l (fun θ => e (f θ) (g θ)) θ = 0 := by
  induction l generalizing f g m n with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at h
    change e (f θ) (g θ) = 0
    rcases lt_or_ge m 0 with hm | hm
    · rw [show f θ = 0 from hf [] .slnil (by simpa using hm) θ]
      simpa only [sub_self] using h₁ 0 0 (g θ)
    · rw [show g θ = 0 from hg [] .slnil (by simp; omega) θ]
      simpa only [sub_self] using h₂ (f θ) 0 0
  | cons s l ih =>
    let φ := single s.1 s.2
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have delta :
        (fun θ => e (f (θ+φ)) (g (θ+φ)) - e (f θ) (g θ)) =
        (fun θ => e (f (θ+φ) - f θ) (g (θ+φ)) + e (f θ) (g (θ+φ) - g θ)) := by
      funext _
      rw [h₁, h₂, sub_add_sub_cancel]
    rw [diff_cons_right, delta, diff_add]
    have z₁ : diff l (fun θ => e (f (θ+φ) - f θ) (g (θ+φ))) θ = 0 := by
      apply ih (f := fun θ => f (θ+φ) - f θ) (g := fun θ => g (θ+φ)) (m-1) n (by omega)
      · intro l' hl hlm θ
        rw [← diff_cons_right]
        exact hf _ (hl.cons_cons s) (by rw [List.length_cons]; omega) θ
      · intro l' hl hln θ
        rw [diff_translate]
        exact hg l' (hl.cons s) hln _
    have z₂ : diff l (fun θ => e (f θ) (g (θ+φ) - g θ)) θ = 0 := by
      apply ih (g := fun θ => g (θ+φ) - g θ) m (n-1) (by omega)
      · exact fun l' hl => hf l' (hl.cons s)
      · intro l' hl hln θ
        rw [← diff_cons_right]
        exact hg _ (hl.cons_cons s) (by rw [List.length_cons]; omega) θ
    rw [z₁, z₂, zero_add]

theorem Order.bi {m n : ℕ} (hf : Order m f) (hg : Order n g)
    (e : A → B → C)
    (h₁ : ∀ a a' b, e (a-a') b = e a b - e a' b)
    (h₂ : ∀ a b b', e a (b-b') = e a b - e a b') :
    Order (m+n) (fun θ => e (f θ) (g θ)) := by
  intro l hd hl
  refine diff_bi_zero e h₁ h₂ l m n (by omega) ?_ ?_
  · exact fun l' h h' => hf l' (hd.sublist (h.map _)) (by omega)
  · exact fun l' h h' => hg l' (hd.sublist (h.map _)) (by omega)

theorem Order.bilinear [Module K A] [Module K B] [Module K C]
    {m n : ℕ} (hf : Order m f) (hg : Order n g) (e : A →ₗ[K] B →ₗ[K] C) :
    Order (m+n) (fun θ => e (f θ) (g θ)) :=
  hf.bi hg (fun a b => e a b)
    (fun a a' b => by rw [map_sub, LinearMap.sub_apply])
    (fun _ _ _ => map_sub _ _ _)

end

theorem Order.mul [NonUnitalNonAssocRing A] {m n : ℕ} {f g : Phase → A}
    (hf : Order m f) (hg : Order n g) :
    Order (m+n) (fun θ => f θ * g θ) :=
  hf.bi hg (· * ·) sub_mul mul_sub

theorem Order.smul [Ring A] [AddCommGroup B] [Module A B] {m n : ℕ}
    {f : Phase → A} {g : Phase → B}
    (hf : Order m f) (hg : Order n g) :
    Order (m+n) (fun θ => f θ • g θ) :=
  hf.bi hg (· • ·) sub_smul smul_sub

theorem diff_pi {ι : Type} {C : ι → Type} [∀ i, Sub (C i)]
    (l) (f : Phase → ∀ i, C i) (θ) (i) :
    diff l f θ i = diff l (fun θ => f θ i) θ := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih => rw [diff, diff, Pi.sub_apply, ih, ih]

theorem order_pi {ι : Type} {C : ι → Type} [∀ i, Sub (C i)] [∀ i, Zero (C i)]
    {f : Phase → ∀ i, C i} {n : ℕ} :
    Order n f ↔ ∀ i, Order n (fun θ => f θ i) := by
  constructor
  · intro h i l hd hn θ
    rw [← diff_pi, h l hd hn]
    rfl
  · intro h l hd hn θ
    exact funext fun i => (diff_pi l f θ i).trans (h i l hd hn θ)

end

/-! ## Characters

To define the dot product without importing the site-sum API here, we
characterize it by increments. Among liftable functions this will be
uniquely specifying (by telescoping). See the torus theory.
-/

namespace Dot

@[expose] def Primitive (k : Phase) (f : Phase → K) : Prop :=
  Lifts f ∧ f 0 = 0 ∧
  ∀ θ i w, f (θ + single i w) = f θ + ∑ c, k i c * w c

end Dot

/-- Dot product, summing over sites and colors. -/
def dot (k : Phase) : Phase → K := Classical.epsilon (Dot.Primitive k)

theorem dot_spec (k : Phase) (h : ∃ f, Dot.Primitive k f) :
    Dot.Primitive k k.dot := Classical.epsilon_spec h

/-- Oscillation with the given label (or arbitrary phase as frequency). -/
@[expose] def wave (k θ : Phase) : KC := KC.phase (k.dot θ)

/-- Odd total charge (for labels). -/
@[expose] def Red (k : Phase) : Prop := k.wave deck = -1

@[simp] theorem abs_wave (k θ : Phase) : (k.wave θ).abs = 1 := KC.abs_phase _

@[simp] theorem wave_ne_zero (k θ : Phase) : k.wave θ ≠ 0 := KC.phase_ne_zero _

/-! ## Haar and Fourier coefficients -/

/-- Conditions for a Haar integral over `cube`. -/
structure IsHaar (μ : MeasureZ Phase) : Prop where
  finite : μ.Finite
  mass : μ.mass = 1
  invariant {f : Phase → K} : Lifts f → Per f → ∀ φ, (∫ᶻ θ, f (θ+φ) ∂μ) = integralZ μ f

/-- A Haar measure on phase space, carried by `cube`. -/
@[expose] def haar : MeasureZ Phase := MeasureZ.choose cube IsHaar

theorem haar_set : haar.set = cube := rfl

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section
variable {α : Type} {μ : MeasureZ α} {f : α → Phase → A}

theorem Per.integralZ (hf : ∀ x ∈ μ.set, Per (f x)) :
    Per (fun θ => ∫ᶻ x, f x θ ∂μ) :=
  fun _ _ hk => integralZ_congr fun _ hx => hf _ hx _ _ hk

theorem diff_integralZ (μ : MeasureZ α) (f : α → Phase → A) (l) (θ) :
    diff l (fun θ => ∫ᶻ x, f x θ ∂μ) θ = ∫ᶻ x, diff l (f x) θ ∂μ := by
  induction l generalizing θ with
  | nil => rfl
  | cons s l ih =>
    simp only [diff, ih, integralZ_sub]

theorem Order.integralZ {n : ℕ} (hf : ∀ x ∈ μ.set, Order n (f x)) :
    Order n (fun θ => ∫ᶻ x, f x θ ∂μ) := by
  intro l hd hn θ
  rw [diff_integralZ]
  calc
    _ = ∫ᶻ _ : α, (0 : A) ∂μ := integralZ_congr fun _ hx => hf _ hx _ hd hn θ
    _ = 0 := integralZ_zero μ

end

variable [Module KC A]

/-- Fourier coefficient for a complex vector shape. In applications
also assume `[IsScalarTower K KC A]`. -/
@[expose] def coeff (f : Phase → A) (k : Phase) : A :=
  ∫ᶻ θ, (-k).wave θ • f θ ∂haar

theorem coeff_congr {f g : Phase → A} (h : Set.EqOn f g cube) (k : Phase) :
    coeff f k = coeff g k :=
  integralZ_congr fun _ hθ => congrArg (_ • ·) (h hθ)

@[simp] theorem coeff_zero (k : Phase) : coeff (fun _ => (0 : A)) k = 0 := by
  simp only [coeff, smul_zero, integralZ_zero]

theorem coeff_add (f g : Phase → A) (k : Phase) :
    coeff (fun θ => f θ + g θ) k = coeff f k + coeff g k := by
  simp only [coeff, smul_add, integralZ_add]

theorem coeff_sub (f g : Phase → A) (k : Phase) :
    coeff (fun θ => f θ - g θ) k = coeff f k - coeff g k := by
  simp only [coeff, smul_sub, integralZ_sub]

theorem coeff_neg (f : Phase → A) (k : Phase) :
    coeff (fun θ => -f θ) k = -coeff f k := by
  simp only [coeff, smul_neg, integralZ_neg]

theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → Phase → A) (k : Phase) :
    coeff (fun θ => ∑ i ∈ s, f i θ) k = ∑ i ∈ s, coeff (f i) k := by
  simp only [coeff, Finset.smul_sum, integralZ_sum]

variable [IsScalarTower K KC A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Module KC B] [IsScalarTower K KC B]

theorem map_coeff (f : Phase → A) (k : Phase) (e : A →ₗ[KC] B) :
    e (coeff f k) = coeff (fun θ => e (f θ)) k := by
  calc
    _ = ∫ᶻ θ, e ((-k).wave θ • f θ) ∂haar := map_integralZ haar _ (e.restrictScalars K)
    _ = _ := by simp only [map_smul, coeff]

theorem coeff_smul (c : KC) (f : Phase → A) (k : Phase) :
    coeff (fun θ => c • f θ) k = c • coeff f k :=
  let e : A →ₗ[KC] A := {
    toFun := (c • ·)
    map_add' := smul_add c
    map_smul' := fun _ _ => smul_comm c _ _
  }
  (map_coeff f k e).symm

theorem coeff_smul_const (f : Phase → KC) (x : A) (k : Phase) :
    coeff (fun θ => f θ • x) k = coeff f k • x :=
  (map_coeff f k (LinearMap.toSpanSingleton KC A x)).symm

end

section

variable {A : Type} [AddCommGroup A] [Module K A]

/-- Nonzero Fourier signal, tested by K-linear maps. Useful for fields
with real values or components. Does **not** distinguish frequency
signs: it is unchanged by negating `k`. For oriented frequency support
with complex values, use `coeff ... ≠ 0` directly. Usually `k` ranges
over labels. -/
@[expose] def Signal (f : Phase → A) (k : Phase) : Prop :=
  ∃ e : A →ₗ[K] KC, coeff (fun θ => e (f θ)) k ≠ 0

theorem Signal.of_map {B : Type} [AddCommGroup B] [Module K B]
    (e : A →ₗ[K] B) {f : Phase → A} {k : Phase}
    (h : Signal (fun θ => e (f θ)) k) : Signal f k :=
  let ⟨g, hg⟩ := h
  ⟨g.comp e, hg⟩

end

end Phase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
