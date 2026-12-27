module
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]

/-- Compatible projections to tails. No condition that bounded projections separate.
-/
structure Trim (A : C) where
  tail : ℝ → (A ⟶ A)
  meet (a b : ℝ) : tail a ≫ tail b = tail (max a b)

variable {A B : C}

namespace Trim

attribute [reassoc] meet

variable (T : Trim A)

def band (a b : ℝ) : A ⟶ A := T.tail a - T.tail b

@[reassoc]
lemma join (a b c : ℝ) : T.band a b + T.band b c = T.band a c := by
  simp [band]

@[simp]
lemma band_self (a : ℝ) : T.band a a = 0 := sub_self ..

omit [Preadditive C] in
@[reassoc]
lemma tail_tail {a b : ℝ} (h : a ≤ b) : T.tail a ≫ T.tail b = T.tail b :=
  (T.meet a b).trans (by rw [max_eq_right h])

omit [Preadditive C] in
@[reassoc]
lemma tail_tail' {a b : ℝ} (h : a ≤ b) : T.tail b ≫ T.tail a = T.tail b :=
  (T.meet b a).trans (by rw [max_eq_left h])

@[reassoc]
lemma tail_band {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    T.tail a ≫ T.band b c = T.band b c := by
  rw [band, Preadditive.comp_sub, T.tail_tail h, T.tail_tail (h.trans k)]

@[reassoc]
lemma tail_band_zero {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    T.tail c ≫ T.band a b = 0 := by
  rw [band, Preadditive.comp_sub, T.tail_tail' (h.trans k), T.tail_tail' k, sub_self]

@[reassoc]
lemma band_band {a b c d : ℝ} (h : a ≤ b) (k : b ≤ c) (l : c ≤ d) :
    T.band a d ≫ T.band b c = T.band b c := by
  rw [band, Preadditive.sub_comp, T.tail_band h k, T.tail_band_zero k l, sub_zero]

@[reassoc]
lemma tail_zero (f : B ⟶ A) {a b : ℝ} (hf : f ≫ T.tail a = 0) (h : a ≤ b) :
    f ≫ T.tail b = 0 := by
  rw [← T.tail_tail h, ← Category.assoc, hf, zero_comp]

@[reassoc]
lemma band_zero (f : B ⟶ A) {a b c d : ℝ} (hf : f ≫ T.band a d = 0)
    (h : a ≤ b) (k : b ≤ c) (l : c ≤ d) :
    f ≫ T.band b c = 0 := by
  rw [← T.band_band h k l, ← Category.assoc, hf, zero_comp]

/-- The invisible subobject. -/
structure Germ (K : C) where
  j : K ⟶ A
  mono : Mono j
  high (a : ℝ) : j ≫ T.tail a = j
  universal {W : C} (x : W ⟶ A) (h : ∀ a, x ≫ T.tail a = x) :
    ∃ y, y ≫ j = x

attribute [instance] Germ.mono
attribute [reassoc (attr := simp)] Germ.high

@[reassoc (attr := simp)]
lemma Germ.j_band {K : C} (g : T.Germ K) (a b : ℝ) : g.j ≫ T.band a b = 0 := by
  simp [Trim.band]

end Trim

structure Shelf where
  A : C

structure Scan (X K : C) extends Shelf (C:=C), Trim A where
  germ : toTrim.Germ K
  p : X ⟶ A
  section_ : ∃ s, s ≫ p = 𝟙 _

namespace Scan

variable {X Y Z K L M : C} (S : Scan X K) (T : Scan Y L) (U : Scan Z M)

def lift : S.A ⟶ X := S.section_.choose

omit [Preadditive C] in
@[reassoc (attr := simp)]
lemma lift_p : S.lift ≫ S.p = 𝟙 _ := S.section_.choose_spec

instance : Epi S.p where
  left_cancellation _ _ h := by
    simpa using S.lift ≫= h

/-- Output bands starting at or above `o` need only corresponding input bands,
with displacement in [d,D]. -/
def Narrow (f : X ⟶ Y) (o d D : ℝ) : Prop :=
  ∀ {a b : ℝ}, o ≤ a → a ≤ b → ∀ {W : C} (x : W ⟶ X),
    x ≫ S.p ≫ S.band (a - D) (b - d) = 0 →
    x ≫ f ≫ T.p ≫ T.band a b = 0

structure Gain (f : X ⟶ Y) (o d D : ℝ) : Prop where
  le : d ≤ D
  band : S.Narrow T f o d D
  tail {a : ℝ} (h : o ≤ a) {W : C} (x : W ⟶ X) :
    x ≫ S.p ≫ S.tail (a - D) = 0 → x ≫ f ≫ T.p ≫ T.tail a = 0

namespace Gain

lemma id (o : ℝ) : S.Gain S (𝟙 X) o 0 0 where
  le := le_rfl
  band := by intros a b _ _ W x; simp
  tail := by intro a ha W x; simp

lemma zero {o d D : ℝ} (h : d ≤ D) : S.Gain T 0 o d D where
  le := h
  band := by intros a b _ _ W x; simp
  tail := by intros; simp

variable {S T U} {f g : X ⟶ Y} {o d D : ℝ}

lemma add (hf : S.Gain T f o d D) (hg : S.Gain T g o d D) : S.Gain T (f+g) o d D where
  le := hf.le
  band := by
    intro a b ha hab W x hx
    simp [hf.band ha hab x hx, hg.band ha hab x hx]
  tail ha _ x hx := by simp [hf.tail ha x hx, hg.tail ha x hx]

lemma neg (hf : S.Gain T f o d D) : S.Gain T (-f) o d D where
  le := hf.le
  band := by
    intro a b ha hab W x hx
    simp [hf.band ha hab x hx]
  tail ha _ x hx := by simp [hf.tail ha x hx]

lemma relax (hf : S.Gain T f o d D) {o' d' D'} (ho : o ≤ o') (hd : d' ≤ d)
    (hD : D ≤ D') : S.Gain T f o' d' D' where
  le := hd.trans (hf.le.trans hD)
  band := by
    intro a b ha hab W x hx
    apply hf.band (ho.trans ha) hab
    rw [← Category.assoc] at hx ⊢
    exact S.band_zero _ hx (by linarith) (sub_le_sub hab hf.le) (by linarith)
  tail ha _ x hx := by
    apply hf.tail (ho.trans ha)
    rw [← Category.assoc] at hx ⊢
    exact S.tail_zero _ hx (by linarith)

lemma comp (hf : S.Gain T f o d D) {o' d' D' : ℝ} {k : Y ⟶ Z}
    (hk : T.Gain U k o' d' D') {a} (ho : o + D' ≤ a) (ho' : o' ≤ a) :
    S.Gain U (f ≫ k) a (d+d') (D+D') where
  le := add_le_add hf.le hk.le
  band := by
    intro b c hb hbc W x hx
    rw [Category.assoc, ← Category.assoc x]
    apply hk.band (ho'.trans hb) hbc
    rw [Category.assoc]
    apply hf.band (by linarith) (sub_le_sub hbc hk.le)
    rwa [sub_sub, sub_sub, add_comm D', add_comm d']
  tail hb _ x hx := by
    rw [Category.assoc, ← Category.assoc x]
    apply hk.tail (ho'.trans hb)
    rw [Category.assoc]
    apply hf.tail (by linarith)
    rwa [sub_sub, add_comm D']

end Gain

/-- No invisible arrows in the target steps from this particular source. -/
def SeparatedOn (W : C) : Prop :=
  ∀ x : W ⟶ S.A, (∀ a, x ≫ S.tail a = x) → x = 0

lemma tail_high {W : C} (x : W ⟶ S.A) (a : ℝ) (h : ∀ b ≥ a, x ≫ S.band a b = 0)
    (c : ℝ) : (x ≫ S.tail a) ≫ S.tail c = x ≫ S.tail a := by
  rw [Category.assoc, S.meet]
  exact (sub_eq_zero.mp (by simpa [Trim.band] using h _ (le_max_left a c))).symm

variable {S T U} {f g : X ⟶ Y} {o d D : ℝ}

lemma Narrow.gain (hf : S.Narrow T f o d D) (hle : d ≤ D) (h : T.SeparatedOn X) :
    S.Gain T f o d D where
  le := hle
  band := hf
  tail := by
    intro a ha W x hx
    let r := 𝟙 X - S.p ≫ S.tail (a - D) ≫ S.lift
    have hh : (r ≫ f ≫ T.p) ≫ T.tail a = 0 := by
      apply h
      apply T.tail_high
      intro b hb
      rw [Category.assoc, Category.assoc]
      apply hf ha hb
      simp [r, S.tail_band le_rfl (sub_le_sub hb hle)]
    have e : x ≫ r = x := by simp [r, reassoc_of% hx]
    rw [← e, Category.assoc, ← Category.assoc f, ← Category.assoc r, hh, comp_zero]


variable (S T)

/-- The full input agrees eventually with a specified invisible input. -/
def Sync {W : C} (x : W ⟶ X) (y : W ⟶ K) : Prop :=
  ∃ a, x ≫ S.p ≫ S.tail a = y ≫ S.germ.j

/-- Intertwining up to finite error. Encodes a graph between categories. -/
def Link (f : X ⟶ Y) (g : K ⟶ L) : Prop :=
  ∀ ⦃W : C⦄ ⦃x : W ⟶ X⦄ ⦃y : W ⟶ K⦄, S.Sync x y → T.Sync (x ≫ f) (y ≫ g)

section
variable {S} {W : C} {x x' : W ⟶ X} {y y' : W ⟶ K}

omit [Preadditive C] in
lemma sync_tail [Preadditive C] {X K : C} {S : Scan X K} {W : C} {x : W ⟶ X} {y : W ⟶ K}
    {a b} (h : x ≫ S.p ≫ S.tail a = y ≫ S.germ.j) (hab : a ≤ b) :
    x ≫ S.p ≫ S.tail b = y ≫ S.germ.j := by
  simpa [S.tail_tail hab] using h =≫ S.tail b

lemma Sync.unique (h : S.Sync x y) (h' : S.Sync x y') : y = y' := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  rw [← cancel_mono S.germ.j, ← sync_tail ha (le_max_left a b), ← sync_tail hb (le_max_right a b)]

lemma Sync.add (h : S.Sync x y) (h' : S.Sync x' y') :
    S.Sync (x + x') (y + y') := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨max a b, by simp [sync_tail ha (le_max_left a b), sync_tail hb (le_max_right a b)]⟩

lemma Sync.neg (h : S.Sync x y) : S.Sync (-x) (-y) :=
  ⟨h.choose, by simp [h.choose_spec]⟩

omit [Preadditive C] in
lemma sync_lift [Preadditive C] {X K : C} (S : Scan X K) {W : C} (y : W ⟶ K) :
    S.Sync (y ≫ S.germ.j ≫ S.lift) y := ⟨0, by simp⟩

end

omit [Preadditive C] in
lemma link_id [Preadditive C] {X K : C} (S : Scan X K) : S.Link S (𝟙 X) (𝟙 K) := by
  intro W x y h; simpa

lemma link_zero : S.Link T 0 0 := by
  intro W x y h; exact ⟨0, by simp⟩

variable {S T}

namespace Link
variable {j j' : K ⟶ L}

lemma add (h : S.Link T f j) (h' : S.Link T g j') :
    S.Link T (f + g) (j + j') := by
  intro W x y e
  simpa using (h e).add (h' e)

lemma neg (h : S.Link T f j) : S.Link T (-f) (-j) := by
  intro W x y e
  simpa using (h e).neg

omit [Preadditive C] in
lemma comp [Preadditive C] {X Y Z K L M : C} {S : Scan X K} {T : Scan Y L} {U : Scan Z M}
    {f : X ⟶ Y} {j : K ⟶ L} {f' : Y ⟶ Z} {p : L ⟶ M}
    (h : S.Link T f j) (h' : T.Link U f' p) :
    S.Link U (f ≫ f') (j ≫ p) := by
  intro W x y e
  simpa using h' (h e)

lemma unique (h : S.Link T f j) (h' : S.Link T f j') : j = j' := by
  simpa using (h <| S.sync_lift (𝟙 K)).unique (h' <| S.sync_lift (𝟙 K))

end Link

namespace Gain

lemma factor (hf : S.Gain T f o d D) {a} (ha : o ≤ a) :
    f ≫ T.p ≫ T.tail a =
      S.p ≫ S.tail (a - D) ≫ S.lift ≫ f ≫ T.p ≫ T.tail a := by
  have h := hf.tail ha (𝟙 _ - S.p ≫ S.tail (a - D) ≫ S.lift)
    (by simp [S.meet])
  rwa [Preadditive.sub_comp, sub_eq_zero, Category.id_comp, Category.assoc, Category.assoc] at h

lemma sync_lift (hf : S.Gain T f o d D) :
    ∃ j, T.Sync ((S.germ.j ≫ S.lift) ≫ f) j := by
  let x := S.germ.j ≫ S.lift ≫ f ≫ T.p
  have h (b) (hb : o ≤ b) : x ≫ T.band o b = 0 := by
    simpa [x] using hf.band le_rfl hb (S.germ.j ≫ S.lift) (by simp)
  obtain ⟨j,hj⟩ := T.germ.universal _ (T.tail_high x o h)
  exact ⟨j,o, by simp [x,hj]⟩

lemma link_of_sync_lift (hf : S.Gain T f o d D) {j}
    (hj : T.Sync ((S.germ.j ≫ S.lift) ≫ f) j) :
    S.Link T f j := by
  obtain ⟨a,ha⟩ := hj
  intro W x y h
  obtain ⟨b,hb⟩ := h
  let c := max (max o a) (b + D)
  refine ⟨c, ?_⟩
  rw [Category.assoc, hf.factor ((le_max_left o a).trans (le_max_left ..)),
      reassoc_of% (sync_tail hb (show b ≤ c - D from le_sub_iff_add_le.mpr (le_max_right ..)))]
  simp only [Category.assoc]
  apply congrArg (y ≫ ·)
  simpa using sync_tail ha ((le_max_right o a).trans (show max o a ≤ c from le_max_left ..))

lemma exists_link (hf : S.Gain T f o d D) : ∃ j, S.Link T f j := by
  obtain ⟨j,hj⟩ := hf.sync_lift
  exact ⟨j,hf.link_of_sync_lift hj⟩

end Gain

variable {j j' : K ⟶ L}

lemma Link.transfer (h : S.Link T f j) (h' : S.Link T g j') (e : f = g) : j = j' := by
  cases e
  exact h.unique h'

lemma Link.sub (h : S.Link T f j) (h' : S.Link T g j') :
    S.Link T (f - g) (j - j') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

lemma Link.sum {ι : Type*} (s : Finset ι) {f : ι → (X ⟶ Y)} {j : ι → (K ⟶ L)}
    (h : ∀ i, S.Link T (f i) (j i)) : S.Link T (∑ i ∈ s, f i) (∑ i ∈ s, j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.link_zero T
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

lemma Gain.sum {ι : Type*} (s : Finset ι) {f : ι → (X ⟶ Y)}
    (hle : d ≤ D) (h : ∀ i, S.Gain T (f i) o d D) :
    S.Gain T (∑ i ∈ s, f i) o d D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gain.zero S T (o := o) hle
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

/-- In fact, matching germ inputs give matching germ outputs from
the stated propagation threshold onwards. -/
@[reassoc]
lemma Gain.sync_tail (hf : S.Gain T f o d D) (hl : S.Link T f j)
    {a} (ha : o ≤ a)
    {W : C} {x : W ⟶ X} {y : W ⟶ K}
    (h : x ≫ S.p ≫ S.tail (a-D) = y ≫ S.germ.j) :
    x ≫ f ≫ T.p ≫ T.tail a = y ≫ j ≫ T.germ.j := by
  obtain ⟨b,hb⟩ := hl ⟨_,h⟩
  have hzero : x ≫ f ≫ T.p ≫ T.band a (max a b) = 0 := by
    apply hf.band ha (le_max_left ..)
    rw [← S.tail_band le_rfl (sub_le_sub (le_max_left ..) hf.le), reassoc_of% h]
    simp
  rw [Trim.band, Preadditive.comp_sub, Preadditive.comp_sub, Preadditive.comp_sub] at hzero
  rw [sub_eq_zero.mp hzero]
  simpa using Scan.sync_tail hb (le_max_right a b)

end Scan
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
