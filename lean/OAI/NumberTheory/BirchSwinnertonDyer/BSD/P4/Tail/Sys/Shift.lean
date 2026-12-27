module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys
public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Translation and strictness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys

open CategoryTheory Limits Opposite Filter

universe v u

variable {C : Type u} [Category.{v} C]
variable {X Y Z : Sys C} {d : ℝ}

/-- Translate an index. -/
def slide (d : ℝ) : ℝ ⥤ ℝ where
  obj h := h + d
  map f := homOfLE (add_le_add_left f.le d)

/-- Translate a tower. -/
abbrev towerShift (d : ℝ) : Tower C ⥤ Tower C :=
  (Functor.whiskeringLeft ..).obj (slide d).op

/-- Translate an object. -/
def move (d : ℝ) (X : Sys C) : Sys C := ⟨(towerShift d).obj X.tw⟩

lemma eventually_slide (d : ℝ) {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t in atTop, P (t + d) :=
  (tendsto_atTop_add_const_right _ d tendsto_id).eventually h

/-- Translate a morphism. -/
def moveMap (d : ℝ) (f : X ⟶ Y) : move d X ⟶ move d Y :=
  hom (fun h => rep f (h+d)) ((eventually_slide d (natural f)).mono
    fun _ hf _ p => hf _ (add_le_add_left p d))

lemma rep_moveMap (d : ℝ) (f : X ⟶ Y) :
    ∀ᶠ h in atTop, rep (moveMap d f) h = rep f (h+d) :=
  rep_hom ..

/-- Translate systems. -/
def shift (d : ℝ) : Sys C ⥤ Sys C where
  obj := move d
  map := moveMap d
  map_id X := ext (by
    filter_upwards [rep_moveMap d (𝟙 X), eventually_slide d (rep_id X),
      rep_id (move d X)] with h a b c
    exact a.trans (b.trans c.symm))
  map_comp f g := ext (by
    filter_upwards [rep_moveMap d (f ≫ g), eventually_slide d (rep_comp f g),
      rep_moveMap d f, rep_moveMap d g, rep_comp (moveMap d f) (moveMap d g)]
      with h a b u v c
    erw [a, b, c, u, v])

lemma rep_shift (d : ℝ) (f : X ⟶ Y) :
    ∀ᶠ h in atTop, rep ((shift d).map f) h = rep f (h+d) :=
  rep_moveMap d f

lemma shift_q_map (d : ℝ) {X Y : Tower C} (f : X ⟶ Y) :
    (shift d).map (q.map f) = q.map ((towerShift d).map f) :=
  ext (by
    filter_upwards [rep_shift d (q.map f), eventually_slide d (rep_q f),
      rep_q ((towerShift d).map f)] with h a b c
    exact a.trans (b.trans c.symm))

/-- Compatibility of translation with the quotient. -/
def shiftQ (d : ℝ) : q ⋙ shift d ≅ towerShift d ⋙ (q (C := C)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    change (shift d).map (q.map f) ≫ 𝟙 _ = 𝟙 _ ≫ q.map ((towerShift d).map f)
    erw [Category.comp_id, Category.id_comp, shift_q_map]

section
variable [Abelian C] (d : ℝ)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

instance : PreservesFiniteLimits (shift (C := C) d) :=
  leftExact _ _ (shiftQ d)
instance : PreservesFiniteColimits (shift (C := C) d) :=
  rightExact _ _ (shiftQ d)
instance : (shift (C := C) d).Additive :=
  Functor.additive_of_preserves_binary_products _

end

/-- Tower transition from a nonnegative shift. -/
def towerTr (hd : 0 ≤ d) (X : Tower C) : (towerShift d).obj X ⟶ X where
  app _ := X.map (homOfLE (le_add_of_nonneg_right hd)).op
  naturality i _ f := (X.map_comp _ _).symm.trans
    (X.map_comp (homOfLE (le_add_of_nonneg_right (a := i.unop) hd)).op f)

/-- Transition from a nonnegative shift. -/
def tr (hd : 0 ≤ d) (X : Sys C) : (shift d).obj X ⟶ X :=
  q.map (towerTr hd X.tw)

@[reassoc]
lemma tr_naturality (hd : 0 ≤ d) (f : X ⟶ Y) :
    (shift d).map f ≫ tr hd Y = tr hd X ≫ f := by
  apply ext
  filter_upwards [rep_comp ((shift d).map f) (tr hd Y), rep_comp (tr hd X) f,
    rep_q (towerTr hd X.tw), rep_q (towerTr hd Y.tw), rep_shift d f, natural f]
    with h a b c e g n
  rw [a, b]
  unfold tr
  erw [c, e, g]
  exact (n _ (le_add_of_nonneg_right hd)).symm

/-- The transition as a natural transformation. -/
def trNat (hd : 0 ≤ d) : shift d ⟶ 𝟭 (Sys C) where
  app := tr hd
  naturality _ _ f := tr_naturality hd f

lemma rep_tr (hd : 0 ≤ d) (X : Sys C) :
    ∀ᶠ h in atTop, rep (tr hd X) h = X.trans (le_add_of_nonneg_right hd) :=
  rep_q (towerTr hd X.tw)

/-- Transition by one unit. -/
abbrev tr1 (X : Sys C) : (shift 1).obj X ⟶ X := tr zero_le_one X

/-- Transitions are monic on a tail. -/
def Strict (X : Sys C) : Prop :=
  Mono (tr1 X)

private lemma of_short (P : ∀ {h k : ℝ}, h ≤ k → Prop)
    (comp : ∀ {h k l} (p : h ≤ k) (q : k ≤ l), P p → P q → P (p.trans q))
    (s : ∀ᶠ h in atTop, ∀ k (p : h ≤ k), k ≤ h + 1 → P p) :
    ∀ᶠ h in atTop, ∀ k (p : h ≤ k), P p := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp s
  filter_upwards [eventually_ge_atTop a] with h hh k p
  obtain ⟨n, hn⟩ := exists_nat_gt (k - h)
  induction n generalizing h with
  | zero =>
    simp only [Nat.cast_zero, sub_neg] at hn
    exact (not_lt_of_ge p hn).elim
  | succ n ih =>
    rcases le_total k (h + 1) with q|q
    · exact ha h hh k p q
    have r : h ≤ h + 1 := le_add_of_nonneg_right zero_le_one
    refine comp r q (ha _ hh _ _ le_rfl) (ih _ (hh.trans r) q ?_)
    rwa [← sub_sub, sub_lt_iff_lt_add, ← Nat.cast_succ]

variable [Abelian C]

lemma mono_tr_iff (hd : 0 ≤ d) (X : Sys C) :
    Mono (tr hd X) ↔ ∀ᶠ h in atTop, Mono (X.trans (h := h) (le_add_of_nonneg_right hd)) := by
  rw [mono_iff]
  apply eventually_congr
  filter_upwards [rep_tr hd X] with i a
  erw [a]

lemma strict_iff (X : Sys C) :
    Strict X ↔ ∀ᶠ h in atTop, ∀ k (p : h ≤ k), Mono (X.trans p) := by
  rw [Strict, tr1, mono_tr_iff]
  refine ⟨fun s => ?_, fun s => s.mono fun _ h => h _ _⟩
  apply of_short
  · intro h k l p q hp hq
    rw [← trans_trans X p q]
    infer_instance
  obtain ⟨a, ha⟩ := eventually_atTop.mp s
  filter_upwards [eventually_ge_atTop (a+1)] with h hh k p q
  obtain ⟨l, rfl⟩ : ∃ l : ℝ, k = l + 1 := ⟨_, (sub_add_cancel k 1).symm⟩
  have r : l ≤ h := (add_le_add_iff_right 1).mp q
  have : Mono (X.trans p ≫ X.trans r) := by
    rw [trans_trans]
    exact ha l ((add_le_add_iff_right 1).mp (hh.trans p))
  exact mono_of_mono _ (X.trans r)

lemma epi_tr1_iff (X : Sys C) :
    Epi (tr1 X) ↔ ∀ᶠ h in atTop, ∀ k (p : h ≤ k), Epi (X.trans p) := by
  rw [epi_iff]
  constructor
  · intro e
    apply of_short
    · intro h k l p q hp hq
      rw [← trans_trans X p q]
      infer_instance
    filter_upwards [e, rep_tr zero_le_one X] with h hh hn k p q
    have : Epi (X.trans q ≫ X.trans p) := by
      rw [trans_trans]
      erw [hn] at hh
      exact hh
    exact epi_of_epi (X.trans q) _
  · intro e
    filter_upwards [e, rep_tr zero_le_one X] with h hh hn
    erw [hn]
    exact hh _ _

lemma Strict.mono (s : Strict X) (hd : 0 ≤ d) : Mono (tr hd X) :=
  (mono_tr_iff hd X).mpr (((strict_iff X).mp s).mono fun _ h => h _ _)

lemma Strict.of_mono (f : X ⟶ Y) [Mono f] (s : Strict Y) : Strict X := by
  unfold Strict at s
  have : Mono (tr1 X ≫ f) := by
    rw [← tr_naturality]
    exact mono_comp _ _
  exact mono_of_mono _ f

lemma Strict.shift (s : Strict X) (d : ℝ) : Strict ((shift d).obj X) := by
  rw [strict_iff] at s ⊢
  filter_upwards [eventually_slide d s] with h hh k p
  exact hh _ (add_le_add_left p d)

omit [Abelian C] in
lemma strict_of_limit {J : Type*} [Category* J] (F : J ⥤ Sys C)
    [PreservesLimit F (shift 1)] {c : Cone F} (hc : IsLimit c)
    (s : ∀ j, Strict (F.obj j)) : Strict c.pt := by
  constructor
  intro A g h e
  apply (isLimitOfPreserves (shift 1) hc).hom_ext
  intro j
  change g ≫ (shift 1).map (c.π.app j) = h ≫ (shift 1).map (c.π.app j)
  have : Mono (tr1 (F.obj j)) := s j
  rw [← cancel_mono (tr1 (F.obj j)), Category.assoc, Category.assoc,
    tr_naturality, reassoc_of% e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys
