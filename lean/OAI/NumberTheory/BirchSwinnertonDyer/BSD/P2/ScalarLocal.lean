module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarLayout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relax
public import Mathlib.Data.Set.Card

/-!
# Layouts on controlled families

Hard families have uniform bound on number of live axes and controlled
components. We express control by membership in a finite palette of
controlled values (pointwise, allowed to permute). This is equivalent to
covering the live axes by embeddings of a fixed finite window, with the
family there controlled in each pole/seam component. Soft families mean
after polynomial relaxation, for compatibility with all budget changes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι κ : Type} {u : ι → ℝ} {A P S : Type*}

section Palette

variable [AddCommGroup P] [Controls P]

/-- A finite palette of controlled values suffices to cover `s`. -/
def Palette (u : ι → ℝ) (s : ι → Set P) : Prop :=
  ∃ t : Set (Ctrl u P), t.Finite ∧ ∀ i, s i ⊆ (fun x => x i) '' t

namespace Palette

variable {s t : ι → Set P}

lemma mono (hs : Palette u s) (h : ∀ i, t i ⊆ s i) : Palette u t := by
  obtain ⟨a, ha, hs⟩ := hs
  exact ⟨a, ha, fun i => (h i).trans (hs i)⟩

lemma union (hs : Palette u s) (ht : Palette u t) :
    Palette u (fun i => s i ∪ t i) := by
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨b, hb, ht⟩ := ht
  refine ⟨_, ha.union hb, fun i => ?_⟩
  rw [Set.image_union]
  exact Set.union_subset_union (hs i) (ht i)

lemma singleton (x : Ctrl u P) : Palette u (fun i => {x i}) :=
  ⟨{x}, Set.finite_singleton _, fun _ => by rw [Set.image_singleton]⟩

lemma const (u : ι → ℝ) {s : Set P} (hs : s.Finite) : Palette u (fun _ => s) :=
  ⟨_, hs.image (Ctrl.const u), fun _ x hx => ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩

lemma range {K : Type*} [Finite K] (f : K → Ctrl u P) :
    Palette u (fun i => Set.range (fun k => f k i)) :=
  ⟨_, Set.finite_range f, fun _ _ ⟨k, h⟩ => ⟨_, ⟨k, rfl⟩, h⟩⟩

lemma reindex (hs : Palette u s) (f : κ → ι) {v : κ → ℝ} (hf : Lin v (u ∘ f)) :
    Palette v (s ∘ f) := by
  obtain ⟨a, ha, hs⟩ := hs
  refine ⟨_, ha.image (Ctrl.reindex f hf), fun i x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hs (f i) hx
  exact ⟨_, ⟨_, hy, rfl⟩, rfl⟩

lemma select (hs : Palette u s) {x} (hx : ∀ i, x i ∈ s i) : Controlled u x := by
  classical
  obtain ⟨a, ha, hs⟩ := hs
  have aux (b : Set (Ctrl u P)) (hb : b.Finite) :
      ∃ y : Ctrl u P, ∀ i, ∀ z ∈ b, z i = x i → y i = x i := by
    induction b, hb using Set.Finite.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert z b _ _ ih =>
      obtain ⟨y, h⟩ := ih
      refine ⟨⟨_, z.controlled.ite y.controlled (fun i => z i = x i)⟩, ?_⟩
      rintro i z' (rfl|hz) hi
      · simp [hi]
      · simp [h i z' hz hi]
  obtain ⟨y, hy⟩ := aux a ha
  apply y.controlled.congr
  intro i
  obtain ⟨z, hz, hi⟩ := hs i (hx i)
  exact hy i z hz hi

end Palette

end Palette

variable [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Controls P] [Controls S]

/-- A hard local family. -/
structure LocalFam (r : P) (u : ι → ℝ) (D : ι → Twist A P S) : Prop where
  bound : ∃ n : ℕ, ∀ i, ((D i).live r).encard ≤ n
  pole : Palette u (fun i => Set.range (D i).pole)
  seam : Palette u (fun i => Set.range (Function.uncurry (D i).seam))

namespace LocalFam

variable {r : P} {D E : ι → Twist A P S}

lemma finite (h : LocalFam r u D) (i : ι) : ((D i).live r).Finite := by
  obtain ⟨_, hn⟩ := h.bound
  exact Set.finite_of_encard_le_coe (hn i)

lemma reindex (h : LocalFam r u D) (f : κ → ι) {v : κ → ℝ} (hf : Lin v (u ∘ f)) :
    LocalFam r v (D ∘ f) :=
  ⟨h.bound.imp (fun _ hn _ => hn _), h.pole.reindex f hf, h.seam.reindex f hf⟩

lemma pole_controlled (h : LocalFam r u D) (a : ι → A) :
    Controlled u (fun i => (D i).pole (a i)) :=
  h.pole.select (fun _ => ⟨_, rfl⟩)

lemma seam_controlled (h : LocalFam r u D) (a b : ι → A) :
    Controlled u (fun i => (D i).seam (a i) (b i)) :=
  h.seam.select (fun i => ⟨(a i, b i), rfl⟩)

lemma const (u : ι → ℝ) {d : Twist A P S} (hd : (d.live r).Finite) :
    LocalFam r u (fun _ => d) where
  bound := ⟨_, fun _ => hd.cast_ncard_eq.ge⟩
  pole := by
    apply Palette.const
    apply ((hd.image d.pole).insert r).subset
    rintro _ ⟨a, rfl⟩
    by_cases h : a ∈ d.live r
    · exact Or.inr ⟨_, h, rfl⟩
    · exact Or.inl (Twist.pole_of_notMem_live h)
  seam := by
    apply Palette.const
    apply (((hd.prod hd).image (Function.uncurry d.seam)).insert 0).subset
    rintro _ ⟨⟨a,b⟩, rfl⟩
    by_cases h : a ∈ d.live r
    · by_cases k : b ∈ d.live r
      · exact Or.inr ⟨(a,b), ⟨h,k⟩, rfl⟩
      · exact Or.inl (Twist.seam_of_notMem_live' k a)
    · exact Or.inl (Twist.seam_of_notMem_live h b)

lemma boxplus (h : LocalFam r u D) (k : LocalFam r u E)
    (hd : ∀ i, Disjoint ((D i).live r) ((E i).live r)) :
    LocalFam r u (fun i => (D i).boxplus r (E i)) where
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    obtain ⟨m, hm⟩ := k.bound
    refine ⟨n+m, fun i => ?_⟩
    rw [Twist.live_boxplus (hd i), Nat.cast_add]
    exact (Set.encard_union_le ..).trans (add_le_add (hn i) (hm i))
  pole := by
    apply (h.pole.union k.pole).mono
    rintro i _ ⟨a, rfl⟩
    by_cases ha : a ∈ (D i).live r
    · have ha' := Set.disjoint_left.mp (hd i) ha
      exact Or.inl ⟨_, (Twist.boxplus_pole_of_notMem_right ha').symm⟩
    · exact Or.inr ⟨_, (Twist.boxplus_pole_of_notMem_left ha).symm⟩
  seam := by
    apply (h.seam.union k.seam).mono
    rintro i _ ⟨⟨a,b⟩, rfl⟩
    by_cases ha : a ∈ (D i).live r
    · have ha' := Set.disjoint_left.mp (hd i) ha
      exact Or.inl ⟨(a,b), (Twist.boxplus_seam_of_notMem_right ha' b).symm⟩
    · exact Or.inr ⟨(a,b), (Twist.boxplus_seam_of_notMem_left ha b).symm⟩

end LocalFam

open Filter

variable (A S) in
def localHard (r : P) : HardScope (Twist A P S) where
  Good D := (D.live r).Finite
  Fam := LocalFam r
  good := LocalFam.finite
  reindex h f hf := h.reindex f hf

variable (A S) in
def LocalLayout (r : P) : Layout A P S r where
  toScope := (localHard A S r).relax
  base := by change ((Twist.base r).live r).Finite; simp
  finite := id
  const _ _ h := Eventually.of_forall fun _ => LocalFam.const _ h
  good_boxplus h k _ := (h.union k).subset (Twist.live_boxplus_subset ..)
  fam_boxplus h k hd := (Eventually.and h k).mono fun _ p => LocalFam.boxplus p.1 p.2 hd

lemma LocalFam.soft {b : Budget ι} {r : P} {D}
    (h : LocalFam r b.u D) : (LocalLayout A S r).Fam b D :=
  (localHard A S r).soft h

variable (A S) in
/-- All rectangles (all widths). -/
def RectLayout (r : P) : Layout A P S r :=
  (LocalLayout A S r).cut (fun D => D.seam = 0) rfl (by
    intros D E _ _ _ h k
    rw [Twist.boxplus_seam, h, k, add_zero])

variable [Nulls S]

variable (A S) in
/-- All twists with null seams. -/
def NullLayout (r : P) : Layout A P S r :=
  (LocalLayout A S r).cut Twist.Null (Twist.null_base r)
    (fun _ _ _ _ _ h k => h.boxplus k)

section

variable [IsOrderedAddMonoid S]

variable (A S) in
/-- Negative null seams. -/
def NegLayout (r : P) : Layout A P S r :=
  (LocalLayout A S r).cut (fun D => D.Null ∧ D.seam ≤ 0)
    ⟨Twist.null_base r, le_rfl⟩ (by
      intros D E _ _ _ h k
      refine ⟨h.1.boxplus k.1, ?_⟩
      rw [Twist.boxplus_seam]
      exact add_nonpos h.2 k.2)

variable (A S) in
/-- Positive null seams. -/
def PosLayout (r : P) : Layout A P S r :=
  (LocalLayout A S r).cut (fun D => D.Null ∧ 0 ≤ D.seam)
    ⟨Twist.null_base r, le_rfl⟩ (by
      intros D E _ _ _ h k
      refine ⟨h.1.boxplus k.1, ?_⟩
      rw [Twist.boxplus_seam]
      exact add_nonneg h.2 k.2)

end

section

variable [PartialOrder P] [Mass P ℝ] [Mass S ℝ]

variable (A S) in
/-- Null wide twists; here allowances can be taken zero. -/
def WideNullLayout {r : P} (hr : 0 ≤ mass r) : Layout A P S r :=
  (LocalLayout A S r).cut (fun D => D.Null ∧ ∀ a, 0 ≤ D.width a)
    ⟨Twist.null_base r, by simpa only [Twist.width_base] using fun _ => hr⟩
    (fun _ _ _ _ hd h k => ⟨h.1.boxplus k.1, Twist.boxplus_width_nonneg h.2 k.2 hd⟩)

lemma wideNull_le_null {r : P} (hr : 0 ≤ mass r) :
    WideNullLayout A S hr ≤ NullLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => h.2.1)

end

variable {r : P}

omit [AddCommGroup P] [Controls P] [Controls S] in
lemma Twist.null_of_seam_eq_zero {D : Twist A P S} (h : D.seam = 0) : D.Null := by
  intro a b
  rw [h]
  exact (nulls S).zero_mem

lemma rect_le_null : RectLayout A S r ≤ NullLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => Twist.null_of_seam_eq_zero h.2)

variable [IsOrderedAddMonoid S]

lemma rect_le_neg : RectLayout A S r ≤ NegLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => ⟨Twist.null_of_seam_eq_zero h.2, h.2.le⟩)

lemma rect_le_pos : RectLayout A S r ≤ PosLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => ⟨Twist.null_of_seam_eq_zero h.2, h.2.ge⟩)

lemma neg_le_null : NegLayout A S r ≤ NullLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => h.2.1)

lemma pos_le_null : PosLayout A S r ≤ NullLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => h.2.1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
