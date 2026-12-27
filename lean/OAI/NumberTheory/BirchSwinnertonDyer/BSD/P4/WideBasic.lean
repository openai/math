module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Fee
public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public section
noncomputable section

universe w v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4
namespace Wide

section SES
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B D : C} (i : A ⟶ B) (p : B ⟶ D)

/-- Kernel-cokernel pair, convenient formulation for preadditive
categories without all kernels or cokernels. -/
structure SES : Prop where
  zero : i ≫ p = 0
  mono : Mono i
  epi : Epi p
  kernel {Z : C} (f : Z ⟶ B) (h : f ≫ p = 0) : ∃ g, g ≫ i = f
  cokernel {Z : C} (f : B ⟶ Z) (h : i ≫ f = 0) : ∃ g, p ≫ g = f

attribute [reassoc] SES.zero

/-- A splitting (including that the composite `i ≫ p` vanishes). -/
structure Splitting where
  r : B ⟶ A
  s : D ⟶ B
  zero : i ≫ p = 0
  i_r : i ≫ r = 𝟙 A
  s_p : s ≫ p = 𝟙 D
  total : r ≫ i + p ≫ s = 𝟙 B

abbrev Splits : Prop := Nonempty (Splitting i p)

variable {i p}

attribute [reassoc] Splitting.zero Splitting.i_r Splitting.s_p

theorem Splits.ses (h : Splits i p) : SES i p := by
  let ⟨s⟩ := h
  constructor
  · exact s.zero
  · constructor; intro Z f g h
    simpa [s.i_r] using congrArg (· ≫ s.r) h
  · constructor; intro Z f g h
    simpa [s.s_p_assoc] using congrArg (s.s ≫ ·) h
  · intro Z f h
    refine ⟨f ≫ s.r, ?_⟩
    have := f ≫= s.total
    simpa [Preadditive.comp_add, show (f ≫ p ≫ s.s)=0 from by rw [← Category.assoc,h]; simp] using this
  · intro Z f h
    refine ⟨s.s ≫ f, ?_⟩
    simpa [Preadditive.add_comp,h] using congrArg (· ≫ f) s.total
end SES

/-- Raw local bands (naturality but not exactness).
Depth notation: `B k l` is the band from k to l; reversed
or empty intervals give zero. Transition maps decrease both endpoints. -/
structure BandData (C : Type u) [Category.{v} C] [Preadditive C] where
  B : ℝ → ℝ → C
  tr {k l k' l' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) : B k l ⟶ B k' l'
  empty {k l} (h : l ≤ k) : Limits.IsZero (B k l)
  tr_refl (k l) : tr (le_refl k) (le_refl l) = 𝟙 _
  tr_tr {k l k' l' k'' l'' : ℝ} (hk : k' ≤ k) (hl : l' ≤ l) (hk' : k'' ≤ k') (hl' : l'' ≤ l') :
    tr hk hl ≫ tr hk' hl' = tr (hk'.trans hk) (hl'.trans hl)

attribute [simp] BandData.tr_refl
attribute [reassoc (attr := simp)] BandData.tr_tr

def BandData.Exact {C : Type u} [Category.{v} C] [Preadditive C] (X : BandData C) : Prop :=
  ∀ ⦃k l m⦄ (hk : k ≤ l) (hl : l ≤ m), SES (X.tr hk le_rfl) (X.tr le_rfl hl)

structure Band (C : Type u) [Category.{v} C] [Preadditive C] extends BandData C where
  concat : toBandData.Exact

/-- Raw wide data with naturality but not exactness or detection.

`ceil` and `floor` are high and low thresholds, not necessarily integers.
Reads are from a pole vector with total ≥ ceil to a band whose start is
low enough to see the pole at that place. -/
structure Data (V : Type) (C : Type u) [Category.{v} C] [Preadditive C] where
  ceil : ℝ
  floor : ℝ
  localData : V → BandData C
  E : Pole V → C
  inc {a b} (ha : ceil ≤ deg a) (hab : a ≤ b) : E a ⟶ E b
  read (v : V) {k : ℝ} (l : ℝ) {a} (ha : ceil ≤ deg a) (hk : k ≤ -a v) :
    E a ⟶ (localData v).B k l
  inc_refl {a} (ha : ceil ≤ deg a) : inc ha le_rfl = 𝟙 _
  inc_inc {a b c} (ha : ceil ≤ deg a) (hab : a ≤ b) (hbc : b ≤ c) :
    inc ha hab ≫ inc (ha.trans (deg_mono hab)) hbc = inc ha (hab.trans hbc)
  inc_read {a b} (ha : ceil ≤ deg a) (hab : a ≤ b) (v : V) {k} (l) (hk : k ≤ -b v) :
    inc ha hab ≫ read v l (ha.trans (deg_mono hab)) hk =
      read v l ha (hk.trans (neg_le_neg (hab v)))
  read_tr (v) {k l k' l' a} (ha : ceil ≤ deg a) (hk : k ≤ -a v)
      (hk' : k' ≤ k) (hl : l' ≤ l) :
    read v l ha hk ≫ (localData v).tr hk' hl = read v l' ha (hk'.trans hk)

attribute [simp] Data.inc_refl
attribute [reassoc (attr := simp)] Data.inc_inc Data.inc_read Data.read_tr

/-- `Bump v a b` means that b is obtained by increasing the pole
at the single place v. -/
structure Bump {V : Type} (v : V) (a b : Pole V) : Prop where
  le : a ≤ b
  away : ∀ {w}, w ≠ v → a w = b w

namespace Data

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable (X : Data V C)

abbrev High (a : Pole V) := X.ceil ≤ deg a
abbrev Low (a : Pole V) := deg a ≤ X.floor

variable {X} {a b : Pole V}

theorem High.mono (ha : X.High a) (hab : a ≤ b) : X.High b :=
  ha.trans (deg_mono hab)

theorem Low.mono (hb : X.Low b) (hab : a ≤ b) : X.Low a :=
  (deg_mono hab).trans hb

variable (X)

structure Exact : Prop where
  band (v) : (X.localData v).Exact
  bump {v a b} (ha : X.High a) (h : Bump v a b) :
    SES (X.inc ha h.le) (X.read v (-a v) (ha.mono h.le) le_rfl)
  detect {v a b} (ha : X.Low a) (hb : X.High b) (h : Bump v a b) :
    Mono (X.read v (-a v) hb le_rfl)

/-- Existence of splittings for all bands, one-place increases
and one-place detections. -/
structure IsSplit : Prop where
  band (v) {k l m} (hk : k ≤ l) (hl : l ≤ m) :
    Splits ((X.localData v).tr hk le_rfl) ((X.localData v).tr le_rfl hl)
  bump {v a b} (ha : X.High a) (h : Bump v a b) :
    Splits (X.inc ha h.le) (X.read v (-a v) (ha.mono h.le) le_rfl)
  detect {v a b} (ha : X.Low a) (hb : X.High b) (h : Bump v a b) :
    IsSplitMono (X.read v (-a v) hb le_rfl)

theorem IsSplit.exact {X : Data V C} (hx : X.IsSplit) : X.Exact where
  band v _ _ _ hk hl := (hx.band v hk hl).ses
  bump ha h := (hx.bump ha h).ses
  detect ha hb h := by let := hx.detect ha hb h; infer_instance

end Data
end Wide

/-- A wide system with exactness and detection. Splittings, if needed,
are supplied by `X.IsSplit`. -/
structure Wide (V : Type) (C : Type u) [Category.{v} C] [Preadditive C] extends Wide.Data V C where
  exact : toData.Exact

namespace Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]

abbrev band (X : Wide V C) (v : V) : Band C := ⟨X.localData v, X.exact.band v⟩
@[simp] theorem band_toBandData (X : Wide V C) (v) :
    (X.band v).toBandData = X.localData v := rfl

namespace Band

variable (X : Band C)

theorem mono_tr {k k' : ℝ} (h : k' ≤ k) (l) : Mono (X.tr h (le_refl l)) := by
  rcases le_total k l with h'|h'
  · exact (X.concat h h').mono
  · exact (X.empty h').mono _

theorem epi_tr (k) {l l'} (h : l' ≤ l) : Epi (X.tr (le_refl k) h) := by
  rcases le_total k l' with h'|h'
  · exact (X.concat h' h).epi
  · exact (X.empty h').epi _

end Band

namespace Bump

variable {v : V} {a b c : Pole V}

theorem refl (v) (a : Pole V) : Bump v a a := ⟨le_rfl,fun _ ↦ rfl⟩

theorem trans (h : Bump v a b) (h' : Bump v b c) : Bump v a c :=
  ⟨h.le.trans h'.le,fun hne ↦ (h.away hne).trans (h'.away hne)⟩

theorem update {x : ℝ} (hx : a v ≤ x) : Bump v a (a.update v x) :=
  ⟨le_update le_rfl hx, fun h ↦ (update_of_ne _ _ h).symm⟩

theorem of_update {x : ℝ} (hx : x ≤ a v) : Bump v (a.update v x) a :=
  ⟨update_le le_rfl hx, fun h ↦ update_of_ne _ _ h⟩

theorem updates (v) (a : Pole V) {x y} (hxy : x ≤ y) :
    Bump v (a.update v x) (a.update v y) :=
  ⟨update_le_update le_rfl _ hxy, fun h ↦ by rw [update_of_ne _ _ h,update_of_ne _ _ h]⟩

end Bump

namespace Data

variable (X : Data V C)

/-- Raise to high by adjusting a single pole. -/
theorem raise (a : Pole V) (v : V) : ∃ b, X.High b ∧ Bump v a b := by
  refine ⟨a.update v (max ((X.ceil - deg a)+a v) (a v)), ?_, Bump.update (le_max_right ..)⟩
  rw [High,deg_update,← sub_le_iff_le_add', le_sub_iff_add_le]
  exact le_max_left ..

/-- Lower to low by adjusting a single pole. -/
theorem lower (a : Pole V) (v : V) : ∃ b, X.Low b ∧ Bump v b a := by
  refine ⟨a.update v (min ((X.floor - deg a)+a v) (a v)), ?_, Bump.of_update (min_le_right ..)⟩
  rw [Low,deg_update,← le_sub_iff_add_le',sub_le_iff_le_add]
  exact min_le_left ..

theorem exists_high_ge [Nonempty V] (a : Pole V) : ∃ b, X.High b ∧ a ≤ b :=
  let ⟨_,hb,h⟩ := X.raise a (Classical.arbitrary _); ⟨_,hb,h.le⟩

theorem raise_away [Nontrivial V] (a : Pole V) (v : V) :
    ∃ b, X.High b ∧ a ≤ b ∧ b v = a v :=
  let ⟨w,hw⟩ := exists_ne v
  let ⟨_,hb,h⟩ := X.raise a w
  ⟨_,hb,h.le,(h.away hw.symm).symm⟩

@[reassoc]
theorem short_read {a} (ha : X.High a) (v : V) {k} (hk : k ≤ -a v) {l}
    (hl : l ≤ -a v) : X.read v l ha hk = 0 := by
  rw [← X.read_tr v (l:=l) ha le_rfl hk le_rfl]
  rw [((X.localData v).empty hl).eq_of_tgt (X.read ..) 0]; simp

end Data

variable (X : Wide V C)

/-- A long enough band detects sections from any high anchor. -/
theorem exists_detect {a} (ha : X.High a) (v : V) :
    ∃ l, Mono (X.read v l ha le_rfl) :=
  let ⟨_,hb,h⟩ := X.lower a v; ⟨_,X.exact.detect hb ha h⟩

theorem read_ext {a} (ha : X.High a) (v : V) {Z} (f g : Z ⟶ X.E a)
    (h : ∀ l, f ≫ X.read v l ha le_rfl = g ≫ X.read v l ha le_rfl) : f = g :=
  let ⟨l,_hl⟩ := X.exists_detect ha v; (cancel_mono _).mp (h l)

end Wide
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
