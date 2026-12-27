module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic

/-!
# Filling a Wide shape

To specify opaque wide systems whose `ceil`, `floor`, `E` and bands are definitionally
specified; along with the split property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4


open CategoryTheory
namespace Wide

universe v u

structure Shape (V : Type) (C : Type u) where
  ceil : ℝ
  floor : ℝ
  E : Pole V → C
  B : V → ℝ → ℝ → C

namespace Shape

variable {V : Type} {C : Type u} (s : Shape V C)

abbrev High (a : Pole V) := s.ceil ≤ deg a
abbrev Low (a : Pole V) := deg a ≤ s.floor

variable [Category.{v} C] [Preadditive C]

structure Ops where
  inc {a b} : s.High a → a ≤ b → (s.E a ⟶ s.E b)
  read (v : V) {k : ℝ} (l : ℝ) {a} : s.High a → k ≤ -a v → (s.E a ⟶ s.B v k l)
  tr (v : V) {k l k' l'} : k' ≤ k → l' ≤ l → (s.B v k l ⟶ s.B v k' l')

variable {s}


/-- Split wide system laws. -/
structure Laws (x : s.Ops) : Prop where
  inc_refl {a} (ha : s.High a) : x.inc ha le_rfl = 𝟙 _
  inc_inc {a b c} (ha : s.High a) (hab : a ≤ b) (hbc : b ≤ c) :
    x.inc ha hab ≫ x.inc (ha.trans (deg_mono hab)) hbc = x.inc ha (hab.trans hbc)
  inc_read {a b} (ha : s.High a) (hab : a ≤ b) (v : V) {k} (l) (hk : k ≤ -b v) :
    x.inc ha hab ≫ x.read v l (ha.trans (deg_mono hab)) hk =
      x.read v l ha (hk.trans (neg_le_neg (hab v)))
  read_tr (v) {k l k' l' a} (ha : s.High a) (hk : k ≤ -a v)
      (hk' : k' ≤ k) (hl : l' ≤ l) :
    x.read v l ha hk ≫ x.tr v hk' hl = x.read v l' ha (hk'.trans hk)
  empty (v) {k l} (h : l ≤ k) : Limits.IsZero (s.B v k l)
  tr_refl (v k l) : x.tr v (le_refl k) (le_refl l) = 𝟙 _
  tr_tr (v) {k l k' l' k'' l'' : ℝ}
      (hk : k' ≤ k) (hl : l' ≤ l) (hk' : k'' ≤ k') (hl' : l'' ≤ l') :
    x.tr v hk hl ≫ x.tr v hk' hl' = x.tr v (hk'.trans hk) (hl'.trans hl)
  band (v) {k l m} (hk : k ≤ l) (hl : l ≤ m) :
    Splits (x.tr v hk le_rfl) (x.tr v le_rfl hl)
  bump {v a b} (ha : s.High a) (h : Bump v a b) :
    Splits (x.inc ha h.le) (x.read v (-a v) (ha.trans (deg_mono h.le)) le_rfl)
  detect {v a b} (ha : s.Low a) (hb : s.High b) (h : Bump v a b) :
    IsSplitMono (x.read v (-a v) hb le_rfl)

variable (s) in
structure Fill where
  ops : s.Ops
  laws : Laws ops

@[instance_reducible] def Fill.data (f : s.Fill) : Data V C where
  ceil := s.ceil
  floor := s.floor
  E := s.E
  localData v :=
    { B := s.B v
      tr := f.ops.tr v
      empty := f.laws.empty v
      tr_refl := f.laws.tr_refl v
      tr_tr := f.laws.tr_tr v }
  inc := f.ops.inc
  read := f.ops.read
  inc_refl := f.laws.inc_refl
  inc_inc := f.laws.inc_inc
  inc_read := f.laws.inc_read
  read_tr := f.laws.read_tr

theorem Fill.isSplit (f : s.Fill) : f.data.IsSplit :=
  ⟨f.laws.band, f.laws.bump, f.laws.detect⟩

@[instance_reducible] def Fill.wide (f : s.Fill) : Wide V C :=
  ⟨_, f.isSplit.exact⟩

private theorem splits_zero {A B D : C} {i : A ⟶ B} {p : B ⟶ D}
    (a : Limits.IsZero A) (b : Limits.IsZero B) (d : Limits.IsZero D) :
    Splits i p :=
  ⟨⟨0,0,a.eq_of_src ..,a.eq_of_src ..,d.eq_of_src ..,b.eq_of_src ..⟩⟩


theorem laws_zero (x : s.Ops)
    (e : ∀ a, Limits.IsZero (s.E a)) (b : ∀ v k l, Limits.IsZero (s.B v k l)) :
    Laws x where
  inc_refl _ := (e _).eq_of_src ..
  inc_inc _ _ _ := (e _).eq_of_src ..
  inc_read _ _ _ _ _ _ := (e _).eq_of_src ..
  read_tr _ _ _ _ _ _ _ _ _ _ := (e _).eq_of_src ..
  empty _ _ _ _ := b ..
  tr_refl _ _ _ := (b ..).eq_of_src ..
  tr_tr _ _ _ _ _ _ _ _ _ _ _ := (b ..).eq_of_src ..
  band _ _ _ _ _ _ := splits_zero (b ..) (b ..) (b ..)
  bump _ _ := splits_zero (e ..) (e ..) (b ..)
  detect _ _ _ := ⟨⟨⟨0,(e _).eq_of_src ..⟩⟩⟩

end Shape
end Wide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
