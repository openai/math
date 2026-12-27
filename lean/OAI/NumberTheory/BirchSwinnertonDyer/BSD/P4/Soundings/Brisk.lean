module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair

/-!
# Threshold conditions for a paired system
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Shore P3.Paired

variable {R : Realization}

variable {s t : Soundings} {i j : ℤ} {S : Finset Nat.Primes} {p : Nat.Primes}
open Filter

section
variable {X Y Z : Shore R} {f : X ⟶ Y}

/-- Absolute gain on the depth scale above the chosen threshold. -/
def Zippy (s : Soundings) (f : X ⟶ Y) (i : ℤ) : Prop :=
  ∀ p d, s.β p i ≤ d → f.Allows p d (1000*d)

lemma Zippy.mono (h : s.Zippy f i) (st : s ≤ t) : t.Zippy f i :=
  fun p d hd => h p d ((st p i).trans hd)

lemma Zippy.gain (h : s.Zippy f i) (ij : |j-i| ≤ 2)
    (p : Nat.Primes) (d : ℝ) (hd : 0 ≤ d) :
    f.Allows p (s.β p i + d) (s.β p j + (1000*d + s.β p i)) :=
  (h p _ (le_add_of_nonneg_right hd)).mono le_rfl (s.gain i j ij p d _ le_rfl)

/-- Relative non-loss. -/
def Stream (s : Soundings) (f : X ⟶ Y) (i j : ℤ) : Prop :=
  ∀ p d, 0 ≤ d → f.Allows p (s.β p i + d) (s.β p j + d)

lemma Zippy.stream (h : s.Zippy f i) (ij : |j-i| ≤ 2) : s.Stream f i j :=
  fun p d hd => (h.gain ij p d hd).mono le_rfl (by linarith [s.nonneg p i])


namespace Stream

lemma id : s.Stream (𝟙 X) i i :=
  fun _ _ _ => .id le_rfl

lemma zero : s.Stream (0 : X ⟶ Y) i j :=
  fun _ _ _ => .zero

lemma comp {k : ℤ} {g : Y ⟶ Z} (h : s.Stream f i j) (l : s.Stream g j k) :
    s.Stream (f ≫ g) i k :=
  fun p d hd => (h p d hd).comp (l p d hd)

lemma add {g : X ⟶ Y} (h : s.Stream f i j) (l : s.Stream g i j) :
    s.Stream (f + g) i j :=
  fun p d hd => (h p d hd).add (l p d hd)

lemma depth (h : s.Stream f i j) (e : f.In S) (p : Nat.Primes) :
    f.Allows p (s.depth S i p) (s.depth S j p) := by
  by_cases hp : p ∈ S
  · rw [s.depth_mem hp, s.depth_mem hp]
    simpa using h p 0 le_rfl
  · rw [s.depth_nonmem hp, s.depth_nonmem hp]
    exact e p hp

lemma pin (h : s.Stream f i j) (e : f.In S) {r u : ℝ} (g : f.Reaches r u) :
    f.Pays r (s.pin S i) u (s.pin S j) :=
  ⟨g, fun p => by simpa using h.depth e p⟩

end Stream
end

lemma eventually_zippy {X Y : ℤ → Shore R} (f : ∀ i, X i ⟶ Y i)
    (h : ∀ p, ∃ u : ℤ → ℝ, Bound.Poly (↑) u ∧
      ∀ i d, u i ≤ d → (f i).Allows p d (1000*d)) :
    ∀ᶠ s : Soundings in atTop, ∀ i, s.Zippy (f i) i := by
  choose u k b using h
  exact (eventually_ge u k).mono fun _ g i p d e => b p i d ((g p i).trans e)

variable {C : Type*} [Category* C] [Preadditive C]

abbrev riff (X : Pair C ℤ) := X.blocks - Blocks.basic X.R

lemma get_eq (X : Pair C ℤ) (k : Tag) (i : ℤ) :
    X.blocks.get k i = (riff X).get k i + (Blocks.basic X.R).get k i := by
  rw [riff, Blocks.sub_get, sub_add_cancel]

variable (X : Pair (Shore R) ℤ)

def Brisk (s : Soundings) (X : Pair (Shore R) ℤ) : Prop :=
  ∀ k i, s.Zippy ((riff X).get k i) i

lemma eventually_brisk
    (h : ∀ k p, ∃ u : ℤ → ℝ, Bound.Poly (↑) u ∧
      ∀ i d, u i ≤ d → ((riff X).get k i).Allows p d (1000*d)) :
    ∀ᶠ s : Soundings in atTop, s.Brisk X :=
  eventually_all.mpr fun k => eventually_zippy _ (h k)

def Seas (S : Finset Nat.Primes) : Prop :=
  ∀ k i, ((riff X).get k i).In S

structure Shift (r u : ℝ) : Prop where
  le : r ≤ u
  reaches (k i) : ((riff X).get k i).Reaches r u

variable {X} {r u : ℝ}

lemma tag_near (k : Tag) (i : ℤ) : |k.dst i - i| ≤ 2 := by
  rw [abs_le]
  cases k <;> simp only [Tag.dst] <;> omega

lemma Brisk.stream (h : s.Brisk X) (k : Tag) (i : ℤ) :
    s.Stream (X.blocks.get k i) i (k.dst i) := by
  rw [get_eq]
  refine ((h k i).stream (tag_near _ _)).add ?_
  cases k
  · exact Stream.zero
  · exact Stream.zero
  · exact Stream.zero
  · exact Stream.id

lemma Brisk.mono (h : s.Brisk X) (st : s ≤ t) : t.Brisk X :=
  fun k i => (h k i).mono st

lemma Seas.mono (h : Seas X S) {T : Finset Nat.Primes} (e : S ⊆ T) :
    Seas X T := fun k i => (h k i).mono e

lemma Seas.get (h : Seas X S) (k : Tag) (i : ℤ) :
    (X.blocks.get k i).In S := by
  rw [get_eq]
  refine (h k i).add ?_
  cases k
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .id

lemma Shift.get (h : Shift X r u) (k : Tag) (i : ℤ) :
    (X.blocks.get k i).Reaches r u := by
  rw [get_eq]
  refine (h.reaches k i).add ?_
  cases k
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .id _ h.le

lemma Shift.mono (h : Shift X r u) {r' u' : ℝ} (hr : r' ≤ r) (hu : u ≤ u') :
    Shift X r' u' :=
  ⟨hr.trans (h.le.trans hu), fun k i => (h.reaches k i).mono hr hu⟩

lemma Brisk.pays (h : s.Brisk X) (e : Seas X S) (g : Shift X r u) (k : Tag) (i : ℤ) :
    (X.blocks.get k i).Pays r (s.pin S i) u (s.pin S (k.dst i)) :=
  (h.stream k i).pin (e.get k i) (g.get k i)

variable {D : Type*} [Category* D] [Preadditive D]

lemma riff_map (F : C ⥤ D) [F.Additive] (X : Pair C ℤ) (k : Tag) (i : ℤ) :
    (riff (X.map F)).get k i = F.map ((riff X).get k i) := by
  rw [← Blocks.map_get, riff, riff, Blocks.map_sub, Blocks.map_basic]
  rfl

/-- Release the open set. -/
abbrev unfurl (X : Pair (Restrict R S) ℤ) :=
  X.map (Restrict.forget R S)

lemma seas (X : Pair (Restrict R S) ℤ) : Seas (unfurl X) S := by
  intro k i
  rw [unfurl, riff_map]
  exact ((riff X).get k i).mem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings
