module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Trading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flight

/-!
# Flying

The flight theorem for a vector says: at any axis, scale, modulus
and duration, we can echo that vector locally by a column of
motions, with

* wire price (for each prime-power congruence),
* global arch price,
* global arch transport complexity,
* and even collective complexity: for all arch sectors where we
  request echo, the whole list of arch columns admits a cheap dictionary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
open P2 P3 Proxy Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped _root_.Matrix

/-! ### Collective complexity -/

variable (R : Realization) [R.World]

abbrev Notes (t : Trial) := Tone (R.sWire t.x) arch
abbrev Melody := ∀ t, Set (Notes R t)

variable {R}

/-- A list from which any member can be formed by a subset sum.
All list members jointly have cheap transport on level panes. -/
structure Dictionary (c : ℝ) (f : Melody R) where
  ι : Trial → Log.Shape
  a (t) : ι t → Notes R t
  covers (t) (x) (h : x ∈ f t) :
    ∃ s : ι t → Bool, x = ∑ j, if s j then a t j else 0
  few : Few (fun t => Fintype.card (ι t))
  paid (t j) : Paid (t.α c) (a t j)
  trade {I : Type} {b : Budget I} {t : I → Trial}
    (h : Budgeted b t) (j : ∀ i, ι (t i)) :
    Trade b (fun i => (t i).α c) (fun i => a (t i) (j i))

def Light (c : ℝ) (f : Melody R) : Prop := Nonempty (Dictionary c f)

/-! ### Reduction of operators -/

variable (S : Type*) [Ring S] (m : ℕ)

def multiples : Ideal S where
  carrier := { x | ∃ y, x = m • y }
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,(smul_add ..).symm⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨a*x,mul_smul_comm m a x⟩

instance : (multiples S m).IsTwoSided :=
  ⟨by rintro _ b ⟨x,rfl⟩; exact ⟨x*b,smul_mul_assoc m x b⟩⟩

abbrev Dots := S ⧸ multiples S m

variable {S}

/-- Reduction mod m. -/
def drip : S →+* Dots S m := Ideal.Quotient.mk _

lemma drip_eq (x y : S) : drip m x = drip m y ↔ Congruent m x y :=
  Ideal.Quotient.eq

variable (S)

lemma dots_char : ringChar (Dots S m) ∣ m := by
  rw [← ringChar.spec, ← map_natCast (drip (S := S) m), ← (drip (S := S) m).map_zero, drip_eq]
  exact ⟨1,by simp⟩

/-- Scalar map for operations mod m. -/
def dye : ZMod m →+* Dots S m := ZMod.castHom (dots_char S m) _

lemma dye_commute (a) (x) : Commute (dye S m a) x := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast]
  exact Int.cast_commute n x


/-! ### Columns -/

/-- A common wire lifting a column up to the given gauge. -/
def Files {t : Trial} (k : Pole) {ι : Type} [Fintype ι]
    (m : ℕ) (G : ArchSector → Matrix ι ι (ZMod m)) (u : ι → Notes R t) : Prop :=
  ∃ w : ι → Op (R.sWire t.x), (∀ i, (w i).Admits k) ∧
    ∀ y : PlaceOver arch,
      (fun i => drip m (u i y)) =
        (fun i => drip m (w i)) ᵥ* (G (sector y)).map (dye _ m)

/-- Silent in a neighborhood, through trial duration. -/
def Hush {t : Trial} (y : PlaceOver arch) (k : Pole) (u : Notes R t) : Prop :=
  ∃ U : Zone arch, y ∈ U ∧ Silent t.h k (scalar _ (flag U) * u)

variable (R)

/-- Conditions on columns giving integral approximations to a vector,
with exact echo locally and a set of augmentation equalities. -/
structure Flying (P : SectorRep) (v : P.ι → ℤ) (A : Set (P.ι → ℤ))
    (c : ℝ) (B : Pole) (u : ∀ t, PlaceOver arch → P.ι → Notes R t) : Prop where
  light : Light c (fun t => {x | ∃ y i, u t y i = x})
  echo (t y i) : Hush y (t.α c) (u t y i - (v i : Notes R t))
  aug (t y a) (ha : a ∈ A) :
    (u t y) ⬝ᵥ (fun i => (a i : Notes R t)) = ↑(v ⬝ᵥ a)
  files (t y) (p : Nat.Primes) (n : ℕ) (h : pp p n ∣ t.N) :
    Files (t.β c B (pp p n)) (p.val ^ n) (P.G p n) (u t y)

def Fly (P : SectorRep) (v : P.ι → ℤ) (A : Set (P.ι → ℤ)) : Prop :=
  ∃ c ≥ 0, ∃ B ≥ 0, ∃ u, Flying R P v A c B u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
