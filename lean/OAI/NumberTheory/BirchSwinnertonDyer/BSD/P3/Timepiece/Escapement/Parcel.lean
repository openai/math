module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Trio.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Reel

/-!
# Boxes aligned with cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Ramp P2
open SharedCat hiding Cell
open FM BSDSpec.Timepiece.Comb Trio

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} {I : Type}

namespace Trio

def roll (b : ℤ) (d : ℕ) : Seg := ⟨b, b + d, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

@[simp] theorem roll_w (b d) : (roll b d).w = (d:ℝ) := by simp [roll, Seg.w]

def parcel (b : Cell I) (d : I → ℕ) : I → Seg := fun i => roll (b i) (d i)

def Holds (b : ℤ) (d : ℕ) (i : ℤ) : Prop := b ≤ i ∧ i < b + d
def Inside (b : Cell I) (d : I → ℕ) (j : Cell I) : Prop := ∀ i, Holds (b i) (d i) (j i)

theorem Holds.covers {b i d} (h : Holds b d i) : (roll b d).covers i := by
  dsimp [Seg.covers, roll]
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast Int.add_one_le_iff.mpr h.2

theorem Holds.of_hit {b i d} (h : ¬(roll b d).misses i) : Holds b d i := by
  simpa [Seg.spots, roll, Holds] using Seg.mem_spots.mpr h

theorem Inside.covers {b j : Cell I} {d} (h : Inside b d j) (i) :
    (parcel b d i).covers (j i) := (h i).covers

theorem Inside.restrict {J : Type} {b j : Cell I} {d} (h : Inside b d j) (f : J → I) :
    Inside (b ∘ f) (d ∘ f) (j ∘ f) := fun i => h (f i)

theorem Inside.detect {b j : Cell I} (h : b ≤ j) : ∃ d₀, ∀ d ≥ d₀, Inside b d j := by
  refine ⟨fun i => (j i - b i).toNat + 1, fun d hd i => ⟨h i, ?_⟩⟩
  have : (j i - b i).toNat + 1 ≤ d i := hd i
  omega

def blockade (b : ℤ) (d : ℕ) : Finset ℤ := Finset.Ico b (b+d)

theorem mem_blockade {b i d} : i ∈ blockade b d ↔ Holds b d i := Finset.mem_Ico

variable [Fintype I] [DecidableEq I]

def table (b : Cell I) (d : I → ℕ) : Finset (Cell I) :=
  Fintype.piFinset (fun i => blockade (b i) (d i))

theorem mem_table {b j : Cell I} {d} : j ∈ table b d ↔ Inside b d j := by
  simp only [table, Fintype.mem_piFinset, mem_blockade, Inside]

end Trio

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I) (w : I → Wet R p)
variable {b : Cell I} {d : I → ℕ}

theorem sum_table :
    ∑ j ∈ table b d, A.read B w (parcel b d) j ≫ A.send B w (parcel b d) j = 𝟙 _ :=
  A.sum_read_send B w _ _ (fun _ h => mem_table.mpr fun i => Holds.of_hit (h i))

theorem parcel_ext {x y : El (A.sheet B w (parcel b d))}
    (h : ∀ j, Inside b d j → ap (A.read B w (parcel b d) j) x = ap (A.read B w (parcel b d) j) y) :
    x = y := by
  rw [← ap_id x, ← ap_id y, ← A.sum_table B w, ap_sum, ap_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [ap_comp, ap_comp, h j (mem_table.mp hj)]

/-- Form the finite element from coefficients on integral cells. -/
def load (b : Cell I) (d : I → ℕ) :
    Series I (W R c n) →ₗ[FM.R (Cinema R)] El (A.sheet B w (parcel b d)) :=
  ∑ j ∈ table b d, ap (A.send B w (parcel b d) j) ∘ₗ Series.eval j

theorem load_apply (v : Series I (W R c n)) :
    A.load B w b d v = ∑ j ∈ table b d, ap (A.send B w (parcel b d) j) (v j) := by
  simp [load]

theorem read_load (v : Series I (W R c n)) {j} (h : Inside b d j) :
    ap (A.read B w (parcel b d) j) (A.load B w b d v) = v j := by
  rw [load_apply, map_sum, Finset.sum_eq_single_of_mem j (mem_table.mpr h)]
  · rw [← ap_comp, A.send_read B w h.covers, _root_.ite_eq_left rfl, ap_id]
  · intro k _ hne
    rw [← ap_comp, A.send_read_ne B w hne, ap_zero]

def album : Album I (W R c n) where
  page b d := A.sheet B w (parcel b d)
  crop := A.load B w
  detect {b v} hv h := by
    ext j
    change v j = 0
    by_contra hn
    obtain ⟨d, hd⟩ := Inside.detect (hv j hn)
    obtain ⟨d', hle, e⟩ := h d
    exact hn (by rw [← A.read_load B w v (hd _ hle), e, map_zero])

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
