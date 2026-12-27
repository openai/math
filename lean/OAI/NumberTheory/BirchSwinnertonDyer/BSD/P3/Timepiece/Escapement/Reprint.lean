module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Block

/-!
# Comparing kernels on pages along an injection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2
open SharedCat hiding Cell
open FM BSDSpec.Timepiece.Comb Trio

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} {I : Type}
variable {J : Type}

namespace Trio

/-- Holds in spectator coordinates. -/
def Beside (e : I ↪ J) (b : Cell J) (d : J → ℕ) (k : Cell J) : Prop :=
  ∀ j ∉ Set.range e, Holds (b j) (d j) (k j)

variable {e : I ↪ J} {b k : Cell J} {d : J → ℕ}

theorem Beside.plug_in (h : Beside e b d k) {i} (hi : Inside (b ∘ e) (d ∘ e) i) :
    Inside b d (plug e k i) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hj
    rw [plug_apply]
    exact hi a
  · rw [off_plug _ _ _ _ hj]
    exact h _ hj

variable [Fintype J] [DecidableEq J]

/-- One representative per spectator cell which occurs. -/
def crate (e : I ↪ J) (b : Cell J) (d : J → ℕ) : Finset (Cell J) :=
  (table b d).image (fun k => plug e k 0)

theorem beside_of_crate (h : k ∈ crate e b d) : Beside e b d k := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
  intro j hj
  rw [off_plug _ _ _ _ hj]
  exact mem_table.mp hi j

theorem crate_eq {j} (h : k ∈ crate e b d) (hj : Off e k j) : k = plug e j 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact ((off_plug_left ..).mp hj).plug_eq _

end Trio

namespace Drama

open scoped Classical

variable [R.World] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable (A : Drama R z c p n) (B : Block z I) (D : Block z J)
variable (w : I → Wet R p) (u : J → Wet R p)
variable (e : I ↪ J) (b : Cell J) (d : J → ℕ)

/-- Insertion and exit arrows, respecting ideals and computing on cells. -/
structure Reprint (K : Subobject (A.sheet B w (parcel (b ∘ e) (d ∘ e))))
    (L : Subobject (A.sheet D u (parcel b d))) :
    Prop where
  enter (k) : Beside e b d k →
    ∃ f, K.push f ≤ L ∧ ∀ j,
      f ≫ A.read D u (parcel b d) j =
        if Off e k j then A.read B w (parcel (b ∘ e) (d ∘ e)) (j ∘ e) else 0
  leave (k) : Beside e b d k →
    ∃ g, L.push g ≤ K ∧ ∀ j, Off e k j →
      g ≫ A.read B w (parcel (b ∘ e) (d ∘ e)) (j ∘ e) = A.read D u (parcel b d) j

variable {A B D w u e b d}
variable {K : Subobject (A.sheet B w (parcel (b ∘ e) (d ∘ e)))}
variable {L : Subobject (A.sheet D u (parcel b d))}
variable {v : Series J (W R c n)}

namespace Reprint

variable (r : A.Reprint B D w u e b d K L)
include r

theorem slice (h : A.load D u b d v ∈ L) {k} (hk : Beside e b d k) :
    A.load B w (b ∘ e) (d ∘ e) (Series.slice e k v) ∈ K := by
  obtain ⟨g, le, eq⟩ := r.leave k hk
  apply mem_of_le le
  rw [mem_push]
  refine ⟨_, h, ?_⟩
  apply A.parcel_ext B w
  intro i hi
  have p := eq _ (off_plug e k i).symm
  rw [plug_comp] at p
  rw [← ap_comp, p, read_load _ _ _ _ (hk.plug_in hi), read_load _ _ _ _ hi]
  rfl

private theorem part {k} (hk : Beside e b d k)
    (h : A.load B w (b ∘ e) (d ∘ e) (Series.slice e k v) ∈ K) :
    ∃ x ∈ L, ∀ j, Inside b d j →
      ap (A.read D u (parcel b d) j) x = if Off e k j then v j else 0 := by
  obtain ⟨f, le, eq⟩ := r.enter k hk
  refine ⟨_, mem_of_le le ((mem_push ..).mpr ⟨_, h, rfl⟩), fun j hj => ?_⟩
  rw [← ap_comp, eq]
  split
  · rename_i off
    rw [read_load _ _ _ _ (hj.restrict e), Series.slice_apply, off.plug_comp]
  · rw [ap_zero]

theorem together (h : ∀ k, Beside e b d k →
    A.load B w (b ∘ e) (d ∘ e) (Series.slice e k v) ∈ K) :
    A.load D u b d v ∈ L := by
  choose! f m c using fun k hk => r.part hk (h k hk)
  have hsum : A.load D u b d v = ∑ k ∈ crate e b d, f k := by
    apply A.parcel_ext D u
    intro j hj
    have hj' : plug e j 0 ∈ crate e b d := Finset.mem_image.mpr ⟨j, mem_table.mpr hj, rfl⟩
    rw [A.read_load D u _ hj, map_sum, Finset.sum_eq_single_of_mem _ hj']
    · rw [c _ (beside_of_crate hj') _ hj, _root_.ite_eq_left (off_plug e j 0)]
    · intro k hk ne
      rw [c _ (beside_of_crate hk) _ hj, _root_.ite_eq_right (mt (crate_eq hk) ne)]
  rw [hsum]
  exact L.sum_mem (fun _ hk => m _ (beside_of_crate hk))

end Reprint
end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
