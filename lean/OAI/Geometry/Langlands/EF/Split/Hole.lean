module

public import OAI.Geometry.Langlands.EF.Split.Bag
public import OAI.Geometry.Langlands.EF.Split.Can
public import OAI.Geometry.Langlands.EF.Compactor
public import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Ring

/-!
# Active bag equality with one tag hole

Part of the Euclidean flats proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

variable {A : Type} {u w n : ℕ} (C : Compactor)

/-- Equivalence with addresses of an array of length `2^u`. -/
def wrd (u : ℕ) : Fin (2 ^ u) ≃ BitVec u :=
  ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

scoped instance : Fintype (BitVec u) := Fintype.ofEquiv _ (wrd u)

theorem card_word : Fintype.card (BitVec u) = 2 ^ u := by
  simpa using Fintype.card_congr (wrd u).symm

theorem card_word' : Nat.card (BitVec u) = 2 ^ u :=
  (Bits.card _).trans (by simp)

@[tv_rule]
theorem tc_resize [Bits A] (pad : A) (m : ℕ) :
    TC 0 (resize pad m (n := n)) := by
  apply TC.rewire
  apply Rewire.pi
  intro i
  unfold resize
  by_cases h : i.val < n
  · simp only [h, dite_true]; exact .eval _
  · simp only [h, dite_false]; exact .const _

/-- Reorder bringing active packets to the front. -/
def compact (x : Row (Fin n) A) : Row (Fin n) A :=
  fun i => x (C.perm (fun j => (x j).1) i)

@[simp] theorem bag_compact (x : Row (Fin n) A) :
    bag (compact C x) = bag x :=
  bag_equiv x _

theorem packed_compact (x : Row (Fin n) A) : Packed (compact C x) := by
  intro i
  rw [bag_compact, card_bag, ← Nat.card_eq_fintype_card]
  exact C.spec (fun j => (x j).1) i

@[tv_rule]
theorem tc_compact [Bits A] :
    TC (C.c * n * (1 + width A + Nat.clog 2 n + 1)) (compact C (A := A) (n := n)) :=
  ((C.tc_pull n (Bool × A)).comp
    (.rewire (.pair (.pi fun j => Rewire.fst.comp (.eval j)) .id))).mono (by simp)

namespace Hole

/-- Full bags, no flags necessary. Left side has no repetitions. -/
theorem full [Bits A] (hw : width A ≤ w) :
    Can u w 1 (2 ^ u * u)
      (fun x : (Fin (2 ^ u) → A) × (Fin (2 ^ u) → A) => allBag x.1 = allBag x.2)
      (fun x => (allBag x.1).Nodup) := by
  obtain ⟨f, hf, hin⟩ := Rewire.exists_injective (β := BitVec w)
    (α := A) (by simpa)
  let e := wrd u
  let I := Fin (2 ^ u)
  have ht : TC 0
      (fun x : ((I → A) × (I → A)) × (BitVec u → BitVec u) => fun j =>
        (x.2 j, f (x.1.2 (e.symm j)), f (x.1.1 (e.symm j)))) := by
    tvolume [TC.rewire hf]
    simp
  let R (x : ((I → A) × (I → A)) × (BitVec u → BitVec u)) :=
    Function.Bijective x.2 ∧ ∀ j, x.1.2 (e.symm j) = x.1.1 (e.symm (x.2 j))
  have h : Can u w 1 0 R :=
    (Can.gate.comp ht).congr fun _ => and_congr Iff.rfl (forall_congr' fun _ => hin.eq_iff)
  refine Can.monoV ((Can.guessD (D := fun x => (allBag x.1).Nodup)
    h.restrict ?_).congrD (fun _ hx => hx) ?_) (by simp [card_word])
  · intro x hx y z hy hz
    funext j
    exact e.symm.injective ((nodup_allBag x.1).mp hx ((hy.2 j).symm.trans (hz.2 j)))
  · intro x _
    rw [eq_comm, allBag_eq_iff]
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨e.trans ((Equiv.ofBijective y hy).trans e.symm), fun i => ?_⟩
      simpa using he (e i)
    · rintro ⟨g, hg⟩
      refine ⟨_, (e.symm.trans (g.trans e)).bijective, ?_⟩
      simpa using fun i => hg (e.symm i)

variable (a : A) (x y : Row (Fin (2 ^ u)) A)

/-- Pad inactive positions with distinguishable entries. -/
def fill : Fin (2 ^ u) → Bool × A × BitVec u :=
  fun i => bif (x i).1 then (true, (x i).2, 0) else (false, a, wrd u i)

theorem nodup_fill (h : (bag x).Nodup) : (allBag (fill a x)).Nodup := by
  rw [nodup_allBag]
  intro i j
  cases hi : (x i).1 <;> cases hj : (x j).1 <;> simp [fill, hi, hj]
  exact (nodup_bag x).mp h i hi j hj

theorem filter_fill :
    (allBag (fill a x)).filter (fun z => z.1 = true) =
      (bag x).map (fun z => (true, z, 0)) := by
  rw [← bag_map, allBag_sum, filter_sum, bag_sum]
  exact Finset.sum_congr rfl fun i _ => by
    unfold fill
    cases (x i).1 <;> simp [Multiset.filter_singleton]

theorem fill_eq_iff (hx : Packed x) (hy : Packed y) :
    allBag (fill a x) = allBag (fill a y) ↔ bag x = bag y := by
  have hmap : Function.Injective (fun z : A => (true, z, (0 : BitVec u))) :=
    fun _ _ h => congrArg (·.2.1) h
  constructor
  · intro h
    apply Multiset.map_injective hmap
    rw [← filter_fill a, ← filter_fill a, h]
  · intro h
    rw [← Multiset.filter_add_not (fun z => z.1 = true) (allBag (fill a x)),
      ← Multiset.filter_add_not (fun z => z.1 = true) (allBag (fill a y)),
      filter_fill, filter_fill, h]
    congr 1
    rw [allBag_sum, allBag_sum, filter_sum, filter_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (x i).1 = (y i).1 := Bool.eq_iff_iff.mpr (by rw [hx i, hy i, h])
    unfold fill
    rw [he]
    cases (y i).1 <;> simp [Multiset.filter_singleton]

/-- Bound includes the compaction and padding. -/
theorem active [Bits A] (hw : 1 + width A + u ≤ w) :
    Can u w 1 ((4 * C.c + 7) * 2 ^ u * w)
      (fun z : Row (Fin (2 ^ u)) A × Row (Fin (2 ^ u)) A => bag z.1 = bag z.2)
      (fun z => (bag z.1).Nodup) := by
  let a : A := bits.symm (fun _ => false)
  let f (x : Row (Fin (2 ^ u)) A) := fill a (compact C x)
  have hf : TC ((2 * C.c + 3) * 2 ^ u * w) f := by
    change TC _ (fun x => let y := compact C x; fill a y)
    unfold fill
    tvolume
    simp [FS.sum_const, Nat.clog_pow _ _ (by decide : 1 < 2)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
    ring_nf
    omega
  refine Can.monoV (Can.congrD
    ((full (by simpa [add_assoc] using hw)).comp ((hf.comp .fst).pair (hf.comp .snd)))
    ?_ ?_) ?_
  · intro z hz
    exact nodup_fill _ _ (by rw [bag_compact]; exact hz)
  · intro z _
    simpa using fill_eq_iff a _ _ (packed_compact C z.1) (packed_compact C z.2)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
    ring_nf
    omega

end Hole


theorem tv_fits [Bits A] (m : ℕ) :
    TV n (fun x : Row (Fin n) A => iv (Fits m x)) := by
  unfold Fits
  simp_rw [iv_forall]
  refine (TV.finprod (n := fun _ => 1) ?_).mono (by simp [FS.sum_const])
  intro i
  by_cases h : i.val < m
  · simp only [h, implies_true, iv_true]
    exact TV.one.mono (by decide)
  · simp [h]
    tvolume
    simp

end OAI.Geometry.Langlands.EF.Split
