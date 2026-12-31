module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paid splittings, base properties

A cut c can be partitioned into pieces with regular binary intersections;
a common increase kills the overlaps. This is to separate colors of a seam
(and of unary cuts). Splits need not be exact direct sums before paying.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {ι : Type}

/-- Split off the piece a of c at cost g. -/
structure OneSplit (F : Fabric R D) (c a g : D) : Prop where
  nonneg : 0 ≤ a
  le : a ≤ c
  monic : F.Monic {a} (c-a)
  guard : F.Guard {a,c-a} g

/-- A partition with any one piece splittable from its complement. -/
structure Split (F : Fabric R D) (c : D) [Fintype ι] (v : ι → D) (g : D) : Prop where
  sum : ∑ i, v i = c
  nonneg_fee : 0 ≤ g
  one (i : ι) : F.OneSplit c (v i) g

variable {F : Fabric R D} {c a g : D}

namespace OneSplit

variable (h : F.OneSplit c a g)
include h

theorem nonneg_fee : 0 ≤ g := h.guard.nonneg
theorem nonneg_all : 0 ≤ c := h.nonneg.trans h.le
theorem nonneg_sub : 0 ≤ c-a := h.monic.nonneg

/-- Intersection of lower twists. -/
theorem meet (d : D) :
    F.w (d - (c-a)) ⊓ F.w (d - a) ≤ F.w (d - c) := by
  have r := (F.monic_iff h.nonneg_sub _).mp h.monic d
  rwa [F.den_singleton h.nonneg, F.den_singleton h.nonneg, sub_sub, sub_add_cancel] at r

theorem complement : F.OneSplit c (c-a) g where
  nonneg := h.nonneg_sub
  le := sub_le_self _ h.nonneg
  monic := by
    rw [sub_sub_cancel, monic_iff F h.nonneg]
    intro d
    rw [F.den_singleton h.nonneg_sub, F.den_singleton h.nonneg_sub, inf_comm,
      sub_sub, add_sub_cancel]
    exact h.meet d
  guard := by rw [sub_sub_cancel, Set.pair_comm]; exact h.guard

theorem pay {k : D} (hk : g ≤ k) : F.OneSplit c a k :=
  { h with
    guard := ⟨h.nonneg_fee.trans hk, fun d =>
      (h.guard.le d).trans (F.den_mono _ (by gcongr))⟩ }

/-- Split the same piece from a smaller whole. -/
theorem shrink {c' : D} (ha : a ≤ c') (hc : c' ≤ c) : F.OneSplit c' a g := by
  have hn := sub_nonneg.mpr ha
  have hl := sub_le_sub_right hc a
  refine ⟨h.nonneg,ha,h.monic.of_le hn hl,h.nonneg_fee, fun d => (h.guard.le d).trans ?_⟩
  rw [F.den_insert h.nonneg, F.den_insert h.nonneg, F.den_singleton h.nonneg_sub,
    F.den_singleton hn]
  exact sup_le_sup le_rfl (F.mono (by gcongr))

/-- Cut down both pieces. -/
theorem parts {a' b' : D} (ha : 0 ≤ a') (ha' : a' ≤ a) (hb : 0 ≤ b') (hb' : b' ≤ c-a) :
    F.OneSplit (a'+b') a' g := by
  have h1 :=
    (h.shrink (le_add_of_nonneg_right hb)
      (by rwa [add_comm, ← le_sub_iff_add_le])).complement
  rw [add_sub_cancel_left] at h1
  simpa only [add_sub_cancel_right] using
    (h1.shrink (le_add_of_nonneg_left ha) (by gcongr)).complement

end OneSplit

theorem CRT.oneSplit {b : D} (h : F.CRT a b) : F.OneSplit (a+b) a 0 where
  nonneg := h.left
  le := le_add_of_nonneg_right h.right
  monic := by rw [add_sub_cancel_left]; exact h.symm.monic
  guard := by rw [add_sub_cancel_left]; exact h.guard

theorem oneSplit_zero (F : Fabric R D) (hc : 0 ≤ c) (hg : 0 ≤ g) : F.OneSplit c 0 g := by
  simpa using ((crt_zero_left (F := F) hc).oneSplit.pay hg)

theorem oneSplit_self (F : Fabric R D) (hc : 0 ≤ c) (hg : 0 ≤ g) : F.OneSplit c c g := by
  simpa using (F.oneSplit_zero hc hg).complement

namespace Split

variable [Fintype ι] {v : ι → D} (h : F.Split c v g)
include h

theorem nonneg (i) : 0 ≤ v i := (h.one i).nonneg

theorem nonneg_all : 0 ≤ c :=
  h.sum ▸ Finset.sum_nonneg (fun i _ => h.nonneg i)

theorem sum_nonneg (s : Finset ι) : 0 ≤ ∑ i ∈ s, v i :=
  Finset.sum_nonneg (fun i _ => h.nonneg i)

theorem sum_le (s : Finset ι) : ∑ i ∈ s, v i ≤ c :=
  h.sum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h.nonneg i)

theorem sum_le_sub {s : Finset ι} {i : ι} (hi : i ∉ s) :
    ∑ j ∈ s, v j ≤ c - v i := by
  classical
  simpa only [Finset.sum_insert hi, ← le_sub_iff_add_le'] using h.sum_le (insert i s)

theorem le_sub {i j : ι} (hne : j ≠ i) : v j ≤ c - v i := by
  simpa using h.sum_le_sub (show i ∉ ({j} : Finset ι) from by simpa using Ne.symm hne)

theorem pay {k : D} (hk : g ≤ k) : F.Split c v k :=
  ⟨h.sum,h.nonneg_fee.trans hk,fun i => (h.one i).pay hk⟩

theorem meet_all {d : D} {x : F.A} (hx : x ∈ (F.w d).space)
    (hxi : ∀ i, x ∈ (F.w (d-v i)).space) : x ∈ (F.w (d-c)).space := by
  classical
  suffices ∀ s : Finset ι, x ∈ (F.w (d - ∑ i ∈ s, v i)).space by simpa [h.sum] using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply ((h.one i).shrink (le_add_of_nonneg_right (h.sum_nonneg s))
      (by rw [← le_sub_iff_add_le']; exact h.sum_le_sub hi)).meet d
    exact ⟨by simpa using ih,hxi i⟩

end Split

/-- Divide an element, modulo a common higher twist. -/
theorem OneSplit.divide {d e : D} (h : F.OneSplit c a g) (he : d+g ≤ e)
    (x : (F.w d).space) :
    ∃ y : (F.w e).space,
      (x : F.A) - (y : F.A) ∈ (F.w (e-a)).space ∧
      (y : F.A) ∈ (F.w (e-(c-a))).space := by
  have hx : (x : F.A) ∈ (F.den {a,c-a} e).space :=
    F.den_mono _ he (h.guard.le d x.2)
  rw [F.den_insert h.nonneg, F.den_singleton h.nonneg_sub, DC.Sub.sup_space,
    Submodule.mem_sup] at hx
  obtain ⟨z,hz,y,hy,hzy⟩ := hx
  refine ⟨⟨y,F.mono (sub_le_self _ h.nonneg_sub) hy⟩, ?_, hy⟩
  change (x : F.A) - y ∈ _
  rwa [← hzy, add_sub_cancel_right]

theorem OneSplit.split (h : F.OneSplit c a g) :
    F.Split c (fun b : Bool => if b then a else c-a) g where
  sum := by simp
  nonneg_fee := h.nonneg_fee
  one
  | true => h
  | false => h.complement

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
