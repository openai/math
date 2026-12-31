module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Ray
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Palm

/-! # Cube resolutions for star inserts and trims -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {R : Type} [Ring R]

/-- Optional root pin for starred diagrams. -/
inductive Stud
  | off
  | pin (x : Pin) (hx : 0 ≤ x)

def Stud.add (i : ℕ) (k : Set (Paint K)) : Stud → Set (Paint K)
  | .off => k
  | .pin x _ => insert (tack K i x) k

abbrev Stud.dot (u : Stud) (i : ℕ) (p : Post (Paint K)) : Post (Paint K) :=
  ⟨u.add i p.cut, p.twist⟩

lemma Stud.add_eq (u : Stud) (i : ℕ) (k : Set (Paint K)) :
    u.add i k = u.add i ∅ ∪ k := by cases u <;> simp [Stud.add]

variable (K)

def strobe (X : Fan) (v : ℕ → Win) (P : Finset ℕ) (d : Holes) (u : Stud) :
    Ray (Paint K) where
  k := u.add X.root ∅
  d := -drip K X.root d
  paid := P
  a j := seam j X.root ((v j).run K)
  b j := seam j X.root ((X.win j).run K)

variable {K} {F : Fabric R (Paint K)} (reg : Regular F)
  {X : Fan} {v : ℕ → Win} {P I : Finset ℕ}

lemma Stud.arbor (u : Stud) (i : ℕ) {c : ℕ → Seam K}
    (hi : i ∉ P) (hc : ∀ j ∈ P, Bud (c j)) :
    ∃ Q, Arbor (u.add i (arcs i P c)) Q (insert i P) := by
  have h := Arbor.arbor_arcs hi hc
  cases u with
  | off => exact ⟨_,h⟩
  | pin x hx => exact ⟨_, h.mark (by simp) hi hx⟩

include reg

lemma strobe_fresh (hv : Inside X v) (pi : P ⊆ X.leaves) (si : I ⊆ X.leaves)
    (d : Holes) (u : Stud) :
    (strobe K X v P d u).Fresh F I := by
  refine ⟨fun i hi _ => seam_mono _ _ (Win.run_mono K (hv i (si hi))), ?_⟩
  intro s hs t i hi
  let c (j : ℕ) : Seam K :=
    if j ∈ s then (v j).run K
    else if j ∈ t then (X.win j).run K - (v j).run K
    else (X.win j).run K
  let L := (P ∪ s).erase i
  have sub : L ⊆ X.leaves := (Finset.erase_subset ..).trans
    (Finset.union_subset pi (hs.trans si))
  have root : X.root ∉ X.leaves := by simp [Fan.leaves]
  obtain ⟨_,h⟩ := u.arbor (c := c) X.root
    (show X.root ∉ L from fun f => root (sub f))
    (by intro j hj; unfold c; split_ifs
        exact run_bud _
        exact gap_bud (hv j (sub hj))
        exact run_bud _)
  have w : (strobe K X v P d u).width t s = fun j => seam j X.root (c j) := by
    funext j
    simp only [Ray.width, strobe, c]
    split_ifs <;> simp
  rw [u.add_eq] at h
  rw [Ray.hole, w]
  exact h.mono_arc reg (by simp)
    (by simp [L, show i ≠ X.root from fun e => root (e ▸ si hi)]) (run_bud _)

theorem sew_trim (hv : Inside X v) (d : Holes) (u : Stud) :
    Sew F (I := X.leaves) (fun s _ => u.dot X.root (hub K (X.trim v s) d))
      (u.dot X.root (bite K X v d)) := by
  apply (strobe_fresh reg hv le_rfl le_rfl d u).sew
  · intro s h
    simp only [Stud.dot, Fan.cut, Fan.trim, Ray.atMix, strobe,
      Finset.sum_empty, sub_zero, Finset.union_eq_left.mpr h, Post.mk.injEq, and_true]
    rw [u.add_eq]
    congr 2
    funext j
    simp [Ray.width]
    split <;> rfl
  · simp only [Stud.dot, jaw, Bunch.twist, Bunch.cut, Ray.atMix, strobe, pricks,
      Post.mk.injEq, and_true, Finset.union_empty]
    rw [u.add_eq]
    congr 1
    apply Set.EqOn.image_eq
    intro j hj
    change j ∈ X.leaves at hj
    simp [Ray.width,hj]

omit reg

/-- Joint kernel bunch for inserting a block of leaves. -/
def migrate (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (X : Fan) (I : Finset ℕ) :
    Bunch K :=
  ⟨X.root, X.leaves, X.leaves \ I,
   fun j => (X.win j).run K,
   fun j => if j ∈ I then (X.win j).run K else 0⟩

lemma migrate_out (hi : I ⊆ X.leaves) : (migrate K X I).out = I := by
  simp [Bunch.out, migrate, sdiff_sdiff_eq_self hi]

lemma migrate_twist (hi : I ⊆ X.leaves) (d : Holes) :
    (migrate K X I).twist d =
      -drip K X.root d - pricks X.root I (fun j => (X.win j).run K) := by
  unfold Bunch.twist
  simp only [migrate, pricks]
  rw [← Finset.sum_subset hi (by intro j _ hj; simp [hj])]
  exact congrArg _ (Finset.sum_congr rfl (by intro j hj; simp [hj]))

include reg

theorem sew_ins (hi : I ⊆ X.leaves) (d : Holes) (u : Stud) :
    Sew F (I := I) (fun s _ => u.dot X.root (hub K (X.prune (I \ s)) d))
      (u.dot X.root (base (migrate K X I) d)) := by
  apply (strobe_fresh reg (v := X.win) (fun _ _ => le_rfl)
    (show X.leaves \ I ⊆ _ from Finset.sdiff_subset) hi d u).sew
  · intro s h
    have e : X.leaves \ (I \ s) = X.leaves \ I ∪ s := by grind
    simp only [Stud.dot, Fan.cut, Fan.root_prune, Fan.win_prune, Fan.leaves_prune,
      Ray.atMix, strobe, Finset.sum_empty, sub_zero, e, Post.mk.injEq, and_true]
    rw [u.add_eq]
    congr 2
    funext j
    simp [Ray.width]
  · simp only [Stud.dot, migrate_twist hi, Ray.atMix, strobe, Post.mk.injEq,
      pricks, and_true, Finset.union_empty]
    rw [u.add_eq]
    congr 1
    apply Set.EqOn.image_eq
    intro j hj
    have ni : j ∉ I := (Finset.mem_sdiff.mp hj).2
    simp [Ray.width,ni,migrate]

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
