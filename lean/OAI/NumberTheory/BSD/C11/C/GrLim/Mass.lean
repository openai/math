module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C11.C.GrLim.Telescope

/-!
# Projection loss

At a finite stage. The rank of the projection of one associated graded cell is
`projMass`. The total length of kernels is `gapLoss`. Can be estimated using
more stringent through-cut conditions than just grading on the finite columns,
see `gapLoss_le_sum`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} {X : C.Obj} {J : Type} [Finite J]

open Classical in
def testCut (A : X.Cut) (s : Set J) : (C.copies J X).Cut :=
  Cut.pi fun j => if j ∈ s then A else ⊤

lemma mem_testCut {A : X.Cut} {s : Set J} {x : C.copies J X} :
    x ∈ testCut A s ↔ ∀ j ∈ s, x j ∈ A := by
  classical
  rw [testCut, Cut.mem_pi]
  constructor
  · intro h j hj
    simpa [hj] using h j
  · intro h j
    by_cases hj : j ∈ s
    · simpa [hj] using h j hj
    · simp [hj]

@[simp] lemma testCut_univ (A : X.Cut) :
    testCut A (Set.univ : Set J) = Cut.pi (fun _ => A) := by simp [testCut]

def projMass (A B : X.Cut) (c : (C.copies J X).Cut) (s : Set J) : ℝ :=
  gap (c ⊓ Cut.pi (fun _ => B)) (testCut A s)

lemma projMass_nonneg (A B : X.Cut) (c : (C.copies J X).Cut) (s : Set J) :
    0 ≤ projMass A B c s :=
  gap_nonneg ..

lemma projMass_mono (A B : X.Cut) (c : (C.copies J X).Cut) :
    Monotone (projMass A B c) := by
  intro s t h
  exact gap_anti_right _ fun _ hx => mem_testCut.mpr fun j hj => mem_testCut.mp hx j (h hj)

lemma projMass_univ {A B : X.Cut} (h : A ≤ B) (c : (C.copies J X).Cut) :
    projMass A B c Set.univ =
      len (c ⊓ Cut.pi (fun _ => B)) - len (c ⊓ Cut.pi (fun _ => A)) := by
  have hab : Cut.pi (fun _ : J => A) ≤ Cut.pi (fun _ => B) :=
    fun _ hx => Cut.mem_pi.mpr fun j => h (Cut.mem_pi.mp hx j)
  rw [projMass, testCut_univ, gap_eq, inf_assoc, inf_eq_right.mpr hab]

variable {ι : Type} [LinearOrder ι] [Fintype ι] (N : Net ι X.Cut)

def gapLoss (c : (C.copies J X).Cut) (s : ι → Set J) : ℝ :=
  len c - ∑ i, projMass (N.lo i) (N.hi i) c (s i)

lemma gapLoss_anti (c : (C.copies J X).Cut) :
    Antitone (gapLoss N c) :=
  fun _ _ h => sub_le_sub_left
    (Finset.sum_le_sum fun i _ => projMass_mono _ _ _ (h i)) _

lemma gapLoss_univ (c : (C.copies J X).Cut) :
    gapLoss N c (fun _ => Set.univ) = 0 := by
  rw [gapLoss]
  simp_rw [projMass_univ (N.lo_le_hi _)]
  rw [N.sum_hi_sub_lo (fun u => len (c ⊓ Cut.pi (fun _ => u)))]
  simp

lemma gapLoss_nonneg (c : (C.copies J X).Cut) (s : ι → Set J) :
    0 ≤ gapLoss N c s := by
  rw [← gapLoss_univ N c]
  exact gapLoss_anti N c fun _ => Set.subset_univ _

lemma gapLoss_le_sum (c : (C.copies J X).Cut) (s : ι → Set J)
    (f : X.Cut → (C.copies J X).Cut)
    (hf : ∀ B, f B ≤ c ⊓ Cut.pi (fun _ => B)) (ht : f ⊤ = c) :
    gapLoss N c s ≤ ∑ i, (len (f (N.hi i) ⊓ testCut (N.lo i) (s i)) - len (f (N.lo i))) := by
  have hb : f ⊥ = ⊥ := by simpa using hf ⊥
  have hs : len c = ∑ i, (len (f (N.hi i)) - len (f (N.lo i))) := by
    rw [N.sum_hi_sub_lo (fun u => len (f u)), ht, hb, Cut.len_bot, sub_zero]
  rw [gapLoss, hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_right_comm]
  exact sub_le_sub_right (sub_le_comm.mp (gap_mono_left (hf _) _)) _

end OAI.NumberTheory.BSD.C11
