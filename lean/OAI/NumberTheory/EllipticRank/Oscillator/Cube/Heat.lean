module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Flow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj}

/-- Relative compactness needed for evaluating dyadic cubes:
every small family has a codec closed under midpoint. -/
class Oven (V : A.Obj) : Prop where
  token {I : Obj.{3}} [Testable I] (f : I → V.Pt) (lf : Legal f) :
    ∃ (T : Obj.{3}) (read : T → V.Pt)
      (mid : T ⟶ᵢ T ⟶ᵢ T) (write : I ⟶ᵢ T),
      Legal read ∧
      (∀ x y, read (mid x y) = (read x).seg (read y) (1/2)) ∧
      (∀ i, read (write i) = f i)

private def grid {T : Type*} (m : T → T → T) (x : ℕ → T) :
    ℕ → ℕ → ℕ → T
| 0, _, j => x j
| d+1, k, j => m (grid m x d (k+1) j) (grid m x d (k+1) (j+2^k))

@[internal] private def igrid {T : Obj} (m : T ⟶ᵢ T ⟶ᵢ T) (x : ℕˢ ⟶ᵢ T)
    (d k j : ℕˢ) : T :=
  ★(grid m x (d-k) k j)

@[internal] private def src {I T : Obj} {n : ℕˢ}
    (w : (I ×ᵢ Forks n) ⟶ᵢ T) (i : I) : ℕˢ ⟶ᵢ T :=
  ★[f := opack (Fork.pack n n)] (fun j => w (i,f j))

variable [Oven V]

theorem baked_family {I : Obj.{3}} [Testable I]
    (f : I → ℕˢ → V.Pt) (lf : Legal f) :
    ∃ root : I → ℕˢ → V.Pt, Legal root ∧
      ∀ i d, d ≤ full → Fired d (f i) (root i d) := by
  have := forks_test (le_refl full)
  obtain ⟨T,r,m,w,lr,step,base⟩ := Oven.token
    (fun p : I ×ᵢ Forks full => f (ifst p) (Fork.j (isnd p))) (by legal)
  let t i d k j := r (igrid m (src w i) d k j)
  have : Legal t := by unfold t; legal
  refine ⟨fun i d => t i d 0 0, by legal,
    fun i d a => ⟨t i d, ⟨by legal,?_⟩, rfl, ?_⟩⟩
  · intro k j hk _
    unfold t
    rw [← step]
    congr 1
    generalize src w i = x
    standardize with hk
    rw [show d-k = (d-(k+1))+1 by omega]
    simp [grid]
  · intro j hj
    unfold t
    rw [show igrid m (src w i) d d j = w (ipair i (Fork.pack full full j)) by
      standardize; simp [grid],base,ifst_ipair,isnd_ipair,
      (Fork.proj (le_refl full) (show j < 2^full from ?_)).2]

    standardize with hj a
    exact hj.trans_le (Nat.pow_le_pow_right (by decide) a)

@[legal] theorem legal_bake : Legal (bake (V:=V)) := by
  classical
  legal_intro P d ld f lf
  obtain ⟨r,lr,h⟩ := baked_family f lf.asLegal
  rw [show (fun p => bake (d p) (f p)) =
    fun p => if d p ≤ full then r p (d p) else 0 by
      funext p
      split
      · exact (h _ _ ‹_›).bake ‹_›
      · exact bake_long ‹_›]
  legal

theorem bake_fired {d : ℕˢ} (a : d ≤ full) {f : ℕˢ → V.Pt}
    (lf : Legal f) : Fired d f (bake d f) := by
  obtain ⟨r,_,h⟩ := baked_family (fun _ : fixed PUnit => f) (by legal)
  specialize h (std PUnit.unit) d a
  rwa [h.bake a]
