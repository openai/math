module
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Glowing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {I : Obj.{0}} {d k j : ℕˢ}

/-- Cube mean temperature. -/
@[internal] def roast (d : ℕˢ) (v : ℕˢ ⟶ᵢ Vec I) : Vec I :=
  ★(fun i => (Tree.uniform d).avg (fun j => v j i))

@[internal] private def branch (k j : ℕˢ) (v : ℕˢ ⟶ᵢ Vec I) : ℕˢ ⟶ᵢ Vec I :=
  ★(fun r => v (j+2^k*r))

@[internal] private def rest (d : ℕˢ) (v : ℕˢ ⟶ᵢ Vec I) (k j : ℕˢ) :=
  roast (d-k) (branch k j v)

theorem roast_box (v : ℕˢ ⟶ᵢ Vec I) (h : ∀ j < 2^d, InBox (v j)) :
    InBox (roast d v) := by
  standardize with h
  intro i
  rw [abs_le]; constructor
  · exact Tree.le_avg fun j hj => (abs_le.mp (h j (by simpa [Tree.size] using hj) i)).1
  · exact Tree.avg_le fun j hj => (abs_le.mp (h j (by simpa [Tree.size] using hj) i)).2

private theorem rest_box (v : ℕˢ ⟶ᵢ Vec I) (h : ∀ j < 2^d, InBox (v j))
    (hk : k ≤ d) (hj : j < 2^k) : InBox (rest d v k j) := by
  apply roast_box
  intro i hi
  rw [show branch k j v i = v (j+2^k*i) by standardize; rfl]
  apply h
  simpa only [show k+(d-k)=d by standardize with hk; omega] using join_lt hj hi

private theorem rest_step (v : ℕˢ ⟶ᵢ Vec I) (hk : k < d) (j : ℕˢ) :
    rest d v k j = wickMix (rest d v (k+1) j) (rest d v (k+1) (j+2^k)) := by
  standardize with hk
  funext i
  rw [show Tree.uniform (d-k) =
    (Tree.uniform (d-(k+1))).cons Tree.half by
      rw [show d-k=d-(k+1)+1 by omega]; rfl,Tree.avg_cons]
  norm_num1
  simp only [pow_succ,mul_add,mul_one,mul_assoc,← add_assoc]
  simp_rw [add_right_comm j _ (2^k)]
  simp only [Tree.half]
  ring

variable [HFinite I] {B C : Obj.{0}}
variable {E : EC.Env} {A : Arena topS} {V : A.Obj} [Oven V]
variable {g : Gourd E V}
variable {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C}

/-- Bake a temperature chart over a variable (tree-valued) offset. -/
theorem Wick.roast (w : Wick g X Y) (a : d ≤ full)
    (f : ℕˢ → V.Pt) (lf : Legal f)
    (k : ∀ j < 2^d, ∀ t, InBox t → Split (w.run t) (w.run (minus t)) (f j))
    (v : ℕˢ ⟶ᵢ Vec I) (h : ∀ j < 2^d, InBox (v j)) :
    bake d (fun j => f j + w.run (v j)) = bake d f + w.run (roast d v) := by
  refine Fired.bake a ⟨fun k j => node d f k j + w.run (rest d v k j),
    ⟨by legal,?_⟩,?_,?_⟩

  · intro l j hl hj
    have u : l+1 ≤ d := by standardize with hl; omega
    obtain ⟨c,e⟩ := both_lt hj
    have L := rest_box v h u c
    have R := rest_box v h u e
    rw [(node_binary a lf).step hl hj,rest_step v hl j,w.mix L R]
    have s {i} (b : i < 2^(l+1)) {t} (ht : InBox t) :=
      split_node a lf (fun j hj => k j hj _ ht) u b
    exact (Split.seg_grid (s c L) (s e L) (s c R) (s e R) (w.self_split R L)
      (by cash) (by cash)).symm
  · beta_reduce
    rw [node_root,show rest d v 0 0 = Ramp.roast d v by standardize; simp]
  · intro j _; beta_reduce
    rw [node_leaf,show rest d v d j = v j by
      standardize; funext i; simp [Tree.uniform,Tree.replicate]]
