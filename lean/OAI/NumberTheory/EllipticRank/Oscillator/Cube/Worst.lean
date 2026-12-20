module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj}
variable {f g : ℕˢ → V.Pt} {d : ℕˢ}
open Arena.Pt

theorem cube_worst (a : d ≤ full) (f : ℕˢ → topS.R) (lf : Legal f) :
    ∃ i < 2^d, ∀ j < 2^d, f j ≤ f i := by
  have := forks_test a
  have : Legal (fun u : Fork d => f u.j) := by legal
  obtain ⟨u,h⟩ := this.exists_max
  change Fork d at u
  refine ⟨u.j,u.lt.trans_le ?_,fun j hj => ?_⟩
  · standardize; exact Nat.pow_le_pow_right (by decide) u.le
  simpa only [(Fork.proj (le_refl d) hj).2] using h (Fork.pack d d j)

variable [Oven V]

theorem worse_bake (a : d ≤ full) (lf : Legal f) (lg : Legal g)
    (c : V.Pt → V.Pt → topS.R) (lc : Legal c)
    (cv : ∀ x y z w, c (x.seg y (1/2)) (z.seg w (1/2)) ≤ max (c x z) (c y w)) :
    ∃ j < 2^d, c (bake d f) (bake d g) ≤ c (f j) (g j) := by
  obtain ⟨j,hj,h⟩ := cube_worst a (fun j => c (f j) (g j)) (by legal)
  refine ⟨j,hj,?_⟩
  rw [← node_root, ← node_root (f:=g)]

  refine cube_bound a (fun k i => c (node d f k i) (node d g k i))
    (by legal) ?_ ?_ (by standardize; omega) base_lt
  · simpa only [node_leaf]
  · intro k i hk hi
    rw [(node_binary a lf).step hk hi,(node_binary a lg).step hk hi]
    exact cv ..

theorem worse_d (a : d ≤ full) (lf : Legal f) (lg : Legal g) :
    ∃ j < 2^d, (bake d f).d (bake d g) ≤ (f j).d (g j) :=
  worse_bake a lf lg Arena.Pt.d (by legal) (fun _ _ _ _ =>
    le_trans (d_seg_diag _ _ _ _ (by cash) (by cash)) (by cash))

theorem d_bake (a : d ≤ full) (lf : Legal f) (lg : Legal g)
    {b} (h : ∀ j < 2^d, (f j).d (g j) ≤ b) :
    (bake d f).d (bake d g) ≤ b :=
  Fired.d_bound a (bake_fired a lf) (bake_fired a lg) h

theorem bake_congr (lf : Legal f) (lg : Legal g)
    (h : ∀ j < 2^d, f j = g j) : bake d f = bake d g := by
  by_cases a : d ≤ full
  · obtain ⟨j,hj,w⟩ := worse_d a lf lg
    rw [h j hj,d_self] at w
    exact (d_eq_zero ..).mp (le_antisymm w (d_nonneg ..))
  rw [bake_long a,bake_long a]

theorem worse_tail (a : d ≤ full) (lf : Legal f) (lg : Legal g) (z) :
    ∃ j < 2^d, (bake d f).tail (bake d g) z ≤ (f j).tail (g j) z :=
  worse_bake a lf lg (fun x y => x.tail y z) (by legal) (fun _ _ _ _ =>
    le_trans (tail_seg _ _ _ _ _ (by cash) (by cash)) (by cash))

theorem worse_pair (a : d ≤ full) (lf : Legal f) (z) :
    ∃ j < 2^d, (f j).pair z ≤ (bake d f).pair z := by
  simpa only [neg_le_neg_iff] using worse_bake a lf lf (fun x _ => -x.pair z)
    (by legal) (fun x y _ _ =>
      by cash [pair_seg x y z (t:=1/2) (by cash) (by cash)])

theorem bake_mono (lf : Legal f) (lg : Legal g)
    (h : ∀ j < 2^d, f j ≤ g j) : bake d f ≤ bake d g := by
  by_cases a : d ≤ full
  · obtain ⟨j,hj,w⟩ := worse_tail a lf lg 0
    have : (f j).tail (g j) 0 = 0 := by rw [tail_eq_zero,shift_zero]; exact h j hj
    rw [this] at w
    simpa [tail_eq_zero] using le_antisymm w (tail_nonneg ..)
  rw [bake_long a,bake_long a]

theorem bake_box (a : d ≤ full) (lf : Legal f)
    {b} (h : ∀ j < 2^d, (f j).box b) : (bake d f).box b := by
  constructor
  · rw [← bake_const a (V.const (-b))]
    exact bake_mono (by legal) lf (fun j hj => (h j hj).1)
  · rw [← bake_const a (V.const b)]
    exact bake_mono lf (by legal) (fun j hj => (h j hj).2)

theorem map_bake (a : d ≤ full) (lf : Legal f)
    (p : V.Pt → V.Pt) (lp : Legal p)
    (m : ∀ x y, p (x.seg y (1/2)) = (p x).seg (p y) (1/2)) :
    p (bake d f) = bake d fun i => p (f i) := by
  symm
  refine Fired.bake a ⟨fun k i => p (node d f k i), ⟨by legal,?_⟩,by simp, ?_⟩
  · intro k i hk hi; rw [(node_binary a lf).step hk hi, m]
  · intro i _; simp only [node_leaf]

theorem spin_bake (p : V.Aut) (lf : Legal f) :
    p (bake d f) = bake d fun i => p (f i) := by
  by_cases a : d ≤ full
  · exact map_bake a lf p (by legal) (fun _ _ => p.map_seg ..)
  rw [bake_long a,bake_long a,p.map_zero]
