module
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Split
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Overture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj} [Oven V]
variable {d : ℕˢ} {f : ℕˢ → V.Pt}

namespace Quarry

variable {q : Quarry E V} {B : Obj.{0}} {Y : Source E ⟶ᵢ B}

theorem warm_bake (a : d ≤ full) (lf : Legal f)
    (h : ∀ j < 2^d, q.Warm Y (f j)) : q.Warm Y (bake d f) := by
  intro t p
  obtain ⟨j,hj,b⟩ := worse_pair a lf t
  exact (h j hj t p).trans b

theorem Warm.update (a : d ≤ full) (lf : Legal f)
    {x : V.Pt} (w : q.Warm Y x) (h : ∀ j < 2^d, q.Warm Y (f j)) :
    q.Warm Y (update d f x) :=
  warm_bake a (by legal) (fun j hj => w.add (h j hj))

theorem warm_run {n : ℕˢ} (n' : n ≤ breaths) (s : Score E)
    (h : ∀ i < n, ∀ j < 2^full, q.Warm Y (q.chip (s i j))) :
    q.Warm Y (q.run s n) := by
  intro t p
  rw [← neg_nonpos]
  refine (fall_total (breaths_mod n') (fun i => -(q.run s i).pair t)
    (by legal) ?_).trans (by rw [(q.runs _).1]; simp)
  intro i hi
  rw [neg_le_neg_iff,(q.runs _).2 i (hi.trans_le n'),update]

  obtain ⟨j,hj,b⟩ := worse_pair le_rfl (f:=fun j => q.run s i + q.chip (s i j)) (by legal) t
  exact (le_add_of_nonneg_right (h i hi j hj t p)).trans
    ((Arena.Pt.pair_superadd ..).trans b)

end Quarry

open Arena.Pt
variable {u v : V.Pt}

theorem split_bake (a : d ≤ full) (lf : Legal f)
    (h : ∀ j < 2^d, Split u v (f j)) : Split u v (bake d f) := by
  obtain ⟨j,hj,w⟩ := worse_bake a lf lf (fun x _ => -(x.pair u + x.pair v))
    (by legal) (fun x y _ _ =>
      by cash [x.pair_seg y u (t:=1/2) (by cash) (by cash),
        x.pair_seg y v (t:=1/2) (by cash) (by cash)])
  exact (h j hj).poles.split ((h j hj).score.ge.trans (le_of_neg_le_neg w))

theorem split_node (a : d ≤ full) (lf : Legal f)
    (h : ∀ j < 2^d, Split u v (f j)) {k j} (hk : k ≤ d) (hj : j < 2^k) :
    Split u v (node d f k j) := by
  refine split_bake (by standardize with a; omega) (by legal)
    (fun i hi => h _ ?_)
  simpa only [show k+(d-k) = d by standardize with hk; omega] using join_lt hj hi

theorem bake_translate (a : d ≤ full) (lf : Legal f)
    (h : ∀ j < 2^d, Split u v (f j)) :
    bake d (fun j => f j + u) = bake d f + u := by
  refine Fired.bake a
    ⟨fun k j => node d f k j + u,⟨by legal,?_⟩, by simp, by simp [node_leaf]⟩
  intro k j hk hj
  rw [(node_binary a lf).step hk hj]
  have hk' : k+1 ≤ d := by standardize with hk; omega
  have l := split_node a lf h hk' (both_lt hj).1
  have r := split_node a lf h hk' (both_lt hj).2
  rw [l.seg_grid r l r l.poles.left (by cash) (by cash)]
  simp

theorem update_translate (a : d ≤ full) (lf : Legal f)
    {x : V.Pt} (hx : Split u v x)
    (h : ∀ j < 2^d, Split u v (f j)) :
    update d f (x+u) = update d f x + u := by
  unfold update
  rw [← bake_translate a (by legal) (fun j hj => hx.add (h j hj))]
  refine bake_congr (by legal) (by legal) (fun j hj => ?_)
  rw [add_comm_pt,(h j hj).assoc hx,add_comm_pt x]
