module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Heat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj}
variable {d m n k j : ℕˢ} {t : ℕˢ → ℕˢ → V.Pt}

theorem join_lt (hj : j < 2^m) (hk : k < 2^n) : j+2^m*k < 2^(m+n) := by
  standardize with hk hj
  norm_num at *
  calc
    _ < 2^m + 2^m*k := by omega
    _ = 2^m*(k+1) := by ring
    _ ≤ 2^m*2^n := Nat.mul_le_mul_left _ hk
    _ = _ := by rw [pow_add]

theorem Binary.trunk (b : Binary d t) (h : m ≤ d) : Binary m t :=
  ⟨b.legal, fun lt => b.step (lt.trans_le h)⟩

theorem Binary.branch (b : Binary (m+n) t) (hj : j < 2^m) :
    Binary n (fun k i => t (m+k) (j+2^m*i)) := by
  have := b.legal
  refine ⟨by legal, fun {k i} hk hi => ?_⟩
  rw [b.step (by standardize with hk; omega) (join_lt hj hi),
    add_assoc m, show j+2^m*i+2^(m+k) = j+2^m*(i+2^k) by
      standardize; rw [pow_add]; ring]

/-- Value at node (k,j), via a subtree bake over the leaf table
restricted to addresses with those low bits. -/
def node (d : ℕˢ) (f : ℕˢ → V.Pt) (k j : ℕˢ) :=
  bake (d-k) (fun i => f (j+2^k*i))

variable {f : ℕˢ → V.Pt}

@[simp] theorem node_root : node d f 0 0 = bake d f := by
  simp [node, show d-0=d by standardize; omega,
    show (2:ℕˢ)^(0:ℕˢ) = 1 by standardize; simp]

theorem Binary.node (b : Binary d t) (a : d ≤ full)
    (h : ∀ j < 2^d, t d j = f j)
    (hk : k ≤ d) (hj : j < 2^k) : Ramp.node d f k j = t k j := by
  have e : k+(d-k) = d := by standardize with hk; omega
  have s : d-k ≤ full := by standardize with a; omega
  have c : Binary (k+(d-k)) t := by rwa [e]
  refine Fired.bake s ⟨_,c.branch hj,by simp,fun i hi => ?_⟩
  rw [e]
  apply h
  simpa only [e] using join_lt hj hi

theorem bake_nil (f : ℕˢ → V.Pt) : bake 0 f = f 0 := by
  refine Fired.bake (by standardize; omega)
    ⟨fun _ _ => f 0, ⟨by legal,by simp⟩, rfl, fun j hj => ?_⟩
  rw [show j=0 by standardize with hj; norm_num at hj; omega]

theorem node_leaf (j : ℕˢ) : node d f d j = f j := by
  simp [node,bake_nil]

variable [Oven V]

@[legal] theorem legal_node : Legal (node (V:=V)) := by unfold node; legal

theorem node_binary (a : d ≤ full) (lf : Legal f) : Binary d (node d f) := by
  refine ⟨by legal, fun {k j} hk hj => ?_⟩
  obtain ⟨t,b,_,h⟩ := bake_fired a lf
  have c : k+1 ≤ d := by standardize with hk; omega
  rw [b.node a h hk.le hj, b.node a h c (both_lt hj).1, b.node a h c (both_lt hj).2]
  exact b.step hk hj

theorem bake_cut (a : d ≤ full) (lf : Legal f) (hk : k ≤ d) :
    bake d f = bake k (node d f k) :=
  (Fired.bake (hk.trans a)
    ⟨_, (node_binary a lf).trunk hk,node_root,fun _ _ => rfl⟩).symm

theorem bake_append (a : m+n ≤ full) (lf : Legal f) :
    bake (m+n) f = bake m fun j => bake n (fun i => f (j+2^m*i)) := by
  rw [bake_cut a lf (show m ≤ m+n by standardize; omega)]
  unfold node; simp only [show m+n-m=n by standardize; omega]

theorem bake_succ (a : d+1 ≤ full) (lf : Legal f) :
    bake (d+1) f =
      (bake d (fun i => f (2*i))).seg (bake d (fun i => f (2*i+1))) (1/2) := by
  rw [← node_root,(node_binary a lf).step (by standardize; omega) base_lt]
  simp [node,show d+1-1=d by standardize; omega,
    show (2:ℕˢ)^(1:ℕˢ)=2 by standardize; simp,
    show (2:ℕˢ)^(0:ℕˢ)=1 by standardize; simp,add_comm]

theorem bake_one (lf : Legal f) :
    bake 1 f = (f 0).seg (f 1) (1/2) := by
  have h : (0:ℕˢ)+1 ≤ full := by
    rw [zero_add]
    exact_mod_cast (show (1:ℝˢ) ≤ full by trop)
  simpa [bake_nil] using bake_succ h lf
