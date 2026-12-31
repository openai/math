module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Scope

/-!
# Cleared movement and observations

One common paid edge cap V; the rotor represents a matrix expressing
movement up to a scalar (the clearing fee). The link axioms are low and
high congruences and surjectivity mod X, deduced separately by tile
calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


namespace Scope

variable {L V W : Type} [CommRing L] [AddCommGroup V] [AddCommGroup W]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : Scope ι L)

/-- Clearing exponent, cleared movement operator. -/
structure Rotor (ι V : Type) [AddCommGroup V] where
  N : ℕ
  C : (ι → V) →+ (ι → V)

variable (m : Mesh L V) (r : Rotor ι V)

def Clear (v t : ι → V) : Prop :=
  col (m.x (s.z ^ r.N)) t = r.C v

structure Link : Prop where
  low (v i) :
    mv m.x s.DR (r.C v) i -
      m.x (s.H ^ s.w * s.z ^ r.N) (mv m.y s.low.D v i)
      ∈ m.pair (s.X ^ s.w) (s.X ^ s.w)
  high : ∀ {v}, v ∈ s.kernel m.y → r.C v ∈ s.cross m.x
  x (v) : r.C (col (m.x s.X) v) = col (m.x s.X) (r.C v)
  y (v) : r.C (col (m.y s.X) v) = col (m.y s.X) (r.C v)
  surge (v) : ∃ t, r.C t - v ∈ ran (col (m.x s.X))

variable {s m r} {u v t : ι → V}

lemma Link.read_leaf (l : s.Link m r) (h : s.Good) (e : s.Clear m r v t) (i) :
    mv m.x s.DR t i - m.x (s.H ^ s.w) (mv m.y s.low.D v i)
      ∈ m.pair (s.X ^ s.k i) (s.X ^ s.k i) := by
  have d := pow_dvd_pow s.X (h.bound i)
  apply m.pair_mono d d
  apply m.pair_cancel (t := s.z ^ r.N) h.xz.pow
  rw [map_sub,← act_mul,mul_comm (s.z ^ r.N),
      ← col_apply,← mv_col,e]
  exact l.low v i

lemma Link.leaf_obs (l : s.Link m r) (h : s.Good) (e : s.Clear m r v t)
    (hv : v ∈ s.kernel m.y) : t ∈ s.obs m := by
  constructor
  · intro i
    have a := l.read_leaf h e i
    have := add_mem a (m.pair_act (s.H ^ s.w) (m.pair_right (hv i)))
    rwa [sub_add_cancel] at this
  · intro i
    apply ran_cancel m.x (y := s.z ^ r.N) h.hz.pow
    rw [← col_apply,← mv_col,e]
    exact l.high hv i

lemma Link.agree (l : s.Link m r) (h : s.Good) (e : s.Clear m r v t)
    (o : t - s.up m.x u ∈ s.lo m) (i) :
    mv m.x s.low.D u i - mv m.y s.low.D v i
      ∈ m.pair (s.X ^ s.k i) (s.X ^ s.k i) := by
  apply m.pair_cancel (t := s.H ^ s.w) h.xh.pow
  have := sub_mem (l.read_leaf h e i) (o i)
  rw [map_sub,Pi.sub_apply,h.read_root,col_apply,sub_sub_sub_cancel_left] at this
  rwa [map_sub]

lemma Tate.inc_eq (a : Act L V) (tate : s.Tate) (u) :
    s.inc a u = col (a s.X) u := by
  rw [inc,tate.up,mv_smul,mv_one]

lemma Tate.up_eq (a : Act L V) (tate : s.Tate) (u) :
    s.up a u = col (a s.H) u := by
  rw [Scope.up,tate.hi,mv_smul,mv_one]

lemma Good.tate_pair (h : s.Good) (tate : s.Tate) (o : t ∈ s.obs m) :
    t ∈ ran (col (m.x s.X)) ⊔ ran (col (m.y s.X)) := by
  obtain ⟨u,rfl⟩ := (h.cross_eq _).le o.2
  have low (i) : mv m.x s.low.D u i ∈ m.pair s.X s.X := by
    apply m.pair_cancel (t := s.H ^ s.w) h.xh.pow_right
    have := (s.mem_lo ..).mp o.1 i
    rwa [h.read_root,tate.k,pow_one] at this
  have raw (i) : u i ∈ m.pair s.X s.X := by
    have jd := h.low.JD_mem m.x u
    rw [tate.w,pow_one,col_range] at jd
    have := sub_mem (m.mv_pair s.low.J low i) (m.pair_left (jd i))
    rwa [Pi.sub_apply,sub_sub_cancel] at this
  exact ran_pair_col.mpr (m.mv_pair _ raw)

lemma Good.tate_both (a : Act L V) (h : s.Good) (tate : s.Tate)
    (c : t ∈ s.cross a) (x : t ∈ ran (col (a s.X))) :
    ∃ u, s.up a (s.inc a u) = t := by
  obtain ⟨v,rfl⟩ := (h.cross_eq _).le c
  rw [tate.up_eq] at x
  obtain ⟨u,rfl⟩ := col_cancel a h.xh x
  exact ⟨u,by rw [tate.inc_eq]⟩

omit [DecidableEq ι] in
lemma Link.surge_dense (l : s.Link m r) (cop : IsCoprime s.X s.z)
    {f : W →+ V} (deep : ∃ n : ℕ, ran (m.x (s.z^n)) ≤ ran f) (v : ι → V) :
    ∃ u, r.C (col f u) - v ∈ ran (col (m.x s.X)) := by
  obtain ⟨t,ht⟩ := l.surge v
  obtain ⟨u,d,hd⟩ := approximate_col deep cop t
  refine ⟨u,?_⟩
  have := sub_mem ht (mem_ran (col (m.x s.X)) (r.C d))
  rwa [← l.x,hd,map_sub,sub_sub_sub_cancel_left] at this

lemma Link.absorb (l : s.Link m r) (h : s.Good) (tate : s.Tate)
    {f : W →+ V} (deep : ∃ n : ℕ, ran (m.x (s.z^n)) ≤ ran f)
    (o : t ∈ s.obs m) :
    ∃ u, ∀ out, s.Clear m r (col (m.y s.X) (col f u)) out →
      t - out ∈ ran (col (m.x s.X)) := by
  obtain ⟨a,b,rfl⟩ := ran_pair.mp (h.tate_pair tate o)
  let Z := s.z ^ r.N
  obtain ⟨u,hu⟩ := l.surge_dense h.xz deep (col (m.x Z) b)
  refine ⟨u, fun out e => ?_⟩
  rw [add_sub_assoc]
  apply add_mem (mem_ran _ _)
  apply col_cancel m.x (s := Z) h.xz.pow_right
  have comm (c v) : col (m.x c) (col (m.y s.X) v) =
      col (m.y s.X) (col (m.x c) v) :=
    (m.stack ι).commute _ _ _
  rw [map_sub,e,l.y,comm,← map_sub]
  obtain ⟨d,hd⟩ := hu
  exact ⟨-col (m.y s.X) d,by rw [map_neg,comm,hd,← map_neg,neg_sub]⟩

theorem Link.tate_sum {D : Type} [AddCommGroup D]
    (l : s.Link m r) (h : s.Good) (tate : s.Tate)
    {a : Act L D} {b : Act L W} {g : D →+ V} {f : W →+ V}
    (root : Pay s.z a m.x g) (leaf : Sync b m.y f)
    (deep : ∃ n : ℕ, ran (m.x (s.z^n)) ≤ ran f)
    (move : (ι → W) → (ι → D))
    (e : ∀ v, s.Clear m r (col f v) (col g (move v)))
    (d : ι → D) (o : col g d ∈ s.obs m) :
    ∃ u v, s.up a (s.inc a u) + move (s.inc b v) = d := by
  obtain ⟨v,hv⟩ := l.absorb h tate deep o
  let out := move (s.inc b v)
  have clear := e (s.inc b v)
  have out_obs : col g out ∈ s.obs m :=
    l.leaf_obs h clear (kernel_send leaf (h.contains b (mem_ran _ _)))
  have x := hv (col g out) (by rwa [← leaf.col_act,← tate.inc_eq])
  have cross : d - out ∈ s.cross a :=
    h.cross_reflect root (by rw [map_sub]; exact (sub_mem o out_obs).2)
  rw [← map_sub,col_range] at x
  obtain ⟨u,hu⟩ := h.tate_both a tate cross (col_range.mpr fun i => root.reflect h.xz (x i))
  exact ⟨u,v,eq_sub_iff_add_eq.mp hu⟩

end Scope

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
