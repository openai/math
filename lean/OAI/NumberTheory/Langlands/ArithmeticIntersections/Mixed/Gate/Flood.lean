module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Relax
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Cue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Widen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic

import OAI.NumberTheory.Langlands.BLine.LineBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sound

/-!
# High argument: propagate from touch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter Topology Jensen Arith

namespace Gate

variable {I J : Type*} {D : I → Ac} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
  {G : Filter J} {σ : J → I} {S : ∀ j, LMS (D (σ j))}
  [LMS.RevalueAPI.{0}] {R : Arith} {v : R.Place} {X : R.Bundle}
  {p : Nat.Primes} {F : GField}

variable (e : v.Eval) (hx : 0 < X.rank)
  (r : Request F) (ι : F →+* Cp p) (a b : Scope)
  {f : Flue G σ S e.system} {W : ∀ i, Row (D i)}
  (k : f.Link W (X.row hx))
  (Y : Stream p v X) (q : Target F X)
  (u : ∀ j, AinfC p → ℝ → S j (W (σ j)))

/-- One sample's data for the high argument. At touch we can
lift the *filled* value, and transports of the lower tail vanish.
-/
structure Flood : Prop where
  valid : f.Valid 1
  widen : Widen r ι a b
  rel {y t} : Thick b.δ y → t ∈ b.J →
    f.Rel k (fun j => u j y t ⊔ 0) (Y.act e hx y t)
  same {y z d t} : Thick b.δ y → Thick b.δ z → r.Close ι y z d →
    t ∈ b.J → t ≤ r.rate p * d → ∀ j, u j y t = u j z t

  touch {m g y t} : b.Touch r ι m g y t →
    rk (Y.display e hx y t) = t * q.mass ∧
    (∀ s ∈ Set.Ioc (0:ℝ) 1, (q.schedule e hx).strip m g s (s*t) ≤ Y.display e hx y t)
  tail {m g y t} : b.Touch r ι m g y t →
    Tendsto (fun j => gap 0 (u j y t)) G (𝓝 0)
  test_gap (j) : Tests r ι b (fun y t => gap 0 (u j y t))
  test_rank (j) (c : ℝ) : Tests r ι b (fun y t => t*c - rk (u j y t))

variable {e hx r ι a b k Y q u}
  (h : Flood e hx r ι a b k Y q u)

omit [LMS.RevalueAPI] in
private theorem rdist_fill {Z : Type*} [Lattice Z] [Ranked Z] [Zero Z] (x : Z) :
    rdist x (x ⊔ 0) = gap 0 x := by
  rw [rdist_of_le le_sup_left, gap_eq, sup_comm]

namespace Flood

open ArithmeticGeometry.Langlands

include h

private theorem follows {y t} (hy : Thick b.δ y) (ht : t ∈ b.J)
    (tail : Tendsto (fun j => gap 0 (u j y t)) G (𝓝 0)) :
    (relax f).Rel k (fun j => u j y t) (Y.act e hx y t) :=
  ⟨_, h.rel hy ht, by simpa only [rdist_fill]⟩

theorem small_gap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in G, ∀ y t, Thick a.δ y → t ∈ a.J → |gap 0 (u j y t)| ≤ ε :=
  h.widen.small _ (.of_forall h.test_gap) (fun ht => h.tail ht) hε

theorem small_rank {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in G, ∀ y t, Thick a.δ y → t ∈ a.J →
      |t*(q.mass/X.rank) - rk (u j y t)| ≤ ε := by
  refine h.widen.small _ (.of_forall fun j => h.test_rank j _) ?_ hε
  intro m g y t ht
  have eta : t*(q.mass/X.rank) = rk (Y.act e hx y t) := by
    rw [← mul_div_assoc, div_eq_iff hx.ne', mul_comm _ X.rank]
    exact (h.touch ht).1.symm
  rw [← sub_eq_zero.mpr eta]
  exact tendsto_const_nhds.sub
    (tender_rank (valid_relax h.valid) (h.follows ht.thick ht.mem (h.tail ht)))

omit h [LMS.RevalueAPI] in
private theorem tiny {d : J → ℝ} (hh : ∀ ε, 0 < ε → ∀ᶠ j in G, |d j| ≤ ε) :
    Tendsto d G (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simpa [Real.dist_eq] using
    ((hh _ (half_pos hε)).mono fun _ hj => hj.trans_lt (half_lt_self hε))

theorem travels {y t} (hy : Thick a.δ y) (ht : t ∈ a.J) :
    (relax f).Rel k (fun j => u j y t) (Y.act e hx y t) :=
  h.follows (hy.mono h.widen.le.1) (Scope.sub h.widen.le ht)
    (tiny fun _ hε => (h.small_gap hε).mono fun _ hj => hj y t hy ht)

theorem meets [G.NeBot] : Y.Meets e hx ι r q a 0 := by
  have vld := valid_relax h.valid
  refine Contact.of_exact ?_ ?_ (fun ht hs => (h.touch (ht.mono h.widen.le)).2 _ hs)
  · intro y z d t hy hz close ht le
    have eq := h.same (hy.mono h.widen.le.1) (hz.mono h.widen.le.1)
      close (Scope.sub h.widen.le ht) le
    have p := h.travels hy ht
    have q := h.travels hz ht
    exact Weight.ext (le_antisymm
      (gap_eq_zero.mp (tendsto_nhds_unique (vld.tends p q) (by simp [eq])))
      (gap_eq_zero.mp (tendsto_nhds_unique (vld.tends q p) (by simp [eq]))))
  · intro y t hy ht
    have e1 := tender_rank vld (h.travels hy ht)
    have e2 : Tendsto (fun j => t*(q.mass/X.rank) - rk (u j y t)) G (𝓝 0) :=
      tiny fun _ hε => (h.small_rank hε).mono fun _ hj => hj y t hy ht
    have eta := sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub e1) e2)
    rw [← mul_div_assoc, div_eq_iff hx.ne', mul_comm _ X.rank] at eta
    exact eta.symm

theorem bound :
    ∃ M, ∀ᶠ j in G, ∀ y t, Thick a.δ y → t ∈ a.J → rdist (u j y t) 0 ≤ M := by
  refine ⟨a.H * |q.mass/X.rank| + 3, ?_⟩
  filter_upwards [h.small_rank zero_lt_one, h.small_gap zero_lt_one] with j hr hg
  intro y t hy ht
  have hi := neg_le_of_abs_le (hr y t hy ht)
  have hg := le_of_abs_le (hg y t hy ht)
  have hi' : t * (q.mass/X.rank) ≤ a.H * |q.mass/X.rank| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) ht.1).trans
      (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  rw [gap_eq, sup_comm] at hg
  rw [rdist, gap_eq, gap_eq, LMS.rk_zero, sup_comm 0]
  linarith only [hi, hg, hi']

theorem lift [BoxBranchAPI] [G.NeBot]
    {w} (fit : r.Fits p w) (loc : r.Local ι)
    {Z : Study (Tilt p (Cp p))} {V} (dom : Z.Domain V)
    {c : Cue p} (hc : c.Good Z V a)
    {g : ∀ j, Rack.Gens (S j) (Tilt p (Cp p))}
    (hu : ∀ᶠ j in G, (fun z => u j (c.y z) (c.t z)) ∈ g j (W (σ j))) :
    (relax f).Lift V g (Y.play e hx c) where
  tame := h.meets.tame dom fit loc hc
  rank := h.meets.harm dom hc
  witness := by
    refine ⟨_, k, _, hu, fun _ hz => h.travels (hc.thick hz) (hc.height hz), ?_⟩
    constructor
    · intro z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_snd.eventually (hc.same dom fit loc hz)] with x same
      obtain ⟨_,cl,le⟩ := same.close
      rw [same.height, h.same (same.left.mono h.widen.le.1)
        (same.right.mono h.widen.le.1) cl (Scope.sub h.widen.le same.mem) le, rdist_self]
    · intro x hx
      obtain ⟨M,hM⟩ := h.bound
      refine ⟨M, ?_⟩
      filter_upwards [tendsto_fst.eventually hM, tendsto_snd.eventually
        ((BLine.tendsto_pt_cn x).eventually (dom.isOpen.eventually_mem hx))] with z hj hz
      exact hj _ _ (hc.thick hz) (hc.height hz)

end Flood

end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
