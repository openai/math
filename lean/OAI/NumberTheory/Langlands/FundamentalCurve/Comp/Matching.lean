module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Loom

/-!
# Replacement in diagonals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type}
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle} (v : Loom A.gen ι) (h : Rack C.gen ι)

/-- The estimates constituting a match. -/
structure Matching : Prop where
  hom (i) : ((lace v h).pair i).Homogeneous
  grid (i) {n} {T : Fin n → Station} : Function.Injective T → ∀ {s : ℝ}, 0 < s →
    v.base.L * (v.width i + h.width i / v.base.freq.lo) < n*s →
    ((lace v h).pair i).Grid (Set.range T) s

namespace Matching

lemma spread (i) : ((lace v h).pair i).Spreads := Mate.spreads _

variable [Fintype ι] {v h} (k : Matching v h)
include k

lemma stripe (i P t e) : (((lace v h).pair i).weight P t).Keeps (v.delta h e) := by
  rw [← lace_cone]
  exact (lace v h).weight_cone (k.hom i) ..

/-- Lower replacement: dropping vertical depth. -/
lemma lower {e Q} (hq : v.delta h e ≤ Q) {P} (o : ∀ i : ι, P i ≠ Site.infinity)
    {u r : ℝ} (hu : 0 ≤ u) {y z : ι → ℝ} (hr : u + (∑ i, z i) + r < e)
    (err : ∀ d ≤ y, r ≤ ∑ i, v.base.L * (y i-d i) →
      v.rect h u P d (fun i => v.base.L*y i + z i) ≤ Q) :
    v.rect h u P y z ≤ Q := by
  let s i : Stamp Station := ⟨⟨_,o i⟩, y i,z i⟩
  rw [← lace_cone] at hq
  refine (lace_box v h u s).ge.trans
    ((lace v h).drop s (spread v h) k.hom hq hu hr (fun d lo hi => ?_))
  rw [lace_box]
  exact err d lo hi

/-- Thin-grid generation, with a single station grid. -/
lemma upper {α : Type} [Fintype α] {T : α → Site} (inj : Function.Injective T)
    (o : ∀ j, T j ≠ Site.infinity) {d : ι → ℝ}
    (big : ∀ i, v.width i + h.width i / v.base.freq.lo < Fintype.card α * d i)
    {e U} (take : ∀ u, 0 ≤ u → ∀ j : ι → α, ∀ z,
      u + ∑ i, z i < e + ∑ i, v.base.L * d i →
      v.rect h u (T ∘ j) d z ≤ U) :
    v.delta h e ≤ U := by
  let n := Fintype.card α
  let f := (Fintype.equivFin α).symm
  let g (j : Fin n) : Station := ⟨_,o (f j)⟩
  have gi : Function.Injective g := fun _ _ w => f.injective (inj (congrArg Station.s w))
  have ex i : ∃ s, s < v.base.L * d i ∧
      ((lace v h).pair i).Grid (Set.range g) s := by
    let m := v.width i + h.width i / v.base.freq.lo
    have pos : 0 < m :=
      add_pos (v.ax i).pos (div_pos (h.ax i).pos v.base.positive)
    have np : (0 : ℝ) < n := by
      refine (Nat.cast_nonneg _).lt_of_ne ?_
      exact Ne.symm (left_ne_zero_of_mul (pos.trans (big i)).ne')
    obtain ⟨s,l,r⟩ := exists_between (show v.base.L*m/n < v.base.L*d i by
      rw [div_lt_iff₀' np,mul_left_comm (n:ℝ)]
      exact mul_lt_mul_of_pos_left (big i) v.base.pos)
    exact ⟨s,r,k.grid i gi ((div_pos (mul_pos v.base.pos pos) np).trans l)
      ((div_lt_iff₀' np).mp l)⟩
  choose s sm gg using ex
  rw [← lace_cone]
  refine Warp.thin _ (spread v h) k.hom gg sm ?_
  intro u hu a m l q
  choose j hj using m
  have p : (fun i => (a i).p.s) = T ∘ (f ∘ j) :=
    funext (fun i => congrArg Station.s (hj i).symm)
  rw [lace_box, p]
  refine (Sb.tensor_mono (v.foot_mono le_rfl l) le_rfl).trans
    (take u hu _ _ (q.trans_le (add_le_add le_rfl
      (Finset.sum_le_sum (fun i _ => (sm i).le)))))

lemma generate {α : Type} [Infinite α] {T : α → Site} (inj : Function.Injective T)
    (o : ∀ p, T p ≠ Site.infinity) {e U}
    (g : ∀ u, 0 ≤ u → ∀ j : ι → α, ∀ y z,
      v.Charge u y z < e → v.rect h u (T ∘ j) y z ≤ U) :
    v.delta h e ≤ U := by
  rw [← lace_cone]
  let w := lace v h
  refine w.replace (fun _ s => s.p.s ∈ Set.range T) (fun _ s => s.cost v.base.L) ?_ ?_
  · intro i t V m
    refine (w.pair i).diag_le ?_
    intro u hu s low
    obtain ⟨z,l,r⟩ := exists_between low
    obtain ⟨n,big⟩ := exists_nat_gt ((w.pair i).budget / (t-z))
    let f := Infinite.natEmbedding α
    let d (j : Fin n) : Station := ⟨_,o (f j.val)⟩
    have di : Function.Injective d :=
      fun _ _ h => Fin.ext (f.injective (inj (congrArg Station.s h)))
    have p := sub_pos.mpr r
    refine ((w.pair i).rect_diag hu l).trans (k.grid i di p ((div_lt_iff₀ p).mp big) _ _ ?_)
    intro a ha s ms q
    rw [add_sub_cancel] at q
    obtain ⟨j, hj⟩ := ms
    exact m a ha s ⟨_, congrArg Station.s hj⟩ q
  · intro u hu s m q
    choose j hj using m
    have p : (fun i => (s i).p.s) = T ∘ j := funext (fun i => (hj i).symm)
    rw [lace_box,p]
    exact g u hu _ _ _ q

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Matching
