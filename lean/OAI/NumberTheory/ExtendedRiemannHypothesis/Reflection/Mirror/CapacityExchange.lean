import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityCone
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityVertical

/-!
# Exchange forces separation

Here is the controlled vectors geometry bound (paragraph after proving the metric
extension claim within ERH `t:capacity`). We follow the cone increment exchange of the
manuscript. To extract angles, instead of passing to a tangent extension at a point of
the upper half-plane, we use two symmetric tilted steps at once. Submodularity and
the semiperimeter bound then suffice at finite scale: for `z` on the chord `a` to `o`,
and `c,c'` the tilted steps from `a`, we get
`dist a c + dist a c' ≤ dist c z + dist c' z`.
Using symmetry, we can then apply CAT(0) comparison for squared distances.
-/

noncomputable section

open Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Topology unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K X : Type} [Field K] [DecidableEq X]

/-- Marginal width. -/
def inc (p : Price K X) (z : X) (A : Finset X) := wid p (insert z A) - wid p A

variable [WidthLaw] {p : Price K X} {S : Finset X}

lemma diminish {A B : Finset X} {z : X} (ha : A.Nonempty) (h : A ⊆ B) :
    inc p z B ≤ inc p z A :=
  WidthLaw.increment p ha h z

lemma exchange {a b c z : X} (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (hf : inc p z ({a, b} ∪ S) ≤ 0) :
    inc p z {a, b} ≤ inc p z {a, c} := by
  have e : inc p c {a, b} ≤ inc p c {z, a, b} :=
    calc
      _ = _ := h
      _ ≤ inc p c (insert z ({a, b} ∪ S)) := sub_le_sub
        (WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))
        (sub_nonpos.mp hf)
      _ ≤ _ := diminish (Finset.insert_nonempty ..)
        (Finset.insert_subset_insert _ Finset.subset_union_left)
  calc
    _ ≤ inc p z {c, a, b} := by
      unfold inc at *
      rw [Finset.insert_comm c z] at e
      linarith only [e]
    _ ≤ inc p z {a, c} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])

variable [MetricSpace X] (hd : p.d = dist)
include hd

lemma inc_le (a c z : X) :
    inc p z {a, c} ≤ (dist z a - dist a c + dist c z) / 2 := by
  have h := WidthLaw.triple p z a c
  rw [hd] at h
  rw [inc, WidthLaw.pair, hd]
  linarith only [h]

lemma opposite {a b b' : X} (hb : dist b b' = dist a b + dist a b') (z : X) :
    dist z a ≤ inc p z {a, b} + inc p z {a, b'} := by
  let A : Finset X := {z, a, b}
  let A' : Finset X := {z, a, b'}
  have hcap : {z, a} ⊆ A ∩ A' := by simp [A, A', Finset.insert_subset_iff]
  have hcup : {b, b'} ⊆ A ∪ A' := by simp [A, A', Finset.insert_subset_iff]
  have h := (add_le_add (WidthLaw.mono p hcup) (WidthLaw.mono p hcap)).trans
    (WidthLaw.submod p ((Finset.insert_nonempty ..).mono hcap))
  rw [WidthLaw.pair, WidthLaw.pair, hd, hb] at h
  rw [inc, inc, WidthLaw.pair, WidthLaw.pair, hd]
  dsimp only [A, A'] at h
  linarith only [h]

variable [CAT.Space X] {o : X} (hS : S.Nonempty) (ho : inc p o S ≤ 0)
include hS ho

lemma free (a b : X) (t : I) :
    inc p (CAT.chord a o t) ({a, b} ∪ S) ≤ 0 := by
  have hop : wid p (insert o ({a, b} ∪ S)) ≤ wid p ({a, b} ∪ S) :=
    sub_nonpos.mp ((diminish hS Finset.subset_union_right).trans ho)
  calc
    _ ≤ inc p (CAT.chord a o t) (insert o ({a, b} ∪ S)) := sub_le_sub
      (WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert ..))) hop
    _ ≤ inc p (CAT.chord a o t) {a, o} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
    _ ≤ 0 := (inc_le hd ..).trans (by
      rw [CAT.dist_chord_left, dist_comm o, CAT.dist_chord_right]
      exact le_of_eq (by ring))

lemma two_steps {a b b' c c' : X}
    (hb : dist b b' = dist a b + dist a b')
    (hc : dist a c = dist a c')
    (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (h' : inc p c' {a, b'} = inc p c' ({a, b'} ∪ S)) :
    dist o a ^ 2 + dist o a ^ 2 ≤ dist o c ^ 2 + dist o c' ^ 2 := by
  -- Exchange puts a lower bound on the sum of distances to the chord.
  have lower (t : I) :
      dist c a ^ 2 + dist c' a ^ 2 ≤
      dist c (CAT.chord a o t) ^ 2 + dist c' (CAT.chord a o t) ^ 2 := by
    let z := CAT.chord a o t
    have lo : dist a c + dist a c' ≤ dist c z + dist c' z := by
      have i := (exchange h (free hd hS ho _ _ t)).trans (inc_le hd a c z)
      have j := (exchange h' (free hd hS ho _ _ t)).trans (inc_le hd a c' z)
      linear_combination 2 * i + 2 * j + 2 * opposite hd hb z
    rw [hc] at lo
    rw [dist_comm c a, dist_comm c' a, hc]
    linarith only [pow_le_pow_left₀ (by positivity) lo 2,
      sq_nonneg (dist c z - dist c' z)]
  -- Compare to CAT(0), divide by the chord parameter and let it go to zero.
  rw [dist_comm o a, dist_comm o c, dist_comm o c']
  suffices 2 * (1 - 0) * dist a o ^ 2 ≤ dist c o ^ 2 + dist c' o ^ 2 by
    linarith only [this]
  apply le_of_tendsto (show Tendsto (fun t => 2 * (1 - t) * dist a o ^ 2) (𝓝[>] 0) _
    from Continuous.continuousWithinAt (by fun_prop))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let u : I := ⟨t, ht.1.le, ht.2⟩
  apply le_of_mul_le_mul_left _ ht.1
  have ht0 : 0 < t := ht.1
  linear_combination lower u + CAT.cn a o u c + CAT.cn a o u c'
    + t * sq_nonneg (dist c a) + t * sq_nonneg (dist c' a)

omit hS ho

/-- A point free over the controls must be at least unit distance from the tip. -/
theorem separation {A : Finset Plane} (hA : Controls A)
    {f : Plane → X} (hf : Isometry f)
    (free : wid p (insert o (A.image f)) ≤ wid p (A.image f)) :
    1 ≤ dist o (f tip) := by
  apply vertical hf
  intro a ha
  obtain ⟨ε, hε, cone⟩ := cone_increment hA a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ
  let b (s : ℝ) := a + δ • !₂[2 * s, 0]
  let c (s : ℝ) := a + δ • !₂[s, ε]
  have eq (s : ℝ) (hs : |s| = 1) :
      inc p (f (c s)) {f a, f (b s)} = inc p (f (c s)) ({f a, f (b s)} ∪ A.image f) := by
    have e := WidthLaw.plane_image p f (by rw [hd]; exact hf.dist_eq)
    unfold inc
    simpa only [← e, Finset.image_insert, Finset.image_union, Finset.image_singleton]
      using cone δ hδ s hs
  refine two_steps hd ((show A.Nonempty from ⟨_, hA.origin⟩).image f) (sub_nonpos.mpr free)
    ?_ ?_ (eq 1 (by simp)) (eq (-1) (by simp))
  · simp only [hf.dist_eq, b, dist_add_left, dist_self_add_right]
    have opp : (!₂[2 * (-1), 0] : Plane) = -!₂[2 * 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [opp, smul_neg, norm_neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num [two_mul]
  · simp only [hf.dist_eq, dist_self_add_right, norm_smul]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
