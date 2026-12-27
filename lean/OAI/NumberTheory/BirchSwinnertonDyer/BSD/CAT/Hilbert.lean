module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Zorn

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open Set

/-! # Maps from inner product spaces -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem euclid_mix (a x y : E) (t : ℝ) :
    dist a ((1-t) • x + t • y)^2 =
      (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

instance (priority := low) : CAT0 E where
  exists_strong _ x y := ⟨_,fun a => (euclid_mix a x y _).le⟩

theorem mix_eq_smul {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    mix t x y = (1-t) • x + t • y := by
  apply dist_eq_zero.mp
  have h := euclid_mix (mix t x y) x y t
  rw [dist_comm _ x, dist_mix_left ht, dist_mix_right ht] at h
  exact sq_eq_zero_iff.mp (h.trans (by ring))

theorem dist_mix_sq_eq {t : ℝ} (ht : t ∈ Icc 0 1) (a x y : E) :
    dist a (mix t x y)^2 =
      (1-t)*dist a x ^ 2 + t*dist a y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  rw [mix_eq_smul ht, euclid_mix]

theorem mix_real {t : ℝ} (ht : t ∈ Icc 0 1) (x y : ℝ) :
    mix t x y = (1-t)*x + t*y := mix_eq_smul ht x y

/-! ## Kirszbraun extension into CAT(0)

We use a maximal graph equipped with a slack variable. Points (x,y,k) and (x',y',k')
are compatible when d(y,y')² ≤ L² d(x,x')² + k + k'. Maximal compatible graphs
are closed under interpolation with a suitable update of slack. Consequently, for
any target input a, the potential L² d(x,a)² + k is nonnegative and strongly convex
(in terms of output distances). Its center b gives a genuine graph point (a,b,0).
-/

variable {Y : Type*} [MetricSpace Y]

namespace Extension

structure Point (E Y : Type*) where
  x : E
  y : Y
  k : ℝ

private def Ok (L : ℝ) (p q : Point E Y) : Prop :=
  dist p.y q.y ^2 ≤ (L^2 * dist p.x q.x ^2 + q.k) + p.k


private def Compatible (L : ℝ) (s : Set (Point E Y)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, Ok L p q

variable {L : ℝ} {s : Set (Point E Y)}
private def MaxGraph (L : ℝ) (s : Set (Point E Y)) : Prop :=
  Maximal (Compatible (E:=E) (Y:=Y) L) s

section
omit [InnerProductSpace ℝ E]

private theorem Ok.symm {p q : Point E Y} (h : Ok L p q) : Ok L q p := by
  unfold Ok
  rw [dist_comm, dist_comm q.x, add_right_comm]
  exact h

private theorem maximal (h : Compatible L s) :
    ∃ u, s ⊆ u ∧ MaxGraph L u := by
  refine zorn_subset_nonempty {s | Compatible L s} ?_ s h
  intro c hc hch _
  refine ⟨⋃₀ c, ?_, fun _ h => subset_sUnion_of_mem h⟩
  rintro p ⟨a,ha,hp⟩ q ⟨b,hb,hq⟩
  obtain ⟨t,ht,hat,hbt⟩ := hch.directedOn a ha b hb
  exact hc ht p (hat hp) q (hbt hq)

private theorem addPoint (h : MaxGraph L s) (p : Point E Y)
    (hp : Ok L p p) (hok : ∀ q ∈ s, Ok L p q) : p ∈ s := by
  have hc : Compatible L (insert p s) := by
    rintro q (rfl|hq) r (rfl|hr)
    · exact hp
    · exact hok r hr
    · exact (hok q hq).symm
    · exact h.1 q hq r hr
  rw [Maximal.eq_of_subset h hc (subset_insert ..)]
  exact mem_insert _ _

end

variable [CAT0 Y]

private def cost (L : ℝ) (a : E) (p : Point E Y) : ℝ :=
  L^2 * dist a p.x ^ 2 + p.k

private def blend (L : ℝ) (p q : Point E Y) (t : ℝ) : Point E Y :=
  ⟨mix t p.x q.x, mix t p.y q.y,
   (1-t)*p.k + t*q.k + t*(1-t)*(L^2 * dist p.x q.x ^ 2 - dist p.y q.y ^ 2)⟩

private theorem cost_blend (a : E) (L : ℝ) (p q : Point E Y) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    cost L a (blend L p q t) =
      (1-t)*cost L a p + t*cost L a q - t*(1-t)*dist p.y q.y ^ 2 := by
  simp only [blend, cost, dist_mix_sq_eq ht]
  ring

private theorem Ok.blend {r p q : Point E Y} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hp : Ok L r p) (hq : Ok L r q) :
    Ok L r (blend L p q t) := by
  change dist r.y p.y ^ 2 ≤ cost L r.x p + r.k at hp
  change dist r.y q.y ^ 2 ≤ cost L r.x q + r.k at hq
  change dist r.y (mix t p.y q.y) ^ 2 ≤ cost L r.x (Extension.blend L p q t) + r.k
  rw [cost_blend _ _ _ _ ht]
  linarith only [dist_mix_sq_le ht r.y p.y q.y,
    mul_le_mul_of_nonneg_left hp (in_flip ht).1, mul_le_mul_of_nonneg_left hq ht.1]

private theorem blend_mem (h : MaxGraph L s) {p q : Point E Y}
    (hp : p ∈ s) (hq : q ∈ s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    blend L p q t ∈ s := by
  have hok (r) (hr : r ∈ s) : Ok L (blend L p q t) r :=
    (Ok.blend ht (h.1 r hr p hp) (h.1 r hr q hq)).symm
  exact addPoint h _ (Ok.blend ht (hok p hp) (hok q hq)) hok

variable [CompleteSpace Y] [Nonempty Y]

private theorem full (h : MaxGraph L s) (a : E) : ∃ b, (⟨a,b,0⟩ : Point E Y) ∈ s := by
  by_cases he : s.Nonempty
  swap
  · let b : Y := Classical.ofNonempty
    exact ⟨b,addPoint h _ (by simp [Ok]) (fun q hq => False.elim (he ⟨q,hq⟩))⟩
  have := he.to_subtype
  have hb (p : s) : 0 ≤ cost L a p.val := by
    refine add_nonneg (by positivity) ?_
    have g := h.1 _ p.property _ p.property
    rw [Ok, dist_self, dist_self] at g
    linarith only [g]
  obtain ⟨b,_,hx⟩ := exists_center (fun p : s => p.val.y) (fun p => cost L a p.val)
    ⟨0,by rintro _ ⟨p,rfl⟩; exact hb p⟩
    (fun p q _ ht => ⟨⟨_,blend_mem h p.property q.property ht⟩, (cost_blend _ _ _ _ ht).le⟩)
  refine ⟨b, addPoint h _ (by simp [Ok]) ?_⟩
  intro q hq
  change dist b q.y ^ 2 ≤ cost L a q + 0
  rw [add_zero]
  exact (le_add_of_nonneg_left (le_ciInf hb)).trans (hx ⟨q,hq⟩)

omit [InnerProductSpace ℝ E] [CAT0 Y] [CompleteSpace Y] [Nonempty Y] in
private theorem ok_iff {a a' : E} {b b' : Y} (hL : 0 ≤ L) :
    Ok L (⟨a,b,0⟩ : Point E Y) ⟨a',b',0⟩ ↔ dist b b' ≤ L * dist a a' := by
  simp only [Ok, add_zero, ← mul_pow]
  exact sq_le_sq₀ dist_nonneg (mul_nonneg hL dist_nonneg)

end Extension

variable [CAT0 Y] [CompleteSpace Y] [Nonempty Y]

open Extension in
/-- Kirszbraun extension. -/
theorem kirszbraun {ι : Type*} (x : ι → E) (y : ι → Y) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j, dist (y i) (y j) ≤ L * dist (x i) (x j)) :
    ∃ f : E → Y, (∀ a b, dist (f a) (f b) ≤ L * dist a b) ∧ ∀ i, f (x i) = y i := by
  obtain ⟨s,hs,hm⟩ := Extension.maximal (s:=range (fun i => (⟨x i,y i,0⟩ : Point E Y))) (L:=L) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (ok_iff hL).mpr (h i j))
  choose f hf using full hm
  refine ⟨f, (fun a b => (ok_iff hL).mp (hm.1 _ (hf a) _ (hf b))), fun i => ?_⟩
  simpa using (ok_iff hL).mp (hm.1 _ (hf (x i)) ⟨x i,y i,0⟩ (hs ⟨i,rfl⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
