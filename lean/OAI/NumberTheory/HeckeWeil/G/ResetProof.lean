module
public import OAI.NumberTheory.HeckeWeil.G.Submod
public import OAI.NumberTheory.HeckeWeil.AR.Augment
public import OAI.NumberTheory.HeckeWeil.AR.Fold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Completion of the reset argument

Use AR.Fold for convexity from submodularity. This gives one-sided
homogeneity for small dilations. Then it must be exact since strict lower
bounds are witnessed by fees and fees are homogeneous: scale down the
witness, with cost of context scaling down at least proportionally.
-/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {A : S.F}
variable {h : HeightFn S}

namespace Proto
variable (H : Proto T h)
include H

lemma convex (s : Finset P) (z : ∀ v, S.Y v A) :
    GeoConvex (aug ν S.R h s z 0) := by
  refine (H.submod s z).geoConvex
    (lsc_aug ν (fun v => (S.solar v).toIsSolar) h s z 0 H.lsc) ?_
  intro x y r
  simp only [aug_zero_ref, H.shift,
    fun v => (S.solar (A := A) v).charge_shift_left]
  rw [add_add_add_comm, add_add_add_comm (h x) _ (h y),
    ← WithTop.coe_add, ← WithTop.coe_add]
  congr 2
  simp only [mul_add, Finset.sum_add_distrib, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

lemma convex_height : GeoConvex (h (A := A)) := by
  rw [← aug_empty ν S.R h 0]
  exact H.convex _ _

lemma damp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : S.X A) :
    h (dil t x) ≤ ↑t * h x := by
  have k := H.convex_height 0 x ⟨t, ht, ht'⟩
  rwa [H.zero, mul_zero, zero_add, chord_zero_left] at k

lemma small {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (x : S.X A) :
    h (dil t x) = ↑t * h x := by
  apply le_antisymm (H.damp ht.le ht' x)
  by_contra! bad
  obtain ⟨c, hc, hx⟩ := WT.between bad
  let a := c / t
  have e : t * a = c := mul_div_cancel₀ c ht.ne'
  rw [← e, WithTop.coe_mul] at hx
  obtain ⟨n, _, B, y, b, hy, s, hs, m, z, hm, w⟩ :=
    H.witness' x a ((WT.mul_strict ht).lt_iff_lt.mp hx)
  have d := H.damp ht.le ht' y
  rw [hy] at d
  have i := H.lower (dil t (powPt x n ⊗ᵍ y)) hs hm
  rw [S.fee_dil s ht.le, ← ten_dil, ← powPt_dil, H.ten, H.pow] at i
  have j := i.trans (add_le_add (WT.mul_le (by positivity) hc.le) d)
  rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe, ← e] at j
  linarith [mul_lt_mul_of_pos_left w ht]

lemma homog : ConeHomog (h (A := A)) := by
  intro t ht x
  rcases ht.eq_or_lt with rfl | ht
  · rw [dil_zero_left, H.zero, WithTop.coe_zero, zero_mul]
  rcases le_total t 1 with e | e
  · exact H.small ht e x
  have k := H.small (inv_pos.mpr ht) (inv_le_one_of_one_le₀ e) (dil t x)
  rw [inv_dil_dil ht] at k
  rw [k, WT.mul_inv_cancel ht.ne']

theorem isHeight : IsHeight S h where
  arith := {
    weights := fun v => (S.pos v).le
    solar := S.solar
    nonneg := H.nonneg
    anchor := H.anchor _
    homog := H.homog
    lsc := H.lsc
    aug_convex := H.convex
    mono := S.mono
    aug_submod := H.submod }
  h_act := H.act
  h_ten := H.ten
  h_stack := H.average
  h_mix := H.mix

end Proto

theorem resetAPI : ResetAPI where
  exists_height hq := by
    obtain ⟨h, H, b⟩ := hq.proto
    exact ⟨h, H.isHeight, H.toWitnessed, b⟩
  robust := Witnessed.robust

end OAI.NumberTheory.HeckeWeil.G
