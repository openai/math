module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Triple
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.RealParts
import OAI.NumberTheory.BSD.RADCOM.ST.QGroupOrder

/-!
# Joint density of time and phase
-/

noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST

namespace Density

open Real Metric

variable {G : QGroup} {H : Subgroup (Z G)}

private def integralTraces (H : Subgroup (Z G)) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
    ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a

private lemma dist_trans (x y : Z G) : dist (x⁻¹ * y) 1 = dist y x := by
  simpa using dist_mul_left x⁻¹ y x

private lemma small_shift (hi : integralTraces H) {s : Set (Z G)} (hs : s ∈ 𝓝 1) :
    ∃ v ∈ H, v ∈ s ∧ 0 < v.t := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨x, hx, y, hy, -, -, hxy, -, hd, -⟩ := triple hi hd
  refine ⟨_, H.mul_mem (H.inv_mem hx) hy, hsub ?_, by simpa⟩
  simpa [dist_trans] using hd

private def rp (z : Z G) : ℝ := (z.g : ℍ).re

@[fun_prop] private lemma continuous_rp : Continuous (rp (G := G)) := by unfold rp; fun_prop

private lemma rp_pair (z v : Z G) :
    rp (z*v) + rp (z*v⁻¹) = 2 * rp v * rp z :=
  QGroup.re_mul_pair z.g v.g

/-- Quotient by another real part (positive for z near x), to exploit a maximum principle.
The real parts satisfy an exact averaging identity up to factor, whereas the exponential
comparison satisfies the strict inequality. -/
private def gap (x : Z G) (c : ℝ) (z : Z G) : ℝ :=
  (rp z / c - exp (-z.t/2)) / rp (x⁻¹ * z)

private lemma exp_pair_lt (z v : Z G) (hv : 0 < v.t) :
    2 * rp v * exp (-z.t/2) <
    exp (-(z*v).t/2) + exp (-(z*v⁻¹).t/2) := by
  simp only [Z.t_mul, Z.t_inv, neg_add, add_div, neg_neg, exp_add]
  rw [← mul_add, mul_comm]
  apply mul_lt_mul_of_pos_left _ (exp_pos _)
  have h : rp v ≤ 1 := QGroup.re_le_one _
  linarith [add_one_lt_exp (show v.t/2 ≠ 0 by positivity), add_one_le_exp (-v.t/2)]

private lemma gap_pair (x : Z G) (c : ℝ) (z v : Z G)
    (h : 0 < rp (x⁻¹ * z))
    (hp : 0 < rp (x⁻¹ * (z*v)))
    (hn : 0 < rp (x⁻¹ * (z*v⁻¹)))
    (hv : 0 < v.t)
    (mp : gap x c z ≤ gap x c (z*v))
    (mn : gap x c z ≤ gap x c (z*v⁻¹)) : False := by
  have e : gap x c z * rp (x⁻¹ * z) = rp z / c - exp (-z.t/2) :=
    div_mul_cancel₀ _ h.ne'
  have sum := add_le_add ((le_div_iff₀ hp).mp mp) ((le_div_iff₀ hn).mp mn)
  rw [← mul_add, ← mul_assoc x⁻¹ z v, ← mul_assoc x⁻¹ z v⁻¹, rp_pair,
    mul_left_comm, e, sub_add_sub_comm, ← add_div, rp_pair] at sum
  rw [mul_sub, ← mul_div_assoc] at sum
  linarith only [sum, exp_pair_lt z v hv]

private lemma gap_zero {x z : Z G} {c : ℝ} (hc : c ≠ 0)
    (h : (z.g : ℍ).re = c * exp (-z.t/2)) : gap x c z = 0 := by
  simp [gap, rp, h, hc]

private lemma no_min (hi : integralTraces H) {s : Set (Z G)} {x z : Z G} {c : ℝ}
    (hz : z ∈ H) (hs : s ∈ 𝓝 z)
    (hpos : ∀ w ∈ (H : Set (Z G)) ∩ s, 0 < rp (x⁻¹ * w))
    (hmin : IsMinOn (gap x c) ((H : Set (Z G)) ∩ s) z) : False := by
  have he : ∀ᶠ v : Z G in 𝓝 1, z*v ∈ s ∧ z*v⁻¹ ∈ s := by
    apply Eventually.and
    · exact (continuous_const.mul continuous_id).continuousAt.eventually (by simpa)
    · exact (continuous_const.mul continuous_id.inv).continuousAt.eventually (by simpa)
  obtain ⟨v, hvs, ⟨hp, hn⟩, hv⟩ := small_shift hi he
  have hp' : z*v ∈ (H : Set (Z G)) ∩ s := ⟨H.mul_mem hz hvs,hp⟩
  have hn' : z*v⁻¹ ∈ (H : Set (Z G)) ∩ s := ⟨H.mul_mem hz (H.inv_mem hvs),hn⟩
  exact gap_pair x c z v (hpos _ ⟨hz, mem_of_mem_nhds hs⟩) (hpos _ hp') (hpos _ hn') hv
    (hmin hp') (hmin hn')

private def isolated (H : Subgroup (Z G)) : Prop :=
  ∀ᶠ z in 𝓝 (1 : Z G), z ∈ H → Z.t z = 0 → z = 1

private lemma branch (hc : IsClosed (H : Set (Z G))) (hi : isolated H) :
    ∃ r > 0, ∃ δ > 0,
      (∀ u : Z G, dist u 1 ≤ r → 0 < rp u) ∧
      (∀ x : Z G, Set.InjOn Z.t ((H : Set (Z G)) ∩ closedBall x r)) ∧
      (∀ u ∈ H, dist u 1 ≤ r → |Z.t u| < δ → dist u 1 < r) := by
  have hp := (isOpen_lt continuous_const continuous_rp).mem_nhds
    (show 0 < rp (1 : Z G) by simp [rp])
  obtain ⟨a, ha, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hi hp)
  let r := a/2
  have hr : 0 < r := half_pos ha
  have hra : r ≤ a := half_le_self ha.le
  have hs := ((isCompact_sphere (1 : Z G) r).inter_left hc).image Z.continuous_t
  have hn : 0 ∉ Z.t '' ((H : Set (Z G)) ∩ sphere 1 r) := by
    rintro ⟨u, ⟨hu, he⟩, ht⟩
    rw [mem_sphere] at he
    have := (h (he.le.trans hra)).1 hu ht
    exact hr.ne (by simpa [this] using he)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hs.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨r, hr, δ, hδ, fun u hu => (h (hu.trans hra)).2, ?_, ?_⟩
  · rintro x y ⟨hy,dy⟩ z ⟨hz,dz⟩ he
    have hd : dist (y⁻¹*z) 1 ≤ a := by
      rw [dist_trans]
      rw [mem_closedBall] at dy dz
      exact (dist_triangle_right z y x).trans (by dsimp [r] at *; linarith)
    have e := (h hd).1 (H.mul_mem (H.inv_mem hy) hz) (by simp [he])
    exact inv_mul_eq_one.mp e
  · intro u hu hd ht
    refine hd.lt_of_ne fun he => ?_
    exact hδ' (show u.t ∈ ball 0 δ by simpa) ⟨u, ⟨hu, he⟩, rfl⟩

/-- In the isolated-kernel case, three collisions in a short branch force zero trace. -/
private lemma near_pair (hc : IsClosed (H : Set (Z G))) (hi : integralTraces H)
    (hiso : isolated H) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ H, ∃ z ∈ H, Z.t z - Z.t x ∈ Ioo 0 ε ∧
      (x.g : ℍ).re = 0 ∧ (z.g : ℍ).re = 0 := by
  obtain ⟨r, hr, δ, hδ, hpos, hinj, hbd⟩ := branch hc hiso
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, dy, dz, c, ex, ey, ez⟩ :=
    triple hi (lt_min hr (lt_min hδ hε))
  have hshort : z.t - x.t < min δ ε :=
    lt_of_le_of_lt (le_abs_self _) (by
      simpa [Z.dist_eq, Real.dist_eq] using
        lt_of_le_of_lt (show dist z.t x.t ≤ dist z x by rw [Z.dist_eq]; exact le_max_left _ _)
          (lt_min_iff.mp dz).2)
  refine ⟨x, hx, z, hz, ⟨sub_pos.mpr (hxy.trans hyz), (lt_min_iff.mp hshort).2⟩, ?_⟩
  by_cases hzero : c = 0
  · simp [ex, ez, hzero]
  exfalso
  -- Seek an interior minimum over the compact branch.
  let s := closedBall x r ∩ (Z.t ⁻¹' Icc x.t z.t)
  let K := (H : Set (Z G)) ∩ s
  have hp (w) (hw : w ∈ K) := hpos (x⁻¹ * w) (by rw [dist_trans]; exact hw.2.1)
  have bad (w) (hw : w ∈ K) (hm : IsMinOn (gap x c) K w)
      (hl : x.t < w.t) (hu : w.t < z.t) : False := by
    have d : dist w x < r := by
      rw [← dist_trans]
      apply hbd _ (H.mul_mem (H.inv_mem hx) hw.1) (by rw [dist_trans]; exact hw.2.1)
      rw [Z.t_mul, Z.t_inv, abs_lt]
      constructor <;> linarith only [hl, hu, hδ, (lt_min_iff.mp hshort).1]
    exact no_min hi hw.1 (inter_mem (closedBall_mem_nhds_of_mem d)
      (Z.continuous_t.continuousAt (Icc_mem_nhds hl hu))) hp hm
  have hy' : y ∈ K := ⟨hy, (lt_min_iff.mp dy).1.le, hxy.le, hyz.le⟩
  apply bad y hy' _ hxy hyz
  have hK : IsCompact K := ((isCompact_closedBall x r).inter_right
    (isClosed_Icc.preimage Z.continuous_t)).inter_left hc
  have hgap : ContinuousOn (gap x c) K := by
    unfold gap
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun w hw => (hp w hw).ne')
  obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn ⟨y,hy'⟩ hgap
  have ew : gap x c w = 0 := by
    rcases hw.2.2.1.eq_or_lt with he|hl
    · rw [← hinj x ⟨hx, mem_closedBall_self hr.le⟩ ⟨hw.1,hw.2.1⟩ he]
      exact gap_zero hzero ex
    rcases hw.2.2.2.eq_or_lt with he|hu
    · rw [hinj x ⟨hw.1,hw.2.1⟩ ⟨hz,(lt_min_iff.mp dz).1.le⟩ he]
      exact gap_zero hzero ez
    exact (bad _ hw hm hl hu).elim
  intro v hv
  rw [gap_zero hzero ey, ← ew]
  exact hm hv

private lemma tau_four {z : Z G} (hz : z ∈ H) (he : (z.g : ℍ).re = 0) :
    Z.tau (4*z.t) ∈ H := by
  have h := H.mul_mem hz hz
  convert H.mul_mem h h using 1
  refine Z.ext ?_ (Subtype.ext ?_)
  · simp only [Z.tau_t, Z.t_mul]; ring
  · simp only [Z.g_mul]
    simp [← pow_two, QGroup.sq_of_re_zero _ he]

private lemma isolated_case (hc : IsClosed (H : Set (Z G))) (hi : integralTraces H)
    (hiso : isolated H) (t : ℝ) : Z.tau t ∈ H := by
  let S : AddSubgroup ℝ := {
    carrier := {x | Z.tau x ∈ H}
    zero_mem' := H.one_mem
    add_mem' := by
      intro x y hx hy
      change Z.tau x ∈ H at hx
      change Z.tau y ∈ H at hy
      change Z.tau _ ∈ H
      convert H.mul_mem hx hy using 1
      exact Z.ext rfl (by simp)
    neg_mem' := by
      intro x hx
      change Z.tau x ∈ H at hx
      change Z.tau _ ∈ H
      convert H.inv_mem hx using 1
      exact Z.ext rfl (by simp) }
  have hd : Dense (S : Set ℝ) := by
    apply S.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨x,hx,z,hz,⟨hl,hu⟩,ex,ez⟩ := near_pair hc hi hiso (show 0 < ε/4 by positivity)
    exact ⟨4*z.t-4*x.t, S.sub_mem (tau_four hz ez) (tau_four hx ex), by linarith, by linarith⟩
  have hs : IsClosed (S : Set ℝ) := hc.preimage Z.continuous_tau
  exact hs.closure_subset (hd t)

end Density
open Density

public theorem density : Density := by
  intro G H hc ht hg hi
  let inj : G →* Z G := {
    toFun := Z.mk 0
    map_one' := rfl
    map_mul' := fun _ _ => Z.ext (by simp) rfl }
  have hc' : IsClosed (H.comap inj : Set G) :=
    hc.preimage (Z.continuous_mk continuous_const continuous_id)
  let K := QGroup.ofClosed _ hc'
  have hk (g : G) : (g : ℍ) ∈ K ↔ Z.mk 0 g ∈ H := QGroup.coe_mem_ofClosed ..
  suffices pure : ∀ t, Z.tau t ∈ H by
    have le : G ≤ K := by
      apply hg
      intro z hz
      apply (hk _).mpr
      convert H.mul_mem (pure (-z.t)) hz using 1
      exact Z.ext (by simp) (by simp)
    apply top_unique
    intro z _
    convert H.mul_mem (pure z.t) ((hk z.g).mp (le z.g.property)) using 1
    exact Z.ext (by simp) (by simp)
  cases finite_or_infinite K with
  | inl hf =>
    apply isolated_case hc hi
    have hp : IsOpen ((K : Set ℍ) \ {1})ᶜ :=
      ((Set.toFinite _).sdiff).isClosed.isOpen_compl
    have hev : ∀ᶠ z : Z G in 𝓝 1, (z.g : ℍ) ∈ ((K : Set ℍ) \ {1})ᶜ :=
      (continuous_subtype_val.comp Z.continuous_g).continuousAt (hp.mem_nhds (by simp))
    filter_upwards [hev] with z hz hm he
    refine Z.ext he (Subtype.ext ?_)
    by_contra hn
    exact hz ⟨(hk _).mpr (by rwa [← he]), hn⟩
  | inr _ =>
    intro t
    obtain ⟨z,hz,he⟩ := ht (t/4)
    obtain ⟨k,hk⟩ := QGroup.exists_re_mul_zero (G := K) z.g
    rcases k with ⟨_, g, h, rfl⟩
    change Z.mk 0 g ∈ H at h
    have hp := tau_four (H.mul_mem hz h) hk
    simpa [he, show 4 * (t / 4) = t by ring] using hp

end OAI.NumberTheory.BSD.RADCOM.ST
