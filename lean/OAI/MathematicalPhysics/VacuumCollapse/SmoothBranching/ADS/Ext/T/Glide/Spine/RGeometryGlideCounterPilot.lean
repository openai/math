module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Advancing around a stationary glider

A helper for glider connectors (ADS rgeo; cf tglide).
In coordinates of the spine, advancing by a given affine time is a
simple translation after moving to Gaussian coordinates at the glider.
Records exact identities for this map, and its differential information
and width. Also derivative estimates for the spine chart and its inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Advance along the glider, in spine coordinates, by the given amount of affine time. -/
def advance (b : Spine K) (a : KV 4 × K) : KV 4 :=
  let p := a.1 2
  b.gauss p (b.ungauss p a.1 + a.2 • b.drift p)

variable {b : Spine K}
namespace Regular

variable {w : ℝ} (h : b.Regular w) {q : KV 4} (hq : b.Near (q 2)) (t : K)
include h hq

theorem advance_udom : (q 2, q) ∈ b.udom :=
  ⟨hq, by simpa using h.near.pos⟩

theorem advance_ungauss_n : b.ungauss (q 2) q 2 = 0 := by
  simpa using h.ungauss_n (h.advance_udom hq)

omit hq in
theorem advance_gdom_of {p : K} {z : KV 4}
    (hp : b.Near p) (hz : z 2 = 0) : (p,z) ∈ b.gdom :=
  ⟨hp, by simpa [hz] using h.near.pos⟩

omit hq in
theorem advance_gauss_p_of {p : K} {z : KV 4}
    (hp : b.Near p) (hz : z 2 = 0) : b.gauss p z 2 = p := by
  simpa [hz, sub_eq_zero] using h.gauss_n (h.advance_gdom_of hp hz)

omit hq in
theorem advance_gauss_s_of {p : K} {z : KV 4}
    (hp : b.Near p) (hz : z 2 = 0) : b.gauss p z 3 = z 3 := by
  simpa [hz, sub_eq_zero] using h.gauss_s (h.advance_gdom_of hp hz)

theorem advance_ungauss_s : b.ungauss (q 2) q 3 = q 3 := by
  simpa only [h.gauss_ungauss (h.advance_udom hq)] using
    (h.advance_gauss_s_of hq (h.advance_ungauss_n hq)).symm

theorem advance_gdom_n : (b.ungauss (q 2) q + t • b.drift (q 2)) 2 = 0 := by
  simp [h.advance_ungauss_n hq, drift]

theorem advance_gdom : (q 2, b.ungauss (q 2) q + t • b.drift (q 2)) ∈ b.gdom :=
  h.advance_gdom_of hq (h.advance_gdom_n hq t)

theorem advance_zero : b.advance (q,0) = q := by
  simp [advance, h.gauss_ungauss (h.advance_udom hq)]

theorem advance_p : b.advance (q,t) 2 = q 2 :=
  h.advance_gauss_p_of hq (h.advance_gdom_n hq t)

theorem advance_s : b.advance (q,t) 3 = q 3 + t := by
  refine (h.advance_gauss_s_of hq (h.advance_gdom_n hq t)).trans ?_
  rw [Pi.add_apply, Pi.smul_apply, h.advance_ungauss_s hq]
  exact congrArg _ (mul_one t)

theorem advance_near : b.Near (b.advance (q,t) 2) := by
  rwa [h.advance_p hq]

theorem advance_ungauss : b.ungauss (q 2) (b.advance (q,t)) =
    b.ungauss (q 2) q + t • b.drift (q 2) :=
  h.ungauss_gauss (h.advance_gdom hq t)

theorem advance_add (r : K) : b.advance (q,t+r) = b.advance (b.advance (q,t),r) := by
  rw [advance, advance]
  dsimp only
  rw [h.advance_p hq, h.advance_ungauss hq, add_smul, add_assoc]

private theorem advance_symmetry
    (F : KV 4 → KV 4) (r : K) (hp : ∀ z, F z 2 = z 2)
    (hg : ∀ z, (q 2,z) ∈ b.gdom → b.gauss (q 2) (F z) = F (b.gauss (q 2) z))
    (hs : ∀ z, F z + r • b.drift (q 2) = F (z + t • b.drift (q 2))) :
    b.advance (F q,r) = F (b.advance (q,t)) := by
  have hz := h.advance_ungauss_n hq
  have e := h.ungauss_gauss (h.advance_gdom_of hq ((hp _).trans hz))
  rw [hg _ (h.advance_gdom_of hq hz), h.gauss_ungauss (h.advance_udom hq)] at e
  dsimp only [advance]
  rw [hp, e, hs, hg _ (h.advance_gdom hq t)]

theorem advance_slide (x y : K) :
    b.advance (slide x y q,t) = slide x y (b.advance (q,t)) :=
  h.advance_symmetry hq t _ t (fun _ => add_zero _)
    (fun _ hz => h.gauss_slide hz x y)
    (fun _ => add_right_comm ..)

theorem advance_deck {v} (hd : Deck v) :
    b.advance (q+v,t) = b.advance (q,t) + v :=
  h.advance_symmetry hq t (· + v) t (fun z => by rw [Pi.add_apply, hd.2.2.1, add_zero])
    (fun _ hz => h.gauss_deck hz hd)
    (fun _ => add_right_comm ..)

theorem advance_flip :
    b.advance (flip q,-t) = flip (b.advance (q,t)) := by
  refine h.advance_symmetry hq t flip (-t) (fun _ => rfl)
    (fun _ hz => h.gauss_flip hz) ?_
  intro z
  ext i
  fin_cases i <;> simp [flip, drift, add_comm]

/-! ## Width estimate -/

omit hq in
theorem advance_drift_rate : Rate w b.pitches b.drift := by
  refine .pi fun i => ?_
  fin_cases i
  · exact h.τ_reg
  · exact h.dz_reg
  · exact Rate.const Price.zero
  · exact Rate.const (Price.one.mono (neg_nonpos.mpr h.width))

variable [ArcTheory]

omit hq in
theorem advance_rate {r : ℝ} (hr : 0 ≤ r) :
    ShiftRate (10 * (r + w))
      {a | b.Near (a.1 2) ∧ Price (-r) a.2} b.advance := by
  have hw := h.width
  let U : Set (KV 4 × K) := {a | b.Near (a.1 2) ∧ Price (-r) a.2}
  have idu := ShiftRate.id (U := U) le_rfl
  have hp := idu.fst.apply 2
  have hu := h.ungauss_reg.comp (hp.pair idu.fst)
    (fun _ ha => h.advance_udom ha.1) hw
  have hd := h.advance_drift_rate.comp_shift hp
    (fun _ ha => h.near_wide ha.1) le_rfl hw
  rw [zero_add] at hd
  have ht := (idu.snd.mono hr).rate hr (fun _ ha => ha.2)
  have hs := (ht.smul hd hr hw).shift (add_nonneg hr hw)
  have hi := (hp.mono (show 0 ≤ 2 * (r+w) by positivity)).pair
    ((hu.mono (by linarith)).add hs)
  exact (h.gauss_reg.comp hi (fun _ ha => h.advance_gdom ha.1 _) hw).mono
    (by linarith)

omit hq [ArcTheory] in
theorem advance_lifts : LiftsOn b.advance {a | b.Near (a.1 2)} := by
  have i : LiftsOn (fun a : KV 4 × K => a) {a | b.Near (a.1 2)} := .id
  have p := i.fst.apply 2
  have u := h.ungauss_reg.lifts.comp (p.pair i.fst) (fun _ ha => h.advance_udom ha)
  have d := h.advance_drift_rate.lifts.comp p (fun _ ha => h.near_wide ha)
  exact h.gauss_reg.lifts.comp (p.pair (u.add (i.snd.smul d)))
    (fun _ ha => h.advance_gdom ha _)

theorem advance_hol : HolAt b.advance (q,t) := by
  obtain ⟨p,hp⟩ := exists_price t
  exact ((h.advance_rate (le_max_left 0 (-p))).hol (q,t)
    ⟨hq,hp.mono (neg_le.mp (le_max_right ..))⟩).at_disc mem_disc_self

theorem advance_curve : HasDifZ (fun r => b.advance (q,r)) t 1
    (b.vel (b.advance (q,t))) := by
  let p := q 2
  let f (r : K) := b.ungauss p q + r • b.drift p
  have hf : HasDifZ f t 1 (b.drift p) := by
    simpa only [one_smul, smul_zero, add_zero, zero_add] using
      (HasDifZ.const (b.ungauss p q)).add
        ((HasDifZ.id (x := t) (v := 1)).smul (.const (b.drift p)))
  have hd : (p, f t) ∈ b.gdom := h.advance_gdom hq t
  have hg : HolAt (b.gauss p) (f t) :=
    ((h.gauss_reg.hol _ hd).at_disc mem_disc_self).comp ((HolAt.const p).pair .id)
  have e : difZ (b.gauss p) (f t) (b.drift p) = b.vel (b.advance (q,t)) := by
    rw [← jac_mulVec hg]
    exact h.drift_tangent hd (h.advance_gdom_n hq t)
  rw [← e]
  exact hf.comp hg

theorem advance_time : HasDifZ b.advance (q,t) (0,1)
    (b.vel (b.advance (q,t))) := by
  have f : HasDifZ (fun r => (q,r)) t 1 (0,1) := .pair (.const q) .id
  have hh := h.advance_hol hq t
  rw [← (f.comp hh).uniq (h.advance_curve hq t)]
  exact hh.hasDifZ _

end Regular

/-! ## Derivative estimates for the chart -/

open Filter

section

variable {ι : Type} {l : Filter ι} {x ε : K} {f : ι → K}

theorem pilot_close (hf : LimZ l f x) (he : 0 < ε) :
    ∀ᶠ i in l, |f i - x| < ε := by
  obtain ⟨p,hp⟩ := exists_exact he.ne'
  filter_upwards [hf.high p] with i hi
  simpa only [abs_of_pos he] using hi.abs_lt hp.low

theorem pilot_abs_lt (hf : LimZ l f x) (h : |x| < ε) :
    ∀ᶠ i in l, |f i| < ε := by
  filter_upwards [pilot_close hf (sub_pos.mpr h)] with i hi
  linarith only [hi, abs_sub_abs_le_abs_sub (f i) x]

theorem pilot_abs_le [l.NeBot] (hf : LimZ l f x) (h : ∀ᶠ i in l, |f i| ≤ ε) :
    |x| ≤ ε := by
  by_contra! e
  obtain ⟨i,hi,hj⟩ := ((pilot_close hf (sub_pos.mpr e)).and h).exists
  rw [abs_sub_comm] at hi
  linarith only [hi,hj,abs_sub_abs_le_abs_sub x (f i)]

end

theorem pilot_band {q} (hq : q ∈ b.band) : ∀ᶠ p in nhdsZ q, p ∈ b.band :=
  pilot_abs_lt ((LimZ.id.apply 2).sub (.const b.p₀)) hq

theorem pilot_near {q : KV 4} (hq : b.Near (q 2)) : ∀ᶠ p in nhdsZ q, b.Near (p 2) :=
  pilot_abs_lt ((LimZ.id.apply 2).sub (.const b.p₀)) hq

namespace Regular
variable {w : ℝ} (h : b.Regular w) {q : KV 4}
include h

theorem pilot_chart (hq : q ∈ b.band) : HolAt b.chart q :=
  (h.chart_reg.hol _ hq).at_disc mem_disc_self

variable [ArcTheory]

theorem pilot_tube {x} (hx : x ∈ b.tube) : ∀ᶠ y in nhdsZ x, y ∈ b.tube :=
  pilot_abs_lt ((contAtZ_iff_limZ.mp
    ((h.pitch_reg.hol _ hx).at_disc mem_disc_self).contAtZ).sub (.const b.p₀)) hx

theorem pilot_unchart (hq : q ∈ b.band) :
    HolAt (b.unchart (q 1,q 3)) (b.chart q) := by
  have hc : ((q 1,q 3), b.chart q) ∈ b.branches := ⟨q,hq,by simp,by simp,rfl⟩
  exact ((h.unchart_reg.hol _ hc).at_disc mem_disc_self).comp ((HolAt.const _).pair .id)

theorem pilot_inverse (hq : q ∈ b.band) :
    (jac b.chart q)⁻¹ = jac (b.unchart (q 1,q 3)) (b.chart q) := by
  have e (i : Fin 4) : ∀ᶠ p in nhdsZ q, |p i - q i| < 2 :=
    pilot_close (LimZ.id.apply _) (by norm_num)
  refine Matrix.inv_eq_left_inv ?_
  rw [← jac_comp (h.pilot_unchart hq) (h.pilot_chart hq), ← jac_id q]
  refine jac_congr ?_
  filter_upwards [pilot_band hq, e 1, e 3] with p hp h1 h3
  exact h.unchart_chart hp h1 h3

omit h in
private theorem pilot_jac_lip {x : KV 4} {f : KV 4 → KV 4}
    (hf : HolAt f x) {ε L : K} (he : 0 < ε)
    (hl : ∀ᶠ y in nhdsZ x, ∀ r < ε,
      (∀ i, |y i - x i| ≤ r) → ∀ i, |f y i - f x i| ≤ L * r)
    (i j : Fin 4) : |jac f x i j| ≤ L := by
  let v : KV 4 := Pi.single j 1
  refine pilot_abs_le (((hf.apply i).hasDifZ v).limZ) ?_
  filter_upwards [((limZ_line x v).mono puncturedZ_le).tendsto.eventually hl,
    pilot_abs_lt LimZ.punctured (by simpa using he), eventually_ne_puncturedZ]
    with r hr hr' hr0
  rw [smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hr0), mul_comm]
  refine hr |r| hr' (fun k => ?_) i
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
  simp only [v, Pi.single_apply]
  split <;> simp

theorem pilot_jac_bound (hq : q ∈ b.band) (i j : Fin 4) : |jac b.chart q i j| ≤ 100 :=
  pilot_jac_lip (h.pilot_chart hq) zero_lt_one ((pilot_band hq).mono fun _ hp r _ =>
    h.chart_lip r hp hq) i j

theorem pilot_inv_jac_bound (hq : q ∈ b.band) (i j : Fin 4) :
    |(jac b.chart q)⁻¹ i j| ≤ 100 / b.len := by
  rw [h.pilot_inverse hq]
  refine pilot_jac_lip (h.pilot_unchart hq) (ε := b.len / 100)
    (div_pos h.len.pos (by norm_num)) ?_ i j
  filter_upwards [h.pilot_tube (h.toCharted.into hq)] with y hy
  intro r hr hd k
  have hr' : 100 * r < b.len := by linarith only [hr]
  obtain ⟨p,hp,rfl,h1⟩ := h.branch_near r hq hy hd hr'
  have h2 : 100 * r / b.len < 2 :=
    ((div_lt_one h.len.pos).mpr hr').trans (by norm_num)
  rw [h.unchart_chart hp ((h1 1).trans_lt h2) ((h1 3).trans_lt h2),
      h.unchart_chart hq (by simp) (by simp), div_mul_eq_mul_div]
  exact h1 k

end Regular

/-! ## Reversal of the metric in chart coordinates -/

theorem pilot_cart_pair (b : Spine K) (q x y : KV 4) :
    pair (b.g q) x y =
      (b.len ^ 2)⁻¹ * pair (b.gCart (b.chart q))
        (jac b.chart q *ᵥ x) (jac b.chart q *ᵥ y) := by
  rw [g, pull, Jacobian.pair_scale, Jacobian.pair_conj]

def pilotFlip : KV 4 →ₗ[K] KV 4 where
  toFun := flip
  map_add' x y := by
    ext i; fin_cases i <;> simp [flip, add_comm]
  map_smul' a x := by
    ext i; fin_cases i <;> simp [flip]

theorem pilot_revM (x : KV 4) : AxK.revM *ᵥ x = AxK.rev x := by
  ext i
  rw [AxK.revM, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [AxK.rev, vec4]

theorem pilot_rev (x : KV 4) : AxK.rev (AxK.rev x) = x := by
  ext i; fin_cases i <;> simp [AxK.rev, vec4]

namespace Regular

variable {w : ℝ} (h : b.Regular w) {q : KV 4}
include h

theorem pilot_rev_pair {p} (hp : p ∈ b.tube) (x y : KV 4) :
    pair (b.gCart (AxK.rev p)) (AxK.rev x) (AxK.rev y) = pair (b.gCart p) x y := by
  have r : b.gCart (AxK.rev p) = AxK.revMᵀ * b.gCart p * AxK.revM := by
    simpa only [AxK.revM, Matrix.diagonal_transpose, AxK.ReversibleAt] using h.rev hp
  rw [r, Jacobian.pair_conj, pilot_revM, pilot_revM, pilot_rev, pilot_rev]

variable [ArcTheory]

theorem pilot_flip_jac (hq : q ∈ b.band) (v : KV 4) :
    jac b.chart (flip q) *ᵥ flip v = AxK.rev (jac b.chart q *ᵥ v) := by
  have hf : HasDifZ flip q v (flip v) := HasDifZ.id.linear pilotFlip
  have hh : HolAt b.chart (flip q) := h.pilot_chart hq
  rw [jac_mulVec hh, jac_mulVec (h.pilot_chart hq), ← pilot_revM]
  refine (hf.comp hh).uniq
    ((((h.pilot_chart hq).hasDifZ v).linear (Matrix.toLin' AxK.revM)).congr ?_)
  filter_upwards [pilot_band hq] with x hx
  rw [Matrix.toLin'_apply, pilot_revM, h.chart_flip hx]

theorem pilot_flip_pair (hq : q ∈ b.band) (x y : KV 4) :
    pair (b.g (flip q)) (flip x) (flip y) = pair (b.g q) x y := by
  rw [pilot_cart_pair, pilot_cart_pair, h.chart_flip hq,
      h.pilot_flip_jac hq, h.pilot_flip_jac hq,
      h.pilot_rev_pair (h.toCharted.into hq)]

end Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine
