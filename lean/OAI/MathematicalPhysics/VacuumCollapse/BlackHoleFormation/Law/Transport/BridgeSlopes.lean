module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport.BridgeCorridor

/-!
# Differential barriers

Choose a large **fixed** M by seeing what happens for M → ∞. Near
the axis, `q > 0`, write d for vector label difference from a reference
label, assumed small. We want

* each component hat `highFactor * (q + dᵢ²)` strictly decreasing
  in all timelike directions;
* each component hat `lowFactor * q ± dᵢ` strictly increasing in
  **some common** timelike direction.

See `Slopes`. This will eventually let us argue just using local
steps and the extreme value theorem. These properties are special
to quadratic control of the angle. Tilting the normal by the
gradient of the quadratic produces normal-square error
`O(q + dᵢ²)`. We can absorb this with a further tilt by a past
causal gradient, corresponding to the exponential weight.

All cones/directions default to future-pointing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

open Filter Set SmoothBranching.Ultra
open scoped Topology Matrix Matrix.Norms.Elementwise

@[expose] public section

def highFactor (M : ℝ) (x : V 4) := Real.exp (-M * x 0)
def lowFactor (M : ℝ) (x : V 4) := Real.exp (M * (M + 2 * x 0))

namespace Corridor

def angle (c : Corridor) (i : Fin 3) (x : V 4) := c.label x i

def dq (c : Corridor) (x v : V 4) := fderiv ℝ c.q x v
def da (c : Corridor) (i : Fin 3) (x v : V 4) := fderiv ℝ (c.angle i) x v

end Corridor

def Slopes (M : ℝ) (c : Corridor) (x : V 4) (d : V 3) : Prop :=
  (∀ i v, c.g.time x v →
    c.dq x v + 2 * d i * c.da i x v < M * (c.q x + d i ^ 2) * v 0) ∧
  (∃ v, c.g.time x v ∧ ∀ i,
    |c.da i x v| < lowFactor M x * (c.dq x v + 2 * (M * c.q x * v 0)))

end

/-! ## Pointwise linear algebra -/

namespace Corridor

def angular (c : Corridor) (i : Fin 3) := Coord.gradUp c.g.mat (c.angle i)

/-- Add gradient of squared angular error. -/
def tilt (c : Corridor) (x : V 4) (i : Fin 3) (s : ℝ) :=
  c.normal x + (2 * s) • c.angular i x

end Corridor

namespace Local

variable {c : Corridor} {x : V 4} (h : Local c x)
include h

lemma mono : (c.g.cone x).mono (Pi.single 0 1) := by
  intro v hv
  rw [single_dotProduct, one_mul]
  exact h.advance _ hv

public lemma pos {v} (hv : c.g.time x v) : 0 < v 0 := by
  have ne : (Pi.single 0 1 : V 4) ≠ 0 := by simp
  simpa only [single_dotProduct, one_mul] using h.good.mono_dot_pos h.mono ne hv

lemma lean {r : ℝ} (hr : 0 < r) {w : V 4} (hw : 0 < w 0)
    (hn : bil (c.g.mat x) w w < r * w 0) :
    c.g.time x (w - r • c.up x) ∧ w 0 ≤ (w - r • c.up x) 0 := by
  have hu : c.up x 0 ≤ 0 := by
    exact neg_nonneg.mp (h.advance (-(c.up x)) (h.good.mono_iff.mp h.mono))
  have nz : bil (c.g.mat x) (w - r • c.up x) (w - r • c.up x) < 0 := by
    rw [bil_sub_self h.lor.isSymm, bil_smul_smul, bil_smul_right,
      h.lor.bil_comm w (c.up x), h.up, h.up]
    exact add_neg_of_neg_of_nonpos
      (sub_neg.mpr (hn.trans (lt_two_mul_self (mul_pos hr hw))))
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu)
  have hp : w 0 ≤ (w - r • c.up x) 0 :=
    (le_sub_self_iff ..).mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hu)
  refine ⟨(h.good.time_or_neg nz).resolve_right ?_, hp⟩
  intro h'
  exact (hw.trans_le hp).not_ge (neg_nonneg.mp (h.pos h').le)

lemma angular (v) (i) : bil (c.g.mat x) (c.angular i x) v = c.da i x v :=
  c.grad h.lor ..

lemma tilt (i) (s : ℝ) (v) : bil (c.g.mat x) (c.tilt x i s) v =
    c.dq x v + 2 * s * c.da i x v := by
  rw [Corridor.tilt, bil_add_left, bil_smul_left, h.angular, c.bil_normal h.lor]
  rfl

lemma tilt_norm (i) (s : ℝ) :
    bil (c.g.mat x) (c.tilt x i s) (c.tilt x i s) =
      c.dq x (c.normal x) +
        2 * ((2 * s) * c.da i x (c.normal x)) +
          (2 * s)^2 * c.da i x (c.angular i x) := by
  rw [Corridor.tilt, bil_add_self h.lor.isSymm, bil_smul_smul, bil_smul_right,
    h.lor.bil_comm (c.normal x) (c.angular i x), h.angular, h.angular, c.bil_normal h.lor]
  rfl

lemma upper {r : ℝ} (hr : 0 < r) {i} {s} (hp : 0 < c.tilt x i s 0)
    (hn : bil (c.g.mat x) (c.tilt x i s) (c.tilt x i s) < r * c.tilt x i s 0)
    (v) (hv : c.g.time x v) :
    c.dq x v + 2 * s * c.da i x v < r * v 0 := by
  rw [← h.tilt, ← h.up v, ← bil_smul_left, ← sub_neg, ← bil_sub_left]
  exact h.good.bil_time (h.lean hr hp hn).1 hv

lemma lower {r : ℝ} (hr : 0 < r) {L : ℝ} (hL : 0 < L)
    (hp : 0 < c.normal x 0) (hn : c.dq x (c.normal x) < r * c.normal x 0)
    (ha : ∀ i, |c.da i x (c.normal x) - r * c.angular i x 0| <
      L * (c.dq x (c.normal x) + r * c.normal x 0)) :
    ∃ v, c.g.time x v ∧ ∀ i, |c.da i x v| < L * (c.dq x v + 2 * (r * v 0)) := by
  obtain ⟨ht, hv⟩ := h.lean hr hp (by rw [c.bil_normal h.lor]; exact hn)
  refine ⟨_, ht, fun i => ?_⟩
  unfold Corridor.da Corridor.dq
  rw [map_sub, map_smul, h.deriv_up, smul_eq_mul,
    map_sub, map_smul, h.deriv_up, smul_eq_mul]
  apply (ha i).trans_le
  apply mul_le_mul_of_nonneg_left _ hL.le
  rw [two_mul, ← add_assoc]
  exact add_le_add (sub_add_cancel (c.dq x (c.normal x)) (r * c.normal x 0) |>.ge.trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hv hr.le)))
    (mul_le_mul_of_nonneg_left hv hr.le)

end Local

/-! ## Taking the coefficients large -/

structure Inputs (M : Hy ℝ) (c : Hy Corridor) (x : Hy (V 4)) : Prop where
  here : Ev (Local c x)
  pos : Ev (0 < M)
  large : 1 ≺ M
  low : 1 ≺ lowFactor M x
  qp : Ev (0 < c.q x)
  adv : Ev (0 < c.normal x 0)
  unit : c.normal x 0 ≐ 1
  ang (i) : c.angular i x 0 ≲ 1
  dn : c.dq x (c.normal x) ≲ c.q x
  an (i) : c.da i x (c.normal x) ≲ c.q x
  aa (i) : c.da i x (c.angular i x) ≲ 1

namespace Inputs

variable {M : Hy ℝ} {c : Hy Corridor} {x : Hy (V 4)} (h : Inputs M c x)
include h

lemma upper (i) {s : Hy ℝ} (hs : s ≺ 1) :
    Ev (∀ v, c.g.time x v →
      c.dq x v + 2 * s * c.da i x v < M * (c.q x + s^2) * v 0) := by
  have pw : Ev (0 < c.tilt x i s 0) ∧ c.tilt x i s 0 ≐ 1 := by
    simp only [Corridor.tilt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ugrow [h.adv, h.unit, h.ang i, hs]
  have bw : bil (c.g.mat x) (c.tilt x i s) (c.tilt x i s) ≲ c.q x + s^2 := by
    refine Bound.trans (.of_ev_eq (h.here.mono fun g => g.tilt_norm i s)) ?_
    ugrow [h.dn, h.an i, h.aa i, h.qp, hs]
  have hn : Ev (bil (c.g.mat x) (c.tilt x i s) (c.tilt x i s) <
      M * (c.q x + s^2) * c.tilt x i s 0) := by
    ugrow [bw, pw, h.qp, h.large, h.pos]
  filter_upwards [h.pos, h.qp, h.here, pw.1, hn] with _ hp hq g pw hn
  exact g.upper (mul_pos hp (add_pos_of_pos_of_nonneg hq (sq_nonneg _))) pw hn

lemma slopes {d : Hy (V 3)} (hd : Near (𝓝 0) d) : Ev (Slopes M c x d) := by
  refine Ev.and (eventually_all.mpr fun i => h.upper i (near_zero_iff.mp (hd.apply i))) ?_
  have hn : Ev (c.dq x (c.normal x) < M * c.q x * c.normal x 0) := by
    ugrow [h.dn, h.adv, h.unit, h.qp, h.large, h.pos]
  have lowp : Ev (0 < lowFactor M x) := .of_forall (Real.exp_pos _)
  have ha : Ev (∀ i, |c.da i x (c.normal x) - M * c.q x * c.angular i x 0| <
      lowFactor M x * (c.dq x (c.normal x) + M * c.q x * c.normal x 0)) := by
    refine eventually_all.mpr fun i => ?_
    change Ev _
    ugrow [h.an i, h.ang i, h.dn, h.adv, h.unit, h.qp, h.large, h.pos, h.low, lowp]
  filter_upwards [h.here, h.pos, h.qp, lowp, h.adv, hn, ha] with _ g hp hq hL a n b
    using g.lower (mul_pos hp hq) hL a n b

end Inputs

namespace Regular
variable {I : Set ℝ} {C : ℝ → Corridor} (h : Regular I C)
include h

lemma inputs {b M : Hy ℝ} {x : Hy (V 4)} (hx : Start I C b x)
    (hm : Near atTop M) : Inputs M (C b) x := by
  obtain ⟨p, hp, hn⟩ := hx.1.2
  have g := h.regular hp
  have cdn := g.normal hp
  have cda (i) : ContDiffAt ℝ 2 (fun z : Pair => (C z.1).angle i z.2) p :=
    contDiffAt_pi.mp g.label i
  have cdu (i) : ContDiffAt ℝ 1 (fun z : Pair => (C z.1).angular i z.2) p :=
    g.grad hp (f := fun z => (C z.1).angle i z.2) (cda i)
  have adv := (hn.map_nhds cdn.continuousAt).apply 0
  refine ⟨hx.1.1.mp (hn.ev g.local_at),
    hm.ev (eventually_gt_atTop 0), infinite_size hm,
    ?_, hx.2, adv.ev_pos g.advance, unit_size adv g.advance.ne',
    fun i => finite_size ((hn.map_nhds (cdu i).continuousAt).apply 0),
    ?_, ?_, ?_⟩
  · exact infinite_size (Real.tendsto_exp_atTop.comp
      (hm.tendsto.atTop_mul_atTop₀ (hm.tendsto.atTop_add ((Near.const 2).mul (hn.snd.apply 0)))))
  · exact g.vanish hp hn hx
      (f := fun z => (C z.1).dq z.2 ((C z.1).normal z.2))
      ((cd_slice_deriv g.q).clm_apply cdn) (fun _ hz => (h.regular hz).null)
  · intro i
    refine g.vanish hp hn hx
      (f := fun z => (C z.1).da i z.2 ((C z.1).normal z.2))
      ((cd_slice_deriv (cda i)).clm_apply cdn) (fun z hz => ?_)
    have hd : DifferentiableAt ℝ (C z.1).label z.2 :=
      diff_slice ((h.regular hz).label.differentiableAt (by decide))
    unfold Corridor.da Corridor.angle
    rw [fderiv_apply hd, ContinuousLinearMap.comp_apply, (h.regular hz).ruling, map_zero]
  · intro i
    exact finite_size (hn.map_nhds
      ((cd_slice_deriv (cda i)).clm_apply (cdu i)).continuousAt)

public lemma slopes :
    ∃ M : ℝ, ∀ ⦃b : Hy ℝ⦄ ⦃x : Hy (V 4)⦄ ⦃d : Hy (V 3)⦄,
      Start I C b x → ‖d‖ ≺ 1 → Ev (Slopes M (C b) x d) := by
  obtain ⟨S, hs⟩ := h.crop
  have e : ∀ᶠ M : ℝ in atTop, ∀ b x d, (b, x) ∈ S → 0 < (C b).q x →
      (C b).q x < M⁻¹ → ‖d‖ < M⁻¹ → Slopes M (C b) x d := by
    simp only [eventually_iff_near, ev_forall, ev_imp]
    intro M hm b x d hx hp hq hd
    have g := infinite_size hm
    have hz : (C b).q x ≺ 1 := by ugrow [hp, hq, g]
    exact (h.inputs ⟨hs.close hx hz, hp⟩ hm).slopes (by
      rw [near_nhds_iff]; simp only [dist_zero_right]; ugrow [hd, g])
  obtain ⟨M, e, hp⟩ := (e.and (eventually_gt_atTop 0)).exists
  refine ⟨M, fun b x d hx hd => ?_⟩
  have hi := inv_pos.mpr hp
  have hq := near_zero_iff.mpr (h.small hx.1)
  filter_upwards [hs.mem hx.1, hx.2, hq.ev_lt (.const _) hi,
    (near_zero_iff.mpr hd).ev_lt (.const _) hi] with _
      using e b x d

end Regular

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transport
