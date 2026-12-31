module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Differential
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI

/-!
# Screen transport in the aligning equations

The aligning field computes a genuine screen rotation rate along its
central ray. It uses the local frame of patch 0.

Also for unprescribed spin, read off the rate from the angular matrix
in screen coordinates (`zweibein`). This uses torsion-freeness and the
Lagrangian property at the center. One can reset the spin prescribing
this matrix in the fiber of the Gram map.

These are algebraic and pointwise-in-time identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar Spin
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {a : ℕ} {s : Slot a} {G : Mat 4 4} {g : Met} {z : V 4}
variable {m : ℕ∞ω}

/-! ## Identification with the standard frame -/

lemma tx_slopeOf_eq {p : V 3} (hp : p 0 ≠ 0) :
    tx 1 (slopeOf p) = (p 0)⁻¹ • p := by
  calc
    _ = tx ((p 0)⁻¹ • p 0) ((p 0)⁻¹ • sp p) := by rw [smul_eq_mul, inv_mul_cancel₀ hp]; rfl
    _ = _ := by rw [smul_eq_mul, tx_smul, tx_sp]

lemma axis_eq (q i) : axis q i = Spin.axis 0 i.succ (tx 1 q) := by
  unfold Frame.axis Spin.axis
  congr 1
  ext j
  cases j using Fin.cases <;> simp [Pi.single_apply]

lemma basis_eq (G q) : basis G q = std 0 G (tx 1 q) := by
  have h : basis G q = gs G (axis q 0) (axis q 1) := by
    ext i : 1
    fin_cases i <;> rfl
  rw [h, std, axis_eq, axis_eq, tx_zero, one_smul]
  rfl

lemma basis_slopeOf {p : V 3} (hp : 0 < p 0) (G) :
    basis G (slopeOf p) = std 0 G p := by
  rw [basis_eq, tx_slopeOf_eq hp.ne', std_rescale (inv_pos.mpr hp)]

lemma basis_pos (h : Sliced G) (q) : Pos G (tx 1 q) (basis G q) :=
  basis_eq .. ▸ std_pos h (by simp)

lemma screen_rot (G q φ) : screen G q φ = rot (basis G q) (cis φ) := by
  ext i : 1
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [rot_first, vec, cis_re, cis_im]; rfl
  · rw [rot_second, vec_mul_I, cis_re, cis_im]; rfl

lemma screen_pos (h : Sliced G) (q φ) : Pos G (tx 1 q) (screen G q φ) := by
  rw [screen_rot]
  exact (basis_pos h q).rotate (norm_cis _)

lemma screen_add (G q φ θ) : screen G q (φ + θ) = rot (screen G q φ) (cis θ) := by
  rw [screen_rot, screen_rot, cis_add, rot_rot]

lemma basis_conformal {c : ℝ} (hc : 0 < c) (G q) :
    basis (c ^ 2 • G) q = c⁻¹ • basis G q := by
  rw [basis_eq, basis_eq, std_conformal hc]

lemma screen_conformal {c : ℝ} (hc : 0 < c) (G q φ) :
    screen (c ^ 2 • G) q φ = c⁻¹ • screen G q φ := by
  rw [screen_rot, screen_rot, basis_conformal hc, rot_smul_pair]

lemma cd_basis (h : Sliced G) (q) :
    ContDiffAt ℝ m (fun x => basis x.1 x.2) (G, q) := by
  simp_rw [basis_eq]
  exact (contDiffAt_std (k := 0) h (by simp)).comp (G, q)
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := 1)).tx contDiffAt_snd))

lemma cd_screen (h : Sliced G) (q φ) :
    ContDiffAt ℝ m (fun x => screen x.1 x.2.1 x.2.2) (G, q, φ) := by
  simp_rw [screen_rot]
  exact contDiff_rot.contDiffAt.comp (G, q, φ) (((cd_basis h q).comp (G, q, φ)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk
    (contDiff_cis.contDiffAt.comp (G, q, φ) contDiffAt_snd.snd))

lemma turnVel_eq {q : V 2} (hg : DifferentiableAt ℝ g z)
    (h : Patch 0 (g z) (tx 1 q)) :
    turnVel g z q = Spin.turn 0 g z (tx 1 q) := by
  let p := tx 1 q
  let v := tang (g z) p
  let X := fun u : ℝ => z + u • v
  let P := fun u : ℝ => p + u • force g z p
  have dX : HasDerivAt X v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have dP : HasDerivAt P (force g z p) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (force g z p)).const_add p
  have db := (((contDiffAt_pi.mp h.std 1).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0
      ((hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 dX (by simp [X])).prodMk dP)
      (by simp [X, P, p]))
  have e : (fun u => basis (g (X u)) (slopeOf (P u)) 1) =ᶠ[𝓝 (0 : ℝ)]
      fun u => std 0 (g (X u)) (P u) 1 := by
    filter_upwards [((continuous_apply 0).continuousAt.comp dP.continuousAt).eventually
      (lt_mem_nhds (show 0 < P 0 0 by simp [P, p]))] with u hu
    rw [basis_slopeOf (show 0 < P u 0 from hu)]
  dsimp only [turnVel, Spin.turn]
  rw [(db.congr_of_eventuallyEq e).deriv, basis_eq]

lemma turnVel_jet {q : V 2} (hg : DifferentiableAt ℝ g z)
    (h : Patch 0 (g z) (tx 1 q)) :
    turnVel g z q = turnJet 0 (g z) (fderiv ℝ g z) (tx 1 q) :=
  (turnVel_eq hg h).trans (turn_jet h hg)

lemma turnVel_regular (hg : Regular g z) (q) :
    turnVel g z q = Spin.turn 0 g z (tx 1 q) :=
  turnVel_eq (hg.cd.differentiableAt (by decide)) (patch hg.sliced (by simp))

lemma turnVel_slopeOf [CurvatureAPI] (hg : Regular g z) {p : V 3} (hp : 0 < p 0) :
    turnVel g z (slopeOf p) = Spin.turn 0 g z p := by
  rw [turnVel_regular hg, tx_slopeOf_eq hp.ne', turn_rescale hg hp.ne' (inv_pos.mpr hp)]

lemma turn_eq_angle [CurvatureAPI] {b : Phase} {t} (h : Lives g 0 b t)
    (hp : ∀ u ∈ uIcc 0 t, 0 < (ray g 0 b u).2 0) :
    turn g b t = turnAngle 0 g 0 b t := by
  apply intervalIntegral.integral_congr
  intro u hu
  exact turnVel_slopeOf (rayJet_of_lives (h.sub hu)).regular (hp u hu)

lemma turnVel_conformal [CurvatureAPI] [ConformalAPI] {f : Met}
    (hg : Regular g z) (hf : Regular f z)
    (e : ∀ᶠ y in 𝓝 z, ∃ c : ℝ, 0 < c ∧ g y = c • f y) (q) :
    turnVel g z q = turnVel f z q := by
  rw [turnVel_regular hg, turnVel_regular hf]
  exact turn_conformal hg hf e (by simp)

namespace Slot

lemma OK.screen_std (hs : s.OK) (G) :
    s.screen G = rot (std 0 G s.ray.2) (cis s.spin) := by
  have h := basis_slopeOf (hs.normal_pos 0) G
  rw [hs.slopeOf_normal] at h
  exact (screen_rot ..).trans (congrArg (rot · _) h)

lemma OK.screen_pos (hs : s.OK) (hg : Sliced G) :
    Pos G s.ray.2 (s.screen G) :=
  (Frame.screen_pos hg s.slope s.spin).rescale (inv_pos.mpr hs.c_pos)

lemma screen_addSpin (s : Slot a) (G θ) :
    (s.addSpin θ).screen G = rot (s.screen G) (cis θ) := by
  simp [Slot.screen, screen_add]

lemma screen_conformal {c : ℝ} (hc : 0 < c) (s : Slot a) (G) :
    s.screen (c ^ 2 • G) = c⁻¹ • s.screen G :=
  Frame.screen_conformal hc ..

lemma cd_screen (hs : s.OK) (hg : Sliced G) :
    ContDiffAt ℝ m (fun x => screen x.1 x.2) (s, G) :=
  (Frame.cd_screen hg ..).comp (s, G) (contDiffAt_snd.prodMk
    ((cd_slope contDiffAt_fst hs).prodMk (contDiff_spin.contDiffAt.comp _ contDiffAt_fst)))

/-- Angular columns, as spacetime vectors. -/
def legs (s : Slot a) : Pair := fun i => tx 0 ((s.DX 0).col i.succ)

lemma cd_legs : ContDiff ℝ m (legs (a := a)) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    contDiffAt_const.tx ((cd_DX contDiffAt_id contDiffAt_const).matrix_col _)

lemma OK.legs_trans (hs : s.OK) (i) : Trans s.ray.2 (s.legs i) where
  time := rfl
  ker := by simpa [ray, legs] using hs.normal_dot 0 (Pi.single i.succ 1)

lemma OK.legs_vol (hs : s.OK) : 0 < vol s.ray.2 (s.legs 0) (s.legs 1) := by
  let A := s.DX 0
  let p := s.normal 0
  have : vol p (s.legs 0) (s.legs 1) = (A.updateCol 0 p).det := by
    rw [← Matrix.det_transpose, vol]
    simp only [legs, sp_tx]
    congr 1
    ext i j
    fin_cases i <;> rfl
  change 0 < vol p _ _
  rw [this]
  let v := A⁻¹ *ᵥ p
  have e : A *ᵥ v = p := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hs.unit_DX 0),
      Matrix.one_mulVec]
  have h : 0 < v 0 := by
    rw [← hs.normal_dot 0 v, e, sp_zero]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨0, Finset.mem_univ _, mul_self_pos.mpr (hs.normal_pos 0).ne'⟩
  have col : (fun j => ∑ i, v i • A j i) = p :=
    (funext fun _ => dotProduct_comm ..).trans e
  rw [← col, Matrix.det_updateCol_sum]
  exact mul_pos h (hs.det_DX_pos 0)

/-- Two-by-two matrix of the angular legs, columns in the assigned
screen frame. Only depends on the spatial block of the Eulerian metric. -/
def zweibein (s : Slot a) (G : Mat 4 4) : Mat 2 2 :=
  readout G (s.screen G) s.legs

lemma cd_zweibein (hs : s.OK) (hg : Sliced G) :
    ContDiffAt ℝ m (fun x => zweibein x.1 x.2) (s, G) :=
  contDiff_readout.contDiffAt.comp (s, G) (contDiffAt_snd.prodMk
    ((cd_screen hs hg).prodMk (cd_legs.contDiffAt.comp _ contDiffAt_fst)))

lemma OK.det_zweibein (hs : s.OK) (hg : Sliced G) :
    0 < (s.zweibein G).det :=
  (hs.screen_pos hg).det_readout hs.legs_trans hs.legs_vol

lemma OK.gram_zweibein (hs : s.OK) (hg : Sliced G) (i j) :
    ((s.zweibein G)ᵀ * s.zweibein G) i j = bil G (s.legs i) (s.legs j) := by
  rw [zweibein, (hs.screen_pos hg).gram_readout hs.legs_trans]
  rfl

lemma zweibein_addSpin (s : Slot a) (G θ) :
    (s.addSpin θ).zweibein G = rotMat (cis (-θ)) * s.zweibein G := by
  unfold zweibein legs DX
  rw [screen_addSpin, readout_rot, cis_neg, addSpin_X]

section Congr
variable {H : Mat 4 4}
  (h : ∀ x y : V 4, x 0 = 0 → y 0 = 0 → bil G x y = bil H x y)

private lemma basis_time (q i) : basis G q i 0 = 0 := by
  unfold basis
  split <;> simp [unitVec, Frame.axis]

lemma screen_time (s : Slot a) (G i) : s.screen G i 0 = 0 := by
  unfold Slot.screen Frame.screen
  split <;> simp [basis_time]

include h

lemma screen_congr (s : Slot a) : s.screen G = s.screen H := by
  have a : ∀ x : V 4, x 0 = 0 → unitVec G x = unitVec H x := by
    intro x hx
    rw [unitVec, unitVec, h x x hx hx]
  have b (q) : basis G q = basis H q := by
    funext i
    dsimp only [basis]
    rw [a _ rfl]
    have t : unitVec H (axis q 0) 0 = 0 := basis_time q 0
    rw [h _ _ rfl t, a]
    simp [t, show axis q 1 0 = 0 from rfl]
  unfold Slot.screen
  rw [screen_rot, screen_rot, b]

lemma zweibein_congr (s : Slot a) : s.zweibein G = s.zweibein H := by
  unfold zweibein
  rw [screen_congr h]
  ext i j
  exact h _ _ (s.screen_time _ _) rfl

end Congr

/-! ## Reset spin -/

def offset (s : Slot a) (G : Mat 4 4) (R : Mat 2 2) : ℝ :=
  resetAngle (s.zweibein G) R

/-- Set spin to fit a target angular matrix. -/
def reset (s : Slot a) (G : Mat 4 4) (R : Mat 2 2) : Slot a :=
  s.addSpin (s.offset G R)

lemma cd_offset (hs : s.OK) (hg : Sliced G) :
    ContDiffAt ℝ m (fun x => offset x.1 x.2.1 x.2.2) (s, G, s.zweibein G) := by
  have h := (contDiffAt_resetAngle (m := m) (hs.det_zweibein hg).ne').comp (s, G, s.zweibein G)
    (((cd_zweibein hs hg).comp (s, G, s.zweibein G)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk
      contDiffAt_snd.snd)
  exact h

lemma cd_reset (hs : s.OK) (hg : Sliced G) :
    ContDiffAt ℝ m (fun x => reset x.1 x.2.1 x.2.2) (s, G, s.zweibein G) :=
  cd_addSpin contDiffAt_fst (cd_offset hs hg)

lemma OK.offset_self (hs : s.OK) (hg : Sliced G) : s.offset G (s.zweibein G) = 0 :=
  resetAngle_self (hs.det_zweibein hg).ne'

lemma OK.reset_self (hs : s.OK) (hg : Sliced G) : s.reset G (s.zweibein G) = s :=
  ext_X (addSpin_X ..) (by simp [Slot.reset, hs.offset_self hg])

lemma OK.reset (hs : s.OK) (G R) : (s.reset G R).OK := hs.addSpin _

lemma OK.zweibein_reset (hs : s.OK) (hg : Sliced G) {R : Mat 2 2} (hR : 0 < R.det)
    (h : Rᵀ * R = (s.zweibein G)ᵀ * s.zweibein G) :
    (s.reset G R).zweibein G = R := by
  rw [Slot.reset, zweibein_addSpin]
  exact rotate_reset (hs.det_zweibein hg) hR h

end Slot

/-! ## Rates along slot paths -/

variable [CurvatureAPI]
variable {w : ℝ → Slot a} {u : Slot a} {r : Rates} {t : ℝ}

lemma Kinematic.turns (h : Kinematic g r w t) (ho : (w t).OK)
    (hg : Regular g ((w t).pt t)) (d : HasDerivAt w u t) :
    Turns g (fun b => (w b).pt b) (fun b => (w b).ray.2)
      (fun b => (w b).screen (g ((w b).pt b))) t
      (turnVel g ((w t).pt t) (w t).slope - u.spin) := by
  let c := fun b => Real.exp ((t - b) * r.κ)
  let p := fun b => c b • (w b).ray.2
  have c0 : c t = 1 := by simp [c]
  have p0 : p t = (w t).ray.2 := by simp [p, c0]
  have pos : 0 < p t 0 := p0.symm ▸ ho.normal_pos 0
  have jet : RayJet g (fun b => (w b).pt b) p t := by
    refine ⟨hg, ne_zero_of_patch pos.ne', by rw [p0]; exact h.pt, ?_⟩
    have dc : HasDerivAt c (-r.κ) t := by
      simpa [c] using ((((hasDerivAt_id' t).const_sub t).mul_const r.κ).exp)
    have P : HasDerivAt (fun b => (w b).ray.2)
        (force g ((w t).pt t) (w t).ray.2 + r.κ • (w t).ray.2) t := h.ray.snd
    rw [p0]
    have q := dc.smul P
    simp only [c0, one_smul, neg_smul, add_neg_cancel_right] at q
    exact q
  have eq : (w t).slope = slopeOf (p t) := by
    rw [p0]; exact (ho.slopeOf_normal 0).symm
  rw [eq, turnVel_slopeOf hg pos]
  have ds : HasDerivAt (fun b => (w b).spin) u.spin t :=
    lin_hasDerivAt Slot.lin_spin d
  apply Turns.rescale (p := p) _ (show (0 : ℝ) < 1 from zero_lt_one) (by rw [p0, one_smul])
  refine ((jet.turns_std pos.ne').rotate ds).congr ?_
  filter_upwards [d.continuousAt.eventually ho.eventually] with b hb
  rw [hb.screen_std, show p b = c b • _ from rfl, std_rescale (show 0 < c b from Real.exp_pos _)]

variable [InstantAPI]

omit [CurvatureAPI] in
lemma Kinematic.legs_deriv (h : Kinematic g r w t) (ho : (w t).OK)
    (c : ContinuousAt w t) (i) :
    HasDerivAt (fun b => (w b).legs i)
      (tx 0 (fderiv ℝ (fun e : Phase => Bichar.vel (g (tx t e.1)) e.2)
          (w t).ray ((w t).col i))
        - r.b i • (w t).legs i) t := by
  have q := (hasDerivAt_const t (0 : ℝ)).tx (h.col i)
  have E : (fun b => (w b).legs i) =ᶠ[𝓝 t] (fun b => tx 0 ((w b).col i).1) := by
    filter_upwards [c.eventually ho.eventually] with b hb
    rw [Slot.legs, col_fst hb]
  rw [show (w t).legs i = tx 0 _ from E.self_of_nhds, ← tx_smul, ← tx_sub, mul_zero, sub_self]
  exact q.congr_of_eventuallyEq E

lemma Kinematic.skew_zweibein (h : Kinematic g r w t) (ho : (w t).OK)
    (hg : Regular g ((w t).pt t)) (d : HasDerivAt w u t) :
    let E := fun b => (w b).zweibein (g ((w b).pt b))
    skew ((deriv E t + E t * Matrix.diagonal r.b) * (E t)⁻¹) =
      turnVel g ((w t).pt t) (w t).slope - u.spin := by
  have dy := h.legs_deriv ho d.continuousAt
  refine (h.turns ho hg d).shear (Y := fun b => (w b).legs)
    hg h.pt.differentiableAt (fun i => (dy i).differentiableAt)
    ho.legs_trans (ho.det_zweibein hg.sliced).ne' ?_
  exact lagrangian (a := (w t).ray) (z := fun b => (w b).pt b)
    (Y := fun b => (w b).legs) (b := r.b) rfl h.pt hg (ho.normal_ne _)
    (w t).col (taut_col ho) (dtaut_col ho) (fun i => by rw [Slot.legs, col_fst ho]) dy

lemma turns_of_field (ha : 2 ≤ a) (h : Good g t (w t))
    (d : HasDerivAt w (field g r t (w t)) t) :
    Turns g (fun b => (w b).pt b) (fun b => (w b).ray.2)
      (fun b => (w b).screen (g ((w b).pt b))) t r.ω := by
  have H := (kinematic ha h d (r := r) rfl).turns h.ok h.reg d
  change Turns _ _ _ _ _ (_ - (_ - r.ω)) at H
  rwa [sub_sub_cancel] at H

lemma field_iff_skew (ha : 2 ≤ a) (h : Good g t (w t))
    (d : HasDerivAt w u t) (e : u.X = (field g r t (w t)).X) :
    let E := fun b => (w b).zweibein (g ((w b).pt b))
    u = field g r t (w t) ↔
      skew ((deriv E t + E t * Matrix.diagonal r.b) * (E t)⁻¹) = r.ω := by
  have H := (kinematic ha h d e).skew_zweibein h.ok h.reg d
  dsimp only at H ⊢
  rw [H, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_comm (a := _ - r.ω)]
  exact ⟨congrArg Slot.spin, Slot.ext_X e⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
