module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Affine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Tests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos

/-!
# Passage from phase transport to log radial model

Proof of `Lab.trace`. The field is the combination of the two sign
solutions (`both`). Testing adjoint evolution by a differential model
is justified by the two-order conormal comparison: the leading
difference vanishes quadratically on the radial set and the next
difference vanishes there as well. For the anisotropic bound and the
readout of displacement and velocity data we only need one order,
matching principal symbols on the radial set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab

set_option autoImplicit false

noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive Wave.FastMat

open scoped Est

variable (m : Lab)

/-! ## Model equation -/

def model : Affine where
  v := m.vel
  b t x := (divField (m.vel t) x / 2) • 1 - m.B t x

lemma model_out (t ψ) : m.model.out t ψ = m.G t ψ := by
  funext x
  simp [Affine.out, model, G, halfD, Matrix.sub_mulVec, Matrix.smul_mulVec, ← add_sub_assoc]

lemma model_reg : m.model.patch.Reg m.L where
  field := Cycle.rim_make (fun t _ hx => (m.vel_reg t hx).lower (by decide))
    (fun t _ hx => m.vel_add t hx)
  matrix := by
    apply Cycle.rim_make
    · intro t x hx
      simp only [model]
      unfold Function.uncurry
      have hd := div_reg (v := m.vel) (k := 500) ((m.vel_reg t hx).lower (by decide))
      est
    · intro t x hx
      have he : m.vel (t+m.L) =ᶠ[𝓝 x] m.vel t :=
        (eventually_ne_nhds hx).mono fun _ hy => m.vel_add t hy
      simp [model, div_congr he, m.B_add t]

lemma Z_band (e t) {x} (hx : x ≠ 0) : (m.Z e t x).1 ∈ Band :=
  m.pos_band t hx

private lemma bit_mask (a : Plate) (t) {z : Phase 3} (hz : z.1 ∈ Band) :
    bit mask a t z = 0 := by
  have he : mask t =ᶠ[𝓝 z] fun _ => 1 :=
    (continuous_fst.continuousAt.eventually (band_open.eventually_mem hz)).mono
      fun _ hz' => mask_band t hz'
  have d := he.fderiv_eq (𝕜 := ℝ)
  rw [bit_expand]
  simp only [PDO.dx, PDO.dv, pd]
  erw [d]
  rw [fderiv_fun_const]
  apply smul_eq_zero_of_right
  exact sub_eq_zero.mpr ((Finset.sum_eq_zero fun _ _ => zero_mul _).trans
    (Finset.sum_eq_zero fun _ _ => zero_mul _).symm)

private lemma model_top (e) :
    let q := mm mask (spin IdS (m.p e)) - m.model.patch.top
    m.Vanishes e q ∧ m.Flat e q := by
  intro q
  let f (t) (z : Phase 3) := z.2 ⬝ᵥ m.vel t z.1
  let L := dia IdS (-Complex.I)
  have ce (t) (z : Phase 3) (hz : z.1 ∈ Band) : q t z = L (m.p e t z - f t z) := by
    have hef : m.model.lin t z = f t z := dotProduct_comm ..
    simp only [q, Pi.sub_apply, Affine.top, mm, mask_band t hz, Matrix.one_mul, spin, image,
      m.model.patch_lin t hz, hef]
    exact (map_sub L _ _).symm
  constructor
  · intro t x hx
    have he : m.p e t (m.Z e t x) = f t (m.Z e t x) := m.p_vel e t hx
    rw [ce _ _ (m.Z_band e t hx), he, sub_self, map_zero]
  intro t x hx
  have hc : q t =ᶠ[𝓝 (m.Z e t x)] L ∘ (m.p e t - f t) :=
    (continuous_fst.continuousAt.eventually
      (band_open.eventually_mem (m.Z_band e t hx))).mono (ce t)
  have hp := ((m.p_ok e).slice t (m.Z_ne e t hx)).diff (by decide)
  have hn : (m.Z e t x).1 ≠ 0 := m.pos_ne t hx
  have hf := (show CAt 1 (f t) (m.Z e t x) by unfold f; est).diff1
  have h : HasFDerivAt (m.p e t - f t) (0 : Phase 3 →L[ℝ] ℝ) (m.Z e t x) := by
    have eq : fderiv ℝ (m.p e t) (m.Z e t x) = fderiv ℝ (f t) (m.Z e t x) := m.jet_vel e t hx
    simpa only [eq, sub_self] using hp.hasFDerivAt.sub hf.hasFDerivAt
  have hv := (L.hasFDerivAt.comp _ h).congr_of_eventuallyEq hc
  erw [ContinuousLinearMap.comp_zero] at hv
  exact hv.fderiv

private lemma model_weak (e t) {x} (hx : x ≠ 0) :
    m.model.patch.weak t (m.Z e t x) = (m.adj e).b t (m.Z e t x) := by
  rw [adj_b, m.gen_Z e t hx]
  simp only [Affine.weak, image_ct, Affine.low, m.model.patch_sub t (m.Z_band e t hx)]
  have he (y) : m.model.subprincipal t y = -m.B t y := by
    simp [model, Affine.subprincipal]
  rw [he]
  ext
  simp [Matrix.star_apply]

/-- The masked sign evolution agrees with the differential model
modulo L². -/
lemma match_model (e) {Q} (hg : Generator (m.adj e) Q)
    {y : ℝ → FVec} (hy : Sol m.T e y) :
    HH.ContOn 0 (hit (cat mask Q - m.model.patch.dual) y) m.span := by
  let p := spin IdS (m.p e)
  let b := (m.adj e).b
  have hc : Two 1 (mm mask p)
      (mm mask b + bit mask p) (cat mask Q) := by
    simpa only [zero_mm, zero_add] using mask_stamp.two.cat ((m.safe_adj e).gen_two hg)
  refine (twice hy).improve (hc.sub (m.model_reg.two m.pos)) ?_ ?_
    (m.model_top e).2 (m.model_top e).1 ?_
  · apply PSym.sub _ (m.model_reg.top_ok.lower (by decide))
    rw [← zero_add (1 : ℝ)]
    exact mask_ok.mm ((m.spin_ok e).lower (by decide))
  · apply PSym.sub _ (m.model_reg.weak_ok.lower (by decide))
    apply PSym.add
    · rw [← zero_add (0 : ℝ)]
      exact mask_ok.mm ((m.safe_adj e).regB.lower (by decide))
    · rw [show (0 : ℝ) = 0 + 1 - 1 by norm_num]
      exact mask_ok.bit ((m.spin_ok e).lower (by decide))
  · intro t x hx
    have hz := m.Z_band e t hx
    simp [mm, mask_band t hz, bit_mask p t hz, m.model_weak e t hx, b]

/-! ## Anisotropic bound -/

def euler : Affine where
  v _ x := x
  b _ _ := (3/2 : ℝ) • 1

lemma euler_out (t) {ψ} (h : FineTest ψ) :
    euler.out t ψ = D ψ := by
  funext x
  simp [euler, Affine.out, D, dilDer_eq (h.diff x), Matrix.smul_mulVec]

lemma euler_reg : euler.patch.Reg m.L where
  field := Cycle.rim_make (fun _ _ _ => contDiffAt_snd) (fun _ _ _ => rfl)
  matrix := Cycle.rim_make (fun _ _ _ => contDiffAt_const) (fun _ _ _ => rfl)

lemma euler_inv (e) :
    ∃ p, PSym m.L 500 (-1) p ∧
      m.Vanishes e (mask - mm euler.patch.top p) := by
  let r : Signet ℝ := fun _ z => (z.2 ⬝ᵥ z.1)⁻¹
  have hs : PSym m.L 500 (-1) (m.crop e r) := by
    apply crop_ok _ _ (by decide) _ (fun _ => rfl)
    · intro _ z c _ hc
      simp [r, Ray.dil, Real.rpow_neg hc.le]; ring
    · intro t z hz
      unfold r
      est
      exact hz.dot_ne
  refine ⟨_, hs.map (dia IdS Complex.I), ?_⟩
  intro t x hx
  have hz := m.Z_band e t hx
  simp only [Pi.sub_apply, mm, Affine.top, spin, image_dia, mask_band t hz,
    m.crop_Z e t r hx, euler.patch_lin t hz]
  simp only [Affine.lin, euler, r]
  rw [dotProduct_comm _ (m.Z e t x).1]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one]
  rw [Complex.ofReal_inv, mul_mul_mul_comm, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (m.dot_Z_ne e t hx))]
  simp

/-- Modulo L², the localized field is dual Euler derivative of an L² field. -/
lemma match_euler (e) {y} (hy : Sol m.T e y) :
    ∃ z, HH.Has 0 z ∧
      HH.Has 0 (act mask m.L (y m.L) - act euler.patch.dual m.L z) := by
  obtain ⟨p, hp, hv⟩ := m.euler_inv e
  have hq := ((hp.lower (by decide)).quant m.pos).lead
  have ha := (m.euler_reg.two m.pos).lead
  have hc := ha.cat hq
  norm_num at hc
  have he := (twice hy).toLevel.cut (mask_stamp.lead.sub hc)
    (mask_ok.sub (by
      simpa using (m.euler_reg.top_ok.lower (by decide : (302 : ℕ∞) ≤ _)).mm
        (hp.lower (by decide)))) hv
  have h₀ := hy.1.has m.finish
  refine ⟨act (quant p) m.L (y m.L), ?_, ?_⟩
  · simpa using hq.order.has m.L h₀
  · rw [← ha.order.cat_act hq.order _ h₀, ← mask_stamp.order.sub_act hc.order _ h₀]
    simpa using! he.has m.finish

/-! ## Combining signs -/

def factorSign (e : Bool) : ℂ := -Complex.I * sign e

def blend (x : Bool → FVec) : FVec :=
  factorSign true • x true + factorSign false • x false

def both (x : Bool → ℝ → FVec) (t : ℝ) : FVec :=
  blend (fun e => x e t)

section
variable {i n : ℝ} {x : Bool → FVec} {y y' : Bool → ℝ → FVec}

lemma blend_has (hx : ∀ e, HH.Has i (x e)) : HH.Has i (blend x) :=
  ((hx true).smul _).add ((hx false).smul _)

lemma blend_sub (x z) : blend x - blend z = blend (fun e => x e - z e) := by
  simp only [blend, smul_sub]; abel

lemma act_blend {a : Plate} (ha : Order 1 n a) (t) (hx : ∀ e, HH.Has i (x e)) :
    act a t (blend x) = blend (fun e => act a t (x e)) := by
  rw [blend, ha.act_add t ((hx true).smul _) ((hx false).smul _)]
  simp only [blend, act, PDO.opM_smul]

lemma curve_both (hy : ∀ e, HH.ContOn i (y e) m.span) :
    HH.ContOn i (both y) m.span :=
  ((hy true).smul continuousOn_const).add ((hy false).smul continuousOn_const)

lemma der_both (hy : ∀ e, Der m.span (y e) (y' e)) :
    Der m.span (both y) (both y') :=
  fun i k t ht => ((hy true i k t ht).const_mul (factorSign true)).add
    ((hy false i k t ht).const_mul (factorSign false))

end

lemma evo_slope (e) {y} (hy : Sol m.T e y) :
    ∃ v, HH.ContOn (-2) v m.span ∧ Der m.span y v ∧
      HH.ContOn 0 (hit mask v - hit m.model.patch.dual y) m.span := by
  obtain ⟨Q, g, hq, hg, hd⟩ := hy.2.2.2
  have ho := ((m.safe_adj e).gen_two hq).order
  have hv := ho.curve hy.1
  norm_num at hv
  refine ⟨hit Q y + g, hv.add (hg.lower (by norm_num)), hd, ?_⟩
  apply ((m.match_model e hq hy).add
    ((mask_stamp.order.curve hg).lower (by norm_num))).congr
  intro t ht
  have hu := hy.1.has ht
  simp only [hit, Pi.add_apply, Pi.sub_apply]
  rw [mask_stamp.order.act_add t (ho.has _ hu) (hg.has ht),
    (mask_stamp.order.cat ho).sub_act (m.model_reg.two m.pos).order t hu,
    mask_stamp.order.cat_act ho t hu]
  abel

lemma evo_both {y} (hy : ∀ e, Sol m.T e (y e)) :
    ∃ v, HH.ContOn (-2) v m.span ∧ Der m.span (both y) v ∧
      HH.ContOn 0 (hit mask v - hit m.model.patch.dual (both y)) m.span := by
  choose z hc hd hr using fun e => m.evo_slope e (hy e)
  refine ⟨both z, m.curve_both hc, m.der_both hd, (m.curve_both hr).congr ?_⟩
  intro t ht
  simp only [hit, Pi.sub_apply, both]
  rw [act_blend mask_stamp.order t (fun e => (hc e).has ht),
    act_blend (m.model_reg.two m.pos).order t (fun e => (hy e).1.has ht), blend_sub]

lemma euler_both {y} (hy : ∀ e, Sol m.T e (y e)) :
    ∃ z, HH.Has 0 z ∧
      HH.Has 0 (act mask m.L (both y m.L) - act euler.patch.dual m.L z) := by
  choose z hz hr using fun e => m.match_euler e (hy e)
  refine ⟨blend z, blend_has hz, ?_⟩
  rw [both, act_blend mask_stamp.order m.L (fun e => (hy e).1.has m.finish),
    act_blend (m.euler_reg.two m.pos).order m.L hz, blend_sub]
  exact blend_has hr

/-! ## Reconstruction -/

def readVel : Affine where
  v _ _ := 0
  b t x := m.u t x • 1

def readDisp : Affine where
  v := m.vec
  b _ _ := 0

lemma view_sum (a b) : m.view a b = m.readDisp.out m.L a + m.readVel.out m.L b := by
  funext x
  simp [view, Affine.out, readVel, readDisp, Matrix.smul_mulVec]

lemma vel_patch : m.readVel.patch.Reg m.L where
  field := Cycle.rim_make (fun _ _ _ => CAt.const _) (fun _ _ _ => rfl)
  matrix := by
    apply Cycle.rim_make
    · intro t x _
      simp only [readVel]
      unfold Function.uncurry
      est
    · intro t x _
      simp [readVel, m.u_add t]

lemma disp_patch : m.readDisp.patch.Reg m.L where
  field := by
    apply Cycle.rim_make
    · intro t x _
      simp only [readDisp]
      unfold Function.uncurry
      est
    · intro t x _
      simp [readDisp, m.vec_add t]
  matrix := Cycle.rim_make (fun _ _ _ => CAt.const _) (fun _ _ _ => rfl)

set_option backward.isDefEq.respectTransparency.types false in
lemma vel_lead : Lead 1 0 m.readVel.patch.weak m.readVel.patch.dual := by
  have hv (t x) : m.readVel.patch.v t x = 0 := by
    simp [Affine.patch, readVel, rim, Torus.roll]
  rw [show (0 : ℝ) = 1-1 by norm_num]
  apply (m.vel_patch.two m.pos).drop
  intro t z _
  simp [Affine.top, spin, image, Affine.lin, hv]

lemma disp_lead : Lead 1 1 m.readDisp.patch.top m.readDisp.patch.dual :=
  (m.disp_patch.two m.pos).lead

lemma vel_radial (e t) {x} (hx : x ≠ 0) :
    m.readVel.patch.weak t (m.Z e t x) =
      Complex.ofReal (m.u t (m.Z e t x).1) • 1 := by
  have eq (y) : m.readVel.subprincipal t y = m.u t y • 1 := by
    simp [Affine.subprincipal, readVel, divField, pd]
  simp only [Affine.weak, image_ct, Affine.low, m.readVel.patch_sub t (m.Z_band e t hx), eq]
  ext i j
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

def speed : Signet ℝ := fun t z => Ray.freq z / m.disc t z

lemma speed_ok : PSym m.L 500 0 m.speed := by
  have hf : PSym m.L 500 1 (fun _ z => Ray.freq z) := PSym.freq_one
  have hd : PSym m.L 500 1 m.disc := PSym.of_tc (m.disc_tc.lower (by decide))
    (fun t => by funext z; rw [m.disc_eq, m.disc_eq, m.p_add, m.p_add])
  refine PSym.of_tc ?_ fun t => by unfold speed; rw [hd.time t]
  exact (hf.tc.pair hd.tc).post_hom (f := fun w => w.1 / w.2)
    (fun t _ z hz => contDiffAt_fst.div contDiffAt_snd (m.disc_pos t hz).ne')
    (fun c hc _ _ _ _ => by simp [mul_div_mul_left _ _ hc.ne'])

lemma vel_sym (e) :
    velSym m.T.wave e = image (dia IdS (factorSign e)) m.speed := by
  funext t z
  have h : Wave.ham m.T.wave.prin e t z - Wave.ham m.T.wave.prin (!e) t z =
      sign e * m.disc t z := by cases e <;> simp [m.disc_eq, sign, p, q]
  have hi : (sign e : ℂ)⁻¹ = sign e := by cases e <;> simp [sign]
  rw [velSym, ← Complex.ofReal_sub, h, image_dia, factorSign, speed]
  apply congrArg (fun c : ℂ => c • (1 : Mat IdS IdS))
  rw [Complex.ofReal_mul, Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv_rev, mul_inv_rev, Complex.inv_I, hi]
  ring

lemma vel_ok (e) : PSym m.L 500 0 (velSym m.T.wave e) := by
  rw [m.vel_sym]
  exact m.speed_ok.map _

lemma disp_ok (e) : PSym m.L 500 1 (dispSym m.T.wave e) := by
  have eq : dispSym m.T.wave e = mm (spin IdS (m.p (!e))) (velSym m.T.wave e) := by
    funext t z
    simp only [dispSym, mm, spin, image_dia]
    rw [smul_mul_assoc, one_mul]
  rw [eq]
  simpa using ((m.spin_ok (!e)).lower (by decide)).mm (m.vel_ok e)

lemma vel_match (e t x) (hx : x ≠ 0) :
    velSym m.T.wave e t (m.Z e t x) =
      factorSign e • m.readVel.patch.weak t (m.Z e t x) := by
  rw [m.vel_sym, m.vel_radial e t hx, smul_smul, m.u_Z e t hx]
  simp only [image_dia, speed]

lemma disp_match (e t x) (hx : x ≠ 0) :
    dispSym m.T.wave e t (m.Z e t x) =
      factorSign e • m.readDisp.patch.top t (m.Z e t x) := by
  rw [dispSym, m.vel_match e t x hx, m.vel_radial e t hx]
  simp only [Affine.top, spin, image_dia, m.readDisp.patch_lin t (m.Z_band e t hx)]
  simp only [readDisp, Affine.lin, m.vec_Z e t hx]
  simp only [smul_smul, Complex.ofReal_mul, p, q]
  apply congrArg (fun c : ℂ => c • (1 : Mat IdS IdS))
  ring

/-- Compare one sign reconstruction to a symbol matched on the radial set. -/
lemma match_read (e) {y} (hy : Sol m.T e y)
    {p a q b : Plate} {j}
    (ha : Ticket 10 j p a) (hp : PSym m.L 500 j p)
    (hb : Lead 1 j q b) (hq : PSym m.L 302 j q)
    (he : ∀ t x, x ≠ 0 → p t (m.Z e t x) = factorSign e • q t (m.Z e t x)) :
    HH.Has (-j) (act a m.L (y m.L) - factorSign e • act b m.L (y m.L)) := by
  let L : Mat IdS IdS →L[ℝ] Mat IdS IdS := factorSign e • ContinuousLinearMap.id _ _
  have hl : Lead 0 j p a := ha.lead le_rfl
  have hc := (twice hy).toLevel.cut (hl.sub (hb.map L).weak)
    ((hp.lower (by decide)).sub (hq.map L))
    (fun t x hx => sub_eq_zero.mpr (he t x hx))
  have h := hc.has m.finish
  rw [hit, hl.order.sub_act (hb.map L).order m.L (hy.1.has m.finish),
    show act (image L b) m.L (y m.L) = factorSign e • act b m.L (y m.L) from
      PDO.opM_smul_left ..] at h
  exact h

lemma read_both {y} (hy : ∀ e, Sol m.T e (y e))
    {j f p} (hf : FromSigns m.L y j p f)
    (hp : ∀ e, PSym m.L 500 j (p e))
    {q b : Plate} (hb : Lead 1 j q b) (hq : PSym m.L 302 j q)
    (he : ∀ e t x, x ≠ 0 → p e t (m.Z e t x) = factorSign e • q t (m.Z e t x)) :
    HH.Has (-j) (f - act b m.L (both y m.L)) := by
  obtain ⟨a, ha, hf⟩ := hf
  rw [both, act_blend hb.order m.L (fun e => (hy e).1.has m.finish), blend]
  have hr (e) := m.match_read e (hy e) (ha e) (hp e) hb hq (he e)
  change HH.Has _ (f - ∑ e, act (a e) m.L (y e m.L)) at hf
  rw [Fintype.sum_bool] at hf
  convert hf.add ((hr true).add (hr false)) using 1
  abel

/-! ## Testing the comparisons -/

private lemma sum_max {a b x y A B : ℝ}
    (ha : a ≤ A*x) (hb : b ≤ B*y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a + b ≤ max A B * (x+y) := by
  rw [mul_add]
  exact add_le_add
    (ha.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hx))
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hy))

lemma trace_both {y} (hy : ∀ e, Sol m.T e (y e)) :
    ∃ v, m.Trace (both y) v := by
  obtain ⟨v, hv, hd, hres⟩ := m.evo_both hy
  have hw := m.curve_both fun e => (hy e).1
  refine ⟨v, hw, hv, hd, ?_, ?_, ?_⟩
  · simp only [both, blend_sub]
    exact blend_has fun e => (hy e).2.1.lower (by norm_num)
  · obtain ⟨r, hr⟩ := hw.bounded isCompact_Icc
    obtain ⟨s, hs⟩ := hres.bounded isCompact_Icc
    obtain ⟨C, h⟩ := m.model_reg.compare_mask m.pos r s
    refine ⟨C, fun t ht ψ hp => ?_⟩
    rw [← m.model_out]
    exact h t _ _ (hr t ht) (hv.has ht) (hs t ht) ψ hp
  · obtain ⟨z, ⟨r, hr⟩, ⟨s, hs⟩⟩ := m.euler_both hy
    obtain ⟨C, h⟩ := m.euler_reg.compare_mask m.pos r s
    refine ⟨max C (r * capCost), fun ψ hp => ?_⟩
    have h₁ := h m.L _ _ (hr.lower (by norm_num))
      ((hw.has m.finish).lower (by norm_num)) hs ψ hp
    rw [euler_out _ hp] at h₁
    have hb : ‖look z (D ψ)‖ ≤ r * capCost * size (D ψ) := by
      have bd := rim_bd hp.test.contD hp.test.compactD
      rw [mul_assoc]
      exact hr.pair_norm_le (bd.lower (by norm_num))
    exact (norm_le_norm_sub_add _ _).trans (sum_max h₁ hb (size_nonneg _) (size_nonneg _))

lemma compare_read {a : Affine} (ha : a.patch.Reg m.L)
    {j : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 2) (ho : Order 1 j a.patch.dual)
    {y f} (hy : HH.Has (-1) y)
    (hf : HH.Has (-j) (f - act a.patch.dual m.L y)) :
    HH.Has (-1-j) f ∧ ∃ C, ∀ ψ, TorTest ψ →
      Cl 1 (rim (a.out m.L ψ)) ∧
      ‖HH.pair f (coeff ψ) - look y (a.out m.L ψ)‖ ≤ C * HH.norm j (coeff ψ) := by
  constructor
  · simpa using (hf.lower (show -1-j ≤ -j by linarith only)).add (ho.has m.L hy)
  obtain ⟨r, hr⟩ := hy
  obtain ⟨s, hs⟩ := hf
  obtain ⟨C, h⟩ := ha.compare m.pos hj hj' r s
  refine ⟨C, fun ψ hp => ?_⟩
  have hp' : Cl 2 ψ := hp.cl.lower (by decide)
  have hc : Capped ψ ψ := ⟨hp', fun _ => .rfl⟩
  exact ⟨ha.rim_out _ hc, h m.L _ _ hr hs ψ ψ _ hc (hp'.coeff₂.lower hj').bd⟩

/-- Signs to model traces. -/
public theorem trace {y : Bool → ℝ → FVec}
    (hy : ∀ e, Sol m.T e (y e))
    {f h : FVec}
    (hf : FromSigns m.L y 1 (dispSym m.T.wave) f)
    (hh : FromSigns m.L y 0 (velSym m.T.wave) h) :
    ∃ w w', m.Trace w w' ∧ m.Reads f h (look (w m.L)) := by
  obtain ⟨v, ht⟩ := m.trace_both hy
  have hw := ht.reg.has m.finish
  obtain ⟨hf', A, hA⟩ := m.compare_read m.disp_patch (by norm_num) (by norm_num)
    m.disp_lead.order hw
    (m.read_both hy hf m.disp_ok m.disp_lead
      (m.disp_patch.top_ok.lower (by decide)) m.disp_match)
  obtain ⟨hh', B, hB⟩ := m.compare_read m.vel_patch (by norm_num) (by norm_num)
    m.vel_lead.order hw
    (m.read_both hy hh m.vel_ok m.vel_lead
      (m.vel_patch.weak_ok.lower (by decide)) m.vel_match)
  norm_num at hf' hh'
  refine ⟨both y, v, ht, hf', hh', max A B, fun a b ha hb => ?_⟩
  obtain ⟨pa, ba⟩ := hA a ha
  obtain ⟨pb, bb⟩ := hB b hb
  rw [m.view_sum, look_add hw pa pb, add_sub_add_comm]
  exact (norm_add_le ..).trans (sum_max ba bb (HH.norm_nonneg ..) (HH.norm_nonneg ..))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
