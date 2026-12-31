module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Kelvin.Hodge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere.Moment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelSphereAPI

/-!
# Magnetic rotation and homogeneous-model charge solver

Both aspects reduce to high modes in the balanced frame, hence are
double divergences via the Paneitz Green formula. For the magnetic aspect,
the low-mode condition comes from being the curl of a divergence (see
`curl_roll`, `magnetic`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

section
open scoped SmoothAt TangentTactic TensorLinear

open Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open News

local notation "I" => Fin 3
local notation "Scalar" => V 3 → ℝ
local notation "β" => bil (eta 4)

open Plane

/-! ## Magnetic rotation -/

def axis (i : I) : V 3 := Pi.single i 1

/-- Cross-product matrix. -/
def J (n : V 3) : Mat 3 3 :=
  Matrix.of fun i j => n ⬝ᵥ axis j ⨯₃ axis i

variable {n : V 3}

lemma smJ : Sm J := by
  intro n hn; unfold J; smooth_at

lemma J_cross (n i j) : J n i j = (n ⨯₃ axis j) i := by
  rw [J, Matrix.of_apply, ← triple_product_permutation]
  simp [axis]

lemma J_skew (n i j) : J n i j = -J n j i := by
  simp [J, ← dotProduct_neg]

lemma J_tan (n i) : ∑ j, n j * J n j i = 0 := by
  simp_rw [J_cross]; exact dot_self_cross ..

lemma J_J (hn : n ∈ sky) (i j k l) :
    J n i j * J n k l = proj n i k * proj n j l - proj n i l * proj n j k := by
  let v i := n ⨯₃ axis i
  have a (i j) : v i ⬝ᵥ v j = proj n i j := by
    simp [v, cross_dot_cross, rad_eq_one.mp hn, axis, Pi.single_apply, proj_def,
      eq_comm, mul_comm]
  have b (i j) : v i ⨯₃ v j = -(J n i j • n) := by
    unfold v
    rw [cross_cross_eq_smul_sub_smul, dot_self_cross, zero_smul, zero_sub, J_cross]
    simp [axis]
  simp only [← a, ← cross_dot_cross, b, neg_dotProduct, dotProduct_neg,
    smul_dotProduct, dotProduct_smul, rad_eq_one.mp hn, smul_eq_mul]
  ring

lemma J_sq (hn : n ∈ sky) : ∑ i, ∑ j, J n i j * J n i j = 2 := by
  simp only [J_J hn]
  tensor_linear [proj_mul hn, proj_trace hn]

lemma daJ (hn : n ∈ sky) (l i j) :
    da3 l J n i j = n i * J n j l - n j * J n i l := by
  have v : (proj n).col l = n ⨯₃ axis l ⨯₃ n := by
    rw [cross_cross_eq_smul_sub_smul, rad_eq_one.mp hn]
    funext i
    simp [axis, proj_def, Pi.single_apply, mul_comm]
  trans J ((proj n).col l) i j
  · unfold J; tangent_deriv (along := da3); simp
  rw [v, J_cross, cross_cross_eq_smul_sub_smul]
  simp [J_cross, axis, mul_comm]

lemma divJ (hn : n ∈ sky) : divQ J n = 0 := by
  tensor_linear unfolding [divQ] [daJ hn, J_tan n, J_skew n]

lemma roll_J (A : V 3 → Mat 3 3) : roll A = fun n => A n * J n := by
  ext n i j
  change -((n ⨯₃ (A n i)) j) = _
  rw [Matrix.mul_apply]
  simp_rw [J_cross]
  change _ = A n i ⬝ᵥ n ⨯₃ axis j
  rw [← triple_product_permutation, ← cross_anticomm n (A n i)]
  rw [axis, single_one_dotProduct, Pi.neg_apply]

variable {A : V 3 → Mat 3 3} {f : Scalar}

lemma div_roll (h : TT ∞ A) (hn : n ∈ sky) :
    divQ (roll A) n = (J n)ᵀ *ᵥ divQ A n := by
  funext i
  rw [roll_J]; unfold divQ
  tangent_deriv (along := da3)
  · tensor_linear [daJ hn, h.tangent _ hn, (h.symm _ hn).apply, J_skew n]
  · exact (smTT h).df hn
  · exact smJ.df hn

lemma dd_roll [CircleAPI] (h : TT ∞ A) (hn : n ∈ sky) :
    dd (roll A) n = ∑ i, ∑ j, J n j i * da3 i (divQ A) n j := by
  let X n := (J n)ᵀ *ᵥ divQ A n
  have hd := (smTT h).divQ
  have s : Sm X := by
    intro m hm; have := smJ m hm; have := hd m hm
    unfold X; smooth_at
  trans Div X n
  · exact div_congr (smTT h.roll_tt).divQ s (fun _ => div_roll h) hn
  unfold Div X
  tangent_deriv (along := da3)
  · tensor_linear [daJ hn, J_tan n, J_skew n]
  · exact smJ.df hn
  · exact hd.df hn

lemma curl_roll [CircleAPI] (h : TT ∞ A) (hn : n ∈ sky) (i j) :
    curlQ (divQ A) n i j = -(dd (roll A) n * J n i j) := by
  have t : Tan (divQ A) := fun _ => h.div_tangent (by decide)
  rw [dd_roll h hn]
  tensor_linear unfolding [curlQ] [J_J hn, proj_def n, da3_tangent (divQ A) hn,
    tan_da (smTT h).divQ t hn]

lemma pure_HH [CircleAPI] (hf : Sm f) (hn : n ∈ sky) : dd (roll (HH f)) n = 0 := by
  have e : EqOn (divQ (HH f)) (grad (shifted f)) sky := fun _ => div_HH hf
  rw [dd_roll (tt_HH hf) hn]
  tensor_linear [da3_congr hn (eventually_mem_nhdsWithin.mono e)
    (hf.hh.divQ.df hn) (hf.shift.grad.df hn),
    da_grad_symm hf.shift hn, J_skew n, J_tan n]

/-- Canonical pure-electric lift of high-mode data. -/
def liftTT (f : Scalar) := HH (potential f)

lemma tt_lift (hf : Sm f) : TT ∞ (liftTT f) := tt_HH (sm_potential hf)

lemma pure_lift [CircleAPI] (hf : Sm f) (hn : n ∈ sky) : dd (roll (liftTT f)) n = 0 :=
  pure_HH (sm_potential hf) hn

lemma dd_lift (hf : Sm f) (hm : mom f = 0) (hn : n ∈ sky) :
    dd (liftTT f) n / 2 = f n := by
  rw [liftTT, dd_HH (sm_potential hf) hn, paneitz_potential hf hm hn]
  ring

lemma lift_zero (hf : ∀ n ∈ sky, f n = 0) : liftTT f = 0 := by
  have e : potential f = fun _ => 0 := by
    funext n
    dsimp only [potential]
    trans M (fun _ => 0)
    · exact M_congr (fun _ hn => by rw [hf _ hn, mul_zero])
    · exact M_const _
  rw [liftTT, e]
  have g : grad (fun _ => 0) = fun _ => 0 := by
    funext n i; simp [grad, da3]
  ext n i j; simp [HH, lap, Div, g, da3]

/-! ## The magnetic aspect

The area form from the cut frame (in rest coordinates) agrees with
the sky area form up to a constant sign.
-/

def areaForm (B : Mat 4 4) (o : Rose) (n : V 3) (i j) :=
  orient (B⁻¹ *ᵥ o.U n) (B⁻¹ *ᵥ o.N n) (B⁻¹ *ᵥ o.e n i) (B⁻¹ *ᵥ o.e n j)

variable {B : Mat 4 4} {o : Rose} {c : Charge}

lemma area_mul (ho : o.Valid) (hb : Frame B) (hn : n ∈ sky) (i j k l) :
    areaForm B o n i j * areaForm B o n k l = J n i j * J n k l := by
  have h := ho.frame _ hn
  simp only [areaForm, Kelvin.orient_mul, Kelvin.triple, hb.inv.bil_mul,
    h.uu, h.un, h.ue, h.ee]
  have eu (i) : β (o.e n i) (o.U n) = 0 :=
    (bil_comm (isSymm_eta _) _ _).trans (h.ue i)
  rw [bil_comm (isSymm_eta _) (o.N n) (o.U n), h.un, eu, eu, J_J hn]
  ring

lemma sm_area (ho : o.Valid) (B i j) : Sm (fun n => areaForm B o n i j) := by
  intro n hn
  unfold areaForm orient Rose.e
  have := ho.cd _ hn
  have := ho.cdN _ hn
  smooth_at
  apply contDiffAt_pi.mpr
  intro k
  fin_cases k <;> simp <;> smooth_at
  all_goals exact cd_da3 _ (ho.cd _ hn)

lemma area_J (ho : o.Valid) (hb : Frame B) :
    ∃ s : ℝ, s * s = 1 ∧ ∀ n ∈ sky, ∀ i j, areaForm B o n i j = s * J n i j := by
  let d n := (∑ i, ∑ j, areaForm B o n i j * J n i j) / 2
  have h : Sm d := by
    intro n hn; have := smJ n hn; unfold d
    smooth_at
    exact contDiffAt_pi.mpr (fun _ => contDiffAt_pi.mpr (fun _ => sm_area ho B _ _ _ hn))
  have eq (n) (hn : n ∈ sky) (i j) : d n * areaForm B o n i j = J n i j := by
    unfold d
    tensor_linear [area_mul ho hb hn, J_sq hn]
  have sq (n) (hn : n ∈ sky) : d n * d n = 1 := by
    unfold d
    tensor_linear [area_mul ho hb hn, J_sq hn]
  obtain ⟨b, hB⟩ := connected_sky.nonempty
  refine ⟨d b, sq b hB, ?_⟩
  intro n hn i j
  have one (n) (hn : n ∈ sky) : (d b * d n) ^ 2 = 1 := by
    rw [mul_pow, pow_two, pow_two, sq b hB, sq n hn, mul_one]
  have p : 0 < d b * d n :=
    sky_positive (f := fun n => d b * d n) (continuousOn_const.mul h.co)
      (fun m hm => by intro e; have := one m hm; simp [e] at this)
      hB (by rw [sq b hB]; norm_num) n hn
  rw [← eq n hn, ← mul_assoc, (sq_eq_one_iff.mp (one n hn)).resolve_right (by linarith),
    one_mul]

lemma magnetic [CircleAPI] (ho : o.Valid) (hc : c.Valid) (hb : Frame B) :
    ∃ k : Scalar, Sm k ∧ mom k = 0 ∧
      (∀ n ∈ sky, ∀ i j, c.M n i j = -(k n) * areaForm B o n i j) ∧
      (∀ n ∈ sky, ∀ i, divQ c.M n i = ∑ j, areaForm B o n i j * da3 j k n) ∧
      (∀ n ∈ sky, c.M n = 0 → k n = 0) := by
  obtain ⟨s, hs, h⟩ := area_J ho hb
  obtain ⟨A, ha, hcA⟩ := hc.curl
  let w := dd (roll A)
  have cJ (n) (hn : n ∈ sky) (i j) : c.M n i j = w n * J n i j := by
    rw [hcA _ hn, Matrix.neg_apply, curl_roll ha hn, neg_neg]
  let k n := -s * w n
  have hk : Sm k := fun _ hn => contDiffAt_const.mul ((smTT ha.roll_tt).dd _ hn)
  let T n := (-s * k n) • J n
  have t : EqOn c.M T sky := by
    intro n hn; ext i j; unfold T k
    tensor_linear [cJ _ hn, hs]
  refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
  · funext i
    trans -s * mom w i
    · rw [mom, mom, ← M_smul]; apply M_congr; intro _ _; unfold k; ring
    · rw [mom_dd ha.roll_tt, Pi.zero_apply, mul_zero]
  · intro n hn i j; rw [t hn, h _ hn]; unfold T; tensor_linear
  · intro n hn i
    unfold divQ
    have d : ContDiffAt ℝ ∞ T n := (contDiffAt_const.mul (hk _ hn)).smul (smJ _ hn)
    simp_rw [da3_congr hn (eventually_mem_nhdsWithin.mono t)
      (Sm.df hc.cdM hn) (d.differentiableAt (by decide))]
    unfold T; tangent_deriv (along := da3)
    · tensor_linear unfolding [divQ] [divJ hn, h n hn, J_skew n]
    · exact hk.df hn
    · exact smJ.df hn
  · intro n hn hz
    have z : 2 * w n = ∑ i, ∑ j, c.M n i j * J n i j := by
      tensor_linear [cJ n hn, J_sq hn]
    simp [hz] at z
    unfold k; rw [z, mul_zero]

/-! ## Solve both parts in the rest frame -/

lemma aim_surj (h : Frame B) (hn : n ∈ sky) : ∃ x ∈ sky, aim B x = n :=
  ⟨_, h.inv.aim_sky hn, by
    simpa only [Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (det_ne h.lor))] using h.inv.undo_aim hn⟩

lemma solve [CircleAPI] {b : Balance} {m} (ho : o.Valid) (hc : c.Valid)
    (h : Balanced b o c m) :
    ∃ s : Notes, s.B = b.B ∧ 0 < s.m ∧ s.Valid o c ∧
      (c.Static o m → s.T = 0 ∧ s.S = 0 ∧ s.m = m) := by
  obtain ⟨k, hk, high, mag, div, kz⟩ := magnetic ho hc h.B
  let f n := move b.A c.C n - 2 * b.m
  let g := move b.A k
  have hf : Sm f := fun _ hn => (sm_move h.A hc.cd _ hn).sub contDiffAt_const
  have hg : Sm g := sm_move h.A hk
  have mf : mom f = 0 := by
    unfold f
    rw [mom_sub, law h.A hc.cd, mom_const, h.center, sub_self]
  have mg : mom g = 0 := by
    unfold g
    rw [law h.A hk, high, Matrix.mulVec_zero]
  refine ⟨⟨b.B, b.m, liftTT f, liftTT g, k⟩, rfl, h.pos,
    ⟨h.B.lor, tt_lift hf, tt_lift hg, (fun _ => pure_lift hf),
      (fun _ => pure_lift hg), hk, ?_, ?_, ?_, mag, div⟩, ?_⟩ <;> dsimp only
  · intro n hn; rw [h.rest _ hn, Pi.neg_apply, neg_lt_zero]; exact h.A.pos _ hn
  · intro n hn
    rw [h.rest _ hn, sp_neg, rad_neg, h.A.radial hn, dir_neg, neg_neg, ← aim,
      dd_lift hf mf (h.A.aim_sky hn)]
    unfold f
    rw [move_aim h.A _ hn]; ring
  · intro n hn
    rw [h.rest _ hn, sp_neg, rad_neg, h.A.radial hn, dir_neg, neg_neg, ← aim,
      dd_lift hg mg (h.A.aim_sky hn)]
    exact move_aim h.A k hn
  · intro static
    obtain ⟨hm, hB⟩ := h.star static
    refine ⟨lift_zero ?_, lift_zero ?_, hm⟩
    · intro n hn
      obtain ⟨x, hx, rfl⟩ := aim_surj h.A hn
      have r := h.rest _ hx; rw [hB, inv_one, Matrix.one_mulVec] at r
      unfold f
      rw [move_aim h.A _ hx, hm, (static _ hx).1, r, sp_neg, rad_neg, h.A.radial hx,
        div_mul_cancel₀ _ (pow_ne_zero _ (h.A.pos _ hx).ne'), sub_self]
    · intro n hn
      obtain ⟨x, hx, rfl⟩ := aim_surj h.A hn
      unfold g; rw [move_aim h.A _ hx, kz _ hx (static _ hx).2, zero_mul]

open Ultra

theorem makeNotes [CircleAPI] : NotesAPI where
  place {o m c} ho hm hc h := by
    obtain ⟨b, nb, hb⟩ := balance ho hm hc h
    have ex : Ev (∃ s : Notes, s.B = Balance.B b ∧ 0 < s.m ∧ s.Valid o c ∧
        (Charge.Static c o m → s.T = 0 ∧ s.S = 0 ∧ s.m = m)) := by
      filter_upwards [hc, hb] with i ci bi using solve ho ci bi
    obtain ⟨s, hs⟩ := ev_exists.mp ex
    refine ⟨s, near_zero_iff.mp ?_, hs.mono fun h => h.2⟩
    have ns : Near (𝓝 (1 : Mat 4 4)) (Notes.B s) := nb.congr (hs.mono fun h => h.1.symm)
    simpa only [sub_self, norm_zero] using
      (ns.sub (show Near (𝓝 (1 : Mat 4 4)) 1 from tendsto_const_nhds)).norm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Sphere.makeNotes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Sphere
