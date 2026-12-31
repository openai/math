module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Estimates for the strong rig tests

Here is a finite set of checks used in solving the test equations. Most of
the estimates are deliberately weak: e.g. bounded derivatives at corners,
invertibility with a power loss at exact zeros, just face signs for the
preconditioned tests. At switching apertures we also require a necessary
condition for **any** match.

We also work out a small calculus for legs with tiny nonlinear error,
in particular their behavior as angle suppliers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Code Hb _root_.Set _root_.Filter
open scoped Topology FastInstances

/-- Flat leg estimates at one argument, including angle estimates. -/
structure Quiet (L : Ends → ℝ) (a δ : ℝ) (q : Ends) : Prop where
  cd : ContDiffAt ℝ 6 L q
  jet : jnorm 6 (fun w => L w - L 0 - a * w.1.1) q ≤ δ
  lu_pos : 0 < lu L q
  send : jnorm 5 (fun w => (launch L w).2) q ≤ δ
  receive : jnorm 5 (fun w => (land L w).2) q ≤ δ

namespace Strings

variable (X : Strings)

/-- Stationarity with small angles. -/
def Still (t : Tick) (p : Pos) : Prop :=
  ∃ η θ : V 2, ‖η‖ ≤ X.ε ^ 100 ∧ ‖θ‖ ≤ X.ε ^ 100 ∧ mismatch (X.T t) p η θ = 0

def Sharp (t : Tick) : Prop :=
  X.Still t (X.note t) ∧ ∀ x, X.s.socket t = some x → X.trim t x = 0

/-- Corner and log-factor checks. `B` is the large box size; `J` budgets
for the gate and socket frequency terms in the cord tests. -/
structure Checks (B J : ℝ) : Prop where
  shift {t} : X.s.Corner t → |(X.after t).1 - (X.note t).1| ≤ X.k.σ / 10
  speed {t p} : X.s.Corner t → ‖p‖ ≤ B → dw (X.T t) p ∈ Icc (1/2) 2
  wx {t} : X.s.Corner t → ‖fderiv ℝ (dx (X.T t)) (X.note t)‖ ≤ 1
  ww {t} : X.s.Corner t → ‖fderiv ℝ (dw (X.T t)) (X.note t)‖ ≤ 1
  signs {t η θ} : X.s.Corner t → ‖η‖ ≤ X.ε ^ 100 → ‖θ‖ ≤ X.ε ^ 100 →
    X.Signs t (X.test t η θ)
  total {r c} : r ∈ X.s.rows → |c| ≤ J →
    Out (X.sync r) (X.total r + c)
  twist {t} : X.s.Corner t → X.Sharp t → ∀ v : V 2,
    X.ε ^ 4 * ‖v‖ ≤ ‖twist (X.T t) (X.note t) v‖
  aperture {t x p} : X.s.Corner t → X.s.socket t = some x → X.Sharp t →
    ‖p‖ ≤ B → X.Still t p →
    dist p (X.note t) ≤ X.height / 10 ∧
    dist (step (X.T t) p) (X.after t) ≤ X.height / 10

/-- Also includes regularity, angle and shim checks. -/
structure Control (B J : ℝ) : Prop extends X.Clean B, X.Checks B J where
  small : X.ε ≤ X.k.σ / 10
  tiny : X.ε ≤ 1/1000
  budget : 0 ≤ J
  quiet {t q} : X.s.Leg t → ‖q‖ ≤ B → ∃ a, Quiet (X.E t) a (X.ε ^ 100) q
  shim {t} : X.s.Leg t → Out (X.shim t) (X.offset t)

end Strings

/-! ### Quiet legs -/

private theorem djet {L : Ends → ℝ} {q : Ends} {a δ : ℝ}
    (h : ContDiffAt ℝ 6 L q)
    (hj : jnorm 6 (fun w => L w - L 0 - a * w.1.1) q ≤ δ)
    (v : Ends) (hv : ‖v‖ ≤ 1) :
    jnorm 5 (fun w => fderiv ℝ L w v - a * v.1.1) q ≤ δ := by
  let F (w : Ends) := L w - L 0 - a • w.1.1
  have hf : ContDiffAt ℝ 6 F q :=
    (h.sub contDiffAt_const).sub (contDiffAt_const.fun_smul contDiffAt_fst.fst)
  have he : (fun w => fderiv ℝ F w v) =ᶠ[𝓝 q]
      fun w => fderiv ℝ L w v - a * v.1.1 := by
    refine (h.eventually (by simp)).mono fun w hw => ?_
    exact DFunLike.congr_fun ((((hw.differentiableAt (by decide)).hasFDerivAt.sub_const _).sub
      ((hasFDerivAt_id (𝕜 := ℝ) w).fst.fst.const_smul a)).fderiv) v
  rw [← jnorm_congr he]
  apply (jnorm_clm_apply_const (hf.fderiv_right (by decide)) v).trans
  exact (mul_le_of_le_one_left (jnorm_nonneg ..) hv).trans (jnorm_fderiv_le.trans hj)

theorem lu_jet {L : Ends → ℝ} {q : Ends} {a δ : ℝ}
    (h : ContDiffAt ℝ 6 L q)
    (hj : jnorm 6 (fun w => L w - L 0 - a * w.1.1) q ≤ δ) :
    jnorm 5 (fun w => lu L w - a) q ≤ δ := by
  simpa [lu, along] using djet h hj along (by simp [along, Prod.norm_def])

private theorem transverse_jet {L : Ends → ℝ} {q : Ends} {a δ : ℝ}
    (h : ContDiffAt ℝ 6 L q)
    (hj : jnorm 6 (fun w => L w - L 0 - a * w.1.1) q ≤ δ)
    (v : Ends) (hv : ‖v‖ ≤ 1) (hv' : v.1.1 = 0) :
    jnorm 5 (fun w => fderiv ℝ L w v) q ≤ δ := by
  simpa only [hv', mul_zero, sub_zero] using djet h hj v hv

private theorem inv_jet (m M : ℝ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Ends → ℝ) (q : Ends),
      ContDiffAt ℝ 5 f q → m ≤ f q → jnorm 5 f q ≤ M →
      jnorm 5 (fun w => (f w)⁻¹) q ≤ C := by
  have hi (x : ℝ) (hx : m ≤ x) : ContDiffAt ℝ (↑(5 : ℕ)) Inv.inv x :=
    contDiffAt_id.inv (hm.trans_le hx).ne'
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := m) (b := M)).bddAbove_image
    (fun x hx => (hi x hx.1).continuousAt_jnorm.continuousWithinAt)
  refine ⟨Nat.factorial 5 * |B| * max 1 M ^ 5, by positivity, fun f q h hm' hM => ?_⟩
  have hx : f q ∈ Icc m M :=
    ⟨hm', (le_abs_self _).trans ((norm_le_jnorm ..).trans hM)⟩
  apply (jnorm_comp (hi _ hm') h).trans
  gcongr
  exact (hB (mem_image_of_mem _ hx)).trans (le_abs_self B)

/-- Flatness through six derivatives supplies the small angles through
five. -/
theorem quiet_of_jet (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Ends → ℝ) (q : Ends) (a δ : ℝ),
      ContDiffAt ℝ 6 L q → a ∈ Icc M⁻¹ M → δ ≤ M⁻¹ / 2 →
      jnorm 6 (fun w => L w - L 0 - a * w.1.1) q ≤ δ →
      Quiet L a (C * δ) q := by
  have hm : 0 < M⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨B, hB, hinv⟩ := inv_jet (M⁻¹ / 2) (M⁻¹ / 2 + M) (by positivity)
  let C := 1 + 2 ^ 5 * B
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, fun L q a δ h ha hδ hj => ?_⟩
  have hlu := lu_jet h hj
  have hl : M⁻¹ / 2 ≤ lu L q := by
    have : |lu L q - a| ≤ δ := (norm_le_jnorm ..).trans hlu
    linarith [(abs_le.mp this).1, ha.1]
  have hp : 0 < lu L q := lt_of_lt_of_le (by positivity) hl
  have hδ0 := (jnorm_nonneg ..).trans hlu
  have hδC := le_mul_of_one_le_left hδ0 hC
  have hδC0 := hδ0.trans hδC
  have hd := h.tendsCAt (l := pure ())
  refine ⟨h, hj.trans hδC, hp, ?_, ?_⟩
  · have hc := (tends_launch hd hp.ne' (m := ↑(5 : ℕ)) (by decide)).contDiffAt
    rw [jnorm_pi_le_iff hc.snd hδC0]
    have hlc := (tends_lu hd (m := ↑(5 : ℕ)) (by decide)).contDiffAt
    have hib : jnorm 5 (fun w => (lu L w)⁻¹) q ≤ B := by
      apply hinv _ _ hlc hl
      calc
        _ = jnorm 5 (fun w => lu L w - a + a) q := by simp
        _ ≤ _ := (jnorm_fun_add (hlc.sub contDiffAt_const) contDiffAt_const).trans
          (add_le_add (hlu.trans hδ) (by rw [jnorm_const, Real.norm_eq_abs,
            abs_of_pos (hm.trans_le ha.1)]; exact ha.2))
    intro i
    let v : Ends := ((0, Pi.single i 1), 0)
    change jnorm 5 (fun w => -fderiv ℝ L w v / lu L w) q ≤ _
    simp only [div_eq_mul_inv]
    have hx := (h.fderiv_right (m := ↑(5 : ℕ)) (by decide)).clm_apply
      (contDiffAt_const (c := v))
    apply (jnorm_fun_mul hx.neg (hlc.inv hp.ne')).trans
    rw [jnorm_fun_neg]
    calc
      _ ≤ 2 ^ 5 * δ * B := by
        gcongr
        · exact jnorm_nonneg ..
        · exact transverse_jet h hj _ (by simp [v, Prod.norm_def, Pi.norm_single]) rfl
        · exact hib
      _ ≤ _ := by dsimp [C]; linarith only [hδ0]
  · have hc := (tends_land hd (m := ↑(5 : ℕ)) (by decide)).contDiffAt
    rw [jnorm_pi_le_iff hc.snd hδC0]
    intro i
    exact (transverse_jet h hj _ (by simp [Prod.norm_def, Pi.norm_single]) rfl).trans hδC

namespace Quiet

variable {L : Ends → ℝ} {a δ : ℝ} {q : Ends} (h : Quiet L a δ q)
include h

theorem mono {r : ℝ} (hr : δ ≤ r) : Quiet L a r q :=
  ⟨h.cd, h.jet.trans hr, h.lu_pos, h.send.trans hr, h.receive.trans hr⟩

theorem defect : |L q - L 0 - a * q.1.1| ≤ δ :=
  (norm_le_jnorm ..).trans h.jet

theorem lu_jet : jnorm 5 (fun w => lu L w - a) q ≤ δ :=
  Strong.lu_jet h.cd h.jet

theorem lu_close : |lu L q - a| ≤ δ :=
  (norm_le_jnorm ..).trans h.lu_jet

theorem launch_small : ‖(launch L q).2‖ ≤ δ :=
  (norm_le_jnorm 5 (fun w => (launch L w).2) q).trans h.send

theorem land_small : ‖(land L q).2‖ ≤ δ :=
  (norm_le_jnorm 5 (fun w => (land L w).2) q).trans h.receive

theorem launch_derivative : ‖fderiv ℝ (fun w => (launch L w).2) q‖ ≤ δ :=
  (norm_le_jnorm 4 ..).trans (jnorm_fderiv_le.trans h.send)

theorem land_derivative : ‖fderiv ℝ (fun w => (land L w).2) q‖ ≤ δ :=
  (norm_le_jnorm 4 ..).trans (jnorm_fderiv_le.trans h.receive)

theorem launch_cd : ContDiffAt ℝ 5 (launch L) q :=
  (tends_launch (h.cd.tendsCAt (l := pure ())) h.lu_pos.ne' (m := 5) (by decide)).contDiffAt

theorem land_cd : ContDiffAt ℝ 5 (land L) q :=
  (tends_land (h.cd.tendsCAt (l := pure ())) (m := 5) (by decide)).contDiffAt

end Quiet

namespace Strings

variable {X : Strings} {B J : ℝ}

namespace Checks

variable (h : X.Checks B J) (g : X.Good)
include h g

theorem dw_pos {t p} (hp : ‖p‖ ≤ B) : 0 < dw (X.T t) p := by
  by_cases ht : X.s.Corner t
  · exact lt_of_lt_of_le (by norm_num) (h.speed ht hp).1
  rw [g.gate ht, dw]
  refine lt_of_lt_of_eq zero_lt_one ?_
  exact (DFunLike.congr_fun (hasFDerivAt_id (𝕜 := ℝ) p).fst.fderiv (1, 0)).symm

theorem after_bound (t : Tick) : ‖X.after t‖ < X.k.R := by
  by_cases ht : X.s.Corner t
  · have hu : X.k.σ < X.k.R / 2 :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans_lt g.seed.ordinary
    have hd : ‖X.after t - X.note t‖ ≤ X.k.σ / 10 := by
      refine max_le (h.shift ht) ?_
      change ‖(X.note t).2 - (X.note t).2‖ ≤ _
      rw [sub_self, norm_zero]
      linarith [g.seed.σ_pos]
    linarith [norm_sub_norm_le (X.after t) (X.note t), g.note_bound t, g.R_pos]
  · rw [g.after_zero ht, norm_zero]
    exact g.R_pos

theorem chord_lt (t : Tick) : ‖X.chord t‖ < X.k.R :=
  max_lt (h.after_bound g t) ((norm_snd_le (X.note t.succ)).trans_lt
    ((g.note_bound _).trans (half_lt_self g.R_pos)))

end Checks

namespace Control

variable (h : X.Control B J) {t : Tick}
include h

theorem launch_small (ht : X.s.Leg t) {q} (hq : ‖q‖ ≤ B) :
    ‖(launch (X.E t) q).2‖ ≤ X.ε ^ 100 :=
  let ⟨_, hf⟩ := h.quiet ht hq; hf.launch_small

theorem land_small (ht : X.s.Leg t) {q} (hq : ‖q‖ ≤ B) :
    ‖(land (X.E t) q).2‖ ≤ X.ε ^ 100 :=
  let ⟨_, hf⟩ := h.quiet ht hq; hf.land_small

theorem port_small (s : End) (ht : X.s.Leg t) {q} (hq : ‖q‖ ≤ B) :
    ‖(X.port s t q).2‖ ≤ X.ε ^ 100 := by
  cases s
  · exact h.launch_small ht hq
  · exact h.land_small ht hq

theorem left_small (ht : X.s.Leg t) : ‖(X.left t).2‖ ≤ X.ε ^ 100 :=
  h.launch_small ht (h.chord_bound ht)

theorem right_small (ht : X.s.Leg t) : ‖(X.right t).2‖ ≤ X.ε ^ 100 :=
  h.land_small ht (h.chord_bound ht)

theorem still_of_stitch (ht : X.s.Corner t) {q q'} (hq : ‖q‖ ≤ B) (hq' : ‖q'‖ ≤ B)
    (hj : X.Stitch t q q') :
    X.Still t (land (X.E (X.s.incoming t)) q).1 :=
  ⟨_, _, h.land_small (h.score.incoming_leg ht) hq,
   h.launch_small (h.score.outgoing_leg ht) hq', hj.match_angle⟩

theorem sharp_of_test {η θ} (hi : ‖η‖ ≤ X.ε ^ 100) (ho : ‖θ‖ ≤ X.ε ^ 100)
    (ht : X.test t η θ = 0) : X.Sharp t :=
  ⟨⟨_, _, hi, ho, (h.test_zero ht).1⟩, (h.test_zero ht).2⟩

end Control
end Strings

/-! ### Linearized estimate

At a sharp match, consider deformations in the contact hyperplane.
The transverse variation at the corner is small compared with the
neighboring ones.
-/

theorem small_dot (x y : V 2) : |dotProduct x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  calc
    _ ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin 2, ‖x‖ * ‖y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

section

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {q : Z → Ends}

theorem launch_tilt {L : Ends → ℝ} {δ : ℝ}
    (h : ‖(launch L (q z)).2‖ ≤ δ) (hq : DifferentiableAt ℝ q z)
    {v : Z} (hv : slip (launch L ∘ q) z v = 0) :
    |(fderiv ℝ q z v).1.1| ≤ 2 * δ * ‖(fderiv ℝ q z v).1.2‖ := by
  rw [slip_launch hq, pair] at hv
  rw [sub_eq_zero.mp hv]
  apply (small_dot ..).trans
  gcongr

namespace Quiet

variable {L : Ends → ℝ} {a δ : ℝ} (h : Quiet L a δ (q z))
include h

theorem d_land_pos (hq : DifferentiableAt ℝ q z) (v : Z) :
    fderiv ℝ (fun s => (land L (q s)).1) z v =
      (fderiv ℝ L (q z) (fderiv ℝ q z v), (fderiv ℝ q z v).2) :=
  DFunLike.congr_fun
    (((h.cd.differentiableAt (by decide)).hasFDerivAt.comp z hq.hasFDerivAt).prodMk
      hq.hasFDerivAt.snd).fderiv v

theorem land_tilt (hq : DifferentiableAt ℝ q z)
    {v : Z} (hv : slip (land L ∘ q) z v = 0) :
    |fderiv ℝ L (q z) (fderiv ℝ q z v)| ≤ 2 * δ * ‖(fderiv ℝ q z v).2‖ := by
  dsimp only [slip, Function.comp_apply] at hv
  rw [h.d_land_pos hq] at hv
  have he : fderiv ℝ L (q z) (fderiv ℝ q z v) =
      dotProduct (land L (q z)).2 (fderiv ℝ q z v).2 := by
    apply sub_eq_zero.mp
    exact hv
  rw [he]
  exact (small_dot ..).trans (by gcongr; exact h.land_small)

theorem d_land_angle (hq : DifferentiableAt ℝ q z) (v : Z) :
    ‖fderiv ℝ (fun s => (land L (q s)).2) z v‖ ≤ δ * ‖fderiv ℝ q z v‖ := by
  have hd := (h.land_cd.snd.differentiableAt (by decide))
  have he := DFunLike.congr_fun (hd.hasFDerivAt.comp z hq.hasFDerivAt).fderiv v
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply] at he
  rw [he]
  exact ContinuousLinearMap.le_of_opNorm_le _ h.land_derivative _

theorem d_launch_angle (hq : DifferentiableAt ℝ q z) (v : Z) :
    ‖fderiv ℝ (fun s => (launch L (q s)).2) z v‖ ≤ δ * ‖fderiv ℝ q z v‖ := by
  have hd := (h.launch_cd.snd.differentiableAt (by decide))
  have he := DFunLike.congr_fun (hd.hasFDerivAt.comp z hq.hasFDerivAt).fderiv v
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply] at he
  rw [he]
  exact ContinuousLinearMap.le_of_opNorm_le _ h.launch_derivative _

end Quiet

namespace Strings.Control

variable {X : Strings} {B J : ℝ} (h : X.Control B J) {t : Tick}
include h

theorem ε_one : X.ε ≤ 1 := h.tiny.trans (by norm_num)

private theorem tension_aux (ht : X.s.Corner t) (hs : X.Sharp t)
    (u : Pos) (η dη dθ : V 2) (M : ℝ)
    (hl : fderiv ℝ (dx (X.T t)) (X.note t) u +
      (dw (X.T t) (X.note t) • dη + fderiv ℝ (dw (X.T t)) (X.note t) u • η) = dθ)
    (hu : |u.1| ≤ 2 * X.ε ^ 100 * ‖u.2‖)
    (hx : ‖u.2‖ ≤ M)
    (he : ‖η‖ ≤ X.ε ^ 100)
    (hi : ‖dη‖ ≤ X.ε ^ 100 * M) (ho : ‖dθ‖ ≤ X.ε ^ 100 * M) :
    ‖u.2‖ ≤ X.ε ^ 95 * M := by
  rw [dx_split] at hl
  rw [← eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq] at hl
  have hε := h.ε_pos
  have hM := (norm_nonneg _).trans hx
  have ha : |u.1| ≤ 2 * X.ε ^ 100 * M := hu.trans (by gcongr)
  have hub : ‖u‖ ≤ 2 * M := by
    apply max_le
    · refine ha.trans ?_
      gcongr
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hε.le h.ε_one)
    · linarith
  have hww : ‖fderiv ℝ (dw (X.T t)) (X.note t) u‖ ≤ 2 * M := by
    apply (ContinuousLinearMap.le_of_opNorm_le _ (h.ww ht) u).trans
    rwa [one_mul]
  have hwx : ‖fderiv ℝ (dx (X.T t)) (X.note t) (1,0)‖ ≤ 1 := by
    apply (ContinuousLinearMap.le_of_opNorm_le _ (h.wx ht) (1,0)).trans
    simp [Prod.norm_def]
  have hb : ‖dw (X.T t) (X.note t)‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos (h.dw_pos ht.post (h.note_le t))]
    exact (h.speed ht (h.note_le t)).2
  apply le_of_mul_le_mul_left _ (pow_pos hε 4)
  apply (h.twist ht hs _).trans
  rw [hl]
  apply (norm_sub_le ..).trans
  calc
    _ ≤ X.ε ^ 100 * M + (2 * (X.ε ^ 100 * M) + 2 * M * X.ε ^ 100) +
        (2 * X.ε ^ 100 * M) * 1 := by
      apply add_le_add
      · apply (norm_sub_le ..).trans
        apply add_le_add ho
        apply (norm_add_le ..).trans
        rw [norm_smul, norm_smul]
        gcongr
      · rw [norm_smul, Real.norm_eq_abs]
        gcongr
    _ = (7 * X.ε) * (X.ε ^ 4 * (X.ε ^ 95 * M)) := by ring
    _ ≤ _ := mul_le_of_le_one_left
      (mul_nonneg (pow_nonneg hε.le _) (mul_nonneg (pow_nonneg hε.le _) hM))
      (by linarith only [h.tiny])

theorem tension {r : Z → Ends} (ht : X.s.Corner t) (hs : X.Sharp t)
    (hj : ∀ᶠ y in 𝓝 z, X.Stitch t (q y) (r y))
    (hp : (land (X.E (X.s.incoming t)) (q z)).1 = X.note t)
    (hq : ‖q z‖ ≤ B) (hr : ‖r z‖ ≤ B)
    (dq : DifferentiableAt ℝ q z) (dr : DifferentiableAt ℝ r z)
    {v : Z} (hv : slip (land (X.E (X.s.incoming t)) ∘ q) z v = 0) :
    ‖(fderiv ℝ q z v).2‖ ≤
      X.ε ^ 95 * max ‖fderiv ℝ q z v‖ ‖fderiv ℝ r z v‖ := by
  obtain ⟨_, hi⟩ := h.quiet (h.score.incoming_leg ht) hq
  obtain ⟨_, ho⟩ := h.quiet (h.score.outgoing_leg ht) hr
  have d₁ := ((hi.land_cd.differentiableAt (by decide)).comp z dq)
  have d₂ := ((ho.launch_cd.differentiableAt (by decide)).comp z dr)
  have hl := linearized
    ((cd_dx (h.T ht.post _) (m := 1) (by decide)).differentiableAt (by decide))
    ((cd_dw (h.T ht.post _) (m := 1) (by decide)).differentiableAt (by decide))
    d₁.fst d₁.snd d₂.snd (hj.mono fun _ hy => hy.match_angle) v
  dsimp only [Function.comp_apply] at hl
  rw [hi.d_land_pos dq, hp] at hl
  have m₁ := le_max_left ‖fderiv ℝ q z v‖ ‖fderiv ℝ r z v‖
  have m₂ := le_max_right ‖fderiv ℝ q z v‖ ‖fderiv ℝ r z v‖
  have sn := (norm_snd_le (fderiv ℝ q z v)).trans m₁
  have ep := pow_nonneg h.ε_pos.le 100
  have si := (hi.d_land_angle dq v).trans (mul_le_mul_of_nonneg_left m₁ ep)
  have so := (ho.d_launch_angle dr v).trans (mul_le_mul_of_nonneg_left m₂ ep)
  have hh := h.tension_aux ht hs _ _ _ _ _ hl (hi.land_tilt dq hv) sn hi.land_small si so
  exact hh

theorem norm_variation (ht : X.s.Leg t) (hq : ‖q z‖ ≤ B) (dq : DifferentiableAt ℝ q z)
    {v : Z} (hv : slip (launch (X.E t) ∘ q) z v = 0) (s : End) :
    ‖fderiv ℝ q z v‖ =
      max ‖outer s (fderiv ℝ q z v)‖ ‖hand s (fderiv ℝ q z v)‖ := by
  have hs := launch_tilt (h.launch_small ht hq) dq hv
  have he : 2 * X.ε ^ 100 ≤ 1 :=
    calc
      _ ≤ 2 * X.ε := by
        gcongr
        exact pow_le_of_le_one h.ε_pos.le h.ε_one (by decide)
      _ ≤ _ := by linarith only [h.tiny]
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
    max_eq_right (hs.trans (mul_le_of_le_one_left (norm_nonneg _) he))]
  cases s
  · rfl
  · exact max_comm ..

end Strings.Control
end

/-! ### Cone propagation -/

namespace Strings

def Cone (X : Strings) (s : End) (v : Ends) : Prop :=
  X.ε * ‖v‖ ≤ ‖outer s v‖

def Tight (X : Strings) (s : End) (v : Ends) : Prop :=
  ‖hand s v‖ ≤ X.ε ^ 95 * ‖v‖

namespace Control

variable {X : Strings} {B J : ℝ} (h : X.Control B J) {t : Tick}
include h

private theorem ε_lt : X.ε < 1 := h.tiny.trans_lt (by norm_num)

private theorem tighten_aux {s : End} {v w : Ends} (hv : X.Cone s v)
    (he : hand s w = outer s v)
    (ht : ‖outer s v‖ ≤ X.ε ^ 95 * max ‖v‖ ‖w‖) : X.Tight s w := by
  have ha : X.ε ^ 95 < X.ε := by
    apply lt_of_lt_of_eq _ (pow_one X.ε)
    exact pow_lt_pow_right_of_lt_one₀ h.ε_pos h.ε_lt (by decide)
  have hw : ‖v‖ ≤ ‖w‖ := by
    by_contra! h'
    rw [max_eq_left h'.le] at ht
    exact ha.not_ge ((le_of_mul_le_mul_right (hv.trans ht) ((norm_nonneg _).trans_lt h')))
  rw [Tight, he]
  rwa [max_eq_right hw] at ht

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {q : Z → Ends}

theorem cone_of_tight (ht : X.s.Leg t) (hq : ‖q z‖ ≤ B) (dq : DifferentiableAt ℝ q z)
    {v : Z} (hv : slip (launch (X.E t) ∘ q) z v = 0)
    {s : End} (ha : X.Tight s (fderiv ℝ q z v)) :
    X.Cone s (fderiv ℝ q z v) := by
  let M := ‖fderiv ℝ q z v‖
  suffices M ≤ ‖outer s (fderiv ℝ q z v)‖ from
    (mul_le_of_le_one_left (norm_nonneg _) h.ε_one).trans this
  by_contra! hn
  have hM := (norm_nonneg _).trans_lt hn
  have hl : X.ε ^ 95 * M < M :=
    mul_lt_of_lt_one_left hM (pow_lt_one₀ h.ε_pos.le h.ε_lt (by decide))
  exact (max_lt hn (ha.trans_lt hl)).ne (h.norm_variation ht hq dq hv s).symm

theorem tighten {r : Z → Ends} (ht : X.s.Corner t) (hs : X.Sharp t)
    (hj : ∀ᶠ y in 𝓝 z, X.Stitch t (q y) (r y))
    (hp : (land (X.E (X.s.incoming t)) (q z)).1 = X.note t)
    (hq : ‖q z‖ ≤ B) (hr : ‖r z‖ ≤ B)
    (dq : DifferentiableAt ℝ q z) (dr : DifferentiableAt ℝ r z)
    {v : Z} (hv : slip (land (X.E (X.s.incoming t)) ∘ q) z v = 0) :
    (X.Cone .unstable (fderiv ℝ q z v) → X.Tight .unstable (fderiv ℝ r z v)) ∧
    (X.Cone .stable (fderiv ℝ r z v) → X.Tight .stable (fderiv ℝ q z v)) := by
  have he : (fderiv ℝ q z v).2 = (fderiv ℝ r z v).1.2 :=
    DFunLike.congr_fun (dq.hasFDerivAt.snd.unique
      (dr.hasFDerivAt.fst.snd.congr_of_eventuallyEq
        (hj.mono fun _ hy => congrArg Prod.snd hy.pos))) v
  have hh := h.tension ht hs hj hp hq hr dq dr hv
  refine ⟨fun ha => h.tighten_aux ha he.symm hh, fun ha => h.tighten_aux ha he ?_⟩
  rw [he, max_comm] at hh
  exact hh

end Control
end Strings

/-! ### Starting in the cone from a bank -/

namespace Spindle

variable {X : Strings} {Y : Spindle} {K κ : ℝ} {j : Node} {s : End} {i : ℤ}

theorem d_outer {p : Pos}
    (hd : DifferentiableAt ℝ (Y.bank s i) p)
    (hm : ∀ᶠ p in 𝓝 p, outer s (Y.bank s i p) = p.2) (v : Pos) :
    outer s (fderiv ℝ (Y.bank s i) p v) = v.2 := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) p).snd.congr_of_eventuallyEq
    (f₁ := fun p => outer s (Y.bank s i p)) hm
  cases s
  · exact DFunLike.congr_fun (hd.hasFDerivAt.fst.snd.unique he) v
  · exact DFunLike.congr_fun (hd.hasFDerivAt.snd.unique he) v

namespace Good
variable {B J : ℝ} (hy : Y.Good X j K κ) (h : X.Control B J)
  (hj : j ∈ X.s.c.nodes) (hK : K ≤ B)
include hy

theorem outer_eq {p : Pos} (hp : X.patch ∈ 𝓝 p) (s : End) (i : ℤ) (v : Pos) :
    outer s (fderiv ℝ (Y.bank s i) p v) = v.2 :=
  d_outer ((hy.bounds s i (mem_of_mem_nhds hp)).cd.differentiableAt (by decide))
    (mem_of_superset hp fun _ hq => (hy.bounds s i hq).outer_eq) _

include h hj hK

theorem d_pos {p : Pos} (hp : X.patch ∈ 𝓝 p) (s : End) (i : ℤ) (v : Pos) :
    fderiv ℝ (fun p => (Y.dock X j s i p).1) p v =
      (fderiv ℝ (Y.w X j s i) p v, v.2) := by
  have hd := (hy.bounds s i (mem_of_mem_nhds hp)).cd_dock h.toClean hj hK
  have hw : DifferentiableAt ℝ (Y.w X j s i) p :=
    hd.fst.fst.differentiableAt (by decide)
  exact DFunLike.congr_fun
    (((hw.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) p).snd).congr_of_eventuallyEq
      (f₁ := fun p => (Y.dock X j s i p).1)
      (mem_of_superset hp (fun _ hq => Prod.ext rfl (hy.bounds s i hq).x))).fderiv) v

theorem norm_ver {p : Pos} (hp : X.patch ∈ 𝓝 p) (hκ : κ ≤ 1/2)
    {v : Pos} (hv : slip (Y.dock X j s i) p v = 0) :
    ‖v‖ = ‖v.2‖ := by
  have b := hy.bounds s i (mem_of_mem_nhds hp)
  dsimp only [slip] at hv
  rw [hy.d_pos h hj hK hp] at hv
  let W := fderiv ℝ (Y.w X j s i) p
  let η := (Y.dock X j s i p).2
  have he : W v = dotProduct η v.2 := sub_eq_zero.mp hv
  have hη : ‖η‖ ≤ X.ε ^ 100 :=
    h.port_small s (X.s.leg_cy.mpr hj) (b.fits.1.trans hK)
  have hs : v.1 * W (1,0) = W v - W (0,v.2) := by
    rw [← map_sub, ← smul_eq_mul, ← map_smul]
    congr 1; ext <;> simp
  apply max_eq_right
  have hd : 9 / 10 ≤ W (1,0) := b.dw.1
  apply le_of_mul_le_mul_right _ (by norm_num : (0 : ℝ) < 9/10)
  calc
    _ ≤ |v.1 * W (1,0)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hd.trans (le_abs_self _)) (abs_nonneg _)
    _ ≤ |W v| + |W (0,v.2)| := by rw [hs]; exact abs_sub ..
    _ ≤ 2 * ‖η‖ * ‖v.2‖ + κ * ‖v.2‖ := add_le_add (he ▸ small_dot ..) (b.shear _)
    _ ≤ _ := by
      rw [← add_mul, mul_comm ‖v.2‖]
      gcongr
      have : ‖η‖ ≤ X.ε := hη.trans
        (pow_le_of_le_one h.ε_pos.le h.ε_one (by decide))
      linarith only [this, h.tiny, hκ]

theorem cone {p : Pos} (hp : X.patch ∈ 𝓝 p) (hκ : κ ≤ 1/2) (hs : X.ε * K ≤ 1)
    {v : Pos} (hv : slip (Y.dock X j s i) p v = 0) :
    X.Cone s (fderiv ℝ (Y.bank s i) p v) := by
  rw [Strings.Cone, hy.outer_eq hp, ← hy.norm_ver h hj hK hp hκ hv]
  have b := hy.bounds s i (mem_of_mem_nhds hp)
  calc
    _ ≤ X.ε * (K * ‖v‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_of_opNorm_le _ b.derivative v) h.ε_pos.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) hs

theorem slip_longitudinal {p : Pos} (hp : X.patch ∈ 𝓝 p) (s : End) (i : ℤ) :
    slip (Y.dock X j s i) p (1,0) = dw (Y.w X j s i) p := by
  dsimp only [slip]
  rw [hy.d_pos h hj hK hp]
  simp [dw]

end Good
end Spindle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
