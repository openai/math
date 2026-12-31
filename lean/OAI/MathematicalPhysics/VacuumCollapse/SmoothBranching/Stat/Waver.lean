module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic

/-!
# Negligible perturbations of charts

We use this in comparing constructions at extremely close values of
the frequency parameter. On moderate sets of coordinate space the
coordinates and cutoffs change negligibly, and the physical map by
negligible compared with its natural length scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open D.Wave

variable [Freq]

/-! ### Negligible perturbations -/

namespace D.Wave.Twins

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y z w : Hy E} {a b c d : Hy ℝ} {n : ℕ}

theorem of_diff (hx : ‖x‖ ≲[poly] 1) (h : Tiny ‖x-y‖) : Twins x y :=
  ⟨hx, by simpa only [dist_eq_norm]⟩

theorem of_real (ha : a ≲[poly] 1) (h : Tiny (a-b)) : Twins a b := by
  apply of_diff <;> simp only [Real.norm_eq_abs] <;> fgrow [ha, h]

theorem tiny (h : Twins a b) : Tiny (a-b) := by
  have g := h.diff
  simp only [Real.norm_eq_abs] at g
  fgrow [g]

theorem val (h : Twins a b) : a ≲[poly] 1 := by
  have g := h.fst
  simp only [Real.norm_eq_abs] at g
  fgrow [g]

theorem neg (h : Twins x y) : Twins (-x) (-y) :=
  ⟨by simpa only [norm_neg] using h.fst, by simpa using h.near⟩

theorem sub (h : Twins x y) (g : Twins z w) : Twins (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Twins a b) (g : Twins c d) : Twins (a*c) (b*d) :=
  h.smul g

theorem inv (h : Twins a b) (ha : 1 ≲[poly] a) : Twins a⁻¹ b⁻¹ := by
  have hb : 1 ≲[poly] b := by fgrow [ha, h.tiny]
  refine of_real (by fgrow [ha]) <| ((h.symm.tiny.mul_left (show a⁻¹ ≲[poly] 1 by fgrow [ha])).mul_right
    (show b⁻¹ ≲[poly] 1 by fgrow [hb])).of_eq ?_
  filter_upwards [ha.nz (.of_forall one_ne_zero), hb.nz (.of_forall one_ne_zero)] with _ a b
  field_simp

theorem div (h : Twins a b) (g : Twins c d) (hc : 1 ≲[poly] c) :
    Twins (a/c) (b/d) := h.mul (g.inv hc)

theorem div_const (h : Twins a b) (c : ℝ) : Twins (a/c) (b/c) :=
  h.mul (.std c⁻¹)

theorem of_lip {f : E → F} {C : ℝ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * ‖x-y‖) (h : Twins x y) :
    Twins (f x) (f y) := by
  apply of_diff
  · have g : ‖f x - f 0‖ ≲ C * ‖x‖ :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (fun [_] => by simpa using hf x 0))
    simpa only [sub_add_cancel] using
      (show ‖f x - f 0 + f 0‖ ≲[poly] 1 by fgrow [g, h.fst, plusBound (f x-f 0) (f 0)])
  · exact (h.diff.mul_left (.const C)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (hf ..)))

theorem map_lip {f : E → F} {K} (hf : LipschitzWith K f) (h : Twins x y) :
    Twins (f x) (f y) :=
  h.of_lip (fun x y => by simpa only [dist_eq_norm] using hf.dist_le_mul x y)

theorem norm (h : Twins x y) : Twins ‖x‖ ‖y‖ := h.map_lip lipschitzWith_one_norm

protected theorem sp {x y : Hy (V (n+1))} (h : Twins x y) : Twins (sp x) (sp y) :=
  h.map (spCLM n)

protected theorem rad {x y : Hy (V n)} (h : Twins x y) : Twins (rad x) (rad y) :=
  h.of_lip (fun x y => by simpa using (abs_rad_sub_rad_le x y).trans (rad_le _))

theorem sum {α : Type} {f g : Hy (α → E)} (s : Finset α)
    (h : ∀ i, Twins (f i) (g i)) : Twins (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using std (0 : E)
  | insert i _ hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

section
variable [NormedSpace ℝ E] {ι κ : Type} [Fintype ι] [Fintype κ] {x y : Hy (ι → E)}

theorem pi (h : ∀ i, Twins (x i) (y i)) : Twins x y := by
  classical
  have e (f : ι → E) : ∑ i, Pi.single i (f i) = f := by
    ext
    simp [Finset.sum_apply, Pi.single_apply]
  simpa [ContinuousLinearMap.single_apply, e] using sum Finset.univ
    (fun i => (h i).map (ContinuousLinearMap.single ℝ (fun _ => E) i))

theorem matrix {x y : Hy (Matrix ι κ E)} (h : ∀ i j, Twins (x i j) (y i j)) : Twins x y :=
  pi (fun i => pi (h i))

theorem apply (h : Twins x y) (i : ι) : Twins (x i) (y i) :=
  h.map (ContinuousLinearMap.proj i)

end

protected theorem tx {x y : Hy (V n)} (ht : Twins a b) (h : Twins x y) :
    Twins (tx a x) (tx b y) :=
  pi (Fin.cases ht h.apply)

theorem transition (h : Twins a b) :
    Twins (Real.smoothTransition a) (Real.smoothTransition b) := by
  obtain ⟨K,hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc 0 1) isCompact_Icc
  have e (x : ℝ) : Real.smoothTransition x =
      Real.smoothTransition (Set.projIcc 0 1 zero_le_one x) := by
    rcases le_total x 0 with hx|hx
    · rw [Set.projIcc_of_le_left _ hx, Real.smoothTransition.zero_of_nonpos hx]
      simp
    rcases le_total 1 x with hx'|hx'
    · rw [Set.projIcc_of_right_le _ hx', Real.smoothTransition.one_of_one_le hx']
      simp
    · rw [Set.projIcc_of_mem _ ⟨hx,hx'⟩]
  exact (h.map_lip (hK.to_restrict.comp (.projIcc zero_le_one))).congr
    (.of_forall (e _)) (.of_forall (e _))

theorem shift {r s : ℝ} (h : Twins a b) (hrs : r < s)
    (ha : Ev (a ≤ r)) : Ev (b ≤ s) := by
  have p := sub_pos.mpr hrs
  have s : a-b ≺ s-r := by fgrow [h.tiny, p]
  have t := s.lt
  filter_upwards [t, ha] with _ e f
  rw [abs_of_pos p] at e
  linarith [(abs_lt.mp e).1]

theorem tanh (h : Twins a b) : Twins (Real.tanh a) (Real.tanh b) := by
  let c : Chart := ⟨10^6, 1, 0⟩
  have w : c.Works := ⟨le_rfl, le_rfl⟩
  exact h.of_lip (C := 1) (fun x y => by
    simpa [Chart.tau, c] using w.abs_tau_sub x y)

theorem cosh (h : Twins a b) : Twins (Real.cosh a / Real.cosh b) 1 := by
  have g (x y : ℝ) (p : |x-y| ≤ 1) :
      |Real.exp y - Real.exp x| ≤ 2 * |x-y| * Real.exp y := by
    rw [abs_sub_comm, show Real.exp x - Real.exp y =
      (Real.exp (x-y)-1)*Real.exp y by rw [Real.exp_sub]; field_simp,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.abs_exp_sub_one_le p) (Real.exp_pos _).le
  have hb : 1-Real.cosh a / Real.cosh b ≲ 2*|a-b| := .of_abs_le (by
    filter_upwards [h.tiny.strict.lt] with _ hx
    rw [abs_one] at hx
    have m := g (-a) (-b) (by rw [neg_sub_neg, abs_sub_comm]; exact hx.le)
    rw [neg_sub_neg, abs_sub_comm b a] at m
    rw [sub_div' (Real.cosh_pos b).ne', abs_div, abs_of_pos (Real.cosh_pos _)]
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * |a-b|), Real.cosh_eq, Real.cosh_eq]
    obtain ⟨u,v⟩ := abs_le.mp (g a b hx.le)
    obtain ⟨l,r⟩ := abs_le.mp m
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  exact (of_real (.refl _) (by fgrow [hb, h.tiny])).symm

theorem ratio {a b : Hy ℝ} (g : Twins a b) (ha : 1 ≲[poly] a) :
    Twins 1 (a/b) :=
  ((Twins.refl g.fst).div g ha).congr
    ((ha.nz (.of_forall one_ne_zero)).mono fun h => (div_self h).symm)
    (.of_forall rfl)

end D.Wave.Twins

/-! ### The chart -/

namespace Chart

structure Waver (c c' : Hy Chart) : Prop where
  works : Ev c.Works
  works' : Ev c'.Works
  b : Twins c.B c'.B
  d : Twins c.D c'.D

namespace Waver

variable {c c' : Hy Chart} {y y' : Hy (V 4)} {t t' : Hy ℝ}

theorem of_diffs [Later] (h : Valid c) (h' : Ev c'.Works)
    (hb : Tiny (c.B - c'.B)) (hd : Tiny (c.D - c'.D)) : Waver c c' :=
  ⟨h.works, h',
    .of_real (h.bSize.1.mono (sharp_le.trans subpow_le_poly)) hb,
    .of_real (h.dSub.1.mono subpow_le_poly) hd⟩

variable (h : Waver c c')
include h

theorem symm : Waver c' c := ⟨h.works', h.works, h.b.symm, h.d.symm⟩

theorem lower_b : 1 ≲[poly] c.B := .of_le (.of_forall zero_le_one)
  (h.works.mono fun w => le_trans (by norm_num) w.bLarge)

theorem lower_d : 1 ≲[poly] c.D := .of_le (.of_forall zero_le_one) (h.works.mono Works.dLarge)

theorem b_inv : Twins c.B⁻¹ c'.B⁻¹ := h.b.inv h.lower_b

theorem tau (ht : Twins t t') : Twins (c.tau t) (c'.tau t') := (h.d.mul ht).tanh

theorem damp (ht : Twins t t') : Twins (c.damp t) (c'.damp t') := by
  have g : Twins (c.damp t) (c.damp t) := .refl (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (fun [_] => by simpa [abs_of_pos (c.damp_pos t)] using c.damp_le_one t)))
  simpa [Chart.damp, ← mul_div_assoc, (Real.cosh_pos _).ne'] using g.mul (h.d.mul ht).cosh.symm

theorem base (hy : Twins y y') : Twins (c.base y) (c'.base y') :=
  (h.tau (hy.apply _)).tx (h.b.smul hy.sp)

theorem rho (hy : Twins y y') : Twins (c.rho y) (c'.rho y') := (h.base hy).rad

theorem r (ht : Twins t t') (j : Hy ℤ) : Twins (c.R j t / c'.R j t') 1 := by
  refine (h.d.mul ht).cosh.congr (.of_forall (fun [_] => ?_)) (.of_forall rfl)
  exact mul_div_mul_left _ _ (by positivity : (2:ℝ)^j ≠ 0)

theorem phys (hy : Twins y y') (j : Hy ℤ) :
    Tiny (‖c.phys j y - c'.phys j y'‖ / c.R j (y 0)) := by
  have g := (h.symm.r (hy.symm.apply 0) j).symm.smul (h.base hy)
  refine g.diff.of_eq (.of_forall (fun [_] => ?_))
  rw [div_eq_inv_mul, div_eq_inv_mul]
  rw [← norm_smul_of_nonneg (inv_pos.mpr (c.R_pos ..)).le, c.phys_eq, c'.phys_eq,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ (c.R_pos ..).ne']

theorem J (hy : Twins y y') : Twins (c.J y) (c'.J y') := by
  apply Twins.pi
  refine Fin.cases ?_ ?_
  · simp only [J_zero]
    exact (Twins.std _).tx ((h.tau (hy.apply _)).neg.smul hy.sp)
  intro i
  simp only [J_succ]
  exact (Twins.std _).tx (h.b_inv.map (ContinuousLinearMap.single ℝ (fun _ => ℝ) i))

theorem cut (hy : Twins y y') (a b : ℝ) : Twins (c.cut a b y) (c'.cut a b y') := by
  have t := (Twins.std 10).mul (hy.apply 0)
  have s := Twins.std (1+b)
  have r := h.rho hy
  exact (((((s.sub t).div_const _).transition.mul ((s.add t).div_const _).transition).mul
    (((h.b.mul r).sub (.std _)).div_const _).transition).mul
    ((s.sub (((Twins.std 16).mul r).mul h.b_inv)).div_const _).transition)

theorem zone (hy : Twins y y') {w w' : ℝ} (hw : w < w') (hz : Ev (y ∈ c.zone w)) :
    Ev (y' ∈ c'.zone w') := by
  have g (c : Chart) (hc : c.Works) (w : ℝ) (z : V 4) : z ∈ c.zone w ↔
      10 * ‖z 0‖ - 1 ≤ w ∧ 2 - c.rho z * c.B ≤ w ∧ c.rho z / c.B * 16 - 1 ≤ w := by
    simp only [Chart.zone, Set.mem_ofPred, Real.norm_eq_abs, sub_le_iff_le_add,
      div_mul_eq_mul_div, div_le_iff₀ hc.bPos, le_div_iff₀ (by norm_num : (0:ℝ)<10),
      le_div_iff₀ (by norm_num : (0:ℝ)<16)]
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have t := (h.works.and hz).mono fun ⟨a,b⟩ => (g _ a _ _).mp b
  have r := h.rho hy
  have e := (((Twins.std 10).mul (hy.apply 0).norm).sub (.std _)).shift hw (t.mono And.left)
  have f := ((Twins.std 2).sub (r.mul h.b)).shift hw (t.mono fun x => x.2.1)
  have k := (((r.div h.b h.lower_b).mul (.std 16)).sub (.std _)).shift hw (t.mono fun x => x.2.2)
  filter_upwards [h.works', e, f, k] with _ c e f k
  exact (g _ c _ _).mpr ⟨e,f,k⟩

theorem coords {j : Hy ℤ} {x : Hy (V 4)} (hy : ‖c.coords j x‖ ≲[poly] 1) :
    Twins (c.coords j x) (c'.coords j x) := by
  have t := Twins.refl hy
  refine (((h.d.ratio h.lower_d).mul (t.apply 0)).tx
    ((h.b.ratio h.lower_b).smul t.sp)).congr (.of_forall (fun [_] => by simp)) ?_
  filter_upwards [h.works, h.works'] with _ w w'
  conv_lhs => rw [← show tx (c'.coords j x 0) (sp (c'.coords j x)) = c'.coords j x by simp]
  simp only [coords_sp, coords_time, smul_smul, R]
  simp only [mul_div_cancel₀ _ w.dPos.ne', mul_div_cancel₀ _ w'.dPos.ne']
  congr 1
  · field_simp [w.dPos.ne', w'.dPos.ne']
  · congr 1
    field_simp [w.bPos.ne', w'.bPos.ne']

end Waver
end Chart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
