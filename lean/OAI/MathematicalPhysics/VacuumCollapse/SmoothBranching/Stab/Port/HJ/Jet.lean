module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Move
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Ray jets and transport along them

* Segment: joint jets for nonlinear and linear ODE germs on a leg.
* White: full jets in the ordinary region.
* Hop: ray jets on a short leg under anisotropic scaling. Transfer estimates
  to endpoint; gain lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Set Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget}

namespace Segment

private lemma exp_const {x : Hy ℝ} (h : x ≲ 1) : Real.exp x ≲ 1 := by
  obtain ⟨C, _, h⟩ := h
  refine .of_at (Real.exp C) (h.mono fun hi => ?_)
  rw [abs_one, mul_one] at *
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans hi)

section
variable {x : Hy E} {Y : Hy (E → ℝ → F)} {H : Hy (E × ℝ × F → F)}

/-- See Move.zoom_param; here just ordinary orders and without recentering. -/
private lemma unit [CompleteSpace E] [CompleteSpace F]
    (h : Ev (∀ᶠ y in 𝓝 x,
      ∀ u ∈ Icc 0 1, HasDerivAt (Y y) (H (y, u, Y y u)) u))
    (hH : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 1) → AllJetAt b 1 H (x, u, Y x u))
    (hd : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 1) →
      ‖fderiv ℝ (fun z => H (x, u, z)) (Y x u)‖ ≲ 1)
    (hi : AllJetAt b 1 (fun y => Y y 0) x)
    (hv : ‖Y x 1‖ ≲[b] 1) :
    AllJetAt b 1 (fun y => Y y 1) x := by
  intro k
  have hj : ZoomAt b (k+1) 1 (fun y => Y y 1 - Y x 1) x :=
    Move.zoom_param (i := fun y => Y y 0) (.of_forall (by omega)) (.const (k+1))
      (h.mono fun hy => hy.mono fun _ hx => ⟨rfl, hx⟩)
      (fun u hu => .of_jet (hH u hu (k+1)))
      (.of_jet ((hi (k+1)).sub (.const hi.val)))
      (fun u hu => b.of_bound (exp_const (hd u hu)))
  have hj' := (ZoomAt.one_iff.mp hj).add (.const hv)
  simp only [sub_add_cancel] at hj'
  exact hj'.of_le (.of_forall (by omega))
end

private lemma affine {t u : ℝ} (ht : 0 ≤ t) (hu : u ∈ Icc (0 : ℝ) 1) :
    t*u ∈ Icc 0 t := ⟨mul_nonneg ht hu.1, mul_le_of_le_one_right ht hu.2⟩

def Solves (X : ℝ × E → F) (H : (ℝ × E) × F → F) (z : ℝ × E) : Prop :=
  HasDerivAt (fun s => X (s, z.2)) (H (z, X z)) z.1

omit [NormedSpace ℝ E] in
private lemma germ {X : ℝ × E → F} {H : (ℝ × E) × F → F} {x : E} {t : ℝ}
    (ht : 0 ≤ t) (hg : ∀ s ∈ Icc 0 t, ∀ᶠ z in 𝓝 (s, x), Solves X H z) :
    ∀ᶠ y in 𝓝 (t, x), ∀ u ∈ Icc 0 1,
      HasDerivAt (fun v => X (y.1*v, y.2)) (y.1 • H ((y.1*u, y.2), X (y.1*u, y.2))) u := by
  rw [← uIcc_of_le (zero_le_one' ℝ)]
  refine Evolution.eventually_uIcc tendsto_const_nhds tendsto_const_nhds (fun u hu => ?_)
  rw [uIcc_of_le zero_le_one] at hu
  have hc : Tendsto (fun z => (z.1.1*z.2, z.1.2)) (𝓝 (t, x) ×ˢ 𝓝 u) (𝓝 (t*u, x)) :=
    ((continuousAt_fst.tendsto.comp tendsto_fst).mul tendsto_snd).prodMk_nhds
      (continuousAt_snd.tendsto.comp tendsto_fst)
  filter_upwards [hc.eventually (hg _ (affine ht hu))] with z hz
  unfold Solves at hz
  apply hz.scomp (h := fun v => z.1.1*v)
  simpa using (hasDerivAt_id' z.2).const_mul z.1.1

variable {x : Hy E} {t : Hy ℝ} {X : Hy (ℝ × E → F)} {H : Hy ((ℝ × E) × F → F)}

private lemma joint [CompleteSpace E] [CompleteSpace F]
    (ht : Ev (0 ≤ t)) (ht' : t ≲ 1) (hx : ‖x‖ ≲ 1)
    (he : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → Ev (∀ᶠ z in 𝓝 (s, x), Solves X H z))
    (hH : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → AllJetAt b 1 H ((s, x), X (s, x)))
    (hd : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) →
      ‖fderiv ℝ (fun z => H ((s, x), z)) (X (s, x))‖ ≲ 1)
    (hi : AllJetAt b 1 (fun y => X (0, y)) x)
    (hv : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ‖X (s, x)‖ ≲[b] 1) :
    AllJetAt b 1 X (t, x) := by
  let Y : Hy (ℝ × E → ℝ → F) := fun y u => X (y.1*u, y.2)
  let H' : Hy ((ℝ × E) × ℝ × F → F) := fun z => z.1.1 • H ((z.1.1*z.2.1, z.1.2), z.2.2)
  have hx' : ‖(t, x)‖ ≲[b] 1 := (b.of_bound ht'.abs).max (b.of_bound hx)
  suffices hj : AllJetAt b 1 (fun y => Y y 1) (t, x) from by simpa [Y] using hj
  apply unit (H := H')
  · have hg : Ev (∀ s ∈ Icc 0 t, ∀ᶠ z in 𝓝 (s, x), Solves X H z) :=
      ev_forall.mpr fun s => ev_imp.mpr (he s)
    exact (ht.and hg).mono fun h => germ h.1 h.2
  · intro u hu
    have hu' : Ev (t*u ∈ Icc 0 t) := (ht.and hu).mono fun h => affine h.1 h.2
    have hu'' : u ≲[b] 1 := .of_le (hu.mono fun h => h.1) (hu.mono fun h => h.2)
    have hb : ‖((t, x), u, Y (t, x) u)‖ ≲[b] 1 := hx'.max (hu''.abs.max (hv _ hu'))
    have j := AllJetAt.id hb
    have jm := j.fst.fst.mul j.snd.fst
    simp only [mul_one] at jm
    have jh := ((jm.prodMk j.fst.snd).prodMk j.snd.snd).comp_left (hH _ hu')
    simpa only [mul_one] using j.fst.fst.smul jh
  · intro u hu
    change ‖fderiv ℝ (t • (fun z => H ((t*u, x), z))) (X (t*u, x))‖ ≲ 1
    simp only [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    simpa only [mul_one] using ht'.abs.mul (hd _ ((ht.and hu).mono fun h => affine h.1 h.2))
  · simp only [Y, mul_zero]
    exact (AllJetAt.id hx').snd.comp_left hi
  · simpa only [Y, mul_one] using hv t (ht.mono fun h => ⟨h, le_rfl⟩)

omit [NormedSpace ℝ E] in
lemma bound {s : Hy ℝ} (ht' : t ≲ 1) (hx : ‖x‖ ≲ 1) (hs : Ev (s ∈ Icc 0 t)) :
    ‖(s, x)‖ ≲[b] 1 :=
  have h : s ≲ 1 :=
    (Bound.of_le (hs.mono fun h => h.1) (hs.mono fun h => h.2)).trans ht'
  (b.of_bound h.abs).max (b.of_bound hx)

/-- Nonlinear segment with a priori bounded trajectory. -/
lemma jet [CompleteSpace E] [CompleteSpace F]
    (ht : Ev (0 ≤ t)) (ht' : t ≲ 1) (hx : ‖x‖ ≲ 1)
    (he : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → Ev (∀ᶠ z in 𝓝 (s, x), Solves X H z))
    (hH : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → AllJetAt .base 1 H ((s, x), X (s, x)))
    (hi : AllJetAt .base 1 (fun y => X (0, y)) x)
    (hv : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → ‖X (s, x)‖ ≲ 1) :
    AllJetAt .base 1 X (t, x) := by
  refine joint ht ht' hx he hH ?_ hi (fun s hs => Budget.bound_base.mpr (hv s hs))
  intro s hs
  have j := (AllJetAt.const (c := (s, x)) (bound ht' hx hs)).prodMk
    (.id (Budget.bound_base.mpr (hv s hs)))
  exact Budget.bound_base.mp (j.comp_left (hH _ hs)).fderiv.val

private lemma gron {M : ℝ → F →L[ℝ] F} {f X : ℝ → F} {t ε K s : ℝ}
    (he : ∀ u ∈ Icc 0 t, HasDerivAt X (M u (X u) + f u) u)
    (hf : ∀ u ∈ Icc 0 t, ‖f u‖ ≤ ε)
    (hM : ∀ u ∈ Icc 0 t, ‖M u‖ ≤ K) (hK : 0 < K) (hs : s ∈ Icc 0 t) :
    ‖X s‖ ≤ (‖X 0‖ + ε) * Real.exp ((K+1)*s) := by
  have hε := (norm_nonneg _).trans (hf s hs)
  refine le_trans (norm_le_gronwallBound_of_norm_deriv_right_le (K := K+1) (ε := ε)
    (f' := fun u => M u (X u) + f u)
    (fun u hu => (he u hu).continuousAt.continuousWithinAt)
    (fun u hu => (he u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    le_rfl ?_ s hs) ?_
  · rintro u hu
    have hu := Ico_subset_Icc_self hu
    refine (norm_add_le ..).trans (add_le_add ((M u).le_opNorm _ |>.trans ?_) (hf u hu))
    exact mul_le_mul_of_nonneg_right ((hM u hu).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)
  · rw [gronwallBound, ite_eq_right (show K+1 ≠ 0 by positivity), sub_zero, add_mul _ ε]
    refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ zero_le_one) (show 0 ≤ ε/(K+1) by positivity)) ?_)
    exact mul_le_mul_of_nonneg_right (div_le_self hε (le_add_of_nonneg_left hK.le))
      (Real.exp_pos _).le

private lemma gron_bound {M : Hy (ℝ → F →L[ℝ] F)} {f X : Hy (ℝ → F)}
    (ht : t ≲ 1)
    (he : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 t) → Ev (HasDerivAt X (M u (X u) + f u) u))
    (hf : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 t) → ‖f u‖ ≲[b] 1)
    (hM : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 t) → ‖M u‖ ≲[.base] 1)
    (hi : ‖X 0‖ ≲[b] 1) (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 t)) : ‖X s‖ ≲[b] 1 := by
  obtain ⟨ε, hε, _, hf⟩ := b.uniform (· ∈ Icc 0 t) (fun u => ‖f u‖) (fun _ => 1) hf
  obtain ⟨K, hK, hp, hM⟩ := Budget.base.uniform (· ∈ Icc 0 t) (fun u => ‖M u‖) (fun _ => 1) hM
  simp only [abs_norm, abs_one, mul_one] at hf hM
  have hs' : s ≲ 1 :=
    (Bound.of_le (hs.mono fun h => h.1) (hs.mono fun h => h.2)).trans ht
  have hK' : K ≲ 1 := Budget.bound_base.mp (Budget.base.bound_one.mpr hK)
  have hg : Real.exp ((K+1)*s) ≲ 1 :=
    exp_const (by simpa using (hK'.add .rfl).mul hs')
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((hi.add (b.bound_one.mpr hε)).mul_right (b.of_bound hg))
  have he : Ev (∀ u ∈ Icc 0 t, HasDerivAt X (M u (X u) + f u) u) :=
    ev_forall.mpr fun u => ev_imp.mpr (he u)
  filter_upwards [he, hf, hM, hp, hs] with _ he hf hM hp hs
  exact gron he hf hM hp hs

variable {M : Hy (ℝ × E → F →L[ℝ] F)} {f : Hy (ℝ × E → F)}

private lemma linear_unit [CompleteSpace E] [CompleteSpace F]
    (ht : Ev (0 ≤ t)) (ht' : t ≲ 1) (hx : ‖x‖ ≲ 1)
    (he : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) →
      Ev (∀ᶠ z in 𝓝 (s, x), Solves X (fun w => M w.1 w.2 + f w.1) z))
    (hf : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → AllJetAt b 1 f (s, x))
    (hM : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → AllJetAt .base 1 M (s, x))
    (hi : AllJetAt b 1 (fun y => X (0, y)) x) :
    AllJetAt b 1 X (t, x) := by
  have hv := gron_bound (M := fun s => M (s, x)) (X := fun s => X (s, x))
    (f := fun s => f (s, x)) ht'
    (fun s hs => (he s hs).mono fun h => h.self_of_nhds)
    (fun s hs => (hf s hs).val) (fun s hs => (hM s hs).val) hi.val
  refine joint ht ht' hx he ?_ ?_ hi hv
  · intro s hs
    have hb : ‖((s, x), X (s, x))‖ ≲[b] 1 := (bound ht' hx hs).max (hv s hs)
    have j := AllJetAt.id hb
    refine .add ?_ (j.fst.comp_left (hf _ hs))
    simpa only [mul_one] using (j.fst.comp_left ((hM _ hs).mono_budget b.base_le)).clm_apply j.snd
  · intro s hs
    simpa using Budget.bound_base.mp (hM _ hs).val

variable {r : Hy ℝ}

private lemma normalize (hr : Ev (0 < r)) {X : Hy (E → F)} (hj : AllJetAt b r X x) :
    AllJetAt b 1 (fun y => r⁻¹ • X y) x :=
  (hj.const_smul .rfl).mono (.of_ev_eq (hr.mono fun h => inv_mul_cancel₀ h.ne'))

/-- Linear transport at possibly tiny or large scale. -/
lemma linear [CompleteSpace E] [CompleteSpace F]
    (ht : Ev (0 ≤ t)) (ht' : t ≲ 1) (hx : ‖x‖ ≲ 1) (hr : Ev (0 < r))
    (he : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) →
      Ev (∀ᶠ z in 𝓝 (s, x), Solves X (fun w => M w.1 w.2 + f w.1) z))
    (hf : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → AllJetAt b r f (s, x))
    (hM : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 t) → AllJetAt .base 1 M (s, x))
    (hi : AllJetAt b r (fun y => X (0, y)) x) :
    AllJetAt b r X (t, x) := by
  have hj : AllJetAt b 1 (fun z => r⁻¹ • X z) (t, x) := by
    refine linear_unit (f := fun z => r⁻¹ • f z) ht ht' hx ?_
      (fun s hs => normalize hr (hf s hs)) hM (normalize hr hi)
    intro s hs
    refine (he s hs).mono fun h => h.mono fun z hz => ?_
    simp only [Solves, map_smul, ← smul_add]
    exact HasDerivAt.const_smul _ hz
  have hg := hj.const_smul (.refl r)
  simp only [mul_one] at hg
  exact hg.congr (hr.mono fun h => Eventually.of_forall fun _ =>
    (smul_inv_smul₀ h.ne' _).symm)

end Segment

section Inverse
open SmoothBranching.Extensions
variable [CompleteSpace E] [CompleteSpace F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma residual {f : E → F} {x : E} (h : ContDiffAt ℝ 1 f x) :
    fderiv ℝ f x = fderiv ℝ (fun z : F × E => f z.2 - z.1) (f x, x) ∘L
      ContinuousLinearMap.inr ℝ F E := by
  erw [((h.differentiableAt_one.hasFDerivAt.comp (f := Prod.snd) (f x, x) hasFDerivAt_snd).fun_sub
    hasFDerivAt_fst).fderiv]
  ext
  simp

lemma jet_descend {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E} {r : Hy ℝ}
    (hx : ‖x‖ ≲ 1)
    (hj : AllJetAt .base 1 f x) (hd : UnitOn .base (fderiv ℝ f x))
    (hg : AllJetAt b r (fun y => g (f y)) x) :
    AllJetAt b r g (f x) := by
  have hc : Ev (ContDiffAt ℝ 1 f x) := (hj 1).cd
  have he : Ev (∃ h : F → E, ContinuousAt h (f x) ∧ h (f x) = x ∧
      ∀ᶠ z in 𝓝 (f x), f (h z) = z) := by
    filter_upwards [hc, hd.isInvertible] with _ hc hd
    obtain ⟨_, h, ht, _, hl, _, hr⟩ := TendsCAt.exists_inverse (l := pure ()) hc.tendsCAt le_rfl hd
    exact ⟨h, ht.contDiffAt.continuousAt, hl.self_of_nhds, hr⟩
  obtain ⟨h, he⟩ := ev_exists.mp he
  have eq : Ev (x = h (f x)) := he.mono fun hi => hi.2.1.symm
  have jh : AllJetAt .base 1 h (f x) := by
    have hx := Budget.bound_base.mpr hx
    have hx' : ‖h (f x)‖ ≲[.base] 1 :=
      .trans (.of_ev_eq (eq.mono fun hi => congrArg _ hi.symm)) hx
    have hz : ‖(f x, h (f x))‖ ≲[.base] 1 := hj.val.max hx'
    have j := AllJetAt.id hz
    have jr := (j.snd.comp_left (hj.congr_point eq)).sub j.fst
    intro k
    have jk := (jr (k+1)).implicit (by omega)
      (hd.congr ((eq.and hc).mono fun hi => by rw [← hi.1]; exact residual hi.2))
      (he.mono fun hi => hi.1)
      (he.mono fun hi => hi.2.2.mono fun _ hi => sub_eq_zero.mpr hi)
    have jk := jk.add (.const hx')
    simp only [sub_add_cancel] at jk
    exact jk.of_le (.of_forall (by omega))
  exact ((jh.mono_budget b.base_le).comp_left (hg.congr_point eq)).congr
    (he.mono fun hi => hi.2.2.mono fun _ hi => congrArg _ hi.symm)
end Inverse

/-! ### Hamilton rays -/

local notation "J" => AllJetAt Budget.base 1

variable {r : Hy ℝ}

section
variable {x : Hy E}

lemma j_tx {s : Hy (E → ℝ)} {z : Hy (E → V 4)}
    (hs : AllJetAt b r s x) (hz : AllJetAt b r z x) :
    AllJetAt b r (fun y => tx (s y) (z y)) x :=
  (hs.prodMk hz).map (txCLE 4).toContinuousLinearMap

lemma j_smul {f : Hy (E → F)} (hf : AllJetAt b r f x) {c : Hy ℝ} (hc : c ≲ 1) :
    AllJetAt b r (fun y => c • f y) x := by
  simpa only [one_mul] using hf.const_smul (b.of_bound hc)

lemma j_mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (hf : J f x) (hg : AllJetAt b r g x) :
    AllJetAt b r (fun y => f y * g y) x := by
  simpa only [one_mul] using (hf.mono_budget b.base_le).mul hg

lemma j_mv {m : Hy (E → Mat 4 4)} {v : Hy (E → V 4)}
    (hm : J m x) (hv : AllJetAt b r v x) :
    AllJetAt b r (fun y => m y *ᵥ v y) x := by
  simpa only [one_mul, mulVecB_apply] using (hm.mono_budget b.base_le).bilinear mulVecB hv

lemma j_dot {u v : Hy (E → V 4)}
    (hu : J u x) (hv : AllJetAt b r v x) :
    AllJetAt b r (fun y => u y ⬝ᵥ v y) x := by
  simpa only [one_mul, dotProductB_apply] using (hu.mono_budget b.base_le).bilinear dotProductB hv

variable {z : Hy (E → State)} {A : Hy Principal} {σ : Hy ℝ}

lemma j_H (hs : σ ≲ 1) (hz : J z x) (ha : J A (z x).1) :
    J (fun y => H A σ (z y)) x :=
  j_smul (j_dot hz.snd (j_mv (hz.fst.comp_left ha) hz.snd)) hs

lemma j_rhs_aux (hs : σ ≲ 1) (hp : J (fun y => (z y).2) x)
    (ha : J (fun y => A (z y).1) x)
    (hd : ∀ i : Fin 4, J (fun y => pd i A (z y).1) x) :
    J (fun y => rhs A σ (z y)) x := by
  unfold rhs
  refine .prodMk (j_smul (j_mv ha hp) ?_) (j_smul (.pi (fun i =>
    j_dot hp (j_mv (hd i) hp))) hs.neg)
  simpa using (Bound.const 2).mul hs

lemma j_rhs (hs : σ ≲ 1) (hz : J z x) (ha : J A (z x).1) :
    J (fun y => rhs A σ (z y)) x :=
  j_rhs_aux hs hz.snd (hz.fst.comp_left ha) (fun i => hz.fst.comp_left (ha.pd i))

end

namespace Sheet
variable {S : Hy Sheet} {l : Hy Label} {s : Hy ℝ}

/-- Low regularity, plus launch jets. Used throughout. -/
structure Clean (S : Hy Sheet) (l : Hy Label) : Prop where
  valid : Ev (S.Valid l)
  dz : ‖fderiv ℝ S.Z l‖ ≲ 1
  unit : UnitOn .base (fderiv ℝ S.Z l)
  nn : Ev (0 ≤ l.1)
  time : l.1 ≲ 1
  label : ‖l.2‖ ≲ 1
  state : ‖S.orbit l‖ ≲ 1
  σ : S.σ ≲ 1
  launch : J S.ξ l.2

lemma Clean.bound (h : Clean S l) : ‖l‖ ≲ 1 :=
  Budget.bound_base.mp ((Budget.bound_base.mpr h.time.abs).max (Budget.bound_base.mpr h.label))

lemma Clean.init (h : Clean S l) : J S.init l.2 :=
  (AllJetAt.id (Budget.bound_base.mpr h.label)).prodMk (.pi fun i => h.launch.pd i)

def Earlier (l : Hy Label) (s : Hy ℝ) : Prop := Ev (s ∈ Icc 0 l.1)

lemma Earlier.trans {u : Hy ℝ} (h : Earlier l s) (hu : Earlier (s, l.2) u) : Earlier l u :=
  (Ev.and h hu).mono fun hi => ⟨hi.2.1, hi.2.2.trans hi.1.2⟩

lemma Clean.self (h : Clean S l) : Earlier l l.1 := h.nn.mono fun hi => ⟨hi, le_rfl⟩
lemma Clean.zero (h : Clean S l) : Earlier l 0 := h.nn.mono fun hi => ⟨le_rfl, hi⟩

lemma Earlier.mem (h : Earlier l s) : Ev (s ∈ uIcc 0 l.1) :=
  Eventually.mono h fun _ hi => Icc_subset_uIcc hi

lemma ev_back {P : Hy (Label → Prop)} (hn : Ev (0 ≤ l.1))
    (h : ∀ s : Hy ℝ, Earlier l s → Ev (P (s, l.2))) : Ev (Back l P) :=
  ev_forall.mpr fun s => ev_imp.mpr fun hs => h s
    ((hn.and hs).mono fun hi => uIcc_of_le hi.1 ▸ hi.2)

/-- Full jets along a leg, e.g. on the whole under side. -/
structure White (S : Hy Sheet) (l : Hy Label) : Prop extends Clean S l where
  clean (s : Hy ℝ) : Earlier l s → Clean S (s, l.2)
  coef (s : Hy ℝ) : Earlier l s → J S.A (S.orbit (s, l.2)).1

namespace White
variable (h : White S l)
include h

lemma sub (hs : Earlier l s) : White S (s, l.2) :=
  ⟨h.clean s hs, fun u hu => h.clean u (hs.trans hu), fun u hu => h.coef u (hs.trans hu)⟩

lemma orbit : J S.orbit l := by
  refine Segment.jet (H := fun w => rhs S.A S.σ w.2) h.nn h.time h.label ?_ ?_ ?_
    (fun s hs => (h.clean s hs).state)
  · exact fun s hs => (h.clean s hs).valid.mono fun hi =>
      hi.near.mono fun _ hv => hv.run.deriv
  · intro s hs
    have hb : ‖((s, l.2), S.orbit (s, l.2))‖ ≲[.base] 1 :=
      (Budget.bound_base.mpr (h.clean s hs).bound).max (Budget.bound_base.mpr (h.clean s hs).state)
    exact j_rhs h.σ (AllJetAt.id hb).snd (h.coef s hs)
  · simp only [orbit_zero]
    exact h.init

lemma id : J (fun y => y) l := .id (Budget.bound_base.mpr h.bound)

lemma Z : J S.Z l := j_tx h.id.fst h.orbit.fst

lemma G : J S.G (S.Z l) :=
  jet_descend h.bound h.Z h.unit (h.id.congr (h.valid.mono fun hi => hi.left))

lemma comp {f : Hy (Label → E)} (hf : AllJetAt b r f l) :
    AllJetAt b r (fun z => f (S.G z)) (S.Z l) :=
  (h.G.mono_budget b.base_le).comp_left (hf.congr_point (h.valid.mono fun hi => hi.GZ.symm))

lemma p : J S.p (S.Z l) := h.comp h.orbit.snd

lemma charge : J S.charge l.2 :=
  j_H h.σ h.init (by simpa only [orbit_zero] using h.coef 0 h.zero)

lemma action : J S.action l :=
  (h.id.snd.comp_left h.launch).add (j_mul h.id.fst (h.id.snd.comp_left h.charge))

lemma φ : J S.φ (S.Z l) := h.comp h.action

lemma transport [CompleteSpace E] {L : Hy (Load E)}
    (hal : Ev (L.Along S l)) (hr : Ev (0 < r))
    (hc : AllJetAt b r L.c l.2)
    (hf : ∀ s : Hy ℝ, Earlier l s → AllJetAt b r L.F (S.Z (s, l.2)))
    (hm : ∀ s : Hy ℝ, Earlier l s → J L.M (S.Z (s, l.2))) :
    AllJetAt b r (L.f S) (S.Z l) := by
  refine h.comp (Segment.linear (X := L.w S) (f := fun k => L.F (S.Z k))
    (M := fun k => L.M (S.Z k)) h.nn h.time h.label hr ?_ ?_ ?_ ?_)
  · intro s hs
    exact (hal.and (Earlier.mem hs)).mono fun hi =>
      (hi.1.sub s hi.2).near.mono fun _ hv => hv.deriv
  · exact fun s hs => ((h.sub hs).Z.mono_budget b.base_le).comp_left (hf s hs)
  · exact fun s hs => (h.sub hs).Z.comp_left (hm s hs)
  · simpa only [Load.w_zero] using hc
end White
end Sheet

/-! ### Conjugated inverse bound -/

section Unit

omit [NormedSpace ℝ E] in
lemma near_bound {x : Hy E} {a : E} (h : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, _, h⟩ := h.bounded
  exact .of_at C (h.mono fun hi => by simpa using hi.le)

omit [NormedSpace ℝ E] in
lemma near_of_bound [ProperSpace E] {x : Hy E} (h : ‖x‖ ≲ 1) :
    ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, _, h⟩ := h
  exact exists_near_of_norm_le (C := C) (by simpa using h)

private lemma det_comp (a b : E →L[ℝ] E) : (a ∘L b).det = a.det * b.det :=
  LinearMap.det_comp _ _

private lemma unit_det [FiniteDimensional ℝ E] {A B : Hy (E →L[ℝ] E)}
    (hu : UnitOn .base A) (he : Ev (B.det = A.det)) (hb : ‖B‖ ≲[.base] 1) :
    UnitOn .base B := by
  obtain ⟨b, hb⟩ := near_of_bound (Budget.bound_base.mp hb)
  obtain ⟨c, hc⟩ := near_of_bound (Budget.bound_base.mp hu.bound)
  have h : Near (𝓝 (b.det * c.det)) (B.det * A.inverse.det) :=
    (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hb.tendsto).mul
      (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hc.tendsto)
  have h1 : b.det * c.det = 1 := by
    refine (h.congr (y := 1) ?_).unique (.const _)
    filter_upwards [he, hu.isInvertible] with _ he hi
    rw [he, ← det_comp, hi.self_comp_inverse]
    exact LinearMap.det_id
  exact UnitOn.of_near
    ⟨(LinearMap.equivOfDetNeZero _ (left_ne_zero_of_mul_eq_one h1)).toContinuousLinearEquiv,
      rfl⟩ hb

lemma Sheet.Clean.unitG {S : Hy Sheet} {l : Hy Label} (h : Clean S l) :
    UnitOn .base (fderiv ℝ S.G (S.Z l)) := by
  have hi := h.unit.isInvertible
  have hu : UnitOn .base (fderiv ℝ S.Z l).inverse := ⟨hi.mono fun h => h.inverse,
    .trans (.of_ev_eq (hi.mono fun h => congrArg _ h.inverse_inverse))
      (Budget.bound_base.mpr h.dz)⟩
  apply hu.congr
  filter_upwards [hi, h.valid] with _ hi hv
  have e := (hv.cd.differentiableAt_one.hasFDerivAt.comp l
    hv.cdZ.differentiableAt_one.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hv.left)
  calc
    _ = ContinuousLinearMap.id ℝ Label ∘L (fderiv ℝ S.Z l).inverse := rfl
    _ = _ := by rw [← e, ContinuousLinearMap.comp_assoc, hi.self_comp_inverse]; rfl
end Unit

/-! ### Anisotropic hop

Follow a short segment starting in the low region, of length comparable to
band depth. We must get jets in *all* directions scaled by prescribed
lengths, including the time direction, possibly long.

So we vary the starting point in full spacetime and use a *fixed* length
segment. In the scaled coordinates, we bound joint jets in the segment
parameter and starting point via Hamilton's equations themselves. Note the
endpoint derivative is just a conjugated shift derivative, hence has
determinant bounded below.
-/

structure Hop where
  S : Sheet
  l : Label
  δ : ℝ
  L : V 5

namespace Hop
open Sheet

variable (h : Hop)

def addend (u : ℝ) : Label := (h.δ*u, 0)
def row (u : ℝ) := h.l + h.addend u
def center (u : ℝ) := h.S.Z (h.row u)
def zoom (y : V 5) := h.center 0 + h.L * y
def index (w : ℝ × V 5) := h.S.G (h.zoom w.2) + h.addend w.1
def path (w : ℝ × V 5) := h.S.Z (h.index w)
def B (w : ℝ × V 5) := h.L⁻¹ * (h.path w - h.center 0)
def X (w : ℝ × V 5) := (h.B w, h.S.p (h.path w))

@[simp] lemma addend_zero : h.addend 0 = 0 := by simp [addend]
@[simp] lemma row_zero : h.row 0 = h.l := by simp [row]
@[simp] lemma zoom_zero : h.zoom 0 = h.center 0 := by simp [zoom]

variable {h}
lemma index_zero (hv : h.S.Valid h.l) (u : ℝ) :
    h.index (u, 0) = h.row u := by simp only [index, zoom_zero, center, row_zero, hv.GZ]; rfl

lemma path_zero (hv : h.S.Valid h.l) (u : ℝ) :
    h.path (u, 0) = h.center u := congrArg _ (index_zero hv u)

lemma initial (hv : h.S.Valid h.l) :
    ∀ᶠ y in 𝓝 0, h.path (0, y) = h.zoom y := by
  have hz : ContinuousAt h.zoom 0 := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have ht := hz.tendsto
  rw [zoom_zero, center, row_zero] at ht
  simpa only [path, index, addend_zero, add_zero] using ht.eventually hv.right

variable {u : ℝ} {w : ℝ × V 5}

lemma eventually {P : V 5 → Prop} (hv : h.S.Valid h.l) (hr : h.S.Valid (h.row u))
    (hp : ∀ᶠ z in 𝓝 (h.center u), P z) :
    ∀ᶠ y in 𝓝 (u, 0), h.S.Valid (h.index y) ∧ P (h.path y) := by
  have hc : ContinuousAt h.index (u, 0) := by
    refine .add (ContinuousAt.comp (g := h.S.G) (f := fun y : ℝ × V 5 => h.zoom y.2) ?_
        (continuousAt_const.add (continuousAt_const.mul continuousAt_snd)))
      ((continuousAt_const.mul continuousAt_fst).prodMk_nhds continuousAt_const)
    simp only [zoom_zero, center, row_zero]
    exact hv.cd.continuousAt
  have ht := hc.tendsto
  rw [index_zero hv] at ht
  exact ht.eventually (hr.near.and (hr.cdZ.continuousAt.tendsto.eventually hp))

lemma path_deriv (hv : h.S.Valid (h.index w)) :
    HasDerivAt (fun u => h.path (u, w.2)) (h.δ • h.S.Velo (h.path w)) w.1 := by
  exact hv.derivZ.scomp (h := fun u => (h.S.G (h.zoom w.2)).1 + h.δ*u) _
    (by simpa using ((hasDerivAt_id' w.1).const_mul h.δ).const_add (h.S.G (h.zoom w.2)).1)

lemma zoom_B (hl : h.L * h.L⁻¹ = 1) (w : ℝ × V 5) :
    h.zoom (h.B w) = h.path w := by
  rw [zoom, B, ← mul_assoc, hl, one_mul, add_sub_cancel]

def H (h : Hop) (y : (ℝ × V 5) × (V 5 × V 4)) : V 5 × V 4 :=
  let q := rhs h.S.A h.S.σ (sp (h.zoom y.2.1), y.2.2)
  ((h.δ • h.L⁻¹) * tx 1 q.1, h.δ • q.2)

lemma solves (hl : h.L * h.L⁻¹ = 1) (hv : h.S.Valid (h.index w)) :
    Segment.Solves h.X h.H w := by
  unfold Segment.Solves H X
  simp only [zoom_B hl]
  refine HasDerivAt.prodMk ?_ ?_
  · have hd := ((path_deriv hv).sub_const (h.center 0)).const_mul h.L⁻¹
    rw [smul_mul_assoc, ← mul_smul_comm]
    exact hd
  · have hr : h.S.Here (h.path w) := hv.here
    rw [← hr.dp, ← map_smul]
    exact hr.cdp.differentiableAt_one.hasFDerivAt.comp_hasDerivAt w.1 (path_deriv hv)

def shift (h : Hop) (y : V 5) := h.B (1, y) - h.B (1, 0)

open ContinuousLinearMap in
lemma shift_det (hl : h.L * h.L⁻¹ = 1) (hv : h.S.Valid h.l) (hr : h.S.Valid (h.row 1)) :
    (fderiv ℝ h.shift 0).det =
      (fderiv ℝ h.S.Z (h.row 1) ∘L fderiv ℝ h.S.G (h.S.Z h.l)).det := by
  let A := fderiv ℝ h.S.Z (h.row 1)
  let C := fderiv ℝ h.S.G (h.S.Z h.l)
  let D := mul ℝ _ h.L
  let D' := mul ℝ _ h.L⁻¹
  have di : HasFDerivAt (fun y => h.index (1, y)) (C ∘L D) 0 :=
    (show HasFDerivAt h.S.G C (h.zoom 0) from by
      rw [zoom_zero, center, row_zero]; exact hv.cd.differentiableAt_one.hasFDerivAt).comp
      (f := h.zoom) 0 (D.hasFDerivAt.const_add _) |>.add_const (h.addend 1)
  have dp : HasFDerivAt (fun y => h.path (1, y)) ((A ∘L C) ∘L D) 0 :=
    (show HasFDerivAt h.S.Z A (h.index (1, 0)) from by
      rw [index_zero hv]; exact hr.cdZ.differentiableAt_one.hasFDerivAt).comp
      (f := fun y => h.index (1, y)) 0 di
  have ds : HasFDerivAt h.shift (D' ∘L ((A ∘L C) ∘L D)) 0 :=
    (D'.hasFDerivAt.comp _ (dp.sub_const (h.center 0))).sub_const (h.B (1, 0))
  have dd : D ∘L D' = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro x
    change h.L * (h.L⁻¹ * x) = x
    rw [← mul_assoc, hl, one_mul]
  rw [ds.fderiv, det_comp, det_comp, mul_comm, mul_assoc, ← det_comp, dd]
  rw [show (ContinuousLinearMap.id ℝ (V 5)).det = 1 from LinearMap.det_id, mul_one]

end Hop

namespace Hop
open Sheet

/-- Scaled jets at one of the centers. -/
def Scaled (h : Hy Hop) (b : Budget) (r u : Hy ℝ) (f : Hy (V 5 → E)) : Prop :=
  AllJetAt b r (fun y => f (h.center u + h.L*y)) 0

def Inside (u : Hy ℝ) := Ev (u ∈ Icc 0 1)
lemma Inside.zero : Inside 0 := .of_forall (left_mem_Icc.mpr zero_le_one)
lemma Inside.one : Inside 1 := .of_forall (right_mem_Icc.mpr zero_le_one)
lemma Inside.bound {u : Hy ℝ} (hu : Inside u) : u ≲ 1 :=
  .of_le (Eventually.mono hu fun _ hi => hi.1) (Eventually.mono hu fun _ hi => hi.2)

/-- A rescaled short leg with symbol estimates for metric and connection. -/
structure Ready (h : Hy Hop) : Prop where
  clean (u : Hy ℝ) : Inside u → Clean h.S (h.row u)
  span : h.δ ≲ 1
  dim : Ev (h.L * h.L⁻¹ = 1)
  ratio : ‖h.δ • h.L⁻¹‖ ≲ 1
  dist (u : Hy ℝ) : Inside u → ‖h.L⁻¹ * (h.center u - h.center 0)‖ ≲ 1
  initial : Scaled h .base 1 0 h.S.p
  metric (u : Hy ℝ) : Inside u → Scaled h .base 1 u (fun z => h.S.A (sp z))
  partials (u : Hy ℝ) : Inside u → ∀ i : Fin 4, Scaled h .base 1 u (fun z => pd i h.S.A (sp z))

variable {h : Hy Hop} {u : Hy ℝ}

lemma Scaled.zoom_jet {f : Hy (V 5 → E)} (hj : Scaled h b r u f)
    {x : Hy F} {g : Hy (F → V 5)} (hg : J g x) (he : Ev (h.zoom (g x) = h.center u)) :
    AllJetAt b r (fun y => f (h.zoom (g y))) x := by
  have j := hg.sub (.const hg.val)
  unfold Scaled at hj
  refine ((j.mono_budget b.base_le).comp_left (hj.congr_point (.of_forall (sub_self _).symm))).congr
    (he.mono fun hi => Eventually.of_forall fun y => ?_)
  rw [← hi]
  simp [zoom, mul_sub, add_assoc]

namespace Ready

variable (hr : Ready h)
include hr

lemma start : Clean h.S h.l := by simpa only [row_zero] using hr.clean 0 .zero

lemma path_eq : Ev (h.path (u, 0) = h.center u) :=
  hr.start.valid.mono fun hi => path_zero hi _

lemma zoom_eq : Ev (h.zoom (h.B (u, 0)) = h.center u) :=
  (hr.dim.and hr.path_eq).mono fun hi => (zoom_B hi.1 _).trans hi.2

lemma B_bound (hu : Inside u) : ‖h.B (u, 0)‖ ≲[.base] 1 := by
  refine .trans (.of_ev_eq ?_) (Budget.bound_base.mpr (hr.dist _ hu))
  unfold B
  exact hr.path_eq.mono fun hi => congrArg (fun z => ‖_ * (z - _)‖) hi

lemma X_bound (hu : Inside u) : ‖h.X (u, 0)‖ ≲[.base] 1 := by
  refine (hr.B_bound hu).max (x := ‖h.B (u, 0)‖) (y := ‖h.S.p (h.path (u, 0))‖) ?_
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (Budget.bound_base.mpr
    (hr.clean _ hu).state)
  filter_upwards [hr.path_eq (u := u), (hr.clean _ hu).valid] with _ he hv
  rw [he, p, center, hv.GZ]
  exact le_max_right _ _

lemma jet_H (hu : Inside u) : J h.H ((u, 0), h.X (u, 0)) := by
  have hb : ‖((u, (0 : V 5)), h.X (u, 0))‖ ≲[.base] 1 :=
    ((Budget.bound_base.mpr hu.bound.abs).max (.const ‖(0 : V 5)‖)).max (hr.X_bound hu)
  have j := (AllJetAt.id hb).snd
  have jq := j_rhs_aux (A := h.S.A)
    (z := fun w : (ℝ × V 5) × V 5 × V 4 => (sp (h.zoom w.2.1), w.2.2)) hr.start.σ j.snd
    ((hr.metric u hu).zoom_jet j.fst hr.zoom_eq)
    (fun i => (hr.partials u hu i).zoom_jet j.fst hr.zoom_eq)
  exact (j_mul (.const (Budget.bound_base.mpr hr.ratio)) (j_tx (.const (.const _)) jq.fst)).prodMk
    (j_smul jq.snd hr.span)

lemma initial_X : J (fun y => h.X (0, y)) 0 := by
  have j : J (fun y => h.S.p (h.zoom y)) 0 := hr.initial
  refine ((AllJetAt.id (.const _)).prodMk j).congr ?_
  filter_upwards [hr.dim, hr.start.valid] with _ hl hv
  exact (Hop.initial hv).mono fun y he => by
    change h.X (0, y) = (y, h.S.p (h.zoom y))
    rw [X, B, he, zoom, add_sub_cancel_left, ← mul_assoc, mul_comm _ h.L, hl, one_mul]

lemma jet_X (hu : Inside u) : J h.X (u, 0) := by
  have hs (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 u)) : Inside s :=
    (hs.and hu).mono fun hi => ⟨hi.1.1, hi.1.2.trans hi.2.2⟩
  refine Segment.jet (H := h.H) (Eventually.mono hu fun _ hi => hi.1)
    hu.bound (.const _) ?_ (fun s h => hr.jet_H (hs s h)) hr.initial_X
    (fun s h => Budget.bound_base.mp (hr.X_bound (hs s h)))
  intro s h
  filter_upwards [hr.start.valid, (hr.clean _ (hs s h)).valid, hr.dim] with _ hv hc hl
  exact (eventually hv hc (P := fun _ => True) (by simp)).mono fun _ hi => solves hl hi.1

lemma jet_shift : J h.shift 0 :=
  (((AllJetAt.const (.const _)).prodMk (AllJetAt.id (.const _))).comp_left
    (hr.jet_X .one).fst).sub (.const (hr.B_bound .one))

lemma unit_shift : UnitOn .base (fderiv ℝ h.shift 0) := by
  refine unit_det ((hr.clean _ .one).unit.comp hr.start.unitG) ?_ hr.jet_shift.fderiv.val
  filter_upwards [hr.dim, hr.start.valid, (hr.clean _ .one).valid] with _ hl hv hc
  exact shift_det hl hv hc

/-- Pull any scaled estimates back to path coordinates. -/
lemma path_jet (hu : Inside u) {f : Hy (V 5 → E)} (hj : Scaled h b r u f) :
    AllJetAt b r (fun w => f (h.path w)) (u, 0) :=
  (hj.zoom_jet (hr.jet_X hu).fst hr.zoom_eq).congr
    (hr.dim.mono fun hl => Eventually.of_forall fun _ => congrArg _ (zoom_B hl _).symm)

/-- Descend endpoint estimates from path coordinates. -/
lemma descend {f : Hy (V 5 → E)}
    (hj : AllJetAt b r (fun w => f (h.path w)) (1, 0)) :
    Scaled h b r 1 f := by
  refine AllJetAt.congr_point (jet_descend (.const _) hr.jet_shift hr.unit_shift ?_)
    (.of_forall (sub_self _))
  refine (((AllJetAt.const (.const _)).prodMk (AllJetAt.id (.const _))).comp_left hj).congr ?_
  filter_upwards [hr.dim, hr.path_eq (u := 1)] with _ hl he
  refine Eventually.of_forall fun y => congrArg f ?_
  rw [← he, shift, B, B, ← mul_sub, ← mul_assoc, hl, one_mul]
  abel

lemma p : Scaled h .base 1 1 h.S.p := hr.descend (hr.jet_X .one).snd

lemma gain [CompleteSpace E] {f F : Hy (V 5 → E)} {M : Hy (V 5 → E →L[ℝ] E)}
    (hp : Ev (0 < h.δ*r))
    (he : ∀ u : Hy ℝ, Inside u → Ev (∀ᶠ z in 𝓝 (h.center u), DifferentiableAt ℝ f z ∧
      fderiv ℝ f z (h.S.Velo z) = M z (f z) + F z))
    (hm : ∀ u : Hy ℝ, Inside u → Scaled h .base 1 u M)
    (hf : ∀ u : Hy ℝ, Inside u → Scaled h b r u F)
    (hi : Scaled h b (h.δ*r) 0 f) :
    Scaled h b (h.δ*r) 1 f := by
  refine hr.descend (Segment.linear (M := fun w => h.δ • M (h.path w))
    (f := fun w => h.δ • F (h.path w))
    (.of_forall zero_le_one) .rfl (.const _) hp ?_ ?_ ?_ ?_)
  · intro u hu
    filter_upwards [hr.start.valid, (hr.clean u hu).valid, he u hu] with _ hv hc he
    filter_upwards [eventually hv hc he] with w hw
    have hd := hw.2.1.hasFDerivAt.comp_hasDerivAt _ (path_deriv hw.1)
    rw [map_smul, hw.2.2, smul_add] at hd
    exact hd
  · exact fun u hu => (hr.path_jet hu (hf u hu)).const_smul .rfl
  · exact fun u hu => j_smul (hr.path_jet hu (hm u hu)) hr.span
  · exact ((AllJetAt.const (.const _)).prodMk (AllJetAt.id (.const _))).comp_left
      (hr.path_jet .zero hi)

end Ready
end Hop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
