module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI

/-!
# Dilation

Dilation in Cartesian spacetime and null rays. When we pass from the
dilated geometry to the original, spacetime scales by the dilation factor
and we keep spatial momentum unchanged.

Also scaling/recentering in cylindrical charts, as used for transfer
of sector geometry. Finally, continuation in echo regions with a
temporal function, such as the band between two cap levels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Topology Matrix.Norms.Elementwise

namespace Bichar

/-- Phase identification from `dilate a g` to `g`. -/
def blow (a : ℝ) (e : Phase) : Phase := (a • e.1, e.2)

@[simp] lemma blow_fst (a : ℝ) (e : Phase) : (blow a e).1 = a • e.1 := rfl
@[simp] lemma blow_snd (a : ℝ) (e : Phase) : (blow a e).2 = e.2 := rfl

@[simp] lemma blow_one (e : Phase) : blow 1 e = e := by simp [blow]

lemma blow_blow (a b : ℝ) (e : Phase) : blow a (blow b e) = blow (a * b) e := by
  simp [blow, smul_smul]

lemma tx_blow (a s : ℝ) (e : Phase) :
    tx (a * s) (blow a e).1 = a • tx s e.1 := tx_smul ..

variable {a : ℝ}

def blowCLE (ha : a ≠ 0) : Phase ≃L[ℝ] Phase :=
  (Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ (V 3)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (V 3))

lemma blowCLE_apply (ha : a ≠ 0) (e : Phase) : blowCLE ha e = blow a e := rfl

lemma blowCLE_symm_apply (ha : a ≠ 0) (e : Phase) : (blowCLE ha).symm e = blow a⁻¹ e := rfl

lemma blow_surjective (ha : a ≠ 0) : Function.Surjective (blow a) :=
  (blowCLE ha).surjective

variable {E : Sort*}

@[simp] lemma dilate_one (f : V 4 → E) : dilate 1 f = f :=
  funext fun _ => congrArg f (one_smul ℝ _)

lemma dilate_dilate (a b : ℝ) (f : V 4 → E) :
    dilate a (dilate b f) = dilate (b * a) f :=
  funext fun _ => congrArg f (smul_smul ..)

variable {g : Met} {z : V 4} {s t : ℝ} {e : Phase}

lemma Regular.dilate (a : ℝ) (h : Regular g (a • z)) : Regular (dilate a g) z where
  cd := h.cd.comp (f := fun x => a • x) z (by fun_prop)
  sliced_near := (show ContinuousAt (fun x => a • x) z
    by fun_prop).eventually
      (p := fun x => Sliced (g x)) h.sliced_near

lemma regular_dilate (ha : a ≠ 0) : Regular (dilate a g) z ↔ Regular g (a • z) := by
  refine ⟨fun h => ?_, fun h => h.dilate a⟩
  have h' : Regular (dilate a⁻¹ (dilate a g)) (a • z) :=
    Regular.dilate _ (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])
  rwa [dilate_dilate, mul_inv_cancel₀ ha, dilate_one] at h'

lemma domain_dilate (ha : a ≠ 0) :
    (s, e) ∈ domain (dilate a g) ↔ (a * s, blow a e) ∈ domain g := by
  simp only [domain, mem_ofPred_eq, tx_blow, regular_dilate ha, blow_snd]

lemma force_dilate (a : ℝ) (g : Met) (z : V 4) (p : V 3) :
    force (dilate a g) z p = a • force g (a • z) p := by
  unfold force dilate grad pd
  rw [fderiv_comp_smul (f := fun x => ham (g x) p), smul_neg]
  rfl

lemma field_dilate (a : ℝ) (g : Met) (s : ℝ) (e : Phase) :
    blow a (field (dilate a g) (s, e)) = a • field g (a * s, blow a e) := by
  simp only [field, force_dilate, tx_blow, blow_snd]
  rfl

lemma mem_dilate (ha : 0 < a) (u s t : ℝ) :
    a * u ∈ uIcc (a * s) (a * t) ↔ u ∈ uIcc s t := by
  simp [mem_uIcc, mul_le_mul_iff_right₀ ha]

private lemma dilate_aux (ha : 0 < a) (h : Lives g (a * s) (blow a e) (a * t)) :
    Lives (dilate a g) s e t ∧
    ray (dilate a g) s e t = (blowCLE ha.ne').symm (ray g (a * s) (blow a e) (a * t)) := by
  let c := ray g (a * s) (blow a e)
  let A := blowCLE ha.ne'
  refine follows (c := fun u => A.symm (c (a * u))) ?_ ?_
  · intro u hu
    have hl := h.sub ((mem_dilate ha _ _ _).mpr hu)
    have he : blow a (A.symm (c (a * u))) = c (a * u) := A.apply_symm_apply _
    constructor
    · rw [domain_dilate ha.ne', he]
      exact hl.finish
    have hf : field (dilate a g) (u, A.symm (c (a * u))) =
        A.symm (a • field g (a * u, c (a * u))) := by
      apply A.injective
      rw [A.apply_symm_apply]
      exact (field_dilate a g u _).trans (by rw [he])
    rw [hf]
    have hm : HasDerivAt (fun v => a * v) a u := by simpa using (hasDerivAt_id' u).const_mul a
    exact (A.symm.hasFDerivAt.comp_hasDerivAt u (hl.deriv.scomp u hm)).hasDerivWithinAt
  · dsimp [c]
    rw [ray_self]
    exact A.symm_apply_apply _

lemma lives_dilate (ha : 0 < a) :
    Lives (dilate a g) s e t ↔ Lives g (a * s) (blow a e) (a * t) := by
  refine ⟨fun h => ?_, fun h => (dilate_aux ha h).1⟩
  have h' : Lives (dilate a g) (a⁻¹ * (a * s)) (blow a⁻¹ (blow a e)) (a⁻¹ * (a * t)) := by
    rwa [inv_mul_cancel_left₀ ha.ne', inv_mul_cancel_left₀ ha.ne', blow_blow,
      inv_mul_cancel₀ ha.ne', blow_one]
  simpa only [dilate_dilate, mul_inv_cancel₀ ha.ne', dilate_one] using
    (dilate_aux (inv_pos.mpr ha) h').1

lemma ray_dilate (ha : 0 < a) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    ray g (a * s) (blow a e) (a * t) = blow a (ray (dilate a g) s e t) := by
  by_cases h : Lives g (a * s) (blow a e) (a * t)
  · rw [(dilate_aux ha h).2]
    exact ((blowCLE ha.ne').apply_symm_apply _).symm
  unfold ray Evolution.flow
  rw [dite_eq_right h, dite_eq_right ((lives_dilate ha).not.mpr h)]

lemma as_mul (ha : a ≠ 0) (u : ℝ) : ∃ v, u = a * v :=
  ⟨_, (mul_inv_cancel_left₀ ha u).symm⟩

lemma through_dilate (ha : 0 < a) {U : Set (V 4)} :
    Through (dilate a g) ((a • ·) ⁻¹' U) s e t ↔ Through g U (a * s) (blow a e) (a * t) := by
  constructor
  · intro h
    refine ⟨(lives_dilate ha).mp h.lives, fun u hu => ?_⟩
    obtain ⟨v, rfl⟩ := as_mul ha.ne' u
    rw [ray_dilate ha, tx_blow]
    exact h.mem v ((mem_dilate ha _ _ _).mp hu)
  · intro h
    refine ⟨(lives_dilate ha).mpr h.lives, fun u hu => ?_⟩
    have h' := h.mem _ ((mem_dilate ha _ _ _).mpr hu)
    rw [ray_dilate ha, tx_blow] at h'
    exact h'

lemma mult_dilate (ha : 0 < a) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    mult g (a * s) (blow a e) (a * t) = mult (dilate a g) s e t := by
  rw [mult, mult, ray_dilate ha]
  rfl

lemma pRay_dilate (ha : 0 < a) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :
    pRay g (a * s) (blow a e) (a * t) = blow a (pRay (dilate a g) s e t) := by
  rw [pRay, ray_dilate ha]
  rfl

lemma cov_dilate (a : ℝ) (g : Met) (s : ℝ) (e : Phase) :
    cov g (a * s) (blow a e) = cov (dilate a g) s e := by
  rw [cov, tx_blow]
  rfl

lemma phaseD_dilate (ha : 0 < a) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) (v : Phase) :
    phaseD (ray g) (a * s) (blow a e) (a * t) (blow a v) =
      blow a (phaseD (ray (dilate a g)) s e t v) := by
  let A := blowCLE ha.ne'
  have he : (fun x => ray g (a * s) x (a * t)) ∘ A =
      A ∘ fun x => ray (dilate a g) s x t :=
    funext fun x => ray_dilate ha g s x t
  have hd := congrArg (fun f => fderiv ℝ f e v) he
  rw [A.comp_right_fderiv, A.comp_fderiv] at hd
  exact hd

lemma lens_dilate (ha : 0 < a) :
    Geometry.Lens (dilate a g) s e t ↔ Geometry.Lens g (a * s) (blow a e) (a * t) := by
  have hd (v : V 3) := phaseD_dilate ha g s e t (0, v)
  simp only [show ∀ v : V 3, blow a (0, v) = (0, v) from fun v => by simp [blow]] at hd
  simp only [Geometry.Lens, blow_snd, hd, blow_fst, smul_eq_zero, ha.ne', false_or]

end Bichar

open Bichar Real

namespace Cyl

variable {a : ℝ} {g : Fabric} {z : V 4}

lemma Echo.dilate_pow {E : Type*} {f : V 4 → E} {p : ℕ} (h : Echo p f) (k : ℤ) :
    dilate (2 ^ (k * (p : ℤ))) f = f := funext (h.int_mul k)

lemma Echo.dilate_shift {E : Type*} {f : V 4 → E} {p : ℕ} (h : Echo p f) (k : ℤ) :
    dilate (exp (shift (k * (p : ℤ)))) f = f := by rw [exp_shift, h.dilate_pow]

lemma mem_X_smul_iff (ha : a ≠ 0) : a • z ∈ X ↔ z ∈ X := by simp [ha]

lemma mem_domI_smul_iff (ha : 0 < a) : a • z ∈ domI ↔ z ∈ domI := by
  simp [domI, sp_smul, ha.ne', mul_neg_iff, ha, ha.not_gt]

lemma sp_toI_smul (ha : 0 < a) (hz : z ∈ domI) :
    sp (toI (a • z)) = sp (toI z) := by
  rw [← exp_log ha, toI_exp_smul hz, sp_tx]

lemma met_dilate (a : ℝ) (g : Fabric) :
    met (dilate a g) = dilate a (met g) := rfl

lemma through_X_dilate (ha : 0 < a) {s t : ℝ} {e : Phase} :
    Through (met (dilate a g)) X s e t ↔
      Through (met g) X (a * s) (blow a e) (a * t) := by
  rw [← through_dilate ha, show (a • ·) ⁻¹' X = X from
    Set.ext fun _ => mem_X_smul_iff ha.ne', met_dilate]

lemma back_dilate (c : Ch) (ha : 0 < a) (g : Fabric) :
    back c (dilate a g) = Bichar.shift (c.sgn * log a) (back c g) := by
  funext x
  rw [Bichar.shift, back_shift, show c.sgn * (c.sgn * log a) = log a by cases c <;> simp,
    exp_log ha]
  rfl

lemma gi_dilate (ha : 0 < a) (g : Fabric) :
    gi (dilate a g) = Bichar.shift (- log a) (gi g) := by
  simpa using back_dilate .i ha g

lemma ori_dilate (c : Ch) (ha : 0 < a) (g : Fabric) (x : V 4) :
    ori c (dilate a g) x = ori c g (x + tx (c.sgn * log a) 0) := by
  rw [ori_shift, show c.sgn * (c.sgn * log a) = log a by cases c <;> simp, exp_log ha]
  rfl

lemma Good.dilate (h : Good g) (ha : 0 < a) : Good (dilate a g) :=
  fun _ hz => h _ ((mem_X_smul_iff ha.ne').mpr hz)

lemma Live.dilate (h : Live g) (ha : 0 < a) : Live (dilate a g) :=
  fun _ hz => (h _ ((mem_X_smul_iff ha.ne').mpr hz)).dilate a

lemma Base.dilate (h : Base g) (ha : 0 < a) : Base (dilate a g) := by
  -- As for integer recentering.
  constructor
  · exact h.good.dilate ha
  · intro x hx
    rw [ori_dilate _ ha]
    exact h.tau _ (by simpa [sp_add])
  · intro x hx
    rw [ori_dilate _ ha]
    exact h.t _ (by simpa [sp_add])
  · intro x hx
    rw [ori_dilate _ ha]
    have he := h.rear (x + tx (Ch.e.sgn * log a) 0) (by simpa [sp_add])
    rwa [sp_add, sp_tx, add_zero] at he

lemma rising_lat_dilate (ha : 0 < a)
    (hz : Rising (Cone.ofSlice (met g (a • z))) (a • z) lat) :
    Rising (Cone.ofSlice (met (dilate a g) z)) z lat := by
  have h := fderiv_comp_smul (x := z) (f := lat) a
  rw [show (fun x => lat (a • x)) = lat from funext (lat_smul ha)] at h
  intro v hv hv'
  rw [h, smul_apply]
  exact mul_pos ha (hz v hv hv')

end Cyl

namespace Geometry.Sector

open Cyl

variable {a cap rho : ℝ} {g : Fabric} {z : V 4} {locus : Set (V 3)} {ok : Rule}
  {q t : ℝ} {e : Phase}

lemma mem_stage_smul (ha : 0 < a) :
    a • z ∈ stage cap ↔ z ∈ stage cap := by
  simp only [stage, mem_inter_iff, mem_X_smul_iff ha.ne', mem_ofPred_eq, lat_smul ha]

lemma mem_zone_smul (ha : 0 < a) :
    a • z ∈ zone locus ↔ z ∈ zone locus := by
  simp only [zone, mem_inter_iff, mem_domI_smul_iff ha, mem_ofPred_eq]
  exact and_congr_right fun hz => by rw [sp_toI_smul ha hz]

lemma mem_tube_smul (ha : 0 < a) :
    a • z ∈ tube rho ↔ z ∈ tube rho :=
  mem_zone_smul (locus := {x | rad x ≤ rho}) ha

lemma allowed_dilate (ha : 0 < a) :
    Allowed rho ok q e ↔ Allowed rho ok (a * q) (blow a e) := by
  constructor
  · rintro ⟨hm, hn, hs⟩
    exact ⟨by rwa [tx_blow, mem_tube_smul ha], hn,
      by rwa [tx_blow, sp_toI_smul ha hm.1]⟩
  · rintro ⟨hm, hn, hs⟩
    rw [tx_blow, mem_tube_smul ha] at hm
    rw [tx_blow, sp_toI_smul ha hm.1] at hs
    exact ⟨hm, hn, hs⟩

lemma Gate.dilate (h : Gate cap g) (ha : 0 < a) : Gate cap (dilate a g) where
  large := h.large
  live := h.live.dilate ha
  rising z hz hc := rising_lat_dilate ha
    (h.rising _ ((mem_X_smul_iff ha.ne').mpr hz) (by rwa [lat_smul ha]))

lemma through_stage_dilate (ha : 0 < a) :
    Through (met (dilate a g)) (stage cap) q e t ↔
      Through (met g) (stage cap) (a * q) (blow a e) (a * t) := by
  rw [← through_dilate ha, show (a • ·) ⁻¹' stage cap = stage cap from
    Set.ext fun _ => mem_stage_smul ha, met_dilate]

lemma exit_dilate (ha : 0 < a) :
    Exit (dilate a g) cap q e ↔ Exit g cap (a * q) (blow a e) := by
  unfold Exit
  have hs : Function.Surjective (a * ·) := fun y => ⟨_, mul_inv_cancel_left₀ ha.ne' y⟩
  conv_rhs => rw [hs.exists]
  refine exists_congr fun t => ?_
  rw [mul_lt_mul_iff_right₀ ha, ← through_stage_dilate ha, ray_dilate ha, tx_blow, lat_smul ha]
  rfl

lemma slice_sub_log (ha : 0 < a) (s : ℝ) :
    slice (s - log a) = a * slice s := by
  simp [slice, exp_neg, exp_log ha, sub_eq_add_neg, exp_add]

lemma enter_dilate (ha : 0 < a) (g : Fabric) (s q : ℝ) (e : Phase) :
    enter g (s - log a) (a * q) (blow a e) =
      rescale a (enter (dilate a g) s q e) := by
  rw [enter, slice_sub_log ha, ray_dilate ha, enter, met_dilate]
  simp only [inPhase, rescale, blow_fst, blow_snd, smul_smul]
  rw [exp_sub, exp_log ha, div_mul_cancel₀ _ ha.ne', neg_sub, sub_eq_add_neg, exp_add, exp_log ha]

lemma Linked.dilate {c d : Corr} (ha : 0 < a) (h : Linked c d) :
    Linked (c.shift (- log a)) (d.dilate a) := by
  intro x hx hd
  have he : ofI (x + tx (- log a) 0) = a • ofI x := by
    simpa [exp_log ha] using place_shift .i x (- log a)
  have hh : d.Fiber (a • ofI x) := ⟨hd.left, hd.right, hd.smul⟩
  have hx' : x + tx (- log a) 0 ∈ inside := by simpa [inside, sp_add] using hx
  change c.fwd _ = d.fwd _
  simpa only [he] using h _ hx' (by rwa [he])

variable [Sheet.BasinAPI] [Sheet.LabelAPI]

/-- Transfer probe from dilated to original coordinates. -/
lemma Probe.of_dilate {h : Sheet} {f : Met} {s : ℝ}
    (hp : Probe rho cap (dilate a g) (h.shift (- log a)) (Bichar.shift (- log a) f) s q e)
    (ha : 0 < a) :
    Probe rho cap g h f (s - log a) (a * q) (blow a e) where
  exit := (exit_dilate ha).mp hp.exit
  lens := by
    intro t hn ht
    obtain ⟨t, rfl⟩ := as_mul ha.ne' t
    exact (lens_dilate ha).mp (hp.lens (ne_of_apply_ne _ hn) ((through_stage_dilate ha).mpr ht))
  avoids := by
    intro t ht
    obtain ⟨t, rfl⟩ := as_mul ha.ne' t
    rw [ray_dilate ha, tx_blow, mem_tube_smul ha]
    exact hp.avoids ((through_stage_dilate ha).mpr ht)
  past := by rw [slice_sub_log ha, mul_lt_mul_iff_right₀ ha]; exact hp.past
  through := by rw [slice_sub_log ha, ← through_stage_dilate ha]; exact hp.through
  small := by rw [enter_dilate ha]; exact hp.small
  rank v hv hk := by
    apply hp.rank v hv
    let A := blowCLE ha.ne'
    have he : (h.shift (- log a)).label (Bichar.shift (- log a) f) s
          ∘ enter (dilate a g) s q =
        (h.label f (s - log a) ∘ enter g (s - log a) (a * q)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, blowCLE_apply, Sheet.label_shift,
        enter_dilate ha, h.label_rescale f _ _ ha, ← sub_eq_add_neg]
    rw [he, A.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ _ (blow a e) (blow a (0, v)) = _
    rwa [show blow a (0, v) = (0, v) by simp [blow]]

end Geometry.Sector
namespace Geometry.Sector
open Ultra.Extensions

open Cyl Ultra Filter

/-! ## Compactness in centered windows -/

/-- The log centers with property `W` suffice to capture all hyper-points
in the punctured spacetime. -/
def Centers (W : Hy ℝ → Prop) : Prop :=
  ∀ z : Hy (V 4), Ev (z ∈ X) →
    ∃ τ : Hy ℝ, W τ ∧ ∃ y ∈ X, Near (𝓝 y) ((exp τ)⁻¹ • z)

lemma Centers.echo {W : Hy ℝ → Prop} {p : ℕ} (hp : 0 < p)
    (h : ∀ k : Hy ℤ, W (Cyl.shift (k * p))) :
    Centers W := by
  intro z hz
  have hm : Ev (∃ m : ℤ, dy (m * p) z ∈ band 0 (0 + Cyl.shift p)) := by
    filter_upwards [hz] with _ hz'
    exact exists_dy_mem_band hz' _ (by exact_mod_cast hp)
  obtain ⟨m, hm⟩ := ev_exists.mp hm
  obtain ⟨y, hy, hny⟩ := (isCompact_band ..).exists_near hm
  refine ⟨_, h (-m), y, band_subset_X _ _ hy, hny.congr ?_⟩
  filter_upwards with _
  simp [dy, exp_neg]

lemma Centers.of_all {W : Hy ℝ → Prop} (h : ∀ τ : Hy ℝ, W τ) :
    Centers W :=
  Centers.echo Nat.zero_lt_one fun _ => h _

variable {locus : Set (V 3)} {cap rho : ℝ} {y : V 4} {z : Hy (V 4)}

lemma bound_zone (hk : IsCompact locus) :
    ∃ b, 0.14 ≤ b ∧ zone locus ⊆ before b := by
  obtain ⟨r, hr⟩ := hk.bddAbove_image continuous_rad.continuousOn
  exact ⟨_, le_max_left _ (r + 1), zone_before (le_max_left ..) fun x hx =>
    ((hr (mem_image_of_mem _ hx)).trans_lt (lt_add_one _)).trans_le (le_max_right ..)⟩

lemma limit_stage (hy : y ∈ X) (h : Near (𝓝 y) z) (hz : Ev (z ∈ stage cap)) :
    y ∈ stage cap := by
  have hl := h.map (contDiffAt_lat (k := 1) hy).continuousAt
  refine ⟨hy, show lat y ≤ _ from isClosed_Iic.mem_of_tendsto hl.tendsto ?_⟩
  filter_upwards [hz] with _ hz' using hz'.2

lemma limit_zone (hk : IsCompact locus) (hy : y ∈ X) (h : Near (𝓝 y) z)
    (hz : Ev (z ∈ zone locus)) :
    y ∈ zone locus := by
  obtain ⟨b, hb, hk'⟩ := bound_zone hk
  have hz' : Ev (z ∈ stage b) := by
    filter_upwards [hz] with _ hz' using before_subset (hk' hz')
  have hy' : y ∈ domI := stage_domI ((by norm_num : (0 : ℝ) < 0.14).trans_le hb)
    (limit_stage hy h hz')
  have ht := (h.map (contDiffAt_toI hy').continuousAt).map continuous_sp.continuousAt
  refine ⟨hy', hk.isClosed.mem_of_tendsto ht.tendsto ?_⟩
  filter_upwards [hz] with _ hz' using hz'.2

lemma limit_tube (hy : y ∈ X) (h : Near (𝓝 y) z) (hz : Ev (z ∈ tube rho)) :
    y ∈ tube rho :=
  limit_zone (isCompact_rad_le _) hy h hz

/-- Reduce a pointwise claim in a zone to the centered case. -/
lemma Centers.in_zone {W : Hy ℝ → Prop} (hc : Centers W) (hk : IsCompact locus)
    {P : Hy (V 4 → Prop)}
    (hf : ∀ τ : Hy ℝ, W τ → ∀ y ∈ zone locus, ∀ z : Hy (V 4),
      Near (𝓝 y) z → Ev (z ∈ zone locus) → Ev (P (exp τ • z))) :
    Ev (∀ x ∈ zone locus, P x) := by
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  obtain ⟨τ, hw, y, hy, hny⟩ := hc x (by
    filter_upwards [hx] with _ hx' using domI_subset_X hx'.1)
  let z : Hy (V 4) := (exp τ)⁻¹ • x
  have hz : Ev (z ∈ zone locus) := by
    filter_upwards [hx] with _ hx'
    exact (mem_zone_smul (inv_pos.mpr (exp_pos _))).mpr hx'
  have hp := hf τ hw y (limit_zone hk hy hny hz) z hny hz
  filter_upwards [hp] with _ hp'
  simpa [z, smul_smul, (exp_pos _).ne'] using hp'

lemma Centers.in_tube {W : Hy ℝ → Prop} (hc : Centers W) {P : Hy (V 4 → Prop)}
    (hf : ∀ τ : Hy ℝ, W τ → ∀ y ∈ tube rho, ∀ z : Hy (V 4),
      Near (𝓝 y) z → Ev (z ∈ tube rho) → Ev (P (exp τ • z))) :
    Ev (∀ x ∈ tube rho, P x) :=
  hc.in_zone (isCompact_rad_le _) hf

end Geometry.Sector
namespace Cyl

/-! ## Passage through a temporal region of the cylinder -/

/-- Closed region (on the cylinder) with a clock: a function temporal
throughout, invariant under the echo. Ray segments staying there and
through a given point lie in a bounded scale band. -/
structure ClockRegion (p : ℕ) (g : Fabric) (K : Set (V 4)) (a : V 4 → ℝ) : Prop where
  period_pos : 0 < p
  echo : Echo p g
  live : Live g
  subset : K ⊆ X
  compact : ∀ l r, IsCompact (band l r ∩ K)
  invariant : ∀ m : ℤ, MapsTo (dy (m * p)) K K
  cd : ∀ z ∈ K, ContDiffAt ℝ 1 a z
  repeatClock : Echo p a
  rises : ∀ z ∈ K, Rising (Cone.ofSlice (met g z)) z a

namespace ClockRegion

variable {p : ℕ} {g : Fabric} {K : Set (V 4)} {a : V 4 → ℝ}
  (H : ClockRegion p g K a)
include H

private lemma normalize {z : V 4} (hz : z ∈ K) :
    ∃ m : ℤ, dy (m * p) z ∈ band 0 (0 + Cyl.shift p) ∩ K := by
  obtain ⟨m, hm⟩ := exists_dy_mem_band (H.subset hz) 0 (Int.natCast_pos.mpr H.period_pos)
  exact ⟨m, hm, H.invariant m hz⟩

lemma bounded : ∃ C, ∀ z ∈ K, |a z| ≤ C := by
  obtain ⟨C, hC⟩ := (H.compact 0 (0 + Cyl.shift p)).bddAbove_image (f := fun z => |a z|)
    fun z hz => (H.cd z hz.2).continuousAt.abs.continuousWithinAt
  refine ⟨C, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := H.normalize hz
  rw [← H.repeatClock.int_mul m z]
  exact hC (mem_image_of_mem _ hm)

lemma tang_pos {z : V 4} {k : V 3} (hz : z ∈ K) (hk : k ≠ 0) :
    0 < fderiv ℝ a z (tang (met g z) k) :=
  H.rises z hz _ (tang_causal (H.live _ (H.subset hz)).sliced hk)
    (fun he => by simpa [tang] using congrFun he 0)

private lemma rate :
    ∃ C, ∀ z ∈ K, ∀ k : V 3, k ≠ 0 →
      |fderiv ℝ ell z (tang (met g z) k) / fderiv ℝ a z (tang (met g z) k)| ≤ C := by
  let r (y : V 4 × V 3) :=
    let v := tang (met g y.1) y.2
    |fderiv ℝ ell y.1 v / fderiv ℝ a y.1 v|
  have hcompact := (H.compact 0 (0 + Cyl.shift p)).prod (isCompact_rad_eq (n := 3) 1)
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image (f := r) (by
    intro y hy
    have hz := hy.1.2
    have hk : y.2 ≠ 0 := rad_eq_zero.not.mp ((show rad y.2 = 1 from hy.2) ▸ one_ne_zero)
    have hg := H.live _ (H.subset hz)
    have hv := (cd_tang (n := 1) hg.sliced hk).continuousAt.comp
      (f := fun w : V 4 × V 3 => (met g w.1, w.2)) (x := y)
      ((hg.cd.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
    have hl := (contDiffAt_ell (m := 1) (H.subset hz)).continuousAt_fderiv one_ne_zero
    have ha := (H.cd _ hz).continuousAt_fderiv one_ne_zero
    exact (((hl.comp continuousAt_fst).clm_apply hv).div
      ((ha.comp continuousAt_fst).clm_apply hv)
      (H.tang_pos hz hk).ne').abs.continuousWithinAt)
  refine ⟨C, fun z hz k hk => ?_⟩
  obtain ⟨m, hm⟩ := H.normalize hz
  let j := m * (p : ℤ)
  have hh : r (dy j z, dir k) ≤ C := hC (mem_image_of_mem _ ⟨hm, rad_dir hk⟩)
  have ht : tang (met g (dy j z)) (dir k) = tang (met g z) k := by
    rw [show met g (dy j z) = met g z by unfold met; dsimp [j]; rw [H.echo.int_mul]]
    exact tang_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hk))
  have ha : fderiv ℝ a z = (2 ^ j : ℝ) • fderiv ℝ a (dy j z) :=
    (congrArg (fun f => fderiv ℝ f z) (funext (H.repeatClock.int_mul m))).symm.trans
      (fderiv_comp_smul _)
  have hl : fderiv ℝ ell z = (2 ^ j : ℝ) • fderiv ℝ ell (dy j z) := by
    have he : (fun x => ell (dy j x)) =ᶠ[𝓝 z] (fun x => ell x + Cyl.shift j) := by
      filter_upwards [isOpen_X.mem_nhds (H.subset hz)] with x hx using ell_dy hx j
    rw [← fderiv_add_const (Cyl.shift j), ← he.fderiv_eq]
    exact fderiv_comp_smul _
  rw [hl, ha, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (by positivity), ← ht]
  exact hh

private lemma bound_future :
    ∃ B ≥ 0, ∀ q e t, Through (met g) K q e t → q < t →
      |ell (tx t (ray (met g) q e t).1) - ell (tx q e.1)| ≤ B := by
  obtain ⟨C, hC⟩ := H.rate
  obtain ⟨M, hM⟩ := H.bounded
  refine ⟨(|M| + |M|) * |C|, by positivity, fun q e t h ht => ?_⟩
  let E := ray (met g) q e
  let z u := tx u (E u).1
  let d (f : V 4 → ℝ) u := fderiv ℝ f (z u) (tang (met g (z u)) (E u).2)
  have hd (f : V 4 → ℝ) (hf : ∀ y ∈ K, ContDiffAt ℝ 1 f y) :
      ContinuousOn (f ∘ z) (Icc q t) ∧ ∀ u ∈ Ioo q t, HasDerivAt (f ∘ z) (d f u) u := by
    have hd (u : ℝ) (hu : u ∈ Icc q t) : HasDerivAt (f ∘ z) (d f u) u := by
      have hu' := h.sub (Icc_subset_uIcc hu)
      exact ((hf (z u) hu'.finish).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u
        hu'.lives.base_deriv
    exact ⟨fun _ hu => (hd _ hu).continuousAt.continuousWithinAt,
      fun _ hu => hd _ (Ioo_subset_Icc_self hu)⟩
  have ha := hd a H.cd
  have hl := hd ell fun _ hy => contDiffAt_ell (H.subset hy)
  obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ ht ha.1 ha.2 _ _ hl.1 hl.2
  have hu' := h.sub (Icc_subset_uIcc (Ioo_subset_Icc_self hu))
  have hk : (E u).2 ≠ 0 := hu'.lives.finish.2
  have hne : d a u ≠ 0 := (H.tang_pos hu'.finish hk).ne'
  have he' : ell (z t) - ell (z q) = (a (z t) - a (z q)) * (d ell u / d a u) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff hne).mpr he
  have hq : tx q e.1 = z q := by simp [z, E, ray_self]
  rw [hq, he', abs_mul]
  apply mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
  · exact (abs_sub _ _).trans (add_le_add
      ((hM _ h.finish).trans (le_abs_self _))
      ((hM _ (h.mem _ left_mem_uIcc)).trans (le_abs_self _)))
  · exact (hC _ hu'.finish _ hk).trans (le_abs_self _)

lemma bounded_ell :
    ∃ B, ∀ q e t, Through (met g) K q e t →
      |ell (tx t (ray (met g) q e t).1) - ell (tx q e.1)| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := H.bound_future
  refine ⟨B, fun q e t h => ?_⟩
  rcases lt_trichotomy q t with ht | rfl | ht
  · exact hB _ _ _ h ht
  · simpa [ray_self]
  · rw [abs_sub_comm]
    simpa [h.lives.back] using hB _ _ _ h.rev ht

lemma compact_times (q : ℝ) (e : Phase) : IsCompact {t | Through (met g) K q e t} := by
  obtain ⟨B, hB⟩ := H.bounded_ell
  let c := ell (tx q e.1)
  let U := band (c - B) (c + B) ∩ K
  have he : {t | Through (met g) K q e t} = {t | Through (met g) U q e t} := by
    refine Set.ext fun t => ⟨fun h => ⟨h.lives, fun u hu => ?_⟩,
      fun h => h.mono inter_subset_right⟩
    refine ⟨⟨H.subset (h.mem u hu), ?_⟩, h.mem u hu⟩
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hB q e u (h.sub hu))
    unfold c
    constructor <;> linarith
  rw [he]
  exact isCompact_through_locus (H.compact ..) fun _ hz => H.live _ (H.subset hz.2)

end ClockRegion
end Cyl

namespace Geometry.Sector

open Cyl Filter

variable {p : ℕ} {g : Fabric} {K : Set (V 4)} {a : V 4 → ℝ}
  {b cap q : ℝ} {e : Phase}

/-- Crossing an upper latitude level. Starting above a gate, in a closed
echo region with a clock. Require that below the target, any future ray
endpoint staying in the region is relative interior (to the upper side
of the starting gate). -/
lemma Gate.reach (G : Gate b g) (H : ClockRegion p g K a)
    (hz : tx q e.1 ∈ K) (hb : cut b ≤ lat (tx q e.1)) (he : e.2 ≠ 0)
    (hstay : ∀ t, q ≤ t → Through (met g) K q e t →
      tx t (ray (met g) q e t).1 ∈ before cap →
      ∀ᶠ y in 𝓝 (tx t (ray (met g) q e t).1), cut b ≤ lat y → y ∈ K) :
    ∃ t, q ≤ t ∧ Through (met g) K q e t ∧ cut cap ≤ lat (tx t (ray (met g) q e t).1) := by
  have hq : Through (met g) K q e q := through_refl ⟨H.live _ (H.subset hz), he⟩ hz
  obtain ⟨t, ht, hm⟩ := (H.compact_times q e).exists_isMaxOn ⟨q, hq⟩ continuousOn_id
  change Through _ _ _ _ _ at ht
  have hqt : q ≤ t := hm hq
  refine ⟨t, hqt, ht, le_of_not_gt fun hlt => ?_⟩
  let f u := tx u (ray (met g) q e u).1
  have hx := ht.mono H.subset
  have hc : ContinuousAt f t := ht.lives.base_deriv.continuousAt
  have hext := hx.extend (by rw [isOpen_X.interior_eq]; exact hx.finish)
  obtain ⟨l, r, ⟨hl, hr⟩, hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hext.and
    (hc.eventually (hstay t hqt ht ⟨hx.finish, hlt⟩)))
  obtain ⟨s, hts, hsr⟩ := exists_between hr
  suffices Through (met g) K q e s from hts.not_ge (hm this)
  refine ⟨(hh ⟨hl.trans hts, hsr⟩).1.lives, fun u hu => ?_⟩
  rw [uIcc_of_le (hqt.trans hts.le)] at hu
  rcases le_or_gt u t with hut | htu
  · exact ht.mem u (Icc_subset_uIcc ⟨hu.1, hut⟩)
  obtain ⟨hu₁, hu₂⟩ := hh ⟨hl.trans htu, hu.2.trans_lt hsr⟩
  exact hu₂ (G.after hu₁ (hqt.trans_lt htu) hb).le

theorem lat_clock (hp : 0 < p) (he : Echo p g) (hl : Live g) {I : Set ℝ} (hI : IsClosed I)
    (hr : ∀ x ∈ X, lat x ∈ I → Rising (SmoothBranching.Cone.ofSlice (met g x)) x lat) :
    ClockRegion p g (X ∩ lat ⁻¹' I) lat where
  period_pos := hp
  echo := he
  live := hl
  subset := inter_subset_left
  compact l r := by
    have hc := isCompact_band (n := 4) l r
    rw [← inter_assoc, inter_eq_self_of_subset_left (band_subset_X ..)]
    have h : ContinuousOn lat (band l r) := fun _ hx =>
      (contDiffAt_lat (k := 1) hx.1).continuousAt.continuousWithinAt
    exact hc.of_isClosed_subset (h.preimage_isClosed_of_isClosed hc.isClosed hI) inter_subset_left
  invariant m := by
    simp only [MapsTo, mem_inter_iff, mem_X, mem_preimage, ne_eq, dy_eq_zero, lat_dy]
    exact fun _ => id
  cd _ hx := contDiffAt_lat hx.1
  repeatClock := lat_dy _
  rises _ hx := hr _ hx.1 hx.2

/-- Reaching an upper cap after entering a band of temporal latitude.
Only the terminal latitude matters; the initial point must be strictly
below the target. -/
lemma Gate.exit_after (G : Gate cap g) (hp : 0 < p) (he : Echo p g)
    (G' : Gate b g)
    (hr : ∀ x ∈ X, lat x ∈ Icc (cut b) (cut cap) →
      Rising (SmoothBranching.Cone.ofSlice (met g x)) x lat)
    (hz : tx q e.1 ∈ before cap) {s : ℝ} (hs : q ≤ s)
    (h : Through (met g) X q e s) (hb : cut b ≤ lat (tx s (ray (met g) q e s).1)) :
    Exit g cap q e := by
  rcases le_total (cut cap) (lat (tx s (ray (met g) q e s).1)) with hs' | hs'
  · exact G.exit h hs hz hs'
  have H := lat_clock hp he G.live isClosed_Icc hr
  obtain ⟨t, ht, hu, hl⟩ := G'.reach (cap := cap) H ⟨h.finish, hb, hs'⟩ hb h.lives.finish.2
    fun _ _ _ hy => by
      filter_upwards [isOpen_before.mem_nhds hy] with y hy'
      exact fun hlow => ⟨hy'.1, hlow, le_of_lt hy'.2⟩
  have ht' := h.trans (hu.mono inter_subset_left)
  rw [h.lives.comp ht'.lives] at hl
  exact G.exit ht' (hs.trans ht) hz hl

/-- Exit can be propagated up from a lower cap in the rear temporal
band of a base fabric. -/
lemma Exit.grow_base (h : Exit g b q e) (hg : Cyl.Base g) (hl : Live g)
    (hp : 0 < p) (he : Echo p g)
    (hb : 0.182 ≤ b) (hc : b ≤ cap) (hcap : cap ≤ 0.203) :
    Exit g cap q e := by
  have G := hg.gate hl ⟨hb.trans hc, hcap⟩
  have G' := hg.gate hl ⟨hb, hc.trans hcap⟩
  have hm := h.before G'
  obtain ⟨s, hs, hs', hs''⟩ := h
  refine G.exit_after hp he G' ?_ ?_ hs.le (hs'.mono stage_subset) hs''.ge
  · intro x _ hx
    exact hg.rising_lat ⟨(cut_strictMonoOn.monotoneOn (by norm_num) G'.pos hb).trans hx.1,
      hx.2.trans (cut_strictMonoOn.monotoneOn G.pos (by norm_num) hcap)⟩
  · exact ⟨hm.1, lt_of_lt_of_le hm.2 (cut_strictMonoOn.monotoneOn G'.pos G.pos hc)⟩

end Geometry.Sector

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
