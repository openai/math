module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.RoomMuffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Euclid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Proof of Muffle Theory

Raw comparison via unit Euclidean ball at each bandwidth; lifting
to veils and to models.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Muffle

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

/-! ## Raw -/

section
open ZoomCalc

abbrev View := ℝ × V 4
def weight (x : View) : ℝ := x.1 ^ 2 + ∑ i, x.2 i ^ 2

private def q (u : V 5) : ℝ := ∑ i, u i ^ 2

private theorem q_nonneg (u : V 5) : 0 ≤ q u := by unfold q; positivity

private theorem abs_coord {u : V 5} (h : q u ≤ 1) (i : Fin 5) : |u i| ≤ 1 := by
  have H : u i ^ 2 ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) h
  nlinarith [sq_abs (u i)]

private theorem weight_eq (x : View) : weight x = q (txCLE 4 x) := by
  unfold weight q
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [txCLE_apply, tx_zero, tx_succ]

theorem norm_le_one {x : View} (h : weight x ≤ 1) : ‖x‖ ≤ 1 := by
  rw [weight_eq] at h
  refine max_le (abs_coord h 0) ?_
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  simpa [Real.norm_eq_abs, txCLE_apply] using abs_coord h i.succ

private def clip (x : ℝ) : ℝ := min 1 (max 0 x)
private theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min zero_le_one (le_max_left ..)
private theorem clip_le (x : ℝ) : clip x ≤ 1 := min_le_left ..

private theorem clip_mono {x y δ : ℝ} (hd : 0 ≤ δ) (h : x ≤ y + δ) :
    clip x ≤ clip y + δ := by
  unfold clip
  rw [← min_add_add_right, ← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hd)
    (max_le_max (le_add_of_nonneg_right hd) h)

/-! ### Envelope -/

section
variable {s : ℝ} {f : V 5 → ℝ} {x : V 5}

private theorem le_envelope (u : V 5) :
    clip (f (x + s • u)) - q u ≤ envelope s f x :=
  le_ciSup (f := fun v => clip (f (x + s • v)) - q v)
    ⟨1, by rintro _ ⟨v, rfl⟩; exact (sub_le_self _ (q_nonneg v)).trans (clip_le _)⟩ u

private theorem envelope_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u, q u ≤ 1 → clip (f (x + s • u)) - q u ≤ b) :
    envelope s f x ≤ b := by
  apply ciSup_le
  intro u
  rcases le_total (q u) 1 with hq | hq
  · exact h u hq
  exact (sub_nonpos.mpr ((clip_le _).trans hq)).trans hb

private theorem self_le_envelope : clip (f x) ≤ envelope s f x := by
  simpa [q] using le_envelope (s:=s) (f:=f) (x:=x) 0

private theorem envelope_nonneg : 0 ≤ envelope s f x :=
  (clip_nonneg _).trans self_le_envelope

theorem norm_envelope (s) (f) (x) : ‖envelope s f x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg envelope_nonneg]
  exact envelope_le zero_le_one fun _ _ =>
    (sub_le_self _ (q_nonneg _)).trans (clip_le _)

private def error (v : V 5) : ℝ := ∑ i, (2 * |v i| + v i ^ 2)

private theorem error_bound (u v : V 5) (hu : q u ≤ 1) :
    q (u + v) ≤ q u + error v := by
  unfold q error
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply]
  have h : u i * v i ≤ 1 * |v i| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_coord hu i) (abs_nonneg _))
  linarith only [h]

private theorem error_envelope (hs : 0 < s) (x y : V 5) :
    envelope s f x ≤ envelope s f y + error (s⁻¹ • (x - y)) := by
  apply envelope_le (add_nonneg envelope_nonneg (by unfold error; positivity))
  intro u hu
  have h := le_envelope (s:=s) (f:=f) (x:=y) (u + s⁻¹ • (x - y))
  rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    show y + (s • u + (x - y)) = x + s • u by abel] at h
  linarith only [h, error_bound u (s⁻¹ • (x - y)) hu]

open Filter Topology in
theorem envelope_continuous (hs : 0 < s) (f) : Continuous (envelope s f) := by
  rw [continuous_iff_continuousAt]
  intro x
  have he : Continuous error := by unfold error; fun_prop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun y => envelope s f x - error (s⁻¹ • (x - y)))
    (h := fun y => envelope s f x + error (s⁻¹ • (y - x)))
  · simpa [error] using (show Continuous (fun y => envelope s f x - error (s⁻¹ • (x - y))) by
      fun_prop).tendsto x
  · simpa [error] using (show Continuous (fun y => envelope s f x + error (s⁻¹ • (y - x))) by
      fun_prop).tendsto x
  · exact fun y => sub_le_iff_le_add.mpr (error_envelope hs x y)
  · exact fun y => error_envelope hs y x

end

/-! ### Kernel average -/

private def avg (g : V 5 → ℝ) : ℝ := filterRaw 0 1 g 0

open MeasureTheory ZoomCalc.RawFilter in
private theorem avg_nonneg {g : V 5 → ℝ} (hg : ∀ u, q u ≤ 1 → 0 ≤ g u) : 0 ≤ avg g := by
  have hz : depth 0 = 0 := by simp [depth, slack]
  rw [avg, filterRaw, hz, rich]
  apply integral_nonneg
  intro u
  simp only [Pi.zero_apply]
  rw [one_mul, one_smul, zero_add, smul_eq_mul, kernel]
  rcases le_total (q u) 1 with h|h
  · have hb : ∀ v : V 5, 0 ≤ bell (Fin 5) v := fun v => expNegInvGlue.nonneg _
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (integral_nonneg hb)) (hb _)) (hg u h)
  · have hb : bell (Fin 5) u = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h)
    rw [hb, mul_zero, zero_mul]

variable [FilterTheory]

private theorem avg_cmp {g h : V 5 → ℝ} {δ : ℝ} (hg : Continuous g) (hh : Continuous h)
    (hgh : ∀ u, q u ≤ 1 → g u ≤ h u + δ) :
    avg g ≤ avg h + δ := by
  let i := fun u => h u + δ - g u
  calc
    _ ≤ avg g + avg i := le_add_of_nonneg_right (avg_nonneg fun u hu =>
      sub_nonneg.mpr (hgh u hu))
    _ = avg h + δ := by
      unfold avg
      rw [← congrFun (filterRaw_add _ _ hg (show Continuous i by unfold i; fun_prop)) 0]
      simp only [i, add_sub_cancel]
      rw [filterRaw_add _ _ hh continuous_const, filterRaw_const]

private theorem filtered_eq_avg (Q : V 5 ≃ₗ[ℝ] V 5) (hq : ∀ u, q (Q u) = q u)
    {g : V 5 → ℝ} (hg : Continuous g) (x : V 5) (s : ℝ) :
    filterRaw 0 (fun _ => s) g x = avg fun u => g (x + s • Q u) := by
  have hc : Continuous Q := Q.toLinearMap.continuous_of_finiteDimensional
  refine filterRaw_covariant (σ:=(1 : V 5)) (x:=0) (g:=fun u => g (x + s • Q u))
    0 Q LinearMap.id hq (by fun_prop) hg ?_
  intro u _
  rw [one_mul, zero_add]
  rfl

/-! ### Comparison -/

omit [FilterTheory] in
private theorem q_two {u v : V 5} (hu : q u ≤ 1) (hv : q v ≤ 1) :
    q ((1/100 : ℝ) • (u + v)) ≤ 1 := by
  calc
    _ ≤ (q u + q v) / 2 := by
      unfold q
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      nlinarith only [sq_nonneg (u i - v i), sq_nonneg (u i + v i)]
    _ ≤ 1 := by linarith

private theorem compare_clip {f g : V 5 → ℝ} {x y : V 5} {r s δ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 ≤ δ)
    (Q : V 5 ≃ₗ[ℝ] V 5) (hq : ∀ u, q (Q u) = q u)
    (h : ∀ u, q u ≤ 1 → clip (f (x + r • u)) ≤ clip (g (y + s • Q u)) + δ) :
    filterRaw 0 (fun _ => r/100) (envelope (r/100) f) x ≤
    filterRaw 0 (fun _ => s/100) (envelope (s/100) g) y + δ := by
  have hf := envelope_continuous (s:=r/100) (by positivity) f
  have hg := envelope_continuous (s:=s/100) (by positivity) g
  rw [filtered_eq_avg (.refl ..) (fun _ => rfl) hf, filtered_eq_avg Q hq hg]
  simp only [LinearEquiv.refl_apply]
  have hc : Continuous Q := Q.toLinearMap.continuous_of_finiteDimensional
  refine avg_cmp (hf.comp' (by fun_prop)) (hg.comp' (by fun_prop)) ?_
  intro u hu
  refine envelope_le (add_nonneg envelope_nonneg hd) ?_
  intro v hv
  have he := le_envelope (s:=s/100) (x:=y + (s/100) • Q u) (f:=g) (Q v)
  have hc := h _ (q_two hu hv)
  rw [map_smul, map_add] at hc
  rw [hq] at he
  have id (z : V 5) (a : ℝ) (b c : V 5) :
      z + a • (1/100 : ℝ) • (b+c) = z + (a/100) • b + (a/100) • c := by
    rw [smul_smul, mul_one_div, smul_add, add_assoc]
  rw [id, id] at hc
  linarith only [hc, he]

section

variable {f g : View → ℝ} {x y : View} {r s δ : ℝ}

private theorem muffle_compare_clip
    (hr : 0 < r) (hs : 0 < s) (hd : 0 ≤ δ)
    (Q : View ≃ₗ[ℝ] View) (hq : ∀ u, weight (Q u) = weight u)
    (h : ∀ u, weight u ≤ 1 → clip (f (x + r • u)) ≤ clip (g (y + s • Q u)) + δ) :
    muffle r f x ≤ muffle s g y + δ := by
  let e : View ≃ₗ[ℝ] V 5 := (txCLE 4).toLinearEquiv
  have hw (z : View) : weight z = q (e z) := weight_eq z
  exact compare_clip (f := fun v => f (e.symm v)) (g := fun v => g (e.symm v))
    (x:=e x) (y:=e y) hr hs hd (e.symm.trans (Q.trans e))
    (fun v => by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hw, hq, hw, e.apply_symm_apply])
    (by
      intro v hv
      simp only [map_add, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact h _ (by rwa [hw, LinearEquiv.apply_symm_apply]))

private theorem muffle_le
    (hr : 0 < r) (hs : 0 < s) (hd : 0 ≤ δ)
    (Q : View ≃ₗ[ℝ] View) (hq : ∀ u, weight (Q u) = weight u)
    (h : ∀ u, weight u ≤ 1 → f (x + r • u) ≤ g (y + s • Q u) + δ) :
    muffle r f x ≤ muffle s g y + δ :=
  muffle_compare_clip hr hs hd Q hq fun u hu => clip_mono hd (h u hu)

/-- Local comparison; we can compare in either order without changing coordinates. -/
theorem muffle_compare
    (hr : 0 < r) (hs : 0 < s) (hd : 0 ≤ δ) {t : ℝ} (ht : t = 1 ∨ t = -1)
    (Q : View ≃ₗ[ℝ] View) (hq : ∀ u, weight (Q u) = weight u)
    (h : ∀ u, weight u ≤ 1 → t * (f (x + r • u) - g (y + s • Q u)) ≤ δ) :
    t * (muffle r f x - muffle s g y) ≤ δ := by
  rcases ht with rfl | rfl
  · rw [one_mul, sub_le_iff_le_add']
    apply muffle_le hr hs hd Q hq
    exact fun u hu => by linarith only [h u hu]
  · have hi (v : View) : weight (Q.symm v) = weight v := by
      rw [← hq, Q.apply_symm_apply]
    rw [neg_one_mul, neg_sub, sub_le_iff_le_add']
    apply muffle_le hs hr hd Q.symm hi
    intro u hu
    specialize h (Q.symm u) (by rwa [hi])
    rw [Q.apply_symm_apply] at h
    linarith only [h]

theorem muffle_const (r : ℝ) (x : View) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    muffle r (fun _ => a) x = a := by
  have ha' : clip a = a := by rw [clip, max_eq_right ha.1, min_eq_right ha.2]
  have he : envelope (r/100) (fun _ => a) = fun _ => a := by
    funext v
    refine le_antisymm (envelope_le ha.1 ?_)
      ((le_of_eq ha'.symm).trans (self_le_envelope (f:=fun _ => a) (x:=v)))
    intro u _
    rw [ha']
    exact sub_le_self _ (q_nonneg u)
  rw [muffle, he, filterRaw_const]

theorem muffle_range (hr : 0 < r) (f : View → ℝ) (x) :
    muffle r f x ∈ Set.Icc 0 1 := by
  constructor
  · have h := muffle_compare_clip (f:=fun _ => 0) (g:=f) (x:=x) (y:=x) hr hr (le_refl 0)
      (.refl ..) (fun _ => rfl) (fun _ _ => by
        rw [show clip 0 = 0 by simp [clip], add_zero]; exact clip_nonneg _)
    rwa [muffle_const _ _ ⟨le_rfl, zero_le_one⟩, add_zero] at h
  · have h := muffle_compare_clip (f:=f) (g:=fun _ => 1) (x:=x) (y:=x) hr hr (le_refl 0)
      (.refl ..) (fun _ => rfl) (fun _ _ => by
        rw [show clip 1 = 1 by simp [clip], add_zero]; exact clip_le _)
    rwa [muffle_const _ _ ⟨zero_le_one, le_rfl⟩, add_zero] at h

end

end

/-!
## Veil

Even if the raw input does not model anything at zoom, its muffled
version always does (for a width reading a positive element). Moreover
we get uniform regularity at any corresponding price.
-/

section

open Ultra ZoomCalc

def flatMask (ρ : ℝ) (F : View → ℝ) : V 5 → ℝ :=
  filterRaw 0 (fun _ => ρ/100) (envelope (ρ/100) fun y => F (y 0, sp y))

variable [Zoom]

/-- Mask at zoom obtained from any raw input. -/
def veil (ρ : Hy ℝ) (F : Hy (View → ℝ)) (x : Pin) : K :=
  shadowZ (KV 5) K (flatMask ρ F) (ktx x.1 x.2)

variable [FilterTheory] [TransferTheory]
variable {ρ : Hy ℝ} {r : K}

private theorem rate {w : ℝ} (hr : 0 < r) (hρ : Reads r ρ) (hw : Low w r)
    (F : Hy (View → ℝ)) :
    RateZ (flatMask ρ F) (Set.univ : Set (KV 5)) 0 w := by
  have hs : Reads (r/100) (ρ/100) := hρ.div (.ofNat _) (by norm_num)
  have hl : Low w (r/100) := by
    simpa only [sub_zero] using hw.div (.ofNat 100) (by norm_num)
  have hp := hs.ev_pos (by positivity)
  apply boxRateZ_const_iff.mp
  unfold flatMask
  refine filterRaw_boxRate (.const _) (hp.mono (fun h _ => h))
    (hp.mono (fun h => envelope_continuous h _)) (fun _ => hs.low_iff.mp hl) ?_
  intro _ _ _ _ _ _
  exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro; rw [stepR_zero]; exact norm_envelope ..))

theorem veil_models (hr : 0 < r) (hρ : Reads r ρ) (F : Hy (View → ℝ)) :
    Models (veil ρ F) (muffle ρ F) := by
  obtain ⟨w, hw⟩ := exists_low hr.ne'
  intro x _ x' hx
  exact (rate hr hρ hw F).tame.models_shadowZ (B:=K) (Set.mem_univ _) (hx.fst.ktx hx.snd)

theorem veil_uniform {w : ℝ} (hr : 0 < r) (hρ : Reads r ρ) (hw : Low w r)
    (F : Hy (View → ℝ)) :
    UniformZ w (veil ρ F) := by
  refine ⟨⟨_, veil_models hr hρ F⟩, ?_⟩
  intro x f hf hm
  have hg := ((rate hr hρ hw F).mono (Set.subset_univ
    (disc w (ktx x.1 x.2)))).hol_shadowZ (B:=K)
  refine hg (hf.fst.ktx hf.snd) ?_
  intro t ht
  change High _ (_ - _)
  rw [← ktx_sub]
  have h : High w (f t - x) := hm ht
  exact h.fst.ktx h.snd

theorem veil_range (hr : 0 < r) (hρ : Reads r ρ) (F : Hy (View → ℝ)) (x : Pin) :
    veil ρ F x ∈ Set.Icc 0 1 := by
  have hx := veil_models hr hρ F (Set.mem_univ _) (.rep x)
  exact ⟨hx.nonneg ((hρ.ev_pos hr).mono fun h => (muffle_range h _ _).1),
    hx.le .one ((hρ.ev_pos hr).mono fun h => (muffle_range h _ _).2)⟩

theorem veil_const {a : K} {c : Hy ℝ} (hr : 0 < r) (hρ : Reads r ρ)
    (hc : Reads a c) (h : Ev (c ∈ Set.Icc 0 1)) (x : Pin) :
    veil ρ (fun _ => c) x = a :=
  (veil_models hr hρ _ (Set.mem_univ x) (.rep x)).eq hc
    (h.mono fun h => muffle_const _ _ h)

variable {σ : Hy ℝ} {x y : Pin} {xr yr : Hy View} {F G : Hy (View → ℝ)}
variable {Q : Hy (View ≃ₗ[ℝ] View)}

/-- Comparison by testing all raw points. -/
theorem veil_cmp (hr : 0 < r) (hρ : Reads r ρ) (hσ : Reads r σ)
    (hx : Reads x xr) (hy : Reads y yr)
    (hq : Ev (∀ u, weight (Q u) = weight u)) {t : ℝ} (ht : t = 1 ∨ t = -1)
    (h : ∀ u : Hy View, Ev (weight u ≤ 1) →
      ∃ a : K, K.real t * a ≤ 0 ∧
        Reads a (F (xr + ρ • u) - G (yr + σ • Q u))) :
    K.real t * (veil ρ F x - veil σ G y) ≤ 0 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  refine ((Reads.real t).mul ((veil_models hr hρ F (Set.mem_univ _) hx).sub
    (veil_models hr hσ G (Set.mem_univ _) hy))).le (.rep d) ?_
  have hp : Ev (∀ u, weight u ≤ 1 →
      t * (F (xr + ρ • u) - G (yr + σ • Q u)) ≤ rep d) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨a, ha, ha'⟩ := h u hu
    exact (((Reads.real t).mul ha').ev_lt (.rep d) (ha.trans_lt hd)).mono
      (fun h => h.le)
  filter_upwards [hρ.ev_pos hr, hσ.ev_pos hr, (Reads.rep d).ev_pos hd, hq, hp]
    with i h1 h2 h3 h4 h5
  exact muffle_compare h1 h2 h3.le ht Q h4 h5

theorem veil_eq (hr : 0 < r) (hρ : Reads r ρ) (hσ : Reads r σ)
    (hx : Reads x xr) (hy : Reads y yr)
    (hq : Ev (∀ u, weight (Q u) = weight u))
    (h : ∀ u : Hy View, Ev (weight u ≤ 1) →
      Reads (0 : K) (F (xr + ρ • u) - G (yr + σ • Q u))) :
    veil ρ F x = veil σ G y := by
  have hm {t} (ht : t = 1 ∨ t = -1) :=
    veil_cmp hr hρ hσ hx hy hq ht fun u hu => ⟨0, by simp, h u hu⟩
  apply le_antisymm
  · simpa [sub_nonpos] using hm (.inl rfl)
  · simpa [sub_nonpos] using hm (.inr rfl)

end

/-! ## Muffle Theory -/

section

open Ultra ZoomCalc Canals

/-- Euclidean axial symmetries of the five-dimensional mask domain. -/
def turn (z : ℝ) : View ≃ₗ[ℝ] View :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (rotation z)

def flip (s : ℝ) (h : |s| = 1) : View ≃ₗ[ℝ] View :=
  have he (x : ℝ) : s * (s * x) = x := by
    rw [← mul_assoc, ← sq, ← sq_abs, h, one_pow, one_mul]
  let e : ℝ ≃ₗ[ℝ] ℝ := {
    toFun := (s * ·)
    invFun := (s * ·)
    left_inv := he
    right_inv := he
    map_add' := mul_add s
    map_smul' := by intro c x; dsimp; ring
  }
  e.prodCongr reversal

private theorem weight_rad (u : View) : weight u = u.1 ^ 2 + rad u.2 ^ 2 := by
  rw [rad_sq]
  simp [weight, dotProduct, sq]

theorem weight_turn (z : ℝ) (u : View) : weight (turn z u) = weight u := by
  rw [weight_rad, weight_rad]
  exact congrArg (fun t => u.1 ^ 2 + t ^ 2) (rad_rot z u.2)

theorem weight_flip (s : ℝ) (h) (u : View) : weight (flip s h u) = weight u := by
  rw [weight_rad, weight_rad]
  change (s * _) ^ 2 + rad (Ax.rev _) ^ 2 = _
  rw [mul_pow, ← sq_abs s, h, one_pow, one_mul, rad_rev]

section Zoom

variable [Zoom]

private theorem reads_turn {z : K} {u : Pin} {t : Hy ℝ} {v : Hy View}
    (hz : Reads z t) (hu : Reads u v) :
    Reads (u.1, AxK.rot z u.2) (turn t v) := by
  refine hu.fst.pair ?_
  have g := hu.snd.apply
  rw [reads_pi_iff]
  intro i
  fin_cases i
  · exact g 0
  · exact (hz.cos.mul (g 1)).sub (hz.sin.mul (g 2))
  · exact (hz.sin.mul (g 1)).add (hz.cos.mul (g 2))
  · exact g 3

private theorem reads_flip {s : K} {u : Pin} (t : ℝ) (h) {v : Hy View}
    (hs : Reads s t) (hu : Reads u v) :
    Reads (s * u.1, AxK.rev u.2) (flip t h v) := by
  refine (hs.mul hu.fst).pair ?_
  have g := hu.snd.apply
  rw [reads_pi_iff]
  intro i
  fin_cases i
  · exact (g 0).neg
  · exact g 1
  · exact (g 2).neg
  · exact (g 3).neg

variable [GenericTheory]

theorem read_in_ball {r : K} {u : Hy View}
    (hr : 0 < r) (hu : Ev (weight u ≤ 1)) :
    ∃ v : Pin, (∀ ⦃ρ : Hy ℝ⦄, Reads r ρ → Reads v (ρ • u)) ∧ Cart.size v ≤ r := by
  have hn : Ev (‖u‖ ≤ 1) := hu.mono fun h => norm_le_one h
  have hm : Moderate ‖u‖ := .of_le (.of_forall (norm_nonneg _)) hn
  have hv : Reads (ofZ Pin u) u := hm.reads_ofZ
  have hs : Cart.size (ofZ Pin u) ≤ 1 := by
    rw [Cart.size_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rintro (i|⟨i, j⟩)
    · exact hv.fst.abs.le .one (hn.mono fun h => (le_max_left ..).trans h)
    · exact (hv.snd.apply i).abs.le .one (hn.mono fun h =>
        (norm_le_pi_norm _ _).trans ((le_max_right ..).trans h))
  refine ⟨_, fun _ hρ => hρ.smul hv, ?_⟩
  rw [Cart.size_smul, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hs

variable [FilterTheory] [TransferTheory]
variable {r : K} {ρ σ : Hy ℝ} {f g : Pin → K} {F G : Hy (View → ℝ)}
variable {x y : Pin}

private theorem mono_veil
    (hr : 0 < r) (hρ : Reads r ρ) (hσ : Reads r σ)
    (hf : Models f F) (hg : Models g G)
    (h : ∀ u, Cart.size u ≤ r → f (x + u) ≤ g (y + u)) :
    veil ρ F x ≤ veil σ G y := by
  suffices K.real 1 * (veil ρ F x - veil σ G y) ≤ 0 by
    simpa [sub_nonpos] using this
  refine veil_cmp (Q:=LinearEquiv.refl ..) hr hρ hσ (.rep x) (.rep y)
    (.of_forall (fun _ => rfl)) (.inl rfl) ?_
  intro u hu
  obtain ⟨v, hv, hs⟩ := read_in_ball hr hu
  have ha := hf (Set.mem_univ _) ((Reads.rep x).add (hv hρ))
  have hb := hg (Set.mem_univ _) ((Reads.rep y).add (hv hσ))
  exact ⟨_, by simpa [sub_nonpos] using h v hs, ha.sub hb⟩

private theorem consistent
    (hr : 0 < r) (hρ : Reads r ρ) (hf : Models f F) :
    Models (muffleK r f) (muffle ρ F) := by
  suffices h : ∃ m, ∀ (σ : Hy ℝ) (G : Hy (View → ℝ)),
      Reads r σ → Models f G → Models m (muffle σ G) from
    Classical.epsilon_spec h ρ F hρ hf
  refine ⟨veil ρ F, ?_⟩
  intro σ G hσ hg
  have he : veil ρ F = veil σ G := funext fun x =>
    le_antisymm (mono_veil hr hρ hσ hf hg fun _ _ => le_rfl)
      (mono_veil hr hσ hρ hg hf fun _ _ => le_rfl)
  rw [he]
  exact veil_models hr hσ _

private theorem as_veil
    (hr : 0 < r) (hf : Models f F) : muffleK r f = veil (rep r) F :=
  funext fun x => (consistent hr (.rep r) hf (Set.mem_univ x) (.rep x)).uniq
    (veil_models hr (.rep r) F (Set.mem_univ x) (.rep x))

private theorem covariant
    (hr : 0 < r) (Q : Hy (View ≃ₗ[ℝ] View)) (q : Pin → Pin)
    (hq : Ev (∀ u, weight (Q u) = weight u))
    (mq : ∀ ⦃a : Pin⦄ ⦃b : Hy View⦄, Reads a b → Reads (q a) (Q b))
    (hf : Lifts f) (hg : Lifts g)
    (h : ∀ u, Cart.size u ≤ r → f (x + u) = g (y + q u)) :
    muffleK r f x = muffleK r g y := by
  obtain ⟨F, hf⟩ := hf
  obtain ⟨G, hg⟩ := hg
  rw [as_veil hr hf, as_veil hr hg]
  refine veil_eq hr (.rep r) (.rep r) (.rep x) (.rep y) hq ?_
  intro u hu
  obtain ⟨v, hv, hs⟩ := read_in_ball hr hu
  have ha := hf (Set.mem_univ _) ((Reads.rep x).add (hv (.rep r)))
  have hb := hg (Set.mem_univ _) ((Reads.rep y).add (mq (hv (.rep r))))
  simpa only [h v hs, sub_self, map_smul] using ha.sub hb

private theorem const
    (hr : 0 < r) {a : K} (ha : a ∈ Set.Icc 0 1) (x : Pin) :
    muffleK r (fun _ => a) x = a := by
  let b : Hy ℝ := min 1 (max 0 (rep a))
  have hb : Reads a b := by
    simpa only [max_eq_right ha.1, min_eq_right ha.2] using
      Reads.one.min (Reads.zero.max (.rep a))
  have hm : Models (fun _ : Pin => a) (fun _ => b) := fun _ _ _ _ => hb
  rw [as_veil hr hm]
  exact veil_const hr (.rep r) hb
    (.of_forall ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩) x

private theorem shift (hr : 0 < r) (hf : Lifts f) (hg : Lifts g)
    (h : ∀ u, Cart.size u ≤ r → f (x + u) = g (y + u)) :
    muffleK r f x = muffleK r g y :=
  covariant hr (.refl ..) id (.of_forall (fun _ => rfl)) (fun _ _ h => h) hf hg h

private theorem result (hr : 0 < r) (hf : Lifts f) : Laws r f where
  regular hw := by
    obtain ⟨F, hf⟩ := hf
    rw [as_veil hr hf]
    exact veil_uniform hr (.rep r) hw F
  range x := by
    obtain ⟨F, hf⟩ := hf
    rw [as_veil hr hf]
    exact veil_range hr (.rep r) F x
  constant {x a} ha h := by
    refine (shift hr hf (.const a) ?_).trans (const hr ha x)
    exact fun u hu => h _ (by simpa)
  mono hg h := by
    obtain ⟨F, hf⟩ := hf
    obtain ⟨G, hg⟩ := hg
    rw [as_veil hr hf, as_veil hr hg]
    exact mono_veil hr (.rep r) (.rep r) hf hg h
  shift := shift hr hf
  rotate z := covariant hr (turn (rep z)) (fun u => (u.1, AxK.rot z u.2))
    (.of_forall (weight_turn _)) (fun _ _ => reads_turn (.rep z)) hf
  reverse {g x y s} hg hs h := by
    obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, |t| = 1 ∧ Reads s t := by
      rcases (abs_eq zero_le_one).mp hs with rfl|rfl
      · exact ⟨1, abs_one, .one⟩
      · exact ⟨-1, by simp, Reads.one.neg⟩
    exact covariant hr (flip t ht) (fun u => (s * u.1, AxK.rev u.2))
      (.of_forall (weight_flip t ht)) (fun _ _ => reads_flip t ht ht') hf hg h

end Zoom

theorem theory [GenericTheory] [FilterTheory] [TransferTheory] : Theory where
  laws := result
  models := consistent

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Muffle.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Muffle
