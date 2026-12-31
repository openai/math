module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Brightness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Spaces with a momentum variable

The extra variable is ambient, including the radial cutoff of `Gas.Profile`.
For instance we measure a launch field by a phase gauge in base dimension
three, and the brightness by a phase gauge in base dimension four.

We also pack these fields into ordinary fields on a larger cylinder, using
homogeneity for the additional radial coordinate. This is convenient e.g.
to approximate by smooth fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Cyl _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances

abbrev Phase (n : ℕ) := V n → V 3 → ℝ

variable {n : ℕ}

structure IsPhase (l : ℕ) (k : ℕ∞ω) (F : Phase n) : Prop where
  at_zero : F 0 = 0
  profile (x) : Profile l (F x)
  contDiffAt {x p} : x ≠ 0 → ContDiffAt ℝ k (Function.uncurry F) (x, p)

/-- Pointwise jet norm, in cylinder scale. -/
def pnorm (k : ℕ) (F : Phase n) (x : V n) (p : V 3) : ℝ :=
  jnorm k (Function.uncurry (dilate (rad x) F)) (dir x, p)

structure PhaseBall (l k : ℕ) (F : Phase n) (r : ℝ) : Prop where
  isPhase : IsPhase l k F
  nonneg : 0 ≤ r
  bound {x p} : x ≠ 0 → pnorm k F x p ≤ r

def phaseGauge (l k : ℕ) : Gauge (Phase n) := ⟨PhaseBall l k⟩

variable {F G : Phase n} {l l' : ℕ} {x : V n} {p : V 3}

namespace IsPhase

variable {k : ℕ∞ω}

theorem of_le (h : IsPhase l k F) {k' : ℕ∞ω} (hk : k' ≤ k) : IsPhase l k' F where
  at_zero := h.at_zero
  profile := h.profile
  contDiffAt hx := (h.contDiffAt hx).of_le hk

protected theorem zero : IsPhase l k (0 : Phase n) where
  at_zero := rfl
  profile _ := Profile.zero
  contDiffAt _ := contDiffAt_const

protected theorem add (h : IsPhase l k F) (g : IsPhase l k G) : IsPhase l k (F + G) where
  at_zero := by rw [Pi.add_apply, h.at_zero, g.at_zero, add_zero]
  profile x := (h.profile x).add (g.profile x)
  contDiffAt hx := (h.contDiffAt hx).add (g.contDiffAt hx)

protected theorem sub (h : IsPhase l k F) (g : IsPhase l k G) : IsPhase l k (F - G) where
  at_zero := by rw [Pi.sub_apply, h.at_zero, g.at_zero, sub_self]
  profile x := (h.profile x).sub (g.profile x)
  contDiffAt hx := (h.contDiffAt hx).sub (g.contDiffAt hx)

protected theorem smul (h : IsPhase l k F) (a : ℝ) : IsPhase l k (a • F) where
  at_zero := by rw [Pi.smul_apply, h.at_zero, smul_zero]
  profile x := (h.profile x).smul a
  contDiffAt hx := (h.contDiffAt hx).const_smul a

protected theorem neg (h : IsPhase l k F) : IsPhase l k (-F) := by
  simpa only [neg_smul, one_smul] using h.smul (-1)

protected theorem mul (h : IsPhase l k F) (g : IsPhase l' k G) : IsPhase (l+l') k (F * G) where
  at_zero := by rw [Pi.mul_apply, h.at_zero, zero_mul]
  profile x := (h.profile x).mul (g.profile x)
  contDiffAt hx := (h.contDiffAt hx).mul (g.contDiffAt hx)

protected theorem dilate (h : IsPhase l k F) {a : ℝ} (ha : 0 < a) : IsPhase l k (dilate a F) where
  at_zero := by rw [dilate_apply, smul_zero, h.at_zero]
  profile _ := h.profile _
  contDiffAt hx := by
    refine ContDiffAt.comp (f := fun z : V n × V 3 => (a • z.1, z.2)) _ (h.contDiffAt ?_) ?_
    · exact smul_ne_zero ha.ne' hx
    · exact (contDiffAt_fst.const_smul a).prodMk contDiffAt_snd

protected theorem scroll (h : IsPhase l k F) (j : ℤ) : IsPhase l k (scroll j F) :=
  h.dilate (by positivity)

theorem at_dir (h : IsPhase l k F) (hx : x ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry (dilate (rad x) F)) (dir x, p) :=
  (h.dilate (rad_pos_iff.mpr hx)).contDiffAt (dir_eq_zero.not.mpr hx)

end IsPhase

/-! ## Pointwise bounds -/

variable {k : ℕ}

theorem abs_le_pnorm : |F x p| ≤ pnorm k F x p := by
  refine le_trans ?_ (norm_le_jnorm ..)
  rw [Function.uncurry_apply_pair, dilate_apply, rad_smul_dir, Real.norm_eq_abs]

theorem pnorm_mono {j : ℕ} (h : j ≤ k) : pnorm j F x p ≤ pnorm k F x p := jnorm_mono h

theorem pnorm_zero_field : pnorm k (0 : Phase n) x p = 0 :=
  (jnorm_const k (0 : ℝ) _).trans norm_zero

theorem pnorm_add (h : IsPhase l k F) (g : IsPhase l k G) (hx : x ≠ 0) :
    pnorm k (F + G) x p ≤ pnorm k F x p + pnorm k G x p :=
  jnorm_add (h.at_dir hx) (g.at_dir hx)

theorem pnorm_smul (h : IsPhase l k F) (a : ℝ) (hx : x ≠ 0) :
    pnorm k (a • F) x p = |a| * pnorm k F x p :=
  jnorm_const_smul a (h.at_dir hx)

theorem pnorm_mul (h : IsPhase l k F) (g : IsPhase l' k G) (hx : x ≠ 0) :
    pnorm k (F * G) x p ≤ 2 ^ k * pnorm k F x p * pnorm k G x p :=
  jnorm_mul (h.at_dir hx) (g.at_dir hx)

theorem pnorm_dilate {a : ℝ} (ha : 0 < a) :
    pnorm k (dilate a F) x p = pnorm k F (a • x) p := by
  rw [pnorm, pnorm, ← dilate_mul, rad_smul, abs_of_pos ha, dir_smul ha, mul_comm _ a]

theorem pnorm_scroll (j : ℤ) : pnorm k (scroll j F) x p = pnorm k F (dy j x) p :=
  pnorm_dilate (by positivity)

/-! ## Gauge laws -/

variable {r s : ℝ}

namespace PhaseBall

theorem abs_le (h : PhaseBall l k F r) : |F x p| ≤ r := by
  by_cases e : x = 0
  · subst x; rw [h.isPhase.at_zero, Pi.zero_apply, abs_zero]; exact h.nonneg
  exact abs_le_pnorm.trans (h.bound e)

theorem of_le (h : PhaseBall l k F r) {j : ℕ} (hle : j ≤ k) : PhaseBall l j F r where
  isPhase := h.isPhase.of_le (by exact_mod_cast hle)
  nonneg := h.nonneg
  bound hx := (pnorm_mono hle).trans (h.bound hx)

protected theorem dilate (h : PhaseBall l k F r) {a : ℝ} (ha : 0 < a) :
    PhaseBall l k (dilate a F) r where
  isPhase := h.isPhase.dilate ha
  nonneg := h.nonneg
  bound hx := (pnorm_dilate ha).trans_le (h.bound (smul_ne_zero ha.ne' hx))

protected theorem scroll (h : PhaseBall l k F r) (j : ℤ) : PhaseBall l k (scroll j F) r :=
  h.dilate (by positivity)

protected theorem mul (h : PhaseBall l k F r) (g : PhaseBall l' k G s) :
    PhaseBall (l+l') k (F * G) (2 ^ k * r * s) where
  isPhase := h.isPhase.mul g.isPhase
  nonneg := mul_nonneg (mul_nonneg (by positivity) h.nonneg) g.nonneg
  bound hx := (pnorm_mul h.isPhase g.isPhase hx).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (h.bound hx) (by positivity))
    (g.bound hx) (jnorm_nonneg ..) (mul_nonneg (by positivity) h.nonneg)

end PhaseBall

theorem phaseGauge_ball : phaseGauge l k F r ↔ PhaseBall l k F r := .rfl

theorem phaseGauge_valid : (phaseGauge (n := n) l k).Valid where
  nonneg _ _ h := h.2
  mono _ _ _ h hrs := ⟨h.1, h.2.trans hrs, fun hx => (h.3 hx).trans hrs⟩
  closed _ _ h := ⟨(h _ (lt_add_one _)).1,
    le_of_forall_gt_imp_ge_of_dense fun _ hs => (h _ hs).2,
    fun hx => le_of_forall_gt_imp_ge_of_dense fun _ hs => (h _ hs).3 hx⟩
  zero := ⟨.zero, le_rfl, fun _ => pnorm_zero_field.le⟩
  add _ _ _ _ h g := ⟨h.1.add g.1, add_nonneg h.2 g.2,
    fun hx => (pnorm_add h.1 g.1 hx).trans (add_le_add (h.3 hx) (g.3 hx))⟩
  smul a _ _ h := ⟨h.1.smul a, mul_nonneg (abs_nonneg _) h.2,
    fun hx => (pnorm_smul h.1 a hx).trans_le (mul_le_mul_of_nonneg_left (h.3 hx) (abs_nonneg _))⟩

theorem phaseGauge_separated : (phaseGauge (n := n) l k).Separated := by
  intro F h
  funext x p
  exact abs_nonpos_iff.mp (PhaseBall.abs_le h)

/-! ## Packing -/

/-- Pair the position and momentum as extra homogeneous coordinates,
restoring the dimensionless momentum. -/
def pairOf (z : V (n+3)) : V n × V 3 :=
  let w := (vprod n 3).symm z
  (w.1, (rad w.1)⁻¹ • w.2)

/-- Homogeneous coordinates for position and unit momentum. -/
def joined (w : V n × V 3) : V (n+3) :=
  vprod n 3 (w.1, rad w.1 • dir w.2)

def pack : Phase n →ₗ[ℝ] V (n+3) → ℝ where
  toFun F z := F (pairOf z).1 (pairOf z).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unpack (l : ℕ) : (V (n+3) → ℝ) →ₗ[ℝ] Phase n where
  toFun W x p := chi (rad p)^l * W (joined (x,p))
  map_add' _ _ := by funext x p; exact mul_add _ _ _
  map_smul' _ _ := by funext x p; exact mul_left_comm _ _ _

variable {W : V (n+3) → ℝ}

theorem pack_apply (z : V (n+3)) : pack F z = F (pairOf z).1 (pairOf z).2 := rfl

theorem unpack_apply : unpack l W x p = chi (rad p)^l * W (joined (x,p)) := rfl

theorem unpack_profile : Profile l (unpack l W x) :=
  Profile.mk (fun p => W (vprod n 3 (x, rad x • p)))

theorem pairOf_joined (hx : x ≠ 0) : pairOf (joined (x,p)) = (x, dir p) := by
  simp [pairOf, joined, inv_smul_smul₀ (rad_eq_zero.not.mpr hx)]

@[simp] theorem pairOf_zero : pairOf (n := n) 0 = 0 := by simp [pairOf]

@[simp] theorem joined_zero : joined ((0 : V n),p) = 0 := by simp [joined]

theorem pack_at_zero (h : F 0 = 0) : pack F 0 = 0 := by
  rw [pack_apply, pairOf_zero]; simp [h]

theorem unpack_at_zero (h : W 0 = 0) : unpack l W 0 = 0 := by
  funext p; rw [unpack_apply, joined_zero, h, mul_zero]; rfl

theorem unpack_pack (h : F 0 = 0) (g : ∀ x, Profile l (F x)) : unpack l (pack F) = F := by
  funext x p
  by_cases hx : x = 0
  · rw [hx, unpack_at_zero (pack_at_zero h), h]
  · rw [unpack_apply, pack_apply, pairOf_joined hx]
    exact (g x p).symm

variable {a : ℝ}

theorem pairOf_smul (ha : 0 < a) (z : V (n+3)) :
    pairOf (a • z) = (a • (pairOf z).1, (pairOf z).2) := by
  simp only [pairOf, map_smul, Prod.smul_fst, Prod.smul_snd,
    rad_smul, abs_of_pos ha, mul_inv_rev, mul_smul, inv_smul_smul₀ ha.ne']

theorem joined_smul (ha : 0 < a) : joined (a • x,p) = a • joined (x,p) := by
  rw [joined, joined, ← map_smul]
  simp only [rad_smul, abs_of_pos ha, mul_smul]; rfl

theorem pack_dilate (ha : 0 < a) : pack (dilate a F) = dilate a (pack F) := by
  funext z
  rw [pack_apply, dilate_apply, dilate_apply, pack_apply, pairOf_smul ha]

theorem unpack_dilate (ha : 0 < a) : unpack l (dilate a W) = dilate a (unpack l W) := by
  funext x p
  rw [unpack_apply, dilate_apply, dilate_apply, unpack_apply, joined_smul ha]

theorem pack_scroll (j : ℤ) : pack (scroll j F) = scroll j (pack F) :=
  pack_dilate (by positivity)

theorem unpack_scroll (j : ℤ) : unpack l (scroll j W) = scroll j (unpack l W) :=
  unpack_dilate (by positivity)

/-! ### Smoothness of packing -/

variable {z : V (n+3)} {m : ℕ∞ω}

/-- The closed cone containing the support of packed fields. -/
def cone : Set (V (n+3)) := {z |
  rad ((vprod n 3).symm z).2 ≤ 5 / 4 * rad ((vprod n 3).symm z).1}

theorem isClosed_cone : IsClosed (cone (n := n)) := by
  refine isClosed_le (continuous_rad.comp (continuous_snd.comp ?_))
    (continuous_const.mul (continuous_rad.comp (continuous_fst.comp ?_)))
  all_goals exact (vprod _ _).symm.continuous

theorem pairOf_fst_ne_zero (hc : z ∈ cone) (hz : z ≠ 0) : (pairOf z).1 ≠ 0 := by
  intro h
  change ((vprod n 3).symm z).1 = 0 at h
  change (_ : ℝ) ≤ _ at hc
  rw [h, rad_zero, mul_zero] at hc
  apply hz
  apply (vprod n 3).symm.injective
  rw [map_zero]
  exact Prod.ext h (rad_eq_zero.mp (hc.antisymm (rad_nonneg _)))

theorem mem_cone (hl : l ≠ 0) (h : IsPhase l m F) (hz : pack F z ≠ 0) : z ∈ cone := by
  let w := (vprod n 3).symm z
  change F w.1 ((rad w.1)⁻¹ • w.2) ≠ 0 at hz
  have hw : w.1 ≠ 0 := by
    intro he
    rw [he, h.at_zero] at hz
    exact hz rfl
  have hr := rad_pos_iff.mpr hw
  have hs := ((h.profile w.1).support hl hz).2
  rw [rad_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_comm] at hs
  exact hs.le

theorem pack_off_cone (hl : l ≠ 0) (h : IsPhase l m F) (hc : z ∉ cone) :
    pack F =ᶠ[𝓝 z] 0 := by
  filter_upwards [isClosed_cone.isOpen_compl.mem_nhds hc] with y hy
  exact not_ne_iff.mp fun he => hy (mem_cone hl h he)

theorem contDiffAt_pairOf (hz : (pairOf z).1 ≠ 0) : ContDiffAt ℝ m pairOf z := by
  change ((vprod n 3).symm z).1 ≠ 0 at hz
  have hv : ContDiffAt ℝ m (vprod n 3).symm z := (vprod _ _).symm.contDiff.contDiffAt
  exact hv.fst.prodMk (((contDiffAt_rad hz).comp (f := fun y => ((vprod n 3).symm y).1) z hv.fst).inv
    (rad_eq_zero.not.mpr hz) |>.smul hv.snd)

theorem joined_ne_zero {w : V n × V 3} (hw : w.1 ≠ 0) : joined w ≠ 0 := by
  intro h
  rw [joined, EmbeddingLike.map_eq_zero_iff] at h
  exact hw (congrArg Prod.fst h)

theorem contDiffAt_joined {w : V n × V 3} (hx : w.1 ≠ 0) (hp : w.2 ≠ 0) :
    ContDiffAt ℝ m joined w :=
  (vprod n 3).contDiff.contDiffAt.comp _
    (contDiffAt_fst.prodMk (((contDiffAt_rad hx).comp _ contDiffAt_fst).smul
      ((contDiffAt_dir hp).comp _ contDiffAt_snd)))

/-- Momentum shell containing support of unpacked fields. -/
def shell : Set (V 3) := rad ⁻¹' Icc (3/4) (5/4)

theorem isClosed_shell : IsClosed shell := isClosed_Icc.preimage continuous_rad

theorem ne_zero_of_mem_shell (hp : p ∈ shell) : p ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) hp.1)

theorem eq_zero_off_shell (hl : l ≠ 0) {U : V 3 → ℝ} (h : Profile l U) (hp : p ∉ shell) :
    U p = 0 :=
  not_ne_iff.mp fun he => hp (Ioo_subset_Icc_self (h.support hl he))

theorem off_shell (hl : l ≠ 0) (h : ∀ x, Profile l (F x)) {w : V n × V 3} (hp : w.2 ∉ shell) :
    Function.uncurry F =ᶠ[𝓝 w] 0 :=
  (continuous_snd.continuousAt.eventually
    (isClosed_shell.isOpen_compl.eventually_mem hp)).mono fun _ hy =>
      eq_zero_off_shell hl (h _) hy

theorem IsPhase.pack (h : IsPhase l m F) (hl : l ≠ 0) : IsCd m (pack F) where
  at_zero := pack_at_zero h.at_zero
  contDiffAt {z} hz := by
    by_cases hc : z ∈ cone
    · have hn := pairOf_fst_ne_zero hc hz
      exact ContDiffAt.comp (f := pairOf) z (h.contDiffAt hn) (contDiffAt_pairOf hn)
    · exact contDiffAt_const.congr_of_eventuallyEq (pack_off_cone hl h hc)

private theorem smooth_factor (hm : m ≤ ∞) (w : V n × V 3) :
    ContDiffAt ℝ m (fun y => chi (rad y.2)^l) w :=
  (((contDiff_chi_rad.of_le hm).comp contDiff_snd).pow _).contDiffAt

theorem isPhase_unpack (h : IsCd m W) (hl : l ≠ 0) (hm : m ≤ ∞) :
    IsPhase l m (unpack l W) where
  at_zero := unpack_at_zero h.at_zero
  profile _ := unpack_profile
  contDiffAt {x p} hx := by
    by_cases hp : p ∈ shell
    · exact (smooth_factor hm (x,p)).mul ((h.contDiffAt (joined_ne_zero (w := (x,p)) hx)).comp
        _ (contDiffAt_joined hx (ne_zero_of_mem_shell hp)))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (off_shell hl (fun _ => unpack_profile) hp)

section Params

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : E}

theorem contDiffAt_pack (hl : l ≠ 0) {f : E → Phase n}
    (hf : ∀ᶠ s in 𝓝 t, IsPhase l m (f s))
    (hd : ∀ x p, x ≠ 0 → ContDiffAt ℝ m (fun w : E × V n × V 3 => f w.1 w.2.1 w.2.2) (t,x,p))
    (hz : z ≠ 0) :
    ContDiffAt ℝ m (fun w : E × V (n+3) => pack (f w.1) w.2) (t,z) := by
  by_cases hc : z ∈ cone
  · have hn := pairOf_fst_ne_zero hc hz
    exact ContDiffAt.comp (f := fun w => (w.1, pairOf w.2)) (t,z) (hd _ _ hn)
      (contDiffAt_fst.prodMk ((contDiffAt_pairOf hn).comp (f := Prod.snd) (t,z) contDiffAt_snd))
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually hf, continuous_snd.continuousAt.eventually
      (isClosed_cone.isOpen_compl.eventually_mem hc)] with w hw hs
    exact not_ne_iff.mp fun he => hs (mem_cone hl hw he)

theorem contDiffAt_unpack (hl : l ≠ 0) (hm : m ≤ ∞) {f : E → V (n+3) → ℝ}
    (hd : ∀ z, z ≠ 0 → ContDiffAt ℝ m (Function.uncurry f) (t,z)) (hx : x ≠ 0) :
    ContDiffAt ℝ m (fun w : E × V n × V 3 => unpack l (f w.1) w.2.1 w.2.2) (t,x,p) := by
  by_cases hp : p ∈ shell
  · exact ((smooth_factor hm (x,p)).comp (f := Prod.snd) (t,x,p) contDiffAt_snd).mul
      (ContDiffAt.comp (f := fun w => (w.1, joined w.2)) (t,x,p) (hd _ (joined_ne_zero hx))
        (contDiffAt_fst.prodMk
          ((contDiffAt_joined hx (ne_zero_of_mem_shell hp)).comp _ contDiffAt_snd)))
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.snd.continuousAt.eventually
      (isClosed_shell.isOpen_compl.eventually_mem hp)] with w hw
    exact eq_zero_off_shell hl unpack_profile hw

end Params

/-! ### Bounds for packing -/

theorem isCompact_shell : IsCompact shell :=
  (isCompact_rad_le (5/4)).of_isClosed_subset isClosed_shell fun _ h => h.2

theorem pnorm_nonneg : 0 ≤ pnorm k F x p := jnorm_nonneg ..

private theorem local_dilate (ha : 0 < a)
    (h : ContDiffAt ℝ k (Function.uncurry F) (a • x, p)) :
    jnorm k (Function.uncurry (dilate a F)) (x, p) ≤
      max 1 a ^ k * jnorm k (Function.uncurry F) (a • x, p) := by
  let L := (a • ContinuousLinearMap.id ℝ (V n)).prodMap (ContinuousLinearMap.id ℝ (V 3))
  have hlo : 0 ≤ max 1 a := by positivity
  have hL : ‖L‖ ≤ max 1 a := by
    apply L.opNorm_le_bound hlo
    intro w
    rw [Prod.norm_def (L w)]
    apply max_le
    · change ‖a • w.1‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_mul (le_max_right ..) (norm_fst_le _) (norm_nonneg _) hlo
    · exact (norm_snd_le w).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..))
  refine (jnorm_comp_clm (f := Function.uncurry F) (y := (x,p)) L h).trans ?_
  apply mul_le_mul_of_nonneg_right _ (jnorm_nonneg ..)
  exact pow_le_pow_left₀ (by positivity) (max_le (le_max_left ..) hL) _

theorem pnorm_le_local (h : IsPhase l k F) (hx : x ≠ 0) :
    pnorm k F x p ≤ max 1 (rad x) ^ k * jnorm k (Function.uncurry F) (x, p) := by
  nth_rw 3 [← rad_smul_dir x]
  exact local_dilate (rad_pos_iff.mpr hx) (by rw [rad_smul_dir]; exact h.contDiffAt hx)

theorem local_le_pnorm (h : IsPhase l k F) (hx : x ≠ 0) :
    jnorm k (Function.uncurry F) (x, p) ≤ max 1 (rad x)⁻¹ ^ k * pnorm k F x p := by
  have hr := rad_pos_iff.mpr hx
  have t := local_dilate (x := x) (p := p) (F := dilate (rad x) F) (inv_pos.mpr hr)
    (h.at_dir hx)
  rwa [← dilate_mul, inv_mul_cancel₀ hr.ne', dilate_one] at t

private theorem cd_inv (h : IsCd k W) (hz : z ≠ 0) :
    jnorm k W z ≤ max 1 (rad z)⁻¹ ^ k * cnorm k W z := by
  let L := (rad z)⁻¹ • ContinuousLinearMap.id ℝ (V (n+3))
  have hr := rad_pos_iff.mpr hz
  have hL : ‖L‖ ≤ (rad z)⁻¹ := by
    rw [show L = _ by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hd : ContDiffAt ℝ k (dilate (rad z) W) (L z) :=
    (h.contDiffAt (show rad z • L z ≠ 0 by
      change rad z • dir z ≠ 0; rwa [rad_smul_dir])).comp _ (contDiffAt_id.const_smul _)
  have t := jnorm_comp_clm L hd
  have he : (fun y => dilate (rad z) W (L y)) = W := by
    funext y
    change W (rad z • (rad z)⁻¹ • y) = _
    rw [smul_inv_smul₀ hr.ne']
  rw [he] at t
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (jnorm_nonneg ..))
  exact pow_le_pow_left₀ (by positivity) (max_le_max_left _ hL) _

private theorem pack_unit (n k l : ℕ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Phase n) (z : V (n+3)), IsPhase l k F → rad z = 1 →
      jnorm k (pack F) z ≤ C * pnorm k F (pairOf z).1 (pairOf z).2 := by
  let c (z : V (n+3)) := k.factorial * max 1 (rad (pairOf z).1)⁻¹ ^ k *
    max 1 (jnorm k pairOf z) ^ k
  let S := {z : V (n+3) | rad z = 1} ∩ cone
  have ne {z} (hz : z ∈ S) : (pairOf z).1 ≠ 0 :=
    pairOf_fst_ne_zero hz.2 (rad_pos_iff.mp (hz.1.symm ▸ zero_lt_one))
  have cont : ContinuousOn c S := by
    intro z hz
    have d := contDiffAt_pairOf (m := k) (ne hz)
    have i := (continuous_rad.continuousAt.comp d.continuousAt.fst).inv₀
      (rad_eq_zero.not.mpr (ne hz))
    exact ((continuousAt_const.mul ((continuousAt_const.max i).pow _)).mul
      ((continuousAt_const.max d.continuousAt_jnorm).pow _)).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_rad_eq _).inter_right isClosed_cone).bddAbove_image cont
  refine ⟨max 1 C, by positivity, fun F z h hz => ?_⟩
  by_cases hc : z ∈ cone
  · have hs : z ∈ S := ⟨hz,hc⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((hC (mem_image_of_mem c hs)).trans (le_max_right ..)) pnorm_nonneg)
    refine (jnorm_comp (f := pairOf) (h.contDiffAt (ne hs))
      (contDiffAt_pairOf (ne hs))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (local_le_pnorm (p := (pairOf z).2) h (ne hs)) (Nat.cast_nonneg _))
      (by positivity)).trans ?_
    dsimp [c]
    exact le_of_eq (by ac_rfl)
  · rw [jnorm_congr (pack_off_cone hl h hc), jnorm_zero_fun]
    exact mul_nonneg (by positivity) pnorm_nonneg

theorem pack_bound_pointwise (n k l : ℕ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Phase n) (z : V (n+3)), IsPhase l k F → z ≠ 0 →
      cnorm k (pack F) z ≤ C * pnorm k F (pairOf z).1 (pairOf z).2 := by
  obtain ⟨C,hC,h⟩ := pack_unit n k l hl
  refine ⟨C,hC,fun F z hF hz => ?_⟩
  have hr := rad_pos_iff.mpr hz
  have t := h _ _ (hF.dilate hr) (rad_dir hz)
  rw [pack_dilate hr, pnorm_dilate hr] at t
  nth_rw 2 3 [← rad_smul_dir z]
  rw [pairOf_smul hr]
  exact t

theorem pnorm_at_zero (h : F 0 = 0) : pnorm k F 0 p = 0 := by
  have he : dilate 0 F = 0 := by funext x; rw [dilate_apply, zero_smul, h]; rfl
  rw [pnorm, rad_zero, he]
  exact jnorm_zero_fun

theorem pack_bound (n k l : ℕ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Phase n} {r}, phaseGauge l k F r → cdGauge k (pack F) (C*r) := by
  obtain ⟨C,hC,h⟩ := pack_bound_pointwise n k l hl
  refine ⟨C,hC,fun {F r} hF => ⟨hF.1.pack hl, mul_nonneg hC.le hF.2, fun {z} hz =>
    (h _ _ hF.1 hz).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩⟩
  by_cases e : (pairOf z).1 = 0
  · simpa [e,pnorm_at_zero hF.1.at_zero] using hF.2
  exact hF.3 e

private theorem unpack_unit (n k l : ℕ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : V (n+3) → ℝ) (w : V n × V 3), IsCd k W → rad w.1 = 1 →
      jnorm k (Function.uncurry (unpack l W)) w ≤ C * cnorm k W (joined w) := by
  let f (w : V n × V 3) := chi (rad w.2)^l
  have df (w) : ContDiffAt ℝ k f w := smooth_factor (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤)) w
  let c (w : V n × V 3) := 2 ^ k * jnorm k f w *
    (k.factorial * max 1 (rad (joined w))⁻¹ ^ k * max 1 (jnorm k joined w) ^ k)
  let S := {x : V n | rad x = 1} ×ˢ shell
  have ne {w} (hw : w ∈ S) : w.1 ≠ 0 := rad_pos_iff.mp (hw.1.symm ▸ zero_lt_one)
  have dj {w} (hw : w ∈ S) : ContDiffAt ℝ k joined w :=
    contDiffAt_joined (ne hw) (ne_zero_of_mem_shell hw.2)
  have cont : ContinuousOn c S := by
    intro w hw
    have i := (continuous_rad.continuousAt.comp (dj hw).continuousAt).inv₀
      (rad_eq_zero.not.mpr (joined_ne_zero (ne hw)))
    exact ((continuousAt_const.mul (df w).continuousAt_jnorm).mul
      ((continuousAt_const.mul ((continuousAt_const.max i).pow _)).mul
      ((continuousAt_const.max (dj hw).continuousAt_jnorm).pow _))).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_rad_eq _).prod isCompact_shell).bddAbove_image cont
  refine ⟨max 1 C, by positivity, fun W w h hw => ?_⟩
  have nn : 0 ≤ cnorm k W (joined w) := jnorm_nonneg ..
  by_cases hp : w.2 ∈ shell
  · have hs : w ∈ S := ⟨hw,hp⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((hC (mem_image_of_mem c hs)).trans (le_max_right ..)) nn)
    have hj := joined_ne_zero (ne hs)
    refine (jnorm_fun_mul (df w) ((h.contDiffAt hj).comp _ (dj hs))).trans ?_
    rw [show c w = _ by rfl, mul_assoc (2 ^ k * _)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (jnorm_nonneg ..))
    refine (jnorm_comp (h.contDiffAt hj) (dj hs)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cd_inv h hj)
      (Nat.cast_nonneg _)) (by positivity)).trans ?_
    exact le_of_eq (by ac_rfl)
  · rw [jnorm_congr (off_shell hl (fun _ => unpack_profile) hp), jnorm_zero_fun]
    exact mul_nonneg (by positivity) nn

private theorem cd_dilate (h : IsCd k W) (ha : 0 < a) : IsCd k (dilate a W) where
  at_zero := by rw [dilate_apply, smul_zero, h.at_zero]
  contDiffAt hz := (h.contDiffAt (smul_ne_zero ha.ne' hz)).comp _ (contDiffAt_id.const_smul _)

private theorem cn_dilate (ha : 0 < a) :
    cnorm k (dilate a W) z = cnorm k W (a • z) := by
  simp only [cnorm, dilate_apply, rad_smul, abs_of_pos ha, mul_smul, dir_smul ha]

theorem unpack_bound_pointwise (n k l : ℕ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : V (n+3) → ℝ) x p, IsCd k W → x ≠ 0 →
      pnorm k (unpack l W) x p ≤ C * cnorm k W (joined (x,p)) := by
  obtain ⟨C,hC,h⟩ := unpack_unit n k l hl
  refine ⟨C,hC,fun W x p hW hx => ?_⟩
  have hr := rad_pos_iff.mpr hx
  have t := h _ (dir x,p) (cd_dilate hW hr) (rad_dir hx)
  rwa [unpack_dilate hr, cn_dilate hr, ← joined_smul hr, rad_smul_dir] at t

theorem unpack_bound (n k l : ℕ) (hl : l ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : V (n+3) → ℝ} {r},
      cdGauge k W r → phaseGauge l k (unpack l W) (C*r) := by
  obtain ⟨C,hC,h⟩ := unpack_bound_pointwise n k l hl
  exact ⟨C,hC,fun hW => ⟨isPhase_unpack hW.1 hl
    (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤)), mul_nonneg hC.le hW.2, fun hx =>
    (h _ _ _ hW.1 hx).trans (mul_le_mul_of_nonneg_left (hW.3 (joined_ne_zero hx)) hC.le)⟩⟩

theorem phaseGauge_complete (hl : l ≠ 0)
    (hc : (cdGauge (n := n+3) (E := ℝ) k).Complete) :
    (phaseGauge (n := n) l k).Complete := by
  obtain ⟨C,hC,h⟩ := pack_bound n k l hl
  obtain ⟨D,hD,g⟩ := unpack_bound n k l hl
  intro f hf hfc
  obtain ⟨W,⟨r,hr⟩,hW⟩ := hc (fun i => pack (f i))
    (fun i => by obtain ⟨_,hi⟩ := hf i; exact ⟨_,h hi⟩)
    (fun ε hε => by
      obtain ⟨N,hN⟩ := hfc (ε/C) (div_pos hε hC)
      refine ⟨N,fun i hi j hj => ?_⟩
      simpa only [map_sub, mul_div_cancel₀ _ hC.ne'] using h (hN i hi j hj))
  refine ⟨unpack l W, ⟨_,g hr⟩, fun ε hε => ?_⟩
  filter_upwards [hW (ε/D) (div_pos hε hD)] with i hi
  obtain ⟨_,ht⟩ := hf i
  simpa only [map_sub, mul_div_cancel₀ _ hD.ne', unpack_pack ht.1.at_zero ht.1.profile]
    using g hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
