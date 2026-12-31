module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallExitScriWick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Cylindrical domains at scri

Fiberwise calculation on the compact calibration coordinates:
one tick dimension, plus three extrinsic angular variables.
Radial powers and projection helpers; integrating residue identities
in tick or over the angles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Ultra ZoomCalc
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

class Cylinder [Arena] : Prop where
  ordinary (c : Spot) : ∃ p, Near (𝓝 p) c.p ∧ sp p ≠ 0
  along (c : Spot) (t : Hy ℝ) :
    Ev (t ∈ uIcc (c.p 0) 1) → Arena.ok (tx t (sp c.p))

/-- Domain condition in the vertex case. -/
def Full [Arena] :=
  ∀ ⦃x : Hy (V 3)⦄ ⦃y⦄, Near (𝓝 y) x → y ≠ 0 → Arena.ok (tx 0 x)

attribute [fiber_live] Live.const Live.real Live.add Live.sub Live.neg Live.mul Live.pow
  Live.sum Live.zero Live.one Live.two Live.half Live.d
  LV.χ LV.ip LV.zero LV.add LV.sub LV.neg LV.smul LV.sum LV.D LV.curvature

scoped macro "alive_on_fiber" : tactic => `(tactic| exact (by simp +decide only [OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise.fiber_live]))

variable [Zoom] [Arena]

def s : R := ink (fun p => p 0)
def x : Vec 3 := inkV sp
def r : R := ink (fun p => rad (sp p))
def θ : Vec 3 := fun i => r⁻¹ * x i

def δ (i j : Fin 3) : R := if i = j then 1 else 0
def proj (i j : Fin 3) : R := δ i j - θ i * θ j

@[fiber_live] theorem live_δ {n} (i j : Fin 3) : Live n (δ i j) := by
  unfold δ; split <;> alive_on_fiber

@[simp] theorem d_δ (a : Fin 4) (i j : Fin 3) : d a (δ i j) = 0 := by
  unfold δ; split <;> simp

theorem proj_symm (i j) : proj i j = proj j i := by
  rw [proj, proj, mul_comm, δ, δ]
  simp only [eq_comm (a := i)]

@[simp] theorem δ_refl (i : Fin 3) : δ i i = 1 := ite_eq_left rfl

@[simp] theorem sum_δ (v : Vec 3) (i) : ∑ j, δ i j * v j = v i := by simp [δ]

variable [Cylinder]

omit [Zoom] in
theorem Spot.nz (c : Spot) : Ev (sp c.p ≠ 0) := by
  obtain ⟨p, hp, hz⟩ := Cylinder.ordinary c
  exact hp.ev (continuous_sp.continuousAt.eventually_ne hz)

theorem jet_cyl {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {f : V 4 → G} (h : ∀ p, sp p ≠ 0 → ContDiffAt ℝ n f p) (c : Spot) :
    JetAt wide n 1 f c.p := by
  obtain ⟨p, hp, hz⟩ := Cylinder.ordinary c
  exact .of_near (h p hz) hp

theorem rs (n) : Realizes n (fun p => p 0) s :=
  Allows.ink (jet_cyl (fun _ _ => (contDiff_apply ..).contDiffAt))

theorem rx (n) : RW n sp x :=
  RW.ink_of (jet_cyl (fun _ _ => contDiff_sp.contDiffAt))

theorem rr (n) : Realizes n (fun p => rad (sp p)) r :=
  Allows.ink (jet_cyl fun p h => (contDiffAt_rad h).comp p contDiff_sp.contDiffAt)

theorem rr_aux (n) : Allows n (fun p => (rad (sp p))⁻¹) :=
  jet_cyl fun p h => ((contDiffAt_rad h).inv (rad_eq_zero.not.mpr h)).comp p contDiff_sp.contDiffAt

theorem r_nz (c : Spot) : r c ≠ 0 := by
  have he := (((rr 0).mul (rr_aux 0).ink).eq (Realizes.one (n := 0)) fun e =>
    e.nz.mono fun h => mul_inv_cancel₀ (rad_eq_zero.not.mpr h))
  exact left_ne_zero_of_mul_eq_one (congrFun he c)

theorem rr' (n) : Realizes n (fun p => (rad (sp p))⁻¹) (r⁻¹) :=
  ⟨rr_aux n, fun c => ((rr n).reads c).inv (r_nz c)⟩

theorem rθ (n) : RW n (fun p => dir (sp p)) θ :=
  (rx n).smul (rr' n)

@[fiber_live] theorem live_s {n} : Live n s := (rs n).live

@[fiber_live] theorem live_x {n} (i) : Live n (x i) := (rx n i).live

@[fiber_live] theorem live_r {n} : Live n r := (rr n).live

@[fiber_live] theorem live_rinv {n} : Live n (r⁻¹) := (rr' n).live

@[fiber_live] theorem live_θ {n} (i) : Live n (θ i) := (rθ n i).live

@[fiber_live] theorem live_proj {n} (i j) : Live n (proj i j) := by
  unfold proj; alive_on_fiber

@[simp] theorem r_inv : r * r⁻¹ = 1 := funext fun c => mul_inv_cancel₀ (r_nz c)
@[simp] theorem inv_r : r⁻¹ * r = 1 := by rw [mul_comm, r_inv]

@[simp] theorem r_inv_cancel (a : R) : r * (r⁻¹ * a) = a := by
  rw [← mul_assoc, r_inv, one_mul]
@[simp] theorem inv_r_cancel (a : R) : r⁻¹ * (r * a) = a := by
  rw [← mul_assoc, inv_r, one_mul]

theorem r_cancel {a b : R} (h : r * a = r * b) : a = b := by
  rw [← inv_r_cancel a, h, inv_r_cancel]

theorem r_smul_cancel {M : Type*} [MulAction R M] {a b : M}
    (h : r • a = r • b) : a = b := by
  simpa only [← mul_smul, inv_r, one_smul] using congrArg (r⁻¹ • ·) h

@[simp] theorem r_θ (i) : r * θ i = x i := r_inv_cancel _

theorem r_sq : r ^ 2 = ∑ i, x i * x i :=
  ((rr 0).pow 2).eq ((rx 0).dot (rx 0)) fun _ => .of_forall (rad_sq _)

theorem sum_θ : ∑ i, θ i * θ i = 1 :=
  ((rθ 0).dot (rθ 0)).eq (Realizes.one (n := 0)) fun c =>
    c.nz.mono fun h => rad_eq_one.mp (rad_dir h)

omit [Cylinder] in
theorem proj_sum (v : Vec 3) (i) :
    ∑ j, proj i j * v j = v i - θ i * ∑ j, θ j * v j := by
  simp only [proj, sub_mul, Finset.sum_sub_distrib, sum_δ, mul_assoc, ← Finset.mul_sum]

omit [Cylinder] in
theorem proj_sum_smul {M : Type*} [AddCommGroup M] [Module R M] (v : Fin 3 → M) (i) :
    ∑ j, proj i j • v j = v i - θ i • ∑ j, θ j • v j := by
  simp [proj, δ, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]

theorem proj_θ (i) : ∑ j, proj i j * θ j = 0 := by rw [proj_sum, sum_θ]; ring

theorem θ_proj (i) : ∑ j, θ j * proj i j = 0 := by
  simpa only [mul_comm (proj i _)] using proj_θ i

theorem proj_proj (i j) : ∑ a, proj i a * proj j a = proj i j := by
  rw [proj_sum, θ_proj, mul_zero, sub_zero, proj_symm]

theorem proj_trace : ∑ i, proj i i = 2 := by
  simp only [proj, Finset.sum_sub_distrib, sum_θ, δ_refl, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Polar derivatives -/

omit [Zoom] [Arena] [Cylinder] in
theorem pd_slot (p : V 4) (a b) :
    pd a (fun q => q b) p = if b = a then (1 : ℝ) else 0 := by
  rw [pd_apply (Φ := fun x => x) differentiableAt_id, pd, fderiv_fun_id]
  exact Pi.single_apply ..

@[simp] theorem d0_s : d 0 s = 1 :=
  ((rs 2).d 0).eq (Realizes.one (n := 0)) fun _ => .of_forall (by simp [pd_slot])

variable (i j : Fin 3)

@[simp] theorem di_s : d i.succ s = 0 :=
  ((rs 2).d _).eq (Realizes.zero (n := 0)) fun _ =>
    .of_forall (by intro; rw [pd_slot, ite_eq_right (Fin.succ_ne_zero _).symm])

@[simp] theorem d0_x : d 0 (x j) = 0 :=
  ((rx 2 j).d 0).eq (Realizes.zero (n := 0)) fun _ =>
    .of_forall (by simp [sp, pd_slot])

omit [Cylinder] in
theorem rδ (n) : Realizes n (fun _ => if i = j then 1 else 0) (δ i j) := by
  unfold δ; split
  · exact Realizes.one
  · exact Realizes.zero

@[simp] theorem di_x : d i.succ (x j) = δ i j :=
  ((rx 2 j).d _).eq (rδ i j 0) fun _ =>
    .of_forall (by simp [sp, pd_slot, eq_comm])

theorem d_r (a) : r * d a r = ∑ j, d a (x j) * x j := by
  apply two_cancel
  rw [← mul_assoc, ← d_sq _ live_r, r_sq, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  rw [d_mul _ (live_x _) (live_x _)]
  ring

@[simp] theorem d0_r : d 0 r = 0 := by
  apply r_cancel
  rw [d_r]
  simp

@[simp] theorem di_r : d i.succ r = θ i := by
  apply r_cancel
  rw [d_r]
  simp

theorem d_rinv (a) : d a (r⁻¹) = -(r⁻¹)^2 * d a r := by
  apply r_cancel
  rw [neg_mul, mul_neg, sq, mul_assoc, r_inv_cancel]
  have he := d_mul a live_r live_rinv
  rw [r_inv, d_one] at he
  linear_combination -he

@[simp] theorem d0_rinv : d 0 (r⁻¹) = 0 := by simp [d_rinv]
@[simp] theorem di_rinv : d i.succ (r⁻¹) = -(r⁻¹)^2 * θ i := by simp [d_rinv]

@[simp] theorem d0_θ : d 0 (θ j) = 0 := by
  rw [θ, d_mul _ live_rinv (live_x _)]
  simp

@[simp] theorem di_θ : d i.succ (θ j) = r⁻¹ * proj i j := by
  rw [θ, d_mul _ live_rinv (live_x _), di_rinv, di_x, proj]
  unfold θ
  ring

@[simp] theorem d0_proj : d 0 (proj i j) = 0 := by
  rw [proj, map_sub, d_mul _ (live_θ _) (live_θ _)]
  simp

theorem s_cancel {a b : R} (ha : Live 2 a) (hb : Live 2 b)
    (h : s * a = s * b) : a = b :=
  sub_eq_zero.mp (live_cancel 0 live_s d0_s (ha.sub hb) (by rw [mul_sub, h, sub_self]))

theorem s_cancel_vec {k} {a b : Vec k} (ha : LV 2 a) (hb : LV 2 b)
    (h : s • a = s • b) : a = b :=
  sub_eq_zero.mp ((ha.sub hb).cancel live_s d0_s (by rw [smul_sub, h, sub_self]))

/-! ### Propagation -/

open AffineMap

theorem Live.mvt {a : R} (ha : Live 2 a) (c b : Spot)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → Arena.ok (lineMap c.p b.p t)) :
    ∃ w : Spot, (∃ t : Hy ℝ, Ev (w.p = lineMap c.p b.p t)) ∧
      a b - a c = (s b - s c) * d 0 a w +
        ∑ i : Fin 3, (x i b - x i c) * d i.succ a w := by
  obtain ⟨f,hf⟩ := ha
  let g : Raw := fun p => fderiv ℝ f p (b.p - c.p)
  let γ : Hy (ℝ → V 4) := lineMap c.p b.p
  have hd (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      Ev (HasDerivAt (f ∘ γ) ((g ∘ γ) t) t) := by
    apply (hf.allows.diff ⟨_, h t ht⟩).mono
    intro _ hd
    have hg : HasDerivAt γ (b.p - c.p) t := by
      change HasDerivAt (fun t => t • (b.p - c.p) + c.p) _ _
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (b.p - c.p)).add_const c.p)
    exact hd.hasFDerivAt.comp_hasDerivAt t hg
  obtain ⟨t, ht⟩ := ev_mvt (.of_forall zero_lt_one) _ _ hd
  let w : Spot := ⟨_, h t (ht.mono fun e => Ioo_subset_Icc_self e.1)⟩
  refine ⟨w, ⟨t, .of_forall rfl⟩, ?_⟩
  refine (((hf.reads b).sub (hf.reads c))).eq
    (((((rs 0).reads b).sub ((rs 0).reads c)).mul ((hf.d 0).reads w)).add
      (Reads.sum (g := fun i : Fin 3 => (b.p i.succ - c.p i.succ) * pd i.succ f w.p)
        fun i _ => (((rx 0 i).reads b).sub ((rx 0 i).reads c)).mul ((hf.d i.succ).reads w))) ?_
  filter_upwards [ht] with _ h
  have eq := h.2.symm
  simp only [γ, g, Function.comp_apply, lineMap_apply_zero, lineMap_apply_one, sub_zero,
    mul_one, fderiv_apply_eq_sum_pd] at eq
  rw [Fin.sum_univ_succ] at eq
  exact eq

def start (c : Spot) : Spot :=
  ⟨tx 1 (sp c.p), Cylinder.along _ _ (.of_forall right_mem_uIcc)⟩

@[simp] theorem x_start (c : Spot) : x i (start c) = x i c :=
  ((rx 0 i).reads _).eq ((rx 0 i).reads _) (.of_forall (by simp [start]))

theorem Live.propagate {a : R} (ha : Live 2 a) (hd : d 0 a = 0) (c : Spot) :
    a c = a (start c) := by
  refine (ha.mvt c (start c) ?_).elim fun _ e => (sub_eq_zero.mp (by simpa [hd] using e.2)).symm
  intro t ht
  have e : @Eq OpenPoint (lineMap c.p (start c).p t)
      (tx (lineMap (c.p 0) 1 t) (sp c.p)) := by
    funext _ i
    induction i using Fin.cases <;> simp [lineMap_apply_module', start, sp]
  rw [e]
  exact Cylinder.along c _ (ht.mono (by
    intro _ h
    rw [← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ _ _ h))

/-- Actual vertex label (rather than the residue condition s=0). -/
def AtZero (c : Spot) := Ev (c.p 0 = 0)

theorem AtZero.s_zero {c : Spot} (h : AtZero c) : s c = 0 :=
  ((rs 0).reads c).eq .zero h

omit [Zoom] [Cylinder] in
theorem Full.opened (hf : Full) {p : OpenPoint} {y : V 4}
    (h : Near (𝓝 y) p) (hz : y 0 = 0) (hne : sp y ≠ 0) : Arena.ok p := by
  have a : Arena.ok (tx 0 (sp y)) := hf tendsto_const_nhds hne
  simp only [← hz, tx_sp] at a
  refine Arena.opened a ?_
  simpa only [dist_eq_norm] using near_nhds_iff.mp h

omit [Zoom] [Cylinder] in
def Full.axis (hf : Full) (k : Fin 3) : Spot :=
  ⟨tx 0 (Pi.single k 1), hf tendsto_const_nhds (by simp)⟩

theorem Live.axis {a : R} (ha : Live 2 a) (hf : Full)
    (hd : ∀ (b : Spot), AtZero b → ∀ i : Fin 3, d i.succ a b = 0)
    {c : Spot} (hz : AtZero c) {y : V 4} (hy : Near (𝓝 y) c.p)
    {i : Fin 3} (hi : sp y i ≠ 0) {k} (hk : i ≠ k) :
    a c = a (hf.axis k) := by
  let b : Spot := hf.axis k
  have hb : AtZero b := .of_forall rfl
  have y0 : y 0 = 0 :=
    tendsto_nhds_unique (hy.map (continuous_apply 0).continuousAt).tendsto
      (tendsto_const_nhds.congr' (hz.mono Eq.symm))
  let z : V 4 := tx 0 (Pi.single k 1)
  have path (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) : Arena.ok (lineMap c.p z t) := by
    obtain ⟨r, _, hr⟩ := near_of_isCompact isCompact_Icc ht
    refine hf.opened (y := lineMap y z r) ?_ ?_ ?_
    · exact (hr.tendsto.smul (tendsto_const_nhds.sub hy.tendsto)).add hy.tendsto
    · simp [lineMap_apply_module', z, y0]
    · by_cases hr1 : r = 1
      · simp [hr1, z]
      intro e
      have e' := congrFun e i
      rw [lineMap_apply_module] at e'
      exact (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hr1)) hi)
        (by simpa [sp, z, hk] using e')
  obtain ⟨w, ⟨t,e⟩, he⟩ := ha.mvt c b path
  have hw : AtZero w := by
    unfold AtZero
    filter_upwards [e, hz, hb] with _ a b c
    simp [a, lineMap_apply_module', b, c]
  exact (sub_eq_zero.mp (by simpa [hb.s_zero, hz.s_zero, hd w hw] using he)).symm

theorem Live.singleTip {a : R} (ha : Live 2 a) (hf : Full)
    (hd : ∀ (b : Spot), AtZero b → ∀ i : Fin 3, d i.succ a b = 0)
    {c b : Spot} (hc : AtZero c) (hb : AtZero b) : a c = a b := by
  obtain ⟨y, hy, hy'⟩ := Cylinder.ordinary c
  obtain ⟨z, hz, hz'⟩ := Cylinder.ordinary b
  rw [Ne, funext_iff, not_forall] at hy' hz'
  obtain ⟨i, hi⟩ := hy'
  obtain ⟨j, hj⟩ := hz'
  obtain ⟨k, hki, hkj⟩ := (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  rw [ha.axis hf hd hc hy hi hki, ha.axis hf hd hb hz hj hkj]

/-! ### Codazzi and harmonicity

Scalar extrinsic tensor calculation used to show *tip news vanishes*.
The term `B` here models P/r. It satisfies a Codazzi equation up to
signed tick times a differentiable quantity. Thus, at the tip, it has
vanishing Euclidean Laplacian. So does P.
-/

omit [Cylinder] in
def lap : R →+ R := ∑ i : Fin 3, ((d i.succ).comp (d i.succ)).toAddMonoidHom

omit [Cylinder] in
theorem lap_eq (a : R) : lap a = ∑ i : Fin 3, d i.succ (d i.succ a) := by
  rw [lap, AddMonoidHom.finsetSum_apply]
  rfl

omit [Cylinder] in
theorem lap_mul {a b : R} (ha : Live 3 a) (hb : Live 3 b) :
    lap (a*b) = lap a * b + a * lap b + 2 * ∑ i : Fin 3, d i.succ a * d i.succ b := by
  rw [lap_eq, lap_eq, lap_eq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have ha' := ha.mono (by decide : 2 ≤ 3)
  have hb' := hb.mono (by decide : 2 ≤ 3)
  apply Finset.sum_congr rfl
  intro i _
  rw [d_mul _ ha' hb', map_add, d_mul _ (ha.d _) hb', d_mul _ ha' (hb.d _)]
  ring

theorem lap_r : lap r = r⁻¹ * 2 := by
  simp only [lap_eq, di_r, di_θ, ← Finset.mul_sum, proj_trace]

structure Codazzi (B : Fin 3 → Fin 3 → R) : Prop where
  live (i j : Fin 3) : Live 3 (B i j)
  symm (i j : Fin 3) : B i j = B j i
  tr : ∑ i, B i i = 0
  radial (j : Fin 3) : ∑ i, x i * B i j = 0
  equation (k i j : Fin 3) :
    ∃ a : R, Live 2 a ∧ d k.succ (B i j) - d i.succ (B k j) = s * a

theorem diff_radial {a : Vec 3} (h : ∀ i, Live 2 (a i))
    (hx : ∑ i, x i * a i = 0) (i : Fin 3) :
    a i + ∑ j, x j * d i.succ (a j) = 0 := by
  simpa only [map_sum, d_mul _ (live_x _) (h _), di_x,
    Finset.sum_add_distrib, sum_δ, map_zero] using congrArg (d i.succ) hx

namespace Codazzi
variable {B : Fin 3 → Fin 3 → R} {c : Spot}

theorem exch (h : Codazzi B) (hc : AtZero c) (k i j : Fin 3) :
    d k.succ (B i j) c = d i.succ (B k j) c := by
  obtain ⟨_,_,e⟩ := h.equation k i j
  simpa [hc.s_zero, sub_eq_zero] using congrFun e c

theorem dexch (h : Codazzi B) (hc : AtZero c) (l k i j : Fin 3) :
    d l.succ (d k.succ (B i j)) c = d l.succ (d i.succ (B k j)) c := by
  obtain ⟨a,ha,e⟩ := h.equation k i j
  simpa [d_mul _ live_s ha, hc.s_zero, sub_eq_zero] using
    congrFun (congrArg (d l.succ) e) c

theorem harmonic (h : Codazzi B) (hc : AtZero c) (i j : Fin 3) :
    lap (B i j) c = 0 := by
  have htr := congrArg (d i.succ) (congrArg (d j.succ) h.tr)
  simp only [map_sum, map_zero] at htr
  rw [← Pi.zero_apply (M := fun _ : Spot => K) c, ← htr, lap_eq,
    Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.dexch hc, d_comm _ _ (h.live k j), h.symm k j, h.dexch hc i k j k]

theorem degree (h : Codazzi B) (hc : AtZero c) (i j : Fin 3) :
    B i j c + ∑ k : Fin 3, x k c * d k.succ (B i j) c = 0 := by
  have hd := diff_radial (a := fun k => B k j)
    (fun k => (h.live k j).mono (by decide)) (h.radial j) i
  simpa only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply, Finset.sum_apply, h.exch hc i] using congrFun hd c

theorem harmonic_mul (h : Codazzi B) (hc : AtZero c) (i j : Fin 3) :
    lap (r * B i j) c = 0 := by
  rw [lap_mul live_r (h.live i j), lap_r]
  simp only [Pi.add_apply, Pi.mul_apply, di_r, θ, mul_assoc, ← Finset.mul_sum,
    Finset.sum_apply, h.harmonic hc, mul_zero, add_zero]
  linear_combination (r⁻¹ c) * (2 : R) c * h.degree hc i j

end Codazzi

/-! ### Maximum principle on the cut at the vertex -/

omit [Zoom] [Arena] [Cylinder] in
theorem second_nonpos {f g : ℝ → ℝ} {a : ℝ} (h : IsLocalMax f 0)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (hg : HasDerivAt g a 0) : a ≤ 0 := by
  have hz := h.hasDerivAt_eq_zero hd.self_of_nhds
  by_contra! ha
  have ok : ∀ᶠ t in 𝓝[>] 0, HasDerivAt f (g t) t ∧ f t ≤ f 0 ∧ 0 < t⁻¹ * g t := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from h).filter_mono nhdsWithin_le_nhds,
      hg.tendsto_slope_zero_right.eventually (lt_mem_nhds ha)] with t a b c
    rw [zero_add, hz, sub_zero] at c
    exact ⟨a,b,c⟩
  obtain ⟨u,hu,e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ok
  obtain ⟨t,ht,h'⟩ := exists_between (show (0 : ℝ) < u from hu)
  have dd (s) (hs : s ∈ Icc 0 t) : HasDerivAt f (g s) s := by
    rcases hs.1.eq_or_lt with h0|h0
    · rw [← h0]; exact hd.self_of_nhds
    exact (e ⟨h0,hs.2.trans_lt h'⟩).1
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun s hs => (dd s hs).continuousAt.continuousWithinAt)
    (fun s hs => dd s (Ioo_subset_Icc_self hs))
  have hnp : g s ≤ 0 := by
    rw [he, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (e ⟨ht,h'⟩).2.1) ht.le
  exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le) hnp).not_gt
    (e ⟨hs.1,hs.2.trans h'⟩).2.2

omit [Zoom] [Arena] [Cylinder] in
theorem angular_nonpos {f : V 4 → ℝ} {y : V 4} (hy : ContDiffAt ℝ 2 f y)
    (h : ∀ᶠ z in 𝓝 y, z 0 = y 0 → f z ≤ f y) (i : Fin 3) :
    pd i.succ (pd i.succ f) y ≤ 0 := by
  let v : V 4 := Pi.single i.succ 1
  let q : ℝ → V 4 := fun t => y + t • v
  have q0 : q 0 = y := by simp [q]
  have dq (t) : HasDerivAt q v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add y)
  have tend : Tendsto q (𝓝 0) (𝓝 y) :=
    q0 ▸ (dq 0).continuousAt
  apply second_nonpos (f := f ∘ q) (g := pd i.succ f ∘ q)
  · change ∀ᶠ t in 𝓝 0, f (q t) ≤ f (q 0)
    filter_upwards [tend.eventually h] with t ht
    rw [q0]
    exact ht (by simp [q, v])
  · filter_upwards [tend.eventually (hy.eventually (by decide))] with t ht
    exact (ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (dq t)
  · have hg : ContDiffAt ℝ 1 (pd i.succ f) (q 0) := by
      rw [q0]; exact hy.pd _ (by decide)
    rw [← q0]
    exact (hg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (dq _)

omit [Zoom] [Cylinder] in
theorem Full.sphere (hf : Full) {z : Hy (V 3)} (hz : Ev (rad z = 1)) :
    Arena.ok (tx 0 z) := by
  obtain ⟨y, hy, ye⟩ := near_of_isCompact (isCompact_rad_eq 1) hz
  exact hf ye (rad_pos_iff.mp ((show rad y = 1 from hy).symm ▸ zero_lt_one))

def Radial (f : V 4 → ℝ) :=
  ∀ z : V 3, z ≠ 0 → f (tx 0 (dir z)) = f (tx 0 z)

theorem tip_max (hf : Full) {a : R} {f : Raw}
    (h : Realizes 3 f a) (hr : Ev (Radial f)) :
    ∃ c : Spot, AtZero c ∧ (∀ b, AtZero b → a b ≤ a c) ∧ lap a c ≤ 0 := by
  have hc : Ev (∀ z : V 3, rad z = 1 → ContinuousAt f (tx 0 z)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz =>
      (h.allows ⟨_, hf.sphere hz⟩).cd.mono fun e => e.continuousAt
  have hm : Ev (∃ z : V 3, rad z = 1 ∧ ∀ p : V 4, p 0 = 0 → sp p ≠ 0 → f p ≤ f (tx 0 z)) := by
    filter_upwards [hr, hc] with _ hr hc
    have co : ContinuousOn (fun z => f (tx 0 z)) {z | rad z = 1} :=
      fun z hz => ((hc z hz).comp (continuous_const.tx continuous_id).continuousAt).continuousWithinAt
    have ne : ({z : V 3 | rad z = 1}).Nonempty :=
      ⟨Pi.single 0 1, rad_eq_one.mpr (by simp)⟩
    obtain ⟨z,hz,e⟩ := (isCompact_rad_eq 1).exists_isMaxOn ne co
    refine ⟨z,hz, fun p hp hne => ?_⟩
    apply le_trans _ (e (show dir (sp p) ∈ {z | rad z = 1} from rad_dir hne))
    dsimp
    rw [hr _ hne, ← hp, tx_sp]
  obtain ⟨z,hz⟩ := ev_exists.mp hm
  let c : Spot := ⟨_, hf.sphere hz.left⟩
  refine ⟨c, .of_forall rfl, ?_, ?_⟩
  · intro b hb
    apply (h.reads b).le (h.reads c)
    filter_upwards [hb,b.nz,hz] with _ a b c
    exact c.2 _ a b
  · rw [lap_eq, Finset.sum_apply]
    apply Finset.sum_nonpos
    intro i _
    apply (((h.d _).d _).reads c).le .zero
    filter_upwards [(h.allows c).cd, hz, c.nz] with _ a b e
    refine angular_nonpos (a.of_le (by norm_num)) ?_ i
    filter_upwards [continuous_sp.continuousAt.eventually_ne e] with y hy
    exact fun h => b.2 y h hy

/-- Componentwise harmonicity plus degree zero, radial orthogonality,
force zero. Only the **representative** degree zero is used; the rest
are residue hypotheses. -/
theorem harmonic_tangent_zero (hf : Full) (a : Vec 3) (f : Fin 3 → Raw)
    (h : ∀ i, Realizes 3 (f i) (a i))
    (hr : Ev (∀ i, Radial (f i)))
    (hz : ∑ i, x i * a i = 0)
    (harm : ∀ i c, AtZero c → lap (a i) c = 0)
    (i : Fin 3) (b : Spot) (hb : AtZero b) : a i b = 0 := by
  let u := ∑ j, a j * a j
  have hu : Realizes 3 (fun p => ∑ j, f j p * f j p) u :=
    Realizes.sum fun j => (h j).mul (h j)
  have rad : Ev (Radial (fun p => ∑ j, f j p * f j p)) := by
    filter_upwards [hr] with _ hr z hz
    simp only [fun j => hr j z hz]
  obtain ⟨c, hc, mx, e⟩ := tip_max hf hu rad
  simp only [u, map_sum, lap_mul (h _).live (h _).live, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply, harm _ _ hc, mul_zero, zero_mul, add_zero, zero_add] at e
  rw [← Finset.mul_sum] at e
  replace e := nonpos_of_mul_nonpos_right e (show (0 : K) < 2 from zero_lt_two)
  have part {F : Fin 3 → K} (h : ∑ j, F j ≤ 0) (hp : ∀ j, 0 ≤ F j) (j) : F j ≤ 0 :=
    (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)).trans h
  have done {F : Fin 3 → K} (h : ∑ j, F j * F j ≤ 0) (j) : F j = 0 :=
    mul_self_eq_zero.mp ((part h (fun _ => mul_self_nonneg _) j).antisymm (mul_self_nonneg _))
  have zd (j k : Fin 3) : d k.succ (a j) c = 0 :=
    done (part e (fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) j) k
  have za (j : Fin 3) : a j c = 0 := by
    have ez := diff_radial (fun l => (h l).live.mono (by decide)) hz j
    simpa [Finset.sum_apply, zd] using congrFun ez c
  exact done (F := fun l => a l b) (by simpa [u, Finset.sum_apply, za] using mx b hb) i

/-! ### Tangential contractions -/

section Tangent

structure TT (a : Fin 3 → Fin 3 → R) : Prop where
  symm (i j : Fin 3) : a i j = a j i
  tr : ∑ i, a i i = 0
  radial (j : Fin 3) : ∑ i, θ i * a i j = 0

variable {a : Fin 3 → Fin 3 → R}

theorem TT.radial_x (h : TT a) : ∑ i, x i * a i j = 0 := by
  simp only [← r_θ, mul_assoc, ← Finset.mul_sum, h.radial, mul_zero]

omit [Cylinder] in
theorem TT.project (h : TT a) : ∑ k, proj i k * a k j = a i j := by
  rw [proj_sum (fun k => a k j), h.radial, mul_zero, sub_zero]

theorem Codazzi.mul_radius {f : RawM 3 3}
    (h : TT a) (rep : ∀ i j, Realizes 3 (fun p => f p i j) (a i j))
    (rad : Ev (∀ i j, Radial (fun p => f p i j)))
    (hb : Codazzi (fun i j => r⁻¹ * a i j))
    (hf : Full) {c} (hc : AtZero c) : a i j c = 0 := by
  refine harmonic_tangent_zero hf (fun i => a i j) (fun i => fun p => f p i j)
    (fun i => rep i j) (rad.mono fun e i => e i j) (h.radial_x j)
    (fun i _ e => ?_) i c hc
  simpa only [r_inv_cancel] using hb.harmonic_mul e i j

/-- The scalar deduction from Gauss. The argument n here models
the error in the norm-square of N. -/
theorem TT.scalar (h : TT a) (n : R)
    (eqn : ∀ i j k l,
      (n * proj i j - a i j) * proj k l - proj i j * a k l =
      (n * proj k j - a k j) * proj i l - proj k j * a i l) :
    n = 0 := by
  have nz (k l : Fin 3) : n * proj k l = 0 := by
    have eq := Finset.sum_congr (rfl : Finset.univ = _) (fun i _ => eqn i i k l)
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, proj_trace, h.tr,
      h.project] at eq
    have eq' : ∑ i, (n * proj k i - a k i) * proj i l =
        ∑ i, (n * (proj k i * proj l i) - proj l i * a i k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [proj_symm i l, h.symm]
      ring
    rw [eq', Finset.sum_sub_distrib, ← Finset.mul_sum, proj_proj, h.project, h.symm l k] at eq
    linear_combination eq
  apply two_cancel
  rw [mul_zero, mul_comm, ← proj_trace, Finset.mul_sum]
  simp only [nz, Finset.sum_const_zero]

end Tangent

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Fiberwise
