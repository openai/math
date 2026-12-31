module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RGeometryGlideGlacierKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOpens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Kinematics estimates

Use a mean value estimate over K on segments in the annulus
chart and in segments in physical coordinates. This needs
liftability for selected derivatives, which we obtain by using
some analytic width around the segment (no quantitative test
on this width).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped KSolve

open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Set Filter
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

section
variable [Zoom] [GenericTheory] [ArcTheory]

/-! ## Hessian estimates -/

section

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Set A} {f : A → B} {C : K} {x y : A}

omit [ArcTheory] in
theorem normalized (v : A) : ∃ v', size v' ≤ 1 ∧ size v • v' = v := by
  by_cases hv : size v = 0
  · obtain rfl := size_eq_zero.mp hv
    exact ⟨0, size_zero.trans_le zero_le_one, smul_zero _⟩
  exact ⟨(size v)⁻¹ • v,
    by rw [size_smul, abs_inv, abs_of_nonneg (size_nonneg _), inv_mul_cancel₀ hv],
    smul_inv_smul₀ hv _⟩

theorem grad (bd : DerBound 3 C S f) (hx : x ∈ S)
    (hf : HolAt f x) (v : A) : size (difZ f x v) ≤ size v * C := by
  obtain ⟨v', h, e⟩ := normalized v
  conv => lhs; rw [← e, hf.difZ_dir_smul, size_smul, abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (bd _ hx 1 (by decide) (by decide) (fun _ => v') (fun _ => h)) (size_nonneg _)

theorem hess (bd : DerBound 3 C S f) (hx : x ∈ S) (hf : HolAt f x)
    (v w : A) : size (difZ (fun z => difZ f z w) x v) ≤ size v * (size w * C) := by
  obtain ⟨v', hv, ev⟩ := normalized v
  obtain ⟨w', hw, ew⟩ := normalized w
  conv =>
    lhs
    rw [← ev, (hf.holAt_difZ_const _).difZ_dir_smul, size_smul,
      abs_of_nonneg (size_nonneg _), hf.difZ_comm, ← ew,
      (hf.holAt_difZ_const _).difZ_dir_smul, size_smul, abs_of_nonneg (size_nonneg _)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (size_nonneg _)) (size_nonneg _)
  exact bd _ hx 2 (by decide) (by decide) ![w',v'] (by intro i; fin_cases i; exact hw; exact hv)

variable {r : ℝ} [TransferTheory] [FilterTheory] [IntegrationTheory]
  {A₀ B₀ : Type} [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem chord (h : Adapted r S f) (bd : DerBound 3 C S f)
    (hs : segment K x y ⊆ S) (hd : ∃ p, ∀ z ∈ segment K x y, disc p z ⊆ S) (v : A) :
    size (difZ f y v - difZ f x v) ≤ size (y-x) * (size v * C) := by
  obtain ⟨p, hp⟩ := hd
  have hl : LiftsOn (fun z => difZ f z v) (segment K x y) :=
    LiftsOn.difZ_family (f := fun _ => f) (a := fun z => z) (r := max r p)
      (h.lifts.comp LiftsOn.id.snd (fun _ hz => hp _ hz.1 (disc_anti (le_max_right ..) hz.2)))
      (fun z hz => (h.hol _ (hs hz)).mono (disc_anti (le_max_left ..)))
      .id (.const v)
  have hf z (hz : z ∈ segment K x y) : HolAt f z := ⟨_, h.hol _ (hs hz)⟩
  have hx := left_mem_segment K x y
  refine Opens.segment (x := x) (y := y) (f := fun z => difZ f z v) hl (fun t ht => ?_)
    ((size_nonneg _).trans (hess bd (hs hx) (hf _ hx) (y-x) v)) ?_
  · rw [segment_eq_image']
    exact ⟨_,ht,rfl⟩
  exact fun z hz => ⟨_, ((hf z hz).holAt_difZ_const _).hasDifZ _,
    hess bd (hs hz) (hf z hz) (y-x) v⟩

end

/-! ## The affine conversion -/

def diag (b : Ann K) : KV 4 := ![b.pocketUnit * b.red, b.pocketUnit / 3, 1 / b.a, 1 / b.a]

def lin (b : Ann K) : KV 4 →ₗ[K] KV 4 :=
  LinearMap.pi fun i => diag b i • LinearMap.proj i

section

omit [GenericTheory] [ArcTheory]

theorem pocket_aff (b : Ann K) :
    b.pocket = fun q => ![0,0,b.pdag,0] + lin b q := by
  funext q
  ext i
  change _ = _ + diag b i * q i
  fin_cases i
  · change q 0 * _ * _ = 0 + b.pocketUnit * b.red * _
    rw [zero_add, mul_assoc, mul_comm (q 0)]
    rfl
  · change q 1 * _ / _ = 0 + b.pocketUnit / 3 * _
    rw [zero_add, mul_div_assoc, mul_comm (q 1)]
    rfl
  · change _ + q 2 / _ = b.pdag + 1 / _ * _
    rw [one_div, inv_mul_eq_div]
    rfl
  · change q 3 / _ = 0 + 1 / _ * _
    rw [zero_add, one_div, inv_mul_eq_div]
    rfl

theorem lift_pocket (b : Ann K) : Lifts b.pocket := by
  rw [pocket_aff]
  exact .add (.const _) (LiftsOn.id.linear _)

theorem hol_pocket (b : Ann K) (q) : HolAt b.pocket q := by
  rw [pocket_aff]
  exact .add (.const _) (HolAt.id.linear _)

theorem sub_pocket (b : Ann K) (p q) :
    b.pocket p - b.pocket q = lin b (p-q) := by
  rw [pocket_aff, add_sub_add_left_eq_sub, map_sub]

theorem smul_pocket (b : Ann K) (q : KV 4) (t : K) (v : KV 4) :
    b.pocket (q + t • v) = b.pocket q + t • lin b v := by
  simp only [pocket_aff, map_add, map_smul, add_assoc]

theorem dif_pocket (b : Ann K) (q v) :
    difZ b.pocketChart q v = difZ b.chart (b.pocket q) (lin b v) := by
  apply difZ_congr_line
  filter_upwards with t
  exact congrArg b.chart (smul_pocket ..)

theorem hess_pocket (b : Ann K) (q v w) :
    difZ (fun z => difZ b.pocketChart z w) q v =
      difZ (fun z => difZ b.chart z (lin b w)) (b.pocket q) (lin b v) := by
  apply difZ_congr_line
  filter_upwards with t
  rw [dif_pocket, smul_pocket]

end

variable [Request] [Design] [Block]

/-- Bounds are in terms of neighboring scales controlled by s(600). -/
abbrev big (d : K) := 1 / d ^ s 600

structure Sheet (b : Ann K) (d : K) (w : ℝ) : Prop where
  half : 0 < d ∧ d ≤ 0.5
  rg : b.Regular w
  coarse : b.Coarse (big d)
  d_pitch : DerBound 3 (big d) b.tube b.pitch
  d_chart : DerBound 3 (big d) b.band b.chart

namespace Sheet

variable {b : Ann K} {d : K} {w : ℝ} (h : Sheet b d w)
include h

-- Internal lemmas here can use ambient calculus contracts.

set_option linter.unusedSectionVars false

theorem big_pos : 0 < big d := by ksolve (dial := h.half) []

theorem unit :
    1 / big d ≤ b.pocketUnit ∧ b.pocketUnit ≤ big d := by
  unfold Spine.pocketUnit
  ksolve (dial := h.half) [h.coarse.len.1, h.coarse.a.1, h.rg.len_small, h.rg.a_le]

theorem red : 1 ≤ b.red ∧ b.red ≤ 2 := by
  rw [h.rg.red]
  ksolve []

theorem diag_bd (i : Fin 4) :
    1 / big d ^ 2 ≤ diag b i ∧ diag b i ≤ big d ^ 2 := by
  have hp : 1 / big d ^ 2 ≤ 1 / b.a ∧ 1 / b.a ≤ big d ^ 2 := by
    ksolve (dial := h.half) [h.coarse.a.1, h.rg.a_le]
  fin_cases i
  · change _ ≤ b.pocketUnit * b.red ∧ b.pocketUnit * b.red ≤ _
    ksolve (dial := h.half) [h.unit, h.red]
  · change _ ≤ b.pocketUnit / 3 ∧ b.pocketUnit / 3 ≤ _
    ksolve (dial := h.half) [h.unit]
  · exact hp
  · exact hp

theorem lin_bd (v) : size (lin b v) ≤ big d ^ 2 * size v := by
  refine size_vector_le_iff.mpr fun i => ?_
  change |diag b i * v i| ≤ _
  ksolve (dial := h.half) [abs_apply_le_size v i, h.diag_bd i]

theorem lin_back (v) : size v ≤ big d ^ 2 * size (lin b v) := by
  refine size_vector_le_iff.mpr fun i => ?_
  have : |diag b i * v i| ≤ size (lin b v) := abs_apply_le_size (lin b v) i
  ksolve (dial := h.half) [this,h.diag_bd i]

theorem pocket_bd (p q) : size (b.pocket p - b.pocket q) ≤ big d ^ 2 * size (p-q) := by
  rw [sub_pocket]
  exact h.lin_bd _

theorem pocket_back (p q) : size (p-q) ≤ big d ^ 2 * size (b.pocket p - b.pocket q) := by
  rw [sub_pocket]
  exact h.lin_back _

/-! ## Location -/

theorem shallow_wide {x : K} (hx : |x| ≤ d ^ s 601) : b.Wide (b.atDepth x) := by
  unfold Spine.Wide Ann.atDepth
  ksolve (dial := h.half) [hx,h.coarse.a.1,h.rg.pdag,h.rg.quiet_small,h.rg.near_small,h.coarse.wide.1]

theorem tube {x} (hx : |b.level x| ≤ d ^ s 601) : x ∈ b.tube := by
  change b.Wide (b.pitch x)
  simpa only [Ann.level, b.atDepth_x h.rg.a.pos.ne'] using h.shallow_wide hx

theorem tube' {x} (hx : |b.level x| ≤ d ^ s 602) : x ∈ b.tube :=
  h.tube (by ksolve (dial := h.half) [hx])

theorem at_band {q : KV 4} (hq : |q 2| ≤ d ^ s 602) : q ∈ b.pocketBand :=
  h.shallow_wide (by ksolve (dial := h.half) [hq])

theorem level_eq {q} (hq : q ∈ b.pocketBand) : b.level (b.pocketChart q) = q 2 := by
  change b.x (b.pitch (b.chart (b.pocket q))) = _
  rw [h.rg.pitch_chart hq]
  exact b.x_atDepth h.rg.a.pos.ne' _

theorem chart_hol {q} (hq : q ∈ b.pocketBand) : HolAt b.pocketChart q :=
  let hf : HolAt b.chart (b.pocket q) := ⟨_, h.rg.chart_reg.hol _ hq⟩
  hf.comp (hol_pocket _ _)

theorem chart_lifts : LiftsOn b.pocketChart b.pocketBand :=
  h.rg.chart_reg.lifts.comp ((lift_pocket _).mono (subset_univ _)) (fun _ h => h)

theorem chart_dif {q} (hq : q ∈ b.pocketBand) (v) :
    difZ b.pocketChart q v = jac b.pocketChart q *ᵥ v :=
  (jac_mulVec (h.chart_hol hq) _).symm

theorem pitch_hol {x} (hx : x ∈ b.tube) : HolAt b.pitch x :=
  ⟨_, h.rg.pitch_reg.hol _ hx⟩

theorem level_lifts : Lifts b.level :=
  (.mul (.const _) (h.rg.pitch_lifts.sub (.const _)))

theorem level_hol {x} (hx : x ∈ b.tube) : HolAt b.level x :=
  (.mul (.const _) ((h.pitch_hol hx).sub (.const _)))

theorem dif_level {x} (hx : x ∈ b.tube) (v) :
    difZ b.level x v = b.a * difZ b.pitch x v := by
  unfold Ann.level Ann.x
  have hf := h.pitch_hol hx
  rw [(HolAt.const _).difZ_mul (hf.sub (.const _)), hf.difZ_sub (.const _),
    difZ_const, difZ_const, zero_mul, zero_add, sub_zero]

theorem un_band {q} (hq : q ∈ b.band) : b.unpocket q ∈ b.pocketBand := by
  change b.pocket (b.unpocket q) ∈ b.band
  rw [h.rg.pocket_unpocket]
  exact hq

theorem onto {x} (hx : |b.level x| ≤ d ^ s 602) :
    ∃ q ∈ b.pocketBand, b.pocketChart q = x := by
  obtain ⟨q,hq,rfl⟩ := h.rg.onto (h.tube' hx)
  exact ⟨_, h.un_band hq, congrArg b.chart (h.rg.pocket_unpocket q)⟩

theorem level_bd (x y) :
    |b.level x - b.level y| ≤ big d ^ 2 * size (x-y) := by
  have c := h.rg.pitch_lip x y (size (x-y)) (abs_apply_le_size (x-y))
  unfold Ann.level Ann.x
  rw [← mul_sub, sub_sub_sub_cancel_right]
  refine (show |b.a * _| ≤ |b.pitch x - b.pitch y| by
    ksolve [h.rg.a_le,h.rg.a.pos]).trans (c.trans ?_)
  rw [mul_comm 100, mul_div_assoc]
  rw [mul_comm (big d ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (size_nonneg _)
  ksolve (dial := h.half) [h.coarse.len.1]

theorem level_lip (x y) :
    |b.level x - b.level y| ≤ size (x-y) / d ^ s 601 := by
  ksolve (dial := h.half) [h.level_bd x y,size_nonneg (x-y)]

theorem chart_lip {p q} (hp : p ∈ b.pocketBand) (hq : q ∈ b.pocketBand) :
    size (b.pocketChart p - b.pocketChart q) ≤ size (p-q) / d ^ s 601 := by
  have g := (size_vector_le_iff (x := b.pocketChart p - b.pocketChart q)).mpr
    (h.rg.chart_lip _ hp hq (abs_apply_le_size (b.pocket p - b.pocket q)))
  ksolve (dial := h.half) [g,h.pocket_bd p q,size_nonneg (p-q)]

theorem small_level {x y} (hx : |b.level x| ≤ d ^ s 602)
    (hy : size (y-x) ≤ d ^ s 602) : |b.level y| ≤ d ^ s 601 := by
  ksolve (dial := h.half) [h.level_bd y x, hx,hy]

omit h in
theorem disc_tiny {r : K} (hr : 0 < r) :
    ∃ s, ∀ x : KV 4, ∀ y ∈ disc s x, size (y-x) < r := by
  obtain ⟨s,hs⟩ := exists_low hr.ne'
  refine ⟨s,fun _ _ hy => ?_⟩
  exact (le_abs_self _).trans_lt
    (((high_size.mpr (mem_disc.mp hy)).abs_lt hs).trans_eq (abs_of_pos hr))

omit h in
theorem near_tiny (x : KV 4) {r : K} (hr : 0 < r) : ∀ᶠ y in nhdsZ x, size (y-x) < r :=
  let ⟨s,hs⟩ := disc_tiny hr
  mem_of_superset (disc_mem_nhdsZ s) (fun y => hs x y)

/-- A segment in the open chart stays uniformly away from its edges. -/
theorem thick_band {p q} (hp : p ∈ b.band) (hq : q ∈ b.band) :
    segment K p q ⊆ b.band ∧ ∃ s, ∀ z ∈ segment K p q, disc s z ⊆ b.band := by
  let r := max |p 2 - b.p₀| |q 2 - b.p₀|
  have hr : r < b.wide := max_lt hp hq
  obtain ⟨s,hs⟩ := disc_tiny (sub_pos.mpr hr)
  have hz z (hz : z ∈ segment K p q) : |z 2 - b.p₀| ≤ r := by
    rw [segment_eq_image'] at hz
    obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hz
    change |p 2 + t * (q 2 - p 2) - _| ≤ _
    ksolve [ht,ht', show |p 2 - b.p₀| ≤ r from le_max_left ..,
      show |q 2 - b.p₀| ≤ r from le_max_right ..]
  refine ⟨fun _ hm => (hz _ hm).trans_lt hr, s, fun z hm v hv => ?_⟩
  have : |v 2 - z 2| < b.wide - r := (abs_apply_le_size (v-z) 2).trans_lt (hs z v hv)
  change |v 2 - b.p₀| < _
  ksolve [this,hz z hm]

theorem near_band {p} (hp : p ∈ b.pocketBand) :
    ∀ᶠ q in nhdsZ p, q ∈ b.pocketBand := by
  change b.pocket p ∈ b.band at hp
  obtain ⟨s,hs⟩ := (h.thick_band hp hp).2
  filter_upwards [(hol_pocket b p).contAtZ.tendsto.eventually (eventually_high_nhdsZ s)] with q hq
  exact hs _ (left_mem_segment ..) hq

theorem branch {p y} (hp : p ∈ b.pocketBand) (hy : y ∈ b.tube)
    (he : size (y - b.pocketChart p) ≤ d ^ s 601) :
    ∃ q ∈ b.pocketBand, b.pocketChart q = y ∧
      size (q-p) ≤ big d ^ 4 * size (y - b.pocketChart p) := by
  have hsmall : 100 * size (y - b.pocketChart p) < b.len := by
    ksolve (dial := h.half) [he,h.coarse.len.1]
  obtain ⟨q,hq,hqy,hqp⟩ := h.rg.branch_near _ hp hy
    (abs_apply_le_size (y - b.pocketChart p)) hsmall
  refine ⟨_, h.un_band hq, (congrArg b.chart (h.rg.pocket_unpocket q)).trans hqy, ?_⟩
  apply (h.pocket_back _ _).trans
  rw [h.rg.pocket_unpocket]
  apply (mul_le_mul_of_nonneg_left
    ((size_vector_le_iff (x := q - b.pocket p)).mpr hqp) (sq_nonneg _)).trans
  rw [mul_div_right_comm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (size_nonneg _)
  ksolve (dial := h.half) [h.coarse.len.1]

theorem lift {p y : KV 4} (hp : |p 2| ≤ d ^ s 602)
    (hy : size (y - b.pocketChart p) ≤ d ^ s 602) :
    ∃ q ∈ b.pocketBand, b.pocketChart q = y ∧ size (q-p) ≤ size (y - b.pocketChart p) / d ^ s 601 := by
  have hx := h.at_band hp
  obtain ⟨q,hq,e,c⟩ := h.branch hx
    (h.tube (h.small_level (by rw [h.level_eq hx]; exact hp) hy))
    (by ksolve (dial := h.half) [hy])
  exact ⟨q,hq,e, by ksolve (dial := h.half) [c,size_nonneg (y - b.pocketChart p)]⟩

theorem into {q} (hq : q ∈ b.pocketBand) : b.pocketChart q ∈ b.tube :=
  h.rg.toCharted.into (show b.pocket q ∈ b.band from hq)

/-- Expansion at a point via a local inverse branch. -/
theorem expand₀ {p} (hp : p ∈ b.pocketBand) :
    ∀ᶠ q in nhdsZ p, size (q-p) ≤ big d ^ 4 * size (b.pocketChart q - b.pocketChart p) := by
  let i := (b.pocket p 1, b.pocket p 3)
  have loc r (hr : r ∈ b.pocketBand) (hs : size (b.pocket r - b.pocket p) < 2) :
      b.unpocket (b.unchart i (b.pocketChart r)) = r := by
    change b.pocket r ∈ b.band at hr
    change b.unpocket (b.unchart i (b.chart (b.pocket r))) = _
    rw [h.rg.unchart_chart hr, h.rg.unpocket_pocket]
    · exact (abs_apply_le_size (b.pocket r - b.pocket p) 1).trans_lt hs
    · exact (abs_apply_le_size (b.pocket r - b.pocket p) 3).trans_lt hs
  have hp₀ : 0 < d ^ s 601 := by ksolve (dial := h.half) []
  filter_upwards [h.near_band hp, (h.chart_hol hp).contAtZ.tendsto.eventually (near_tiny _ hp₀),
    (hol_pocket b p).contAtZ.tendsto.eventually (near_tiny _ (show (0 : K) < 2 by norm_num))]
    with q hq hqc hqp
  obtain ⟨r,hr,e,c⟩ := h.branch hp (h.into hq) hqc.le
  have eq : q = r := by
    calc
      _ = _ := (loc q hq hqp).symm
      _ = r := by
        rw [← e]
        apply loc r hr
        ksolve (dial := h.half) [c,hqc,h.pocket_bd r p]
  subst q
  exact c

/-! ## The inverse Jacobian -/

omit h in
theorem by_column {A : KMat 4 4} {r : K} (h : ∀ j, size (A *ᵥ Pi.single j 1) ≤ r) :
    size A ≤ r := by
  simp only [Matrix.mulVec_single_one] at h
  exact size_matrixK_le_iff.mpr fun i j => size_vector_le_iff.mp (h j) i

variable [IntegrationTheory]

theorem expand {p} (hp : p ∈ b.pocketBand) (v) :
    size v ≤ big d ^ 4 * size (jac b.pocketChart p *ᵥ v) := by
  rw [← h.chart_dif hp]
  exact Opens.expansion (pow_pos h.big_pos _) (h.expand₀ hp) ((h.chart_hol hp).hasDifZ v)

theorem unit_jac {p} (hp : p ∈ b.pocketBand) : IsUnit (jac b.pocketChart p).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v e
  have hh := h.expand hp (u-v)
  rw [Matrix.mulVec_sub, e, sub_self, size_zero, mul_zero] at hh
  exact sub_eq_zero.mp (size_eq_zero.mp (hh.antisymm (size_nonneg _)))

theorem jac_inv_size {p} (hp : p ∈ b.pocketBand) :
    size (jac b.pocketChart p)⁻¹ ≤ 1 / d ^ s 601 := by
  apply by_column
  intro j
  apply (h.expand hp _).trans
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h.unit_jac hp), Matrix.one_mulVec,
    size_single, size_k, abs_one, mul_one]
  ksolve (dial := h.half) []

theorem level_dif {p} (hp : p ∈ b.pocketBand) (v) :
    difZ b.level (b.pocketChart p) (jac b.pocketChart p *ᵥ v) = v 2 := by
  rw [← h.chart_dif hp, ← (h.level_hol (h.into hp)).difZ_comp (h.chart_hol hp)]
  have hg : HasDifZ (fun q : KV 4 => q 2) p v (v 2) := HasDifZ.id.apply _
  exact (difZ_congr ((h.near_band hp).mono (fun _ => h.level_eq)) v).trans hg.difZ

/-! ## Second derivative bounds -/

theorem chart_band {p} (hp : p ∈ b.pocketBand) : b.pocket p ∈ b.band := hp

theorem hol_chart {p} (hp : p ∈ b.pocketBand) : HolAt b.chart (b.pocket p) :=
  ⟨_, h.rg.chart_reg.hol _ hp⟩

theorem jac_size {p} (hp : p ∈ b.pocketBand) :
    size (jac b.pocketChart p) ≤ 1 / d ^ s 601 := by
  refine size_matrixK_le_iff.mpr fun i j => ?_
  apply (h.rg.pocket_jac hp i j).trans
  ksolve (dial := h.half) [h.unit.2]

theorem collectJac {r x : K} (j : Fin 4) (hr : 0 ≤ r) (hx : x ≤ big d ^ 2 * r) :
    x * (size (lin b (Pi.single j 1)) * big d) ≤ r / d ^ s 601 := by
  have hp := h.lin_bd (Pi.single j 1)
  rw [size_single, size_k, abs_one, mul_one] at hp
  ksolve (dial := h.half) [hr,hx,hp,size_nonneg (lin b (Pi.single j 1))]

theorem jac_dif {p} (hp : p ∈ b.pocketBand) (v) :
    size (difZ (jac b.pocketChart) p v) ≤ size v / d ^ s 601 := by
  apply by_column
  intro j
  rw [difZ_jac (h.chart_hol hp), hess_pocket]
  exact (hess h.d_chart (h.chart_band hp) (h.hol_chart hp) _ _).trans
    (h.collectJac j (size_nonneg _) (h.lin_bd _))

theorem level_dif_size {x} (hx : |b.level x| ≤ d ^ s 602) (v) :
    |difZ b.level x v| ≤ size v / d ^ s 601 := by
  have hm := h.tube' hx
  rw [h.dif_level hm]
  have hg := grad h.d_pitch hm (h.pitch_hol hm) v
  rw [size_k] at hg
  ksolve (dial := h.half) [hg,h.rg.a_le,h.rg.a.pos,size_nonneg v]

variable [TransferTheory] [FilterTheory]

theorem jac_lip {p q} (hp : p ∈ b.pocketBand) (hq : q ∈ b.pocketBand) :
    size (jac b.pocketChart p - jac b.pocketChart q) ≤ size (p-q) / d ^ s 601 := by
  obtain ⟨ hs, hd⟩ := h.thick_band (h.chart_band hq) (h.chart_band hp)
  apply by_column
  intro j
  rw [Matrix.sub_mulVec, ← h.chart_dif hp, ← h.chart_dif hq, dif_pocket, dif_pocket]
  exact (chord h.rg.chart_reg.toAdapted h.d_chart hs hd _).trans
    (h.collectJac j (size_nonneg _) (h.pocket_bd p q))

theorem level_dif_lip {x y} (hx : |b.level x| ≤ d ^ s 602) (hy : size (y-x) ≤ d ^ s 602) (v) :
    |difZ b.level y v - difZ b.level x v| ≤ size (y-x) * size v / d ^ s 601 := by
  have hm : ∀ z ∈ segment K x y, size (z-x) ≤ d ^ s 602 := by
    rw [segment_eq_image']
    rintro _ ⟨t,⟨ht, ht'⟩,rfl⟩
    rw [add_sub_cancel_left, size_smul, abs_of_nonneg ht]
    ksolve [hy,ht,ht',size_nonneg (y-x)]
  have hs : segment K x y ⊆ b.tube :=
    fun _ hz => h.tube (h.small_level hx (hm _ hz))
  obtain ⟨r,hr⟩ := disc_tiny (show 0 < d ^ s 602 by ksolve (dial := h.half) [])
  have hd : ∃ p, ∀ z ∈ segment K x y, disc p z ⊆ b.tube := by
    refine ⟨r,?_⟩
    intro z hz u hu
    apply h.tube
    ksolve (dial := h.half) [h.level_bd u z, h.level_bd z x, hx, hm z hz, hr z u hu]
  have hc := chord h.rg.pitch_reg.toAdapted h.d_pitch hs hd v
  rw [size_k] at hc
  rw [h.dif_level (hs (right_mem_segment ..)), h.dif_level (hs (left_mem_segment ..)),
    ← mul_sub, abs_mul, abs_of_pos h.rg.a.pos]
  apply (mul_le_of_le_one_left (abs_nonneg _) h.rg.a_le).trans
  apply hc.trans
  rw [← mul_assoc]
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (size_nonneg _) (size_nonneg _))
  ksolve (dial := h.half) []

theorem finish : b.Kinematics d where
  onto := h.onto
  at_band := h.at_band
  level_eq := h.level_eq
  level_lip := h.level_lip
  chart_lip := h.chart_lip
  lift := h.lift
  chart_hol := h.chart_hol
  chart_dif := h.chart_dif
  chart_lifts := h.chart_lifts
  level_hol hx := h.level_hol (h.tube' hx)
  level_dif := h.level_dif
  level_lifts := h.level_lifts
  level_dif_size := h.level_dif_size
  level_dif_lip := h.level_dif_lip
  jac_size := h.jac_size
  jac_lip := h.jac_lip
  jac_dif := h.jac_dif
  jac_inv hp := (h.unit_jac hp).ne_zero
  jac_inv_size := h.jac_inv_size

end Sheet
end

public theorem theory [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Cap]
    [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory] [ArcTheory] :
    KinematicsTheory := by
  constructor
  intro _ a b r w t h hm hd
  have u : KSolve.Dial (a.mag.pow 1) a.mag.pow := ⟨hm.add,hm.pos,hm.anti.antitone,rfl,hd⟩
  have e : major a.mag = big (a.mag.pow 1) := by
    unfold major
    ksolve (dial := u) []
  apply Sheet.finish (w := w)
  exact ⟨⟨hm.pos _, hd⟩, h.regular, e ▸ h.coarse, e ▸ h.slim.der_pitch, e ▸ h.slim.der_chart⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Ice.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ice
