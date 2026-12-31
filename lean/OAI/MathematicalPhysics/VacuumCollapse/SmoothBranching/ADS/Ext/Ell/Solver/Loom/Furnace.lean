module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# High regularity in a scaled patch

Schauder induction, contracting the reduced equation as in the analytic
bootstrap. The two applications are the width transfer for the solver,
and the high iteration when tying a stress. We use a general amplitude s for the
variation of the metric; the relevant choices are constant and the lengthscale
itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Loom

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ax Ultra Ell.Reg EE.Spot Reduced _root_.Filter
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev Four := Mat 4 4

def traceOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Four →L[ℝ] Bulk 4 E E :=
  let op (A : Four) : Bulk 4 E E := LinearMap.toContinuousLinearMap {
    toFun x := tr A x.2.2
    map_add' _ _ := by simp only [tr, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    map_smul' _ _ := by
      simp only [tr, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  }
  LinearMap.toContinuousLinearMap {
    toFun := op
    map_add' A B := ContinuousLinearMap.ext fun x => by
      change tr (A+B) x.2.2 = tr A x.2.2 + tr B x.2.2
      simp only [tr, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' t A := ContinuousLinearMap.ext fun x => by
      change tr (t • A) x.2.2 = t • tr A x.2.2
      simp only [tr, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  }

def tile (A : Four) : Bulk 4 Four Four := traceOp Four (tilt A)

def pencil : Four → BulkSym 4 Four Four :=
  fun g => principal (n:=4) (E:=Four) (G:=Four) (tile g)

/-- Good symbol and metric value. -/
structure Fuel (g : Four) : Prop where
  nd : g.det ≠ 0
  stable : Stable (1/2) (pencil g)

theorem cd_tilt {A : Four} (h : A.det ≠ 0) : ContDiffAt ℝ ∞ tilt A :=
  (contDiffAt_matrix_inv h).add contDiffAt_const

theorem pencil_cont {g : Four} (hg : g.det ≠ 0) : ContinuousAt pencil g :=
  principalL.continuous.continuousAt.comp ((traceOp Four).continuous.continuousAt.comp
    (cd_tilt hg).continuousAt)

theorem open_fuel : IsOpen {A | Fuel A} :=
  isOpen_iff_forall_mem_open.mpr fun A h => by
    have ev : ∀ᶠ B in 𝓝 A, Fuel B := by
      have nd := (continuous_id.matrix_det.continuousAt).eventually_ne h.nd
      have pe := (pencil_cont h.nd).eventually ((isOpen_stable (1/2)).mem_nhds h.stable)
      filter_upwards [nd, pe] with _ nd pe using ⟨nd, pe⟩
    exact mem_nhds_iff.mp ev

private theorem hr {x} (h : x ∈ belt) (a : ℝ) : Kerr.rplus a < srad x :=
  (Kerr.rplus_le a).trans_lt (lt_of_lt_of_le (by norm_num) h.1)

theorem halfGood : (1/2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num

theorem fuel_bl [Kerr.BLTheory] [Kerr.BLExtraTheory] [RegTheory] {x} (hx : x ∈ belt) :
    Fuel (Kerr.bl 0 x) := by
  have met := Kerr.metric_bl (by norm_num) (hr hx 0)
  refine ⟨met.det_ne, BulkTest.stable (g := tilt (Kerr.bl 0 x))
    (fun _ _ h => h) ⟨?_, ?_⟩ halfGood⟩
  · exact (Kerr.symm_bl ..).inv.add (by rw [Matrix.IsSymm, Matrix.transpose_single])
  · intro v hv
    have hr : 2.1 ≤ srad x := le_trans (by norm_num) hx.1
    have inv := Kerr.inv_bl_zero (lt_of_lt_of_le (by norm_num) hr)
    have dt (i) : dt i = if i = 0 then 1 else 0 := by rw [dt_eq, Pi.single_apply]
    have dn : dr x ⬝ᵥ dr x = 1 := by
      have hr : 0 < srad x := lt_of_lt_of_le (by norm_num) hr
      change tx 0 (dir (sp x)) ⬝ᵥ tx 0 (dir (sp x)) = 1
      rw [dotProduct, Fin.sum_univ_succ, tx_zero, zero_mul, zero_add]
      simp only [tx_succ]
      exact rad_eq_one.mp (rad_dir (rad_pos_iff.mp hr))
    refine lt_of_lt_of_le ?_ (tilt_lower hr dt dn inv v)
    rw [← rad_sq]
    exact mul_pos (by norm_num) (pow_pos (rad_pos_iff.mpr hv) _)

theorem compact_near {E : Type*} [TopologicalSpace E] {D : Set E} (h : IsCompact D)
    {x : Hy E} (hx : Ev (x ∈ D)) : ∃ y ∈ D, Near (𝓝 y) x :=
  h.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr hx)

def stripe : Set (V 4) := (tx 0) '' {x : V 3 | rad x ≤ 5.05} ∩ belt

theorem stripe_compact : IsCompact stripe :=
  ((isCompact_rad_le _).image (continuous_const.tx continuous_id)).inter_right
    (isClosed_Icc.preimage continuous_srad)

theorem stripe_mem {x} (hx : x ∈ belt) : shiftT (-(x 0)) x ∈ stripe :=
  ⟨⟨sp x, hx.2, by rw [shiftT, add_neg_cancel]⟩, by
    change srad _ ∈ Set.Icc _ _
    rw [srad_shiftT]
    exact hx⟩

/-- Tolerance for entrance into the stable regime. -/
def Lit (ε : ℝ) : Prop :=
  ∀ (x : Hy (V 4)) (m : Hy Four),
    Ev (x ∈ belt ∧ ‖m - Kerr.bl 0 x‖ ≤ ε) →
    ∃ g, Fuel g ∧ Near (𝓝 g) m

theorem exists_lit [Kerr.BLTheory] [Kerr.BLExtraTheory] [RegTheory] :
    ∃ ε > 0, Lit ε := by
  let D := Kerr.bl 0 '' stripe
  have c : IsCompact D := stripe_compact.image_of_continuousOn fun x hx =>
    (Kerr.metric_bl (by norm_num) (hr hx.2 0)).contDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ε, hε, hp⟩ := c.exists_cthickening_subset_open open_fuel (by
    rintro _ ⟨x, hx, rfl⟩; exact fuel_bl hx.2)
  refine ⟨_, hε, fun x m h => ?_⟩
  have hc : Ev (m ∈ Metric.cthickening ε D) := h.mono fun [_] e =>
    Metric.mem_cthickening_of_dist_le m (Kerr.bl 0 x) ε D
      ⟨_, stripe_mem e.1, (Kerr.toric_bl ..).time _⟩
      (by rw [dist_eq_norm]; exact e.2)
  obtain ⟨g, hg, near⟩ := compact_near c.cthickening hc
  exact ⟨g, hp hg, near⟩

variable {α : ℝ} {k : ℕ} {x : Hy (V 4)}

theorem halo_post {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Hy (V 4 → E)} {q : E → G} {a : E}
    (hf : HAt α k x f) (hα : 0 < α) (ha : Near (𝓝 a) (f x))
    (hq : ContDiffAt ℝ ∞ q a) :
    HAt α k x (fun y => q (f y)) :=
  hf.postcomp_near (q := q) (hq.of_le (WithTop.coe_le_coe.mpr le_top)) fun _ hy =>
    (halo_std ..).mp (((halo_std ..).mpr ha).trans (hf.halo hα (.refl _) hy hy))

theorem kerr_halo [Kerr.BLTheory] (hα : α ∈ Set.Ioo 0 1) (k : ℕ)
    (hx : Ev (x ∈ belt)) {a : Hy ℝ} (ha : Ev (|a| ≤ 1/2)) :
    HAt α k x (Kerr.bl a) ∧ HAt α k x (fun y => (Kerr.bl a y)⁻¹) := by
  let v : Hy (V 4) := (-(x 0)) • dt
  let D := Set.Icc (-(1/2 : ℝ)) (1/2)
  have e [UIdx] (y : V 4) : v + y = shiftT (-(x 0)) y := by rw [shiftT_eq_add_smul, add_comm]
  have mem : Ev ((a, v+x) ∈ D ×ˢ stripe) := (ha.and hx).mono fun [_] h =>
    ⟨abs_le.mp h.1, e x ▸ stripe_mem h.2⟩
  obtain ⟨⟨b, p⟩, ⟨hb, hp⟩, near⟩ := compact_near (isCompact_Icc.prod stripe_compact) mem
  have id : HAt α k p (fun y => y) :=
    hAt_of_cd (Set.Ioo_subset_Icc_self hα) contDiffAt_id
  have move : HAt α k x (fun y => v + y) := id.translate v hα.1.le (by
    intro y hy
    refine ((halo_std ..).mpr (near.map continuous_snd.continuousAt)).trans ?_
    unfold Halo
    simpa only [Halo, dist_add_left] using hy)
  have bd : ‖a‖ ≲ 1 := (Bound.of_le (.of_forall (norm_nonneg _)) ha).trans (.const _)
  have ha' : |b| < 1 := (abs_le.mpr hb).trans_lt (by norm_num)
  have cd := (Kerr.contDiffAt_bl ha' (hr hp.2 b)).of_le (show ∞ ≤ ω from le_top)
  have nd := (Kerr.metric_bl ha' (hr hp.2 b)).det_ne
  have f := (HC.const bd).prodMk move
  have eq [UIdx] (y) : Kerr.bl a (v+y) = Kerr.bl a y := e y ▸ (Kerr.toric_bl ..).time _
  exact ⟨(halo_post f hα.1 near cd).congr_f (.of_forall (funext eq)),
    (halo_post f hα.1 near (cd.matrix_inv nd)).congr_f
      (.of_forall (funext fun y => congrArg Inv.inv (eq y)))⟩

/-! ## Equation in real slot notation -/

open Cal

theorem metric_cd {g : FieldM} {y} (hg : IsMetricAt g y) : ContDiffAt ℝ ∞ g y :=
  (niceM_real.mp hg.nice).contDiffAt

theorem grad_dm {g : FieldM} {y} (hg : niceM g y) : grad g y = dm g y :=
  funext fun i => Matrix.ext (hg.fderiv_D i)

theorem hess_ddm {g : FieldM} {y} (hg : niceM g y) : hess g y = ddm g y := by
  funext i j
  have e : pd j g =ᶠ[𝓝 y] fun z => dm g z j :=
    hg.eventually.mono fun _ h => congrFun (grad_dm h) j
  exact e.pd_eq.trans (congrFun (grad_dm (nice_dm hg _)) _)

theorem state_ms {g : FieldM} {y} (hg : niceM g y) : state g y = ms g y :=
  Prod.ext rfl (Prod.ext (grad_dm hg) (hess_ddm hg))

theorem grad_dv {H : FieldV} {y} (hg : niceV H y) : grad H y = dv H y :=
  funext fun i => funext (hg.fderiv_D i)

theorem bl_metric [Kerr.BLTheory] {y} (hy : y ∈ belt) {a : ℝ} (ha : |a| < 1) :
    IsMetricAt (Kerr.bl a) y :=
  let h := Kerr.metric_bl ha (hr hy _)
  ⟨niceM_real.mpr ((h.contDiffAt.eventually (by decide)).mono
    fun _ c => c.of_le le_top), h.eventually_isSymm, h.det_ne⟩

section
variable {ε h a Λ : ℝ} {S g : FieldM} {H : FieldV} {y : V 4}

private theorem stamp (f : Furnace ε h a Λ S H g) (hy : y ∈ belt) :
    pd 0 g y = 0 := by
  have hd := (metric_cd (f.metric y hy)).differentiableAt (by simp)
  have mv : HasDerivAt (fun t : ℝ => y + t • dt) dt 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const dt).const_add y
  have hg : HasFDerivAt g (fderiv ℝ g y) (y + (0:ℝ) • dt) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  rw [pd, ← dt_eq]
  exact (hg.comp_hasDerivAt 0 mv).unique ((hasDerivAt_const _ (g y)).congr_of_eventuallyEq
    (.of_forall fun t => show g (y + t • dt) = g y from (shiftT_eq_add_smul t y) ▸ (f.toric y hy).time t))

def heat (a Λ : ℝ) (S : FieldM) (H : FieldV) (g : FieldM) (y : V 4) : Four :=
  forceSlot (vol g y) Λ (state (Kerr.bl a) y) (H y) (grad H y) (g y) (grad g y) (S y)

theorem heat_eq [Kerr.BLTheory] [GaugeTheory] (f : Furnace ε h a Λ S H g) (hy : belt ∈ 𝓝 y) :
    tr (tilt (g y)) (hess g y) = heat a Λ S H g y := by
  have m := mem_of_mem_nhds hy
  have M := f.metric _ m
  have b := bl_metric m (f.spin.trans_lt (by norm_num))
  have d := niceV_real.mpr (SmoothNear.of_contDiff (x := y) f.sourceH.cd)
  rw [heat, state_ms b.nice, grad_dm M.nice, grad_dv d, hess_ddm M.nice]
  refine forceSlot_field M b d ?_ (f.solves m)
  rw [← hess_ddm M.nice]
  have e : pd 0 g =ᶠ[𝓝 y] fun _ => 0 := mem_of_superset hy (fun _ h => stamp f h)
  change pd _ _ _ = _
  rw [e.pd_eq, pd_const]

end

/-! ## Patching -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pds_sub_const (G : V 4 → E) (b : E) (y : V 4) {l : List (Fin 4)} (hl : l ≠ []) :
    pds l (fun z => G z - b) y = pds l G y := by
  induction l generalizing y with
  | nil => exact (hl rfl).elim
  | cons i l ih =>
    by_cases h : l = []
    · subst l; exact pd_sub_const _
    rw [pds_cons, pds_cons, funext fun z => ih z h]

variable {C : Hy ℝ} {G : Hy (V 4 → E)}

/-- Bounds on nonempty partials, with the value only controlled at center. -/
theorem priced_from_center
    (cd : ∀ y : Hy (V 4), Halo x y → Ev (ContDiffAt ℝ (k+1 : ℕ) G y))
    (val : ‖G x‖ ≲ C)
    (h : ∀ y : Hy (V 4), Halo x y →
      ∀ l : List (Fin 4), l.length ≤ k+1 → l ≠ [] → ‖pds l G y‖ ≲ C)
    (ha : α ∈ Set.Icc 0 1) :
    HC α k (Halo x) G C := by
  have fd (y : Hy (V 4)) (hy : Halo x y) : ‖fderiv ℝ G y‖ ≲ C := by
    have c : HC 0 (k+1) (fun z => @z = @y) (fun z => G z - G y) C := by
      refine HC.exponent_zero ?_ ?_
      · intro z e
        change @z = @y at e
        subst z
        exact (cd y hy).mono fun h => h.sub contDiffAt_const
      · intro l hl z eq
        change @z = @y at eq
        subst z
        by_cases e : l = []
        · subst l
          change ‖G y - G y‖ ≲ C
          simp only [sub_self, norm_zero]
          exact .zero
        · simp only [pds_sub_const _ _ _ e]; exact h y hy l hl e
    simpa only [fderiv_sub_const] using c.fderiv.val y rfl
  have c : HC 0 (k+1) (Halo x) G C := by
    refine HC.exponent_zero cd fun l hl y hy => ?_
    by_cases e : l = []
    · subst l
      have d : ‖G y - G x‖ ≲ C :=
        (bnd_mvt (fun z hz =>
          let m := SegClosed.halo x y hy x (.refl _) z hz
          ⟨(cd z m).mono fun c => c.differentiableAt (by simp), fd z m⟩)).trans
          (bnd_mul_right .rfl (StrictBound.bound hy))
      change ‖G y‖ ≲ C
      simpa only [sub_add_cancel] using bnd_norm_add d val
    · exact h y hy l hl e
  exact HC.of_jet ha (.halo _) (fun _ => c.jet)

end

/-! ## Elliptic bootstrap

Use width d, amplitude s. The graded jet costs are 1 for the undifferentiated
metric slot and `s/d^n` for degree n positive, including other fields
counted at these costs. We use these as unit costs for Hölder norms
under zooming.
-/

def coal (s d : ℝ) : ℕ → ℝ
| 0 => 1
| n+1 => d⁻¹^(n+1) * s

variable {s d : Hy ℝ}

private theorem coalMul (amp : s ≲ 1) (m n) :
    coal s d m * coal s d n ≲ coal s d (m+n) := by
  cases m with
  | zero => simp only [coal, zero_add, one_mul]; exact .rfl
  | succ m =>
    cases n with
    | zero => simp only [coal, mul_one]; exact .rfl
    | succ n =>
      apply Bound.trans _ (bnd_mul_right .rfl amp)
      exact .of_ev_eq (.of_forall (show _ = (d⁻¹^(m+1 + (n+1)) * s)*s by
        rw [pow_add]; unfold coal; ring))

abbrev Cell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : Hy (V 4 → E)) (w : Hy ℝ) :=
  HC (1/2) n (Halo 0) f w

private abbrev Wind := UIdx × V 4

private def coalGrade (k : ℕ) (amp : s ≲ 1) (d : Hy ℝ) :
    Grade (fun _ : Wind => ℝ) where
  ok n g := Cell k (fun [i : UIdx] z => g (i, z)) (coal s d n)
  zero _ := HC.zero
  one := HC.const (.const _)
  half := HC.const (.const _)
  add := HC.add
  neg := HC.neg
  mul hg hh := (hg.mul hh).mono (coalMul amp _ _)

structure Hearth (ε : ℝ) (h a Λ : Hy ℝ) (S : Hy FieldM) (H : Hy FieldV) (g : Hy FieldM)
    (x : Hy (V 4)) (s d : Hy ℝ) : Prop where
  lit : Lit ε
  body : Ev (Furnace ε h a Λ S H g)
  amp : s ≲ 1
  scale : d ≲ s
  pos : Ev (0 < d)
  around : ∀ z : Hy (V 4), Halo 0 z → Ev (belt ∈ 𝓝 (zoom x d z))
  rad : ∀ z : Hy (V 4), Halo 0 z →
    (Real.sqrt (radius h (zoom x d z)))⁻¹ ≲ coal s d 2

def slag (g : FieldM) (x : V 4) (d : ℝ) (z : V 4) : Four :=
  g (zoom x d z) - g x

namespace Hearth

variable {ε : ℝ} {h a Λ : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} {g : Hy FieldM}

variable (p : Hearth ε h a Λ S H g x s d)
include p

theorem small : d ≲ 1 := p.scale.trans p.amp

theorem big₁ : 1 ≲ coal s d 1 :=
  Bound.trans (.of_ev_eq (p.pos.mono fun hz => by rw [pow_one, inv_mul_cancel₀ hz.ne']))
    (.mul .rfl p.scale)

theorem big₂ : 1 ≲ coal s d 2 := by
  have w : (d ^ 2) ≲ s := by simpa only [pow_two] using bnd_mul_left p.small p.scale
  exact Bound.trans (.of_ev_eq (p.pos.mono fun hz => by
    rw [← mul_pow, inv_mul_cancel₀ hz.ne', one_pow])) (.mul .rfl w)

theorem center : Ev (x ∈ belt) :=
  (p.around _ (.refl _)).mono fun h => (zoom_zero x d) ▸ mem_of_mem_nhds h

theorem fuel : ∃ m, Fuel m ∧ Near (𝓝 m) (g x) :=
  p.lit x _ ((p.body.and p.center).mono fun [_] h =>
    let ⟨_, _, b, e⟩ := h.1.close
    ⟨h.2, by rw [← e h.2]; exact b.bound _ h.2⟩)

theorem finite : ‖g x‖ ≲ 1 :=
  let ⟨_, _, m⟩ := p.fuel
  ((halo_std ..).mpr m).bnd (.const _)

theorem cd (n : ℕ) (z : Hy (V 4)) (hz : Halo 0 z) :
    Ev (ContDiffAt ℝ n (slag g x d) z) :=
  (p.body.and (p.around _ hz)).mono fun h =>
    (((metric_cd (h.1.metric _ (mem_of_mem_nhds h.2))).comp _
      (contDiff_zoom ..).contDiffAt).sub contDiffAt_const).of_le
        (WithTop.coe_le_coe.mpr le_top)

theorem pay (n : ℕ) (hn : n ≠ 0) : d ^ n * coal s d n ≲ s :=
  Bound.of_ev_eq (p.pos.mono fun [_] hz => by
    cases n
    · exact (hn rfl).elim
    · rw [coal, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz.ne', one_pow, one_mul])

variable [Kerr.BLTheory]

private theorem boot_part (z : Hy (V 4)) (hz : Halo 0 z) (l : List (Fin 4))
    (hl : l.length ≤ 2) (ne : l ≠ []) :
    ‖pds l g (zoom x d z)‖ ≲ coal s d l.length := by
  let y : Hy (V 4) := zoom x d z
  have env := p.around z hz
  let b := Kerr.bl 0
  have big : 1 ≲ coal s d l.length := by
    rcases l with _|⟨_, _|⟨_, _|_⟩⟩
    · exact (ne rfl).elim
    · exact p.big₁
    · exact p.big₂
    · simp at hl
  have good : ‖pds l b y‖ ≲ coal s d l.length :=
    ((kerr_halo halfGood 2 (env.mono fun h => mem_of_mem_nhds h)
      (.of_forall (by norm_num))).1.bound l hl y (.refl _)).trans big
  suffices dif : ‖pds l g y - pds l b y‖ ≲ coal s d l.length by
    simpa only [sub_add_cancel] using bnd_norm_add dif good
  have work : Ev (∃ f : FieldM, ∃ α, X α h ε f ∧ pds l g y - pds l b y = pds l f y) := by
    filter_upwards [env, p.body] with _ e v
    have m := mem_of_mem_nhds e
    obtain ⟨t, f, hf, he⟩ := v.close
    refine ⟨_, _, hf, ?_⟩
    have ev : g - f =ᶠ[𝓝 y] g - b := (EventuallyEq.refl ..).sub (mem_of_superset e fun _ a => he a)
    rw [ev.pds_eq]
    exact (pds_sub
      ((metric_cd (v.metric _ m)).of_le (WithTop.coe_le_coe.mpr le_top))
      ((Kerr.metric_bl (by norm_num) (hr m 0)).contDiffAt.of_le le_top)).symm
  rcases l with _|⟨i, _|⟨j, _|_⟩⟩
  · exact (ne rfl).elim
  · refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((Bound.const ε).trans big)
    filter_upwards [work, env] with _ w e
    obtain ⟨_, _, b, d⟩ := w
    rw [d]
    exact (b.der i).bound _ (mem_of_mem_nhds e)
  · refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      (bnd_mul_right (p.rad z hz) (Bound.const ε))
    filter_upwards [work, env, p.body] with _ w e f
    obtain ⟨_, _, b, d⟩ := w
    have pos := f.pos
    have r : 0 < Real.sqrt (radius h y) := by unfold radius; positivity
    rw [d, le_inv_mul_iff₀ r]
    exact ((b.der j).der i).bound _ (mem_of_mem_nhds e)
  · simp at hl

theorem boot : Cell 1 (slag g x d) s := by
  refine priced_from_center (p.cd 2) ?_ (fun z hz l hl ne => ?_) (Set.Ioo_subset_Icc_self halfGood)
  · simp only [slag, zoom_zero, sub_self, norm_zero]; exact .zero
  · have eq [UIdx] : pds l (slag g x d) z = d^l.length • pds l g (zoom x d z) :=
      (pds_sub_const (g ∘ zoom x d) (g x) z ne).trans (pds_zoom ..)
    simp only [eq, norm_smul, Real.norm_eq_abs]
    exact (Bound.mul (Bound.refl _).abs (p.boot_part z hz l hl ne)).trans
      (p.pay _ (fun h => ne (List.length_eq_zero_iff.mp h)))

omit [Kerr.BLTheory] in
theorem gap (z : Hy (V 4)) (hz : Halo 0 z) : Halo x (zoom x d z) := by
  unfold Halo zoom
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have z' : ‖z‖ ≺ 1 := by simpa only [Halo, dist_zero_right] using hz
  simpa only [one_mul] using p.small.abs.mul_strict z' (.of_forall one_ne_zero)

omit [Kerr.BLTheory] in
theorem zoom_field (ig : Cell k (slag g x d) s) : Cell k (g ∘ zoom x d) 1 :=
  ((ig.mono p.amp).add (HC.const p.finite)).congr_f
    (.of_forall (funext fun _ => sub_add_cancel ..))

omit [Kerr.BLTheory] in
theorem zoom_pd (ig : Cell (k+1) (slag g x d) s) (i) :
    Cell k (pd i g ∘ zoom x d) (coal s d 1) := by
  simp only [coal, Nat.zero_add, pow_one]
  refine ((ig.pd i).const_smul (a := d⁻¹) .rfl).congr_f ?_
  filter_upwards [p.pos] with _ hd
  funext z
  have e : pd i (slag g x d) z = pd i (g ∘ zoom x d) z := pd_sub_const _
  change d⁻¹ • pd i (slag g x d) z = _
  rw [e, pd_zoom, inv_smul_smul₀ hd.ne']; rfl

private abbrev asWind {T : Type} (f : Hy (V 4 → T)) : Wind → T :=
  fun w => @f w.1 w.2

private theorem spark (ig : Cell (k+1) (slag g x d) s)
    (ih : Cell k (H ∘ zoom x d) (coal s d 1))
    (idh : ∀ i, Cell k (pd i H ∘ zoom x d) (coal s d 2))
    (is : Cell k (S ∘ zoom x d) (coal s d 2)) :
    Cell k (heat a Λ S H g ∘ zoom x d) (coal s d 2) := by
  have kr := kerr_halo halfGood (k+2) p.center (p.body.mono fun i => i.spin)
  let bg := asWind (state (Kerr.bl a) ∘ zoom x d)
  have slot := kr.1.state.comp_zoom x halfGood.1.le p.small p.gap
  have neg := (kr.2.lower (show k ≤ k+2 by omega)).comp_zoom x halfGood.1.le p.small p.gap
  have bg' : (coalGrade k p.amp d).OnMetric 1 bg :=
    { val := slot.fst.entry
      grad := fun i => ((slot.snd.fst.apply i).mono p.big₁).entry
      hess := fun i j => (((slot.snd.snd.apply i).apply j).mono p.big₂).entry
      inv := neg.entry }
  obtain ⟨m, fm, em⟩ := p.fuel
  have n : Near (𝓝 m) ((g ∘ zoom x d) 0) := by simpa only [Function.comp_apply, zoom_zero] using em
  have value := p.zoom_field (ig.lower (Nat.le_succ k))
  have inv := halo_post value halfGood.1 n (contDiffAt_matrix_inv fm.nd)
  have rate : ContDiffAt ℝ ∞ (fun A : Four => (Real.sqrt |A.det|)⁻¹) m :=
    ((contDiff_det.contDiffAt.abs fm.nd).sqrt (abs_ne_zero.mpr fm.nd)).inv
      (Real.sqrt_pos_of_pos (abs_pos.mpr fm.nd)).ne'
  have root := halo_post value halfGood.1 n rate
  have constant : Cell k (fun _ => Λ) (coal s d 2) :=
    HC.const ((Bound.of_le (.of_forall (norm_nonneg _)) (p.body.mono fun i => i.cosmo)).trans p.big₂)
  exact HC.matrix (gradeForce (coalGrade k p.amp d)
    (μ := asWind (vol g ∘ zoom x d)) (Λ := asWind (fun _ => Λ)) (b := bg)
    (v := asWind (H ∘ zoom x d)) (d := asWind (grad H ∘ zoom x d))
    (g := asWind (g ∘ zoom x d)) (D := asWind (grad g ∘ zoom x d))
    (S := asWind (S ∘ zoom x d))
    root constant bg' ih.apply (fun i => (idh i).apply)
    value.entry inv.entry (fun i => (p.zoom_pd ig i).entry) is.entry)

variable [GaugeTheory]

omit p in
private theorem melts {e h a Λ S H g} (b : Furnace e h a Λ S H g)
    (y : V 4) (r : ℝ) (z : V 4) (m : belt ∈ 𝓝 (zoom y r z)) :
    tile (g (zoom y r z)) (state (slag g y r) z) = r^2 • heat a Λ S H g (zoom y r z) := by
  change tr (tilt _) (hess _ _) = _
  rw [← heat_eq b m]
  have eq (i j) : hess (slag g y r) z i j = r^2 • hess g (zoom y r z) i j :=
    (pds_sub_const (l:=[i, j]) (g ∘ zoom y r) (g y) z (by simp)).trans (pds_zoom ..)
  simp only [tr, eq, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- Bootstrap at fixed input bounds. -/
theorem fire [RegTheory]
    (ih : Cell k (H ∘ zoom x d) (coal s d 1))
    (idh : ∀ i, Cell k (pd i H ∘ zoom x d) (coal s d 2))
    (is : Cell k (S ∘ zoom x d) (coal s d 2)) :
    Cell (k+2) (slag g x d) s := by
  induction k using Nat.strong_induction_on with
  | h k lower =>
    have ig : Cell (k+1) (slag g x d) s := by
      cases k with
      | zero => exact p.boot
      | succ j =>
        exact lower j (Nat.lt_succ_self _)
          (ih.lower (Nat.le_succ _)) (fun i => (idh i).lower (Nat.le_succ _)) (is.lower (Nat.le_succ _))
    obtain ⟨m, fm, em⟩ := p.fuel
    have n : Near (𝓝 m) ((g ∘ zoom x d) 0) := by simpa only [Function.comp_apply, zoom_zero] using em
    have rhs := ((p.spark ig ih idh is).const_smul .rfl).mono (p.pay 2 (by decide))
    have L : Cell k (tile ∘ g ∘ zoom x d) 1 :=
      (halo_post (p.zoom_field (ig.lower (Nat.le_succ k))) halfGood.1 n (cd_tilt fm.nd)).map (traceOp Four)
    exact schauder (L := tile ∘ g ∘ zoom x d) halfGood fm.stable
      ((halo_std ..).mpr (n.map (pencil_cont fm.nd))) L rhs
      (exists_hc (Set.Ioo_subset_Icc_self halfGood) (p.cd _)) ig.val
      (fun z hz => (p.body.and (p.around z hz)).mono fun h => melts h.1 _ _ _ h.2)

theorem temper [RegTheory]
    (ih : Cell (k+1) (H ∘ zoom x d) (coal s d 1))
    (is : Cell k (S ∘ zoom x d) (coal s d 2)) :
    Cell (k+2) (g ∘ zoom x d) 1 ∧
    ∀ i, Cell (k+1) (pd i g ∘ zoom x d) (coal s d 1) := by
  have idh (i) : Cell k (pd i H ∘ zoom x d) (coal s d 2) := by
    have eq [UIdx] : coal s d 2 = d⁻¹ * coal s d 1 := by rw [coal, coal]; ring
    simp only [eq]
    refine ((ih.pd i).const_smul .rfl).congr_f ?_
    filter_upwards [p.pos] with _ hd
    funext z
    rw [pd_zoom, inv_smul_smul₀ hd.ne']; rfl
  have t := p.fire (ih.lower (Nat.le_succ k)) idh is
  exact ⟨p.zoom_field t, p.zoom_pd t⟩

end Hearth

/-! ## Using a Zoom scale -/

open ZoomCalc

variable [Zoom]
variable {r u v : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Zoom] in
theorem iter_zoom (f : V 4 → E) (y : V 4) {δ : ℝ} (hd : δ ≠ 0) (j : ℕ) (z : V 4) :
    iteratedFDeriv ℝ j (f ∘ zoom y δ) z = δ^j • iteratedFDeriv ℝ j f (zoom y δ z) := by
  induction j generalizing z with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, Function.comp_apply, funext ih,
      ← map_smul]
    congr 1
    let := invertibleOfNonzero (pow_ne_zero j hd)
    unfold zoom
    change fderiv ℝ (δ^j • fun z => iteratedFDeriv ℝ j f (y+δ • z)) _ = _
    rw [fderiv_const_smul_of_invertible,
      fderiv_comp_smul δ (f := fun w => iteratedFDeriv ℝ j f (y + w)),
      fderiv_comp_add_left, smul_smul, pow_succ]

theorem step_pow [UIdx] (j : ℕ) : (stepR r)^j = stepR (j*r) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Nat.cast_succ, add_one_mul, stepR_add]

theorem norm_iter_zoom [UIdx] (f : V 4 → E) (y : V 4) (j : ℕ) (z : V 4) :
    ‖iteratedFDeriv ℝ j (f ∘ zoom y (stepR r)) z‖ =
    stepR (j*r) * ‖iteratedFDeriv ℝ j f (zoom y (stepR r) z)‖ := by
  rw [iter_zoom _ _ (stepR_pos _).ne', step_pow, norm_smul, Real.norm_of_nonneg (stepR_pos _).le]

variable {f : Hy (V 4 → E)} {y : Hy (V 4)} {B : Budget}

/-- Jet bound at width r and price v. -/
structure Scaled (B : Budget) (k : ℕ) (r v : ℝ)
    (f : Hy (V 4 → E)) (y : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ k f y)
  bound : ∀ j : ℕ, j ≤ k →
    ‖iteratedFDeriv ℝ j f y‖ ≲[B] stepR (v - j*r)

theorem Scaled_iff :
    Scaled B k r v f (zoom x (stepR r) y) ↔
    JetAt B k (stepR v) (f ∘ zoom x (stepR r)) y := by
  constructor
  · intro h
    refine JetAt.of_iter (h.cd.mono fun c => c.comp _ (contDiff_zoom ..).contDiffAt) (fun i hi => ?_)
    obtain ⟨j, e⟩ := std_zero_iff.mp ((Std.const _).of_le hi)
    refine Budget.Bound.trans (.of_ev_eq (e.mono fun eq => by rw [eq, norm_iter_zoom])) ?_
    have le : j ≤ k := ev_const.mp ((e.and hi).mono fun m => m.1 ▸ m.2)
    exact ((Budget.Bound.refl _).mul (h.bound j le)).trans
      (.of_ev_eq (.of_forall (by intro; rw [← stepR_add, add_sub_cancel])))
  · intro h
    refine ⟨h.cd.mono (fun c => (contDiffAt_zoom_iff _ (stepR_pos _).ne' _).mp c),
      fun j hj => ?_⟩
    apply Budget.Bound.trans _ (((Budget.Bound.refl (stepR (-(j*r)))).mul
      (h.iter (.of_forall hj))).trans (.of_ev_eq
        (.of_forall (by intro; rw [← stepR_add, add_comm, ← sub_eq_add_neg]))))
    exact .of_ev_eq (.of_forall (by
      intro
      rw [norm_iter_zoom, stepR_neg, inv_mul_cancel_left₀ (stepR_pos _).ne']))

theorem Scaled.center_iff :
    Scaled B k r v f x ↔ JetAt B k (stepR v) (f ∘ zoom x (stepR r)) 0 := by
  rw [← Scaled_iff]; simp only [zoom_zero]

theorem Scaled.toThin (h : Scaled Budget.base k r v f y) : Scaled thin k r v f y :=
  ⟨h.cd, fun j hj => (h.bound j hj).mono (Budget.base_le _)⟩

theorem thin_bnd {p q : ℝ} {a : Hy ℝ} (h : a ≲[thin] stepR p) (hq : q < p) :
    a ≲[Budget.base] stepR q :=
  .of_abs_le ((thin_lt h hq).mono fun u => u.le.trans (le_abs_self _))

theorem Scaled.toBase {t : ℝ} (h : Scaled thin k r v f y)
    (hgap : ∀ j : ℕ, j ≤ k → u - j*t < v - j*r) :
    Scaled Budget.base k t u f y :=
  ⟨h.cd, fun j hj => thin_bnd (h.bound j hj) (hgap j hj)⟩

theorem Scaled.cell (h : ∀ z : Hy (V 4), Halo 0 z →
    Scaled Budget.base (k+1) r v f (zoom x (stepR r) z)) :
    Cell k (f ∘ zoom x (stepR r)) (stepR v) :=
  HC.of_jet (Set.Ioo_subset_Icc_self halfGood) (.halo _) (fun z hz => Scaled_iff.mp (h z hz))

end

variable {ε : ℝ} {h a Λ : Hy ℝ} {S : Hy FieldM} {H : Hy FieldV} {g : Hy FieldM}

theorem coal_step1 [UIdx] : coal (stepR u) (stepR r) 1 = stepR (u-r) := by
  rw [coal, zero_add, pow_one, sub_eq_add_neg, stepR_add, stepR_neg, mul_comm]

theorem coal_step2 [UIdx] : coal (stepR u) (stepR r) 2 = stepR (u-2*r) := by
  rw [coal, inv_pow, step_pow, sub_eq_add_neg, stepR_add, stepR_neg, mul_comm]
  norm_num

theorem Hearth.quench [Kerr.BLTheory] [GaugeTheory] [RegTheory]
    (p : Hearth ε h a Λ S H g x (stepR u) (stepR r))
    (ih : ∀ z : Hy (V 4), Halo 0 z →
      Scaled Budget.base (k+2) r (u-r) H (zoom x (stepR r) z))
    (is : ∀ z : Hy (V 4), Halo 0 z →
      Scaled Budget.base (k+1) r (u-2*r) S (zoom x (stepR r) z)) :
    Cell (k+2) (g ∘ zoom x (stepR r)) 1 ∧
    ∀ i, Cell (k+1) (pd i g ∘ zoom x (stepR r)) (stepR (u-r)) := by
  simp only [← coal_step1]
  refine p.temper ?_ ?_
  · simp only [coal_step1]; exact Scaled.cell ih
  · simp only [coal_step2]; exact Scaled.cell is

private theorem step_weaker (h : v ≤ r) : stepR r ≲ stepR v := by
  rcases h.eq_or_lt with E|E
  · subst v; exact .rfl
  · exact .of_le (.of_forall (stepR_pos _).le) ((stepR_lt E).mono fun e => e.le)

/-- Ignition criterion: effective lower bound for the regularized radius. -/
theorem ignite (l : Lit ε) (b : Ev (Furnace ε h a Λ S H g))
    (hu : 0 ≤ u) (hr : u ≤ r)
    (loc : ∀ z : Hy (V 4), Halo 0 z →
      let y : Hy (V 4) := zoom x (stepR r) z
      Ev (belt ∈ 𝓝 y) ∧ stepR (-(u - 2*r) + -(u - 2*r)) ≺[thin] radius h y) :
    Hearth ε h a Λ S H g x (stepR u) (stepR r) := by
  refine ⟨l, b, by simpa only [stepR_zero] using step_weaker hu, step_weaker hr,
    .of_forall (stepR_pos _), fun z hz => (loc z hz).1, fun z hz => ?_⟩
  let y : Hy (V 4) := zoom x (stepR r) z
  simp only [coal_step2]
  apply Bound.of_le (.of_forall (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  filter_upwards [b, (loc z hz).2.strict.lt] with _ f hh
  have pos : 0 < radius h y := by have := f.pos; unfold radius; positivity
  rw [abs_of_pos (stepR_pos _), abs_of_pos pos, stepR_add] at hh
  rw [inv_le_comm₀ (Real.sqrt_pos_of_pos pos) (stepR_pos _), ← stepR_neg]
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact hh.le)

variable {p : ℝ} {Y X : KV 4}

/-! ## Transfer through discs -/

theorem zoom_disc (hr : p < r) (hX : X ∈ disc p Y) (hx : Reads X x)
    {z : Hy (V 4)} (hz : Halo 0 z) :
    ∃ A ∈ disc p Y, Reads A (zoom x (stepR r) z) := by
  have size : ‖stepR r • z‖ ≲[thin] stepR r := by
    simp only [norm_smul, Real.norm_eq_abs]
    exact thin.of_bound (bnd_mul_right (Bound.refl _).abs (hz.bnd (.const _)))
  obtain ⟨d, hd⟩ := (Moderate.of_thin size).exists_norm_value (A := KV 4)
  have diff : High p (X + d - X) := by
    rw [add_sub_cancel_left]; exact (hd.price_norm_iff.mpr size).high hr
  exact ⟨_, mem_disc.mpr (diff.sub_trans (mem_disc.mp hX)), hx.add hd⟩

variable [AxK.Theory]

theorem ignite_patch (l : Lit ε) (b : Ev (Furnace ε h a Λ S H g))
    {hK : K} (hh : Reads hK h) (pos : 0 < hK)
    (m : Y ∈ kBelt) (hp : 0 ≤ p) (patch : Patch hK p Y) (hr : p < r)
    (hX : X ∈ disc p Y) (hx : Reads X x) :
    Hearth ε h a Λ S H g x (stepR 0) (stepR r) := by
  refine ignite l b le_rfl (hp.trans hr.le) (fun z hz => ?_)
  dsimp only
  obtain ⟨A, hA, rd⟩ := zoom_disc hr hX hx hz
  have mem := kBelt_disc m (mem_disc.mpr ((mem_disc.mp hA).mono hp))
  obtain ⟨q, g⟩ := Radius.total pos A
  refine ⟨(kBelt_raw rd mem).mono fun e =>
    continuous_srad.continuousAt (Icc_mem_nhds e.1 e.2), ?_⟩
  have lower := (g.thin hh rd (b.mono fun f => f.pos.le)).2
  have le := g.patch pos.le hp (patch.disc hA)
  exact fun h => (not_lt_of_ge (stepR_thin_iff.mp (lower.trans h))) (by linarith only [le, hr])

omit [AxK.Theory] in
theorem thin_close_width {i : Hy ℝ} (j : ℕ)
    (h : ∀ t : ℝ, r < t → i ≲[thin] stepR (v-j*t)) :
    i ≲[thin] stepR (v-j*r) := by
  refine thin_close (fun q hq => ?_)
  have tend : Tendsto (fun t => v-j*t) (𝓝[>] r) (𝓝 (v-j*r)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.continuousWithinAt
  have ev : ∀ᶠ t in 𝓝[>] r, r < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hq⟩ := (ev.and (tend.eventually (le_mem_nhds hq))).exists
  exact (h t ht).trans (stepR_thin_iff.mpr hq)

omit [Zoom] in
theorem makeForgeTheory [Kerr.BLTheory] [Kerr.BLExtraTheory] [GaugeTheory] [RegTheory] :
    ForgeTheory where
  rule := by
    obtain ⟨ε, he, l⟩ := exists_lit
    refine ⟨_, he, ?_⟩
    intro _ hK h a Λ S H g b hh pos Y p m hp patch is ih X hX x hx k
    have hx' (r : ℝ) (hr : p < r) : Scaled thin (k+2) r 0 g x := by
      have t := ignite_patch l b hh pos m hp patch hr hX hx
      have ok : Cell (k+2) (g ∘ zoom x (stepR r)) 1 := by
        refine (t.quench (fun z hz => ?_) (fun z hz => ?_)).1
        · obtain ⟨A, hA, rd⟩ := zoom_disc hr hX hx hz
          refine Scaled.toBase (r := p) (v := -p)
            ⟨(ih hA rd _).1, fun j _ => (ih hA rd j).2⟩ ?_
          intro j _
          linarith only [hr, mul_le_mul_of_nonneg_left hr.le j.cast_nonneg]
        · obtain ⟨A, hA, rd⟩ := zoom_disc hr hX hx hz
          refine Scaled.toBase (r := p) (v := -2*p)
            ⟨(is hA rd _).1, fun j _ => (is hA rd j).2⟩ ?_
          intro j _
          linarith only [hr, mul_le_mul_of_nonneg_left hr.le j.cast_nonneg]
      apply Scaled.toThin
      rw [Scaled.center_iff]
      simp only [stepR_zero]
      exact ok.jet (.refl _)
    have le : k ≤ k+2 := by omega
    exact ⟨(hx' _ (lt_add_one p)).cd.mono fun c => c.of_le (by exact_mod_cast le),
      thin_close_width k (fun r hr => (hx' r hr).bound k le)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Solver.Loom.makeForgeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Loom
