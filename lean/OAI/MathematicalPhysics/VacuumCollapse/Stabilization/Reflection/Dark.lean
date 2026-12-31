module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualDark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateCausal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IBP
import OAI.MathematicalPhysics.VacuumCollapse.IVDualCoefficients
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVDualSchedule
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.Dark

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Support by finite lifetime (proof)

Use the primal time orientation throughout. Given a point in the
strict gap in `ki`, take the relative causal future cut off at
`ki` and at a late upper time. The sheet prevents approaching the
sensors and finite lifetime prevents touching that upper face.
So only the outer rim is boundary for backward propagation.
There the tester already vanishes on a neighborhood.
-/

set_option autoImplicit false

noncomputable section
section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Cyl Stabilization.Branching.Cal SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.Geometry
open SmoothBranching.PDE hiding cube
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ### Backward propagation on causal futures

Time opposite of the past cone lemma in `PDE.Propagate.Causal`.
-/

lemma future [Lor.LimitAPI] [Lor.PathCalc] {g : V 4 → Mat 4 4}
    {K B : Set (V 4)} (hk : IsCompact K) {x : V 4}
    (hg : ∀ y ∈ K, ContinuousAt g y) (hs : ∀ y ∈ K, Sliced (g y))
    (h : ∀ y, (Lor.ofSlice g).Causal K x y → FutureStep g K y ∨ y ∈ B) :
    Depends g {y | (Lor.ofSlice g).Causal K x y} B := by
  refine .backward ?_ ?_
  · have hc := Lor.goodOn_ofSlice hs
      (fun y hy => (hg y hy).continuousWithinAt)
    exact hk.of_isClosed_subset
      ((((Lor.temporalOn_ofSlice hs).stronglyCausal hc).isClosed_causal hc hk).preimage
        (continuous_const.prodMk continuous_id))
      (fun _ hy => Lor.Causal.right_mem hy)
  intro y (hy : (Lor.ofSlice g).Causal K x y)
  refine (h y hy).imp_left fun hy' v hv hv' => ?_
  let q := fun u : ℝ => y + u • v
  have hq (u) : HasDerivAt q v u :=
    HasDerivAt.const_add y (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  have ht : Tendsto q (𝓝[>] 0) (𝓝 y) := by
    simpa only [q, zero_smul, add_zero] using
      ((hq 0).continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
  have hn : ∀ᶠ u in 𝓝[>] (0 : ℝ), bil (g (q u)) v v < 0 :=
    (((hg y hy.right_mem).tendsto.comp ht).bil tendsto_const_nhds tendsto_const_nhds).eventually
      (gt_mem_nhds hv')
  obtain ⟨δ, hδ, hu⟩ := (nhdsGT_basis _).eventually_iff.mp ((hy' v hv hv').and hn)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hm (u) (h : u ∈ Icc 0 t) : q u ∈ K ∧ bil (g (q u)) v v < 0 := by
    rcases h.1.eq_or_lt with rfl|h'
    · simpa [q] using And.intro hy.right_mem hv'
    exact hu ⟨h', h.2.trans_lt ht.2⟩
  apply hy.trans
  suffices (Lor.ofSlice g).Causal K (q 0) (q t) by simpa [q]
  refine .of_deriv ht.1.le (fun u _ => (hq u).differentiableAt)
    (fun u h => (hm u h).1) ?_
  intro u hu
  rw [(hq u).deriv]
  exact (hs _ (hm _ hu).1).causal_iff.mpr ⟨(hm _ hu).2.le, hv.le⟩

/-! ### Cone cut -/

def box (a b : ℝ) := {x : V 4 | x 0 ∈ Icc a b ∧ sp x ∈ ki}
def rim := {x : V 4 | 0.133 ≤ rad (sp x)}

lemma cube_of_ki {y} (h : y ∈ ki) : y ∈ Ha.cube := by
  rw [Ha.cube, mem_closedBall_zero_iff]
  exact ((norm_le_rad y).trans h).trans (by norm_num)

lemma shell_of_ki {x : V 4} (h : sp x ∈ ki) : x ∈ shell 0 Sector.R :=
  ⟨rad_nonneg _, (show rad (sp x) ≤ 0.133 from h).trans (by norm_num [Sector.R])⟩

lemma compact (a b) : IsCompact (box a b) := by
  have hi : IsCompact ki := (show IsCompact Ha.cube from isCompact_closedBall ..).of_isClosed_subset
    (isClosed_le continuous_rad continuous_const) (fun _ => cube_of_ki)
  have eq : box a b = txCLE 3 '' (Icc a b ×ˢ ki) := by
    ext x; constructor
    · exact fun hx => ⟨(x 0, sp x), hx, tx_sp x⟩
    · rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
      exact ⟨ht, by change sp (tx t y) ∈ ki; simpa only [sp_tx]⟩
  rw [eq]; exact (isCompact_Icc.prod hi).image (txCLE 3).continuous

lemma step {a b} {g : V 4 → Mat 4 4} {y} (hy : y ∈ box a b) (ht : y 0 < b) :
    FutureStep g (box a b) y ∨ y ∈ rim := by
  refine or_iff_not_imp_right.mpr fun hr v hv _ => ?_
  have hr' : rad (sp y) < 0.133 := not_le.mp hr
  have e : Tendsto (fun t => y + t • v) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have c : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using
      (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_apply 0).continuousAt.tendsto.comp e).eventually (gt_mem_nhds ht),
    ((continuous_rad.comp continuous_sp).continuousAt.tendsto.comp e).eventually
      (gt_mem_nhds hr')] with t ht hb hr
  exact ⟨⟨hy.1.1.trans (le_add_of_nonneg_right (mul_nonneg (le_of_lt ht) hv.le)), le_of_lt hb⟩,
    le_of_lt hr⟩

variable {φ : Farm} {r : ℝ} {s : Shell}

def outside (s : Shell) := {x | sp x ∈ ki ∧ 0 < s.sheet.gap x}

section
variable [SiteCore] [HeaderFace] (h : Header φ r s)
include h

lemma regular {x : V 4} (hx : sp x ∈ ki) : Bichar.Regular s.i x :=
  h.setting.setup.reg x ⟨trivial, shell_of_ki hx⟩

lemma only : s.sheet.Only s.i (shell 0 Sector.R ∩ s.sheet.exterior (-1)) := by
  refine h.only.mono fun x hx => ⟨hx.1, h.notMem_dirty ?_⟩
  have hg : 0 ≤ s.sheet.gap x := by
    simpa only [Sheet.exterior, mem_ofPred, neg_neg, one_mul] using hx.2
  exact (h.farm.rho_lt.trans ((lt_trans (by norm_num)
    (h.front.band _ _).1).trans_le (sub_nonneg.mp hg))).le

lemma region [Sheet.BasinAPI] [Lor.LimitAPI] [Lor.PathCalc] {x}
    (hx : x ∈ outside s) :
    ∃ K, x ∈ K ∧ K ⊆ outside s ∧ Depends s.i K rim := by
  obtain ⟨T,hT⟩ := h.setting.lifetime (.inl rfl) h.gentle.gentle_strict (only h) _ hx.2
  let K := box (x 0) (x 0 + |T| + 1)
  have sub : K ⊆ shell 0 Sector.R := fun _ hy => shell_of_ki hy.2
  have mem : x ∈ K := ⟨⟨le_rfl, by linarith only [abs_nonneg T]⟩, hx.1⟩
  refine ⟨{y | (Lor.ofSlice s.i).Causal K x y}, Lor.Causal.refl mem, ?_, ?_⟩
  · intro y (hy : (Lor.ofSlice s.i).Causal K x y)
    refine ⟨hy.right_mem.2, lt_of_not_ge (fun e => ?_)⟩
    exact hx.2.not_ge ((h.setting.valid.gap_causal h.setting.facing hy).2 e)
  · refine future (compact ..)
      (fun _ hy => (regular h hy.2).cd.continuousAt)
      (fun _ hy => (regular h hy.2).sliced) ?_
    intro y hy
    have le := hT _ _ (hy.mono sub) (fun _ => le_rfl) (by norm_num)
    exact step hy.right_mem (by linarith only [le, le_abs_self T])

end

/-! ### The equation in the strict exterior -/

open SmoothBranching.EAlg Stabilization.Branching.EAlg

variable {d : ℕ} {P : ℝ} {b : West.Beam d} {z : Fin d → Ground (Ten ℝ)}

def operator (P : ℝ) (b : West.Beam d) :=
  (LC.formal (b.x P).m.lc).uncurry

lemma operator_cont [LabelAPI] (hb : b.Valid φ.θ P s.g) :
    Continuous (operator P b) := by
  have hall := hb.hall
  have label : Label b.setup.shrink P 600000 b.u :=
    ⟨by decide, hb.one, hall.setup.shape, hall.setup.periodic.shrink,
      Profile.iso hall.profile hall.periodic (zero_lt_one.trans_le hb.one),
      fun t _ => hall.profile.per t, hall.periodic⟩
  have est : (b.x P).m.Established P Machine.threshold :=
    label.established b.γ le_rfl (by norm_num [Machine.threshold])
  obtain ⟨_,hi⟩ := Cake_mem_iso est.lc
  have hc : (LC.formal (b.x P).m.lc).Class 0 univ :=
    LC.skill_formal.smooth (Ground.Iso_class (Ground.Iso_of_le hi (by decide)) isOpen_univ)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [← tx_sp x]; exact (hc _ trivial _).continuousAt

lemma quiet (hl : b.Lights φ s P) {t y} (hy : tx t y ∈ outside s) (j : ℕ) :
    (b.x P).m.dual.delay.sender j (-t) y = 0 := by
  change (b.x P).m.delay.demodSensor j (- -t) y = 0
  rw [neg_neg]
  apply Delay.demodSensor_zero
  rw [← notMem_tsupport_iff_eventuallyEq]
  intro hmem
  have he := ((clip b.γ).duty b.setup.shrink b.u).delay_sensor_subset
    b.setup.shrink j ⟨hmem, cube_of_ki hy.1⟩
  rw [Ha.Setup.shrink_sensors] at he
  exact hy.2.not_gt (hl.inside _ (.inl he))

lemma homogeneous (hz : Supported P b z) (hl : b.Lights φ s P)
    (i) {x} (hx : x ∈ outside s) :
    (operator P b x).resid (WJ.j2 (z i).uncurry x) = 0 := by
  have hu := congrFun (congrFun (hz.raw i) (-(x 0))) (sp x)
  have hd : (b.x P).m.dual.delay.act (z i).rev (-(x 0)) (sp x) = 0 := by
    simp [Delay.act, push, quiet hl (t := x 0) (y := sp x) (by rwa [tx_sp])]
  rw [IBP.raw_eq (m := (b.x P).m.dual) rfl rfl, Pi.add_apply, Pi.add_apply, hd, add_zero] at hu
  rw [← Ground.uncurry_j2]
  change LC.run (LC.formal (b.x P).m.lc) (z i) (x 0) (sp x) = 0
  rw [← IBP.run_dual]
  exact hu

def factor (s : Shell) (x) := -(s.i x)⁻¹ 0 0

lemma principal [ClipAPI] (hb : b.Valid φ.θ P s.g)
    {x} (hx : x ∈ outside s) :
    (operator P b x).a = (factor s x)⁻¹ • (s.i x)⁻¹ := by
  change Reduced.psym (clipValue b.γ (b.u.uncurry x)) = _
  have e : s.i x = Reduced.decode (b.u.uncurry x) := hb.same _ hx.1
  rw [(ClipAPI.clips b.γ).eq (b.u.uncurry x) (hb.ready_all _ _ trivial), Reduced.psym_decode, ← e]
  rfl

/-- Normalized residue equation as a principal wave inequality;
cf. `wave_control` in laser return. -/
lemma principal_bound {I : Type} [Fintype I] {u : V 4 → I → ℝ}
    {x} {g : Mat 4 4} {a : ℝ} {l : LC I ℝ} (ha : 0 < a)
    (hg : l.a = a⁻¹ • g)
    (h : l.resid (WJ.j2 u x) = 0) :
    ‖wavePrincipal g u x‖ ≤ a * ‖LC.residL _ _ l‖ * ‖(u x, grad u x)‖ := by
  let j := WJ.j1 u x
  have e : wavePrincipal l.a u x = -l.lower j :=
    eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h)
  have eq : wavePrincipal l.a u x = LC.residL _ _ l (j,0) := by
    rw [e, LC.residL_apply]; simp [LC.resid, boxJet]
  have scale : wavePrincipal g u x = a • wavePrincipal l.a u x := by
    have g' : g = a • l.a := by rw [hg, smul_inv_smul₀ ha.ne']
    simp only [g', wavePrincipal, Matrix.smul_apply, Finset.smul_sum, smul_assoc]
  rw [scale, eq, norm_smul, Real.norm_of_nonneg ha.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  have t := (LC.residL _ _ l).le_opNorm (j,0)
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at t
  exact t

lemma at_rim (hz : Supported P b z) (i) {x}
    (hx : sp x ∈ ki) (hr : x ∈ rim) :
    (z i).uncurry x = 0 ∧ grad (z i).uncurry x = 0 := by
  have lt : radius < rad (sp x) :=
    lt_of_lt_of_le (by norm_num [radius, rflip] : radius < 0.133) hr
  have hi : rad (sp x) < 1 / 2 := (show rad (sp x) ≤ 0.133 from hx).trans_lt (by norm_num)
  have e : (z i).uncurry =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.tendsto.eventually
      (Ioo_mem_nhds lt hi)] with y hy
    refine hz.inside i y ?_ hy.1.le
    exact mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hy.2.le)
  exact ⟨e.self_of_nhds, by rw [grad_congr e]; funext j; exact pd_zero⟩

public theorem api [SiteCore] [HeaderFace] [Sheet.BasinAPI]
    [Lor.LimitAPI] [Lor.PathCalc] [FinitePropagation] [LabelAPI] [ClipAPI] : DarkAPI where
  dark {d b φ s P r z} hz hb hl hh i x hx hp := by
    obtain ⟨K,mem,sub,h⟩ := region hh ⟨hx,hp⟩
    have reg y (hy : y ∈ K) := regular hh (sub hy).1
    refine (h.zero
      (c := fun y => factor s y * ‖LC.residL _ _ (operator P b y)‖)
      (u := (z i).uncurry)
      (fun y hy => (reg y hy).cd.of_le (by decide))
      (fun y hy => (reg y hy).sliced)
      ?_ ?_ ?_ (fun y hy => at_rim hz i (sub hy.1).1 hy.2) x mem).1
    · intro y _; rw [← tx_sp y]; exact hz.test.cd i _ trivial _
    · intro y hy
      have c : ContinuousAt (factor s) y :=
        (((reg y hy).cd.continuousAt.matrix_inv (reg y hy).sliced.det_ne).matrix_elem _ _).neg
      exact (c.mul ((LC.residL SymIx ℝ).continuous.comp
        (operator_cont hb)).norm.continuousAt).continuousWithinAt
    · intro y hy
      exact principal_bound (neg_pos.mpr (reg y hy).sliced.inv_neg)
        (principal hb (sub hy)) (homogeneous hz hl i (sub hy))

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Reflection.Dark.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.Dark
