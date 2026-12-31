module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEVacuum
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Law
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRRetarded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

-- end internal

/-!
# The auxiliary linear equations on an interior background

We use the linearized identities of V E1:
`lin_eq` (stress splitting), `Studio.x_eq`, `Studio.c_eq`
(auxiliary equations as compositions). Also:
* `gauge_ret`: pure B forcing gives pure gauge in the retarded class;
* `lin_echo`: for a homogeneous solution, linearized constraint dies.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Cyl ER Set Filter Topology

namespace ER

theorem normalizer_reg {g : Ten ℝ} (ht : Temporal (unpack g)) :
    CAt ⊤ normalizer g := /-impl-/
  normalizer_cAt ht.lorentz.det (left_ne_zero_of_mul_eq_one (mul_normalizer ht))

/-- Normalize X right hand side to acceleration. -/
def xRaise (g : TenF) (c : VecF) : VecF :=
  fun x => normalizer (g x) • Raw.mv (invTen (g x)) (c x)

theorem xRaise_cAt {k : ℕ∞} {g : TenF} {c : VecF} {x : X 4}
    (hg : CAt k g x) (ht : Temporal (unpack (g x))) (hc : CAt k c x) :
    CAt k (xRaise g c) x := /-impl-/ by
  refine (((normalizer_reg ht).lower le_top).comp x hg).smul ?_
  have hu := ((invTen_cAt ht.lorentz.det).lower le_top).comp x hg
  exact (CAt.unpack hu).mv hc

theorem xRaise_inj {g : TenF} {c c' : VecF} {x : X 4}
    (ht : Temporal (unpack (g x))) (he : xRaise g c x = xRaise g c' x) :
    c x = c' x := /-impl-/ by
  have hu := congrArg (Raw.mv (g x)) (smul_right_injective _ (normalizer_ne ht) he)
  simpa only [(invTen_isInv_temporal ht).mv_mv] using hu

theorem divPhys_reg {k : ℕ∞} {g h : TenF} {φ : ScalF} {x : X 4}
    (hg : CAt (k+1) g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt (k+1) φ x) (hh : CAt (k+1) h x) :
    CAt k (divPhys φ g h) x := /-impl-/ by
  have hm := physical_metricAt hg hd he
  have ht : CAt (k+1) (tensor h) x := hh.unpack
  have hw : CAt k (fun y => Real.exp (2 * φ y)) x :=
    (contDiffAt_const.mul (he.lower le_self_add)).exp
  refine CAt.congr (hw.smul (div2_reg hm.reg hm.det ht)) ?_
  filter_upwards [ContDiffAt.eventually (hg.lower le_add_self) (by decide),
    ContDiffAt.eventually (he.lower le_add_self) (by decide),
    (tensor_metricAt hg hd).reg.det.continuousAt.eventually_ne hd]
  exact fun _ hg he hd => divPhys_eq_div2 hg hd he h

theorem divPhys_plus (φ : ScalF) (g : TenF) {u v : TenF} {x : X 4}
    (hu : CAt 1 u x) (hv : CAt 1 v x) :
    divPhys φ g (u+v) x = divPhys φ g u x + divPhys φ g v x := /-impl-/
  (Frozen.ofScale φ).div_add g hu hv

namespace Studio
open scoped ER.Tensor

variable {k l : ℕ∞} {s : Side} {p : Settings} {W : Set (X 4)} {L : ℝ} {g : TenF}
    (h : Studio k s p W L g)
include h

local notation "S" => p.repeated 0 L

theorem reg_linC (hl : l + 1 ≤ k) {u : TenF} (hu : COn (l+1) u (tube 1)) :
    COn l ((S).linC g u) (tube 1) := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  intro x hx
  unfold Law.linC
  exact Frozen.varC_cAt (h.field.lower hl x hx) (h.temporal x hx) (hu x hx)
    (h.reg_a.lower (le_self_add.trans hl) x hx) (hm.ia_reg u x)

theorem reg_B (hl : l ≤ k) {c : VecF} (hc : COn (l+1) c (tube 1)) :
    COn l ((S).B g c) (tube 1) := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  intro x hx
  unfold Law.B
  exact (Frozen.B_cAt (h.field.lower hl x hx) (h.temporal x hx)
    (h.reg_a.lower hl x hx) (hc x hx)).add (hm.ic_reg c x)

theorem reg_J (hl : l + 1 ≤ k) {v : VecF} (hv : COn (l+1) v (tube 1)) :
    COn l ((S).J g v) (tube 1) := /-impl-/
  fun x hx => Frozen.J_cAt (h.field.lower hl x hx)
    (h.reg_a.lower (le_self_add.trans hl) x hx) (hv x hx)

theorem J_eq (v : VecF) :
    (S).J g v = JPhys (Cyl.ell s) g v := /-impl-/
  funext fun x => Frozen.J_eq (congrFun h.z x)

theorem B_congr {c c' : VecF} (hc : COn 1 c (tube 1)) (hc' : COn 1 c' (tube 1))
    (he : EqOn c c' (tube 1)) :
    EqOn ((S).B g c) ((S).B g c') (tube 1) := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  have hi : (S).ic c = (S).ic c' := hm.constraint.congr (he.mono h.rep_subset)
  intro x hx
  rw [Law.B, Law.B, hi, Pi.add_apply, Pi.add_apply, Frozen.B, Frozen.B, he hx,
    grad4_eqOn (tube_thick zero_lt_one) hc hc' he hx]

theorem B_sub {c c' : VecF} (hc : COn 1 c (tube 1)) (hc' : COn 1 c' (tube 1)) :
    EqOn ((S).B g (c-c')) ((S).B g c - (S).B g c') (tube 1) := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  have hi : (S).ic (c-c') = (S).ic c - (S).ic c' :=
    hm.constraint.sub (hc.continuousOn.mono h.rep_subset) (hc'.continuousOn.mono h.rep_subset)
  intro x hx
  have hg : grad4 (c-c') x = grad4 c x - grad4 c' x :=
    funext fun i => pd_sub i (hc x hx).diff1 (hc' x hx).diff1
  ein_tensor [Law.B, hi, Frozen.B, hg, Raw.B, Raw.symMul, Raw.rev, Raw.tr]

theorem B_zero {c : VecF} (hc : COn 1 c (tube 1)) (hz : EqOn c 0 (tube 1)) :
    EqOn ((S).B g c) 0 (tube 1) := /-impl-/
  (h.B_congr (c' := 0) hc (fun _ _ => CAt.const _) hz).trans (by simpa using h.B_sub hc hc)

-- begin internal
-- The linearized constraint reads field value, gradient, and auxiliary-channel value.

private def reads (s : Law) (g : TenF) (x : X 4) :
    (Ten ℝ × Four (Ten ℝ) × Aux ℝ) →ₗ[ℝ] X 4 := by
  let j := (s.pre g).input g x
  refine (IsLinearMap.mk' _ (Inp.linC_linear j j.u)).comp
    (show _ →ₗ[ℝ] Inp ℝ from
      ⟨⟨fun d => Inp.mk d.1 d.2.1 0 (.mk d.2.2 0 0 0), ?_⟩, ?_⟩)
  all_goals
    intro _ _
    funext i
    cases i with
    | data k => cases k <;> simp [Inp.mk, Data.mk]
    | _ => simp [Inp.mk]

omit h in
private theorem linC_raw (s : Law) (g u : TenF) (x : X 4) :
    s.linC g u x = reads s g x (u x, grad4 u x, s.ia u x) := rfl

-- end internal

theorem linC_add {u v : TenF}
    (hu : COn 1 u (tube 1)) (hv : COn 1 v (tube 1)) {x : X 4} (hx : x ∈ tube 1) :
    (S).linC g (u+v) x = (S).linC g u x + (S).linC g v x := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  have ia : (S).ia (u+v) = (S).ia u + (S).ia v :=
    hm.aux.add (hu.continuousOn.mono h.rep_subset) (hv.continuousOn.mono h.rep_subset)
  simp only [linC_raw, ia, grad4_add (hu _ hx) (hv _ hx), Pi.add_apply]
  rw [← map_add]
  rfl

omit h in
theorem linC_smul (p : Settings) (a L : ℝ) (g : TenF) (r : ℝ) (u : TenF) (x : X 4) :
    (p.repeated a L).linC g (r • u) x = r • (p.repeated a L).linC g u x := /-impl-/ by
  have ia : (p.repeated a L).ia (r • u) = r • (p.repeated a L).ia u := responseRep_smul ..
  rw [linC_raw, linC_raw, ia, grad4_smul, ← map_smul]
  rfl

/-- Equality locally and at earlier sensor sites suffices. -/
theorem linC_congr {u v : TenF} {x : X 4} (hx : x ∈ tube 1)
    (hu : CAt 1 u x) (hv : CAt 1 v x)
    (he : u =ᶠ[𝓝[tube 1] x] v)
    (hp : ∀ y ∈ repeatSet L W, y 0 < x 0 → u y = v y) :
    (S).linC g u x = (S).linC g v x := /-impl-/ by
  obtain ⟨d, hd, hm⟩ := h.seamed
  have hs : EqOn u v (repeatSample L W d x) :=
    fun y hy => hp y hy.1 ((lt_add_of_pos_right _ hd).trans_le hy.2.2)
  have hi : (S).ia u x = (S).ia v x := (hm.aux.germ_congr hs).eq_of_nhds
  have hg : grad4 u x = grad4 v x :=
    sub_eq_zero.mp <| Eq.trans
      (show _ = grad4 (u-v) x from funext fun i => (pd_sub i hu.diff1 hv.diff1).symm)
      (grad4_zero_tube hx (he.mono fun _ => sub_eq_zero.mpr))
  rw [linC_raw, linC_raw, he.eq_of_nhdsWithin hx, hg, hi]

theorem linC_past {u v : TenF} {t : ℝ}
    (hu : COn 1 u (tube 1)) (hv : COn 1 v (tube 1))
    (he : ∀ x ∈ tube 1, x 0 < t → u x = v x) :
    ∀ x ∈ tube 1, x 0 < t → (S).linC g u x = (S).linC g v x := /-impl-/ by
  intro x hx ht
  refine h.linC_congr hx (hu _ hx) (hv _ hx) ?_
    (fun y hy hlt => he y (h.rep_subset hy) (hlt.trans ht))
  filter_upwards [self_mem_nhdsWithin,
    (continuous_apply 0).continuousAt.continuousWithinAt.eventually (gt_mem_nhds ht)]
  exact he

theorem x_eq (hk : 2 ≤ k) {v : VecF} (hv : COn 2 v (tube 1)) :
    EqOn ((S).xF g v) (xRaise g ((S).linC g ((S).J g v))) (tube 1) := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  intro x hx
  refine Law.xF_eq (h.field.lower hk x hx) (h.temporal x hx).lorentz.det
    (h.reg_a.lower (le_trans (by decide) hk) x hx) (ell_cAt _ _)
    (EventuallyEq.of_eq h.z) (hv x hx) ?_ ?_ ?_
  all_goals
    rw [hm.channels.rep_ia h.scale]
    rfl

theorem c_eq (hk : 2 ≤ k) {c : VecF} (hc : COn 2 c (tube 1))
    {x : X 4} (hx : x ∈ tube 1) :
    (S).cF g c x = (-2 * normalizer (g x)) • divPhys (Cyl.ell s) g ((S).B g c) x := /-impl-/ by
  obtain ⟨_, _, hm⟩ := h.seamed
  rw [Law.cF_eq (h.field.lower hk x hx) (h.temporal x hx).lorentz.det
      (h.reg_a.lower (le_trans (by decide) hk) x hx) (hc x hx) (hm.ic_reg c x),
    Frozen.div_eq (congrFun h.z x)]

end Studio
end ER

namespace Background.Good

variable {b : Background} {c : Source.Config} [c.EReady] (h : b.Good c)
include h

local notation "g" => b.g Side.inner
local notation "S" => b.law Side.inner
local notation "φ" => Cyl.ell Side.inner

theorem studio {k : ℕ∞}
    (hg : COn k g (tube 1)) (hr : (b.par .inner).RegBase k (tube 1)) :
    Studio k .inner (b.par .inner) (room 0 b.L (b.H .inner)) b.L g := /-impl-/
  { h.studio_i (h.geometry.periodic _)
      ((h.geometry.geo.good.of_le (le_trans (by decide) size_200)).good _) with
    field := hg
    base := hr }

theorem desk : Studio 200 .inner (b.par .inner) (room 0 b.L (b.H .inner)) b.L g := /-impl-/
  (h.studio (h.geometry.metric _) (h.reg _)).lower (le_self_add.trans size_200)

theorem ein {x : X 4} (hx : x ∈ tube 1) :
    einPhys φ g x = 0 := /-impl-/ by
  have he := einPhys_vacuum_iff (Λ := 0) (h.desk.field.lower (by decide) x hx)
    (h.desk.temporal x hx).lorentz.det (ell_cAt .inner x)
  rw [zero_mul, zero_smul, zero_smul, add_zero] at he
  exact he.mpr (h.inside x hx).2

/-- Interior splitting of linearized reduced equation (before acceleration normalization):
Einstein variation + B applied to constraint variation. -/
theorem lin_eq {u : TenF} (hu : COn 2 u (tube 1)) {x : X 4} (hx : x ∈ tube 1) :
    (S).linStress g u x = linEinPhys φ g u x + (S).B g ((S).linC g u) x := /-impl-/ by
  have d := h.desk
  obtain ⟨_, _, hm⟩ := d.seamed
  have hc : grad4 ((S).C g) x = 0 := grad4_zero_tube hx
    (mem_of_superset self_mem_nhdsWithin fun y hy => (h.inside y hy).1)
  rw [Law.linStress_vacuum (d.field.lower (by decide) x hx) (d.temporal x hx).lorentz.det
      (d.reg_a.lower (by decide) x hx) (ell_cAt _ _) (EventuallyEq.of_eq d.z) (hu x hx)
      (hm.ia_reg u x) _ _ (h.inside x hx).1 hc]
  · have hl : ((S).pre g).lam x = 0 := congrFun (d.periodic.rep_lam g) x
    have hp : (S).cap u x = 0 := by
      change responseRep _ _ _ _ _ = _
      simp [h.setup.inner.cap, responseRep, shift, response_nil]
    rw [hl, zero_smul, hp, add_zero, sub_zero]
  · refine Eventually.of_forall fun y => ?_
    rw [Function.comp_apply, hm.channels.rep_ia d.scale]
    rfl
  · exact mul_zero _

theorem accel_eq (u : TenF) {x : X 4} (hx : x ∈ tube 1) :
    (S).linF g u x = accel (g x) ((S).linStress g u x) := /-impl-/
  Law.linF_eq_accel (h.desk.temporal x hx) (h.solved _ _ hx) u

theorem ein_J {v : VecF} (hv : COn 3 v (tube 1)) {x : X 4} (hx : x ∈ tube 1) :
    linEinPhys φ g ((S).J g v) x = 0 := /-impl-/ by
  have hz (y : X 4) (hy : y ∈ tube 1) : tensor (einPhys φ g) y = 0 := by
    unfold tensor; rw [h.ein hy]; rfl
  have hd (k) : pd k (tensor (einPhys φ g)) x = 0 :=
    congrFun (grad4_zero_tube hx (mem_of_superset self_mem_nhdsWithin hz)) k
  have he := linEinPhys_J (h.desk.field.lower (by decide) x hx)
    (h.desk.temporal x hx).lorentz.det (ell_cAt .inner x) (hv x hx)
  rw [h.desk.J_eq]
  ext i
  induction i using Sym2.ind with
  | _ i j =>
    simpa [lie, unpack, hd, hz x hx] using congrFun (congrFun he i) j

theorem stress_J {a v : VecF} (ha : COn 1 a (tube 1)) (hv : COn 3 v (tube 1))
    (hs : EqOn ((S).xF g v) (xRaise g a) (tube 1)) :
    EqOn ((S).linStress g ((S).J g v)) ((S).B g a) (tube 1) := /-impl-/ by
  have d := h.desk
  have hu : COn 2 ((S).J g v) (tube 1) := d.reg_J (by decide) hv
  have he : EqOn ((S).linC g ((S).J g v)) a (tube 1) :=
    fun x hx => xRaise_inj (d.temporal x hx)
      ((d.x_eq (by decide) (hv.lower (by decide)) hx).symm.trans (hs hx))
  intro x hx
  rw [h.lin_eq hu hx, h.ein_J hv hx, zero_add]
  exact d.B_congr (d.reg_linC (by decide) hu) ha he hx

theorem gauge_ret {u : TenF} {a : VecF}
    (hu : COn 2 u (tube 1)) (ha : COn 200 a (tube 1))
    (hs : EqOn ((S).linStress g u) ((S).B g a) (tube 1))
    (hp : ∃ t, ∀ x ∈ tube 1, x 0 < t → u x = 0 ∧ a x = 0) :
    ∃ v : VecF, COn 3 v (tube 1) ∧ (∃ t, ∀ x ∈ tube 1, x 0 < t → v x = 0) ∧
      ∀ x ∈ tube 1, u x = JPhys φ g v x := /-impl-/ by
  obtain ⟨t, hp⟩ := hp
  have d := h.desk
  -- Solve normalized X-wave for v, retarded.
  have hr : COn 200 (xRaise g a) (tube 1) :=
    fun x hx => xRaise_cAt (d.field x hx) (d.temporal x hx) (ha x hx)
  have w := (h.piece .inner).x size_200
  have hz (x : X 4) (ht : x 0 ≤ t-1) (hx : x ∈ tube 1) : xRaise g a x = 0 := by
    ext
    simp [xRaise, (hp x hx (ht.trans_lt (sub_one_lt t))).2, Raw.mv]
  obtain ⟨v, hv, ⟨r, hz⟩, he⟩ := w.valid.retarded (k := 200) le_rfl w.resid w.comm w.seam
    hr ⟨_, hz⟩
  have hv' : COn 3 v (tube 1) := hv.lower (by decide)
  refine ⟨v, hv', ⟨r, fun x hx ht => hz x ht.le hx⟩, ?_⟩
  rw [← d.J_eq]
  -- Then Jv gives the same stress B(a), so we're done by retarded uniqueness.
  have wu := (h.piece .inner).e size_200
  have hF : EqOn ((S).linF g u) ((S).linF g ((S).J g v)) (tube 1) := by
    intro x hx
    rw [h.accel_eq _ hx, h.accel_eq _ hx, hs hx,
      h.stress_J (ha.lower (by decide)) hv' he hx]
  refine fun _ hx => wu.valid.retarded_unique (k := 200) le_rfl wu.resid wu.comm
    hu (d.reg_J (by decide) hv') ?_ hF hx
  refine ⟨min r t - 1, fun x ht hx => ?_⟩
  obtain ⟨hr', ht'⟩ := lt_min_iff.mp (ht.trans_lt (sub_one_lt _))
  have hvz : v =ᶠ[𝓝[tube 1] x] 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_apply 0).continuousAt (gt_mem_nhds hr'))]
    exact fun y hy ht => hz y (le_of_lt ht) hy
  rw [(hp x hx ht').1, Law.J, Frozen.J, grad4_zero_tube hx hvz,
    hz x hr'.le hx]
  ext i
  induction i using Sym2.ind with
  | _ i j => simp [Raw.J, pack, Raw.mv]

/-- Linearized Bianchi, through the rim by thickness. -/
theorem div_lin {u : TenF} (hu : COn 3 u (tube 1)) {x : X 4} (hx : x ∈ tube 1) :
    divPhys φ g (linEinPhys φ g u) x = 0 := /-impl-/ by
  have hg : COn 3 g (tube 1) := h.desk.field.lower (by decide)
  have hd (y) (hy : y ∈ tube 1) := (h.desk.temporal y hy).lorentz.det
  have hc := divPhys_reg (k := 0) (hg.lower (by decide) x hx) (hd x hx) (ell_cAt .inner x)
    (linEinPhys_cAt (hg x hx) (hd x hx) (ell_cAt .inner x) (hu x hx))
  refine tendsto_nhds_unique_of_frequently_eq hc.continuousAt tendsto_const_nhds
    ((mem_closure_iff_frequently.mp (tube_thick zero_lt_one hx)).mono fun y hy => ?_)
  have hy' := interior_subset hy
  exact div_linEinPhys (hg _ hy') (hd _ hy') (ell_cAt _ _) (hu _ hy')
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hy) (fun _ => h.ein))

/-- Homogeneous linearized reduced solution gives homogeneous C-wave solution,
by taking the divergence in `lin_eq`. -/
theorem propagate_lin {u : TenF} (hu : COn 3 u (tube 1))
    (hv : EqOn ((S).linF g u) 0 (tube 1)) :
    EqOn ((S).cF g ((S).linC g u)) 0 (tube 1) := /-impl-/ by
  have d := h.desk
  let E := linEinPhys φ g u
  let R := (S).B g ((S).linC g u)
  have hz : EqOn (E+R) 0 (tube 1) := by
    intro y hy
    have he := congrArg (unaccel (g y)) (hv hy)
    rw [Pi.zero_apply, h.accel_eq u hy, unaccel_accel (d.temporal y hy),
      (unaccel_linear _).map_zero, h.lin_eq (hu.lower (by decide)) hy] at he
    exact he
  intro x hx
  have hz' : divPhys φ g (E+R) x = 0 :=
    Frozen.div_zero_tube _ _ hx (mem_of_superset self_mem_nhdsWithin hz)
  have hc : COn 2 ((S).linC g u) (tube 1) := d.reg_linC (by decide) hu
  have he : CAt 1 E x :=
    linEinPhys_cAt (d.field.lower (by decide) x hx) (d.temporal x hx).lorentz.det
      (ell_cAt _ _) (hu x hx)
  have hr : CAt 1 R x := d.reg_B (by decide) hc x hx
  have hde : divPhys φ g E x = 0 := h.div_lin hu hx
  rw [divPhys_plus _ _ he hr, hde, zero_add] at hz'
  change (S).cF g _ x = 0
  rw [d.c_eq (by decide) hc hx, hz', smul_zero]

theorem lin_echo {u : TenF} (hu : COn 40 u (tube 1))
    (hv : EqOn ((S).linF g u) 0 (tube 1)) {x : X 4} (hx : x ∈ tube 1) :
    Tendsto (fun n : ℕ => shift (n*b.L) ((S).linC g u) x) atTop (𝓝 0) := /-impl-/
  h.desk.c_echo h.inner (h.desk.reg_linC (by decide) (hu.lower (by decide)))
    (h.propagate_lin (hu.lower (by decide)) hv) hx

end Background.Good

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
