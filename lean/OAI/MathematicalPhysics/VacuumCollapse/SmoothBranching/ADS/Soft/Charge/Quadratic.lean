module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Tractor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Quadratic form for compact and boost charges

Let X be a symmetry of empty AdS, represented as a parallel adjoint
tractor. On unsplit fields we integrate the three-form

    ⟨[a, X], b⟩

over the slice. From the Bianchi equation this is an exact form,
d⟨X, b⟩. We will identify the boundary integral as an exact charge.
This file gives estimates for perturbing the bulk integral.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily VRing

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open KV
open Action.Internal

/-! ## Action of the generator on forms -/

variable {p : ESU} {I : Set ℝ} {a : ESU → TA} {t : ℝ} {v w y : ESU → Phase}

def bracket (z u : TAlg) := u.br z
def on₁ (z : TAlg) (u : TA) : TA := fun i => bracket z (u i)
def on₂ (z : TAlg) (u : TB) : TB := map₂ (bracket z) u

lemma bracket_bil : IsBilinearMap ℝ bracket := by unfold bracket; poly_fam
lemma on₁_bil : IsBilinearMap ℝ on₁ := by unfold on₁ bracket; poly_fam
lemma on₂_bil : IsBilinearMap ℝ on₂ := by unfold on₂ bracket; poly_fam

def swing (x : ChargeVec) (a : ESU → TA) (p : ESU) := on₁ (genAt x p) (a p)

set_option backward.isDefEq.respectTransparency false in
lemma periodic_gen (x : ChargeVec) (q : S3) :
    Function.Periodic (fun t => genAt x (t, q)) (2*π) := by
  intro t
  simp [genAt, ChargeVec.coeff, ChargeVec.coeff']

section
variable [TractorAPI]

lemma reg_gen (x) : Reg I (genAt x) := fun _ _ => TractorAPI.smooth x _

def genL (p) := LinearMap.toContinuousLinearMap (TractorAPI.linear p).mk'

lemma genL_apply (x p) : genL p x = genAt x p := rfl

lemma gen_bound : ∃ C : ℝ, 0 < C ∧ ∀ x p, ‖genAt x p‖ ≤ C * ‖x‖ := by
  have hc : Cm ESU ∞ genL := by
    apply cm_clm
    intro x
    simp only [genL_apply]
    exact TractorAPI.smooth x
  obtain ⟨C, h⟩ := (SlabLaw.compact_slab (isCompact_Icc (a := 0) (b := 2*π)))
    |>.exists_bound_of_continuousOn hc.continuous.continuousOn

  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun x ⟨t, q⟩ => ?_⟩
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico (show 0 < 2*π by positivity) t 0).exists
  rw [zero_add] at hn
  have e := (periodic_gen x q).zsmul n t
  dsimp only at e
  rw [← e, ← genL_apply]
  exact (genL _).le_of_opNorm_le ((h (_, q) (Ico_subset_Icc_self hn)).trans (le_max_left ..)) x

lemma Reg.swing (ha : Reg I a) (x) : Reg I (Charge.swing x a) :=
  (reg_gen _).map₂ ha on₁_bil

lemma Wire.swing (ha : Wire I a) (x) : Wire I (Charge.swing x a) where
  reg := ha.reg.swing x
  wall p hp hz := by
    have l : IsLinearMap ℝ (bracket (genAt x p)) := (bil bracket_bil _).isLinear
    change pull₁ _ (bracket (genAt x p) ∘ a p) = _
    rw [Sym.pull₁_map l, ha.wall p hp hz]
    exact funext fun _ => l.map_zero

end

lemma w11_zero (a : TA) : w11 bracket 0 a = 0 := by
  have h : IsBilinearMap ℝ (w11 bracket) := by unfold bracket; poly_fam
  exact ((bil h).flip a).map_zero

section
variable [GeoCart]

def flatGen (x p) := GeoCart.par p (genAt x p)

lemma flat_on₁ (x p a) :
    on₁ (flatGen x p) (m₁ (GeoCart.par p) a) = m₁ (GeoCart.par p) (on₁ (genAt x p) a) :=
  funext fun _ => GeoCart.par_br ..

lemma flat_on₂ (x p b) :
    on₂ (flatGen x p) (m₂ (GeoCart.par p) b) = m₂ (GeoCart.par p) (on₂ (genAt x p) b) :=
  Prod.ext (funext fun _ => GeoCart.par_br ..) (funext fun _ => GeoCart.par_br ..)

variable [TractorAPI]

lemma flatGen_smooth (x) : Cm ESU ∞ (flatGen x) := by
  let L p := LinearMap.toContinuousLinearMap (GeoCart.par p).toLinearMap
  have hc : Cm ESU ∞ L := cm_clm fun z => GeoCart.cm_par z
  exact fun p => (hc p).clm_apply (TractorAPI.smooth x p)

lemma flatGen_Ed (x p) : Ed (flatGen x) p = 0 := by
  funext i
  unfold flatGen
  have e : connDiff₀ (genAt x) p i = 0 := TractorAPI.parallel ..
  rw [GeoCart.Ed_par ((TractorAPI.smooth x p).of_le (by decide)), e, map_zero]
  rfl

lemma swing_d [GeoExterior] (h : Reg I a) (x) (hp : p ∈ iSlab I) :
    D₁ (swing x a) p = on₂ (genAt x p) (D₁ a p) := by
  have inj : Function.Injective (m₂ (GeoCart.par p)) :=
    Function.LeftInverse.injective (m₂_cancel (GeoCart.par p).symm)
  let b q := m₁ (GeoCart.par q) (a q)
  have l : (1 : ℕ∞ω) ≤ ∞ := by decide
  apply inj
  rw [← flat₁ (h.swing x p hp), ← flat_on₂, ← flat₁ (h p hp)]
  have e : (fun q => m₁ (GeoCart.par q) (swing x a q)) =
      fun q i => bracket (flatGen x q) (b q i) :=
    funext fun q => (flat_on₁ _ _ _).symm
  have hb : CmAt ESU 1 b p := ((cm_m₁ p).clm_apply (h p hp)).of_le l
  rw [e, GeoExterior.Ed₁_bilinear bracket_bil ((flatGen_smooth x p).of_le l) hb,
    flatGen_Ed, w11_zero, zero_add]
  rfl

end

/-! ## Quadratic integral -/

def beta (t : ℝ) (x : ChargeVec) (v w : ESU → Phase) :=
  slicePair t (swing x (aOf w)) (bOf v)

def kernel (X : TAlg) (v w : Phase) := moment (on₁ X w.a) v.b 0

lemma beta_eq (t x v w) :
    beta t x v w = ∫ q, kernel (genAt x (t, q)) (v (t, q)) (w (t, q)) ∂μ := rfl

lemma kernel_bil (X) : IsBilinearMap ℝ (kernel X) := by
  unfold kernel on₁ bracket
  poly_fam

section
variable [PairingAPI] [TractorAPI]

lemma kernel_int (h : Reg {t} v) (k : Reg {t} w) (x) :
    Integrable (fun q => kernel (genAt x (t, q)) (v (t, q)) (w (t, q))) μ := by
  simpa only [kernel, swing, aOf, bOf] using int_moment ((regA k).swing x) (regB h)

lemma beta_lin (h : Reg {t} v) (k : Reg {t} w) :
    IsLinearMap ℝ (fun x => beta t x v w) where
  map_add x z := by
    rw [beta, beta, beta, ← slicePair.add_left ((regA k).swing x) ((regA k).swing z) (regB h)]
    congr 1
    funext p
    rw [swing, (TractorAPI.linear p).map_add, on₁_bil.add_left]
    rfl
  map_smul r x := by
    rw [beta, beta, smul_eq_mul, ← slicePair.smul_left]
    congr 1
    funext p
    rw [swing, (TractorAPI.linear p).map_smul, on₁_bil.smul_left]
    rfl

lemma beta_add_left (h : Reg {t} v) (k : Reg {t} w) (l : Reg {t} y) (x) :
    beta t x (v+w) y = beta t x v y + beta t x w y := by
  simp only [beta_eq, Pi.add_apply, (kernel_bil _).add_left]
  exact integral_add (kernel_int h l x) (kernel_int k l x)

lemma beta_add_right (h : Reg {t} v) (k : Reg {t} w) (l : Reg {t} y) (x) :
    beta t x v (w+y) = beta t x v w + beta t x v y := by
  simp only [beta_eq, Pi.add_apply, (kernel_bil _).add_right]
  exact integral_add (kernel_int h k x) (kernel_int h l x)

lemma beta_sub_left (h : Reg {t} v) (k : Reg {t} w) (l : Reg {t} y) (x) :
    beta t x (v-w) y = beta t x v y - beta t x w y := by
  rw [eq_sub_iff_add_eq, ← beta_add_left (h.sub k) k l, sub_add_cancel]

lemma beta_sub_right (h : Reg {t} v) (k : Reg {t} w) (l : Reg {t} y) (x) :
    beta t x v (w-y) = beta t x v w - beta t x v y := by
  rw [eq_sub_iff_add_eq, ← beta_add_right h (k.sub l) l, sub_add_cancel]

end

lemma beta_smul_left (t x v w) (c : ℝ) : beta t x (c • v) w = c * beta t x v w := by
  simp only [beta_eq, Pi.smul_apply, (kernel_bil _).smul_left, smul_eq_mul, integral_const_mul]

lemma beta_smul_right (t x v w) (c : ℝ) : beta t x v (c • w) = c * beta t x v w := by
  simp only [beta_eq, Pi.smul_apply, (kernel_bil _).smul_right, smul_eq_mul, integral_const_mul]

/-! ## Compensated estimate -/

structure Paper (I : Set ℝ) (v : ESU → Phase) : Prop where
  reg : Reg I v
  wire : Wire I (aOf v)
  dual : ∀ p ∈ iSlab I, bOf v p = sealB p (fOf v p)

def errA (v : ESU → Phase) (p : ESU) := D₁ (aOf v) p - sealP p (fOf v p)
abbrev errB (v : ESU → Phase) := D₂ (bOf v)

lemma Paper.mono (h : Paper I v) {J : Set ℝ} (s : J ⊆ I) : Paper J v :=
  ⟨h.reg.on s, ⟨h.wire.reg.on s, fun p hp => h.wire.wall p ⟨s hp.1, hp.2⟩⟩,
   fun p hp => h.dual p ⟨s hp.1, hp.2⟩⟩

lemma sealP_lin (p) : IsLinearMap ℝ (sealP p) :=
  ((LinearMap.fst ..).comp (bil seal_bil (ESU.I₀ p)).toLinearMap).isLinear
lemma sealB_lin (p) : IsLinearMap ℝ (sealB p) :=
  ((LinearMap.snd ..).comp (bil seal_bil (ESU.I₀ p)).toLinearMap).isLinear

lemma Paper.sub (h : Paper I v) (k : Paper I w) : Paper I (v-w) where
  reg := h.reg.sub k.reg
  wire := h.wire.sub k.wire
  dual p hp := by
    change bOf v p - bOf w p = sealB p (fOf v p - fOf w p)
    rw [h.dual p hp, k.dual p hp, (sealB_lin _).map_sub]

lemma Paper.smul (h : Paper I v) (c : ℝ) : Paper I (c • v) where
  reg := h.reg.smul c
  wire := h.wire.smul c
  dual p hp := by
    change c • bOf v p = sealB p (c • fOf v p)
    rw [h.dual p hp, (sealB_lin _).map_smul]

lemma plain_paper (h : Plain I v) : Paper I v :=
  ⟨legReg h.1, wire h.1, fun _ hp => (plain_seal h hp).2⟩

lemma plain_errA (h : Plain I v) (hp : p ∈ iSlab I) : errA v p = 0 :=
  sub_eq_zero.mpr (plain_seal h hp).1

lemma plain_errB (h : Plain I v) (hp : p ∈ iSlab I) : errB v p = 0 := h.closed p hp

section
variable [GeoExterior]

lemma Reg.sealP (h : Reg I v) : Reg I (fun p => Charge.sealP p (fOf v p)) :=
  have g : Reg I ESU.I₀ := fun _ _ => GeoExterior.cm_I₀ _
  fun p hp => (g.map₂ (regF h) seal_bil p hp).fst

lemma Reg.errA (h : Reg I v) : Reg I (Charge.errA v) :=
  (regA h).d₁.sub h.sealP

lemma Reg.errB (h : Reg I v) : Reg I (Charge.errB v) :=
  (regB h).d₂

lemma errA_sub (h : Reg I v) (k : Reg I w) (hp : p ∈ iSlab I) :
    errA (v-w) p = errA v p - errA w p := by
  unfold errA
  rw [show aOf (v-w) = aOf v - aOf w from rfl,
    show fOf (v-w) p = fOf v p - fOf w p from rfl,
    d₁_sub ((regA h).one hp) ((regA k).one hp), (sealP_lin _).map_sub]
  abel

lemma errB_sub (h : Reg I v) (k : Reg I w) (hp : p ∈ iSlab I) :
    errB (v-w) p = errB v p - errB w p := by
  unfold errB
  rw [show bOf (v-w) = bOf v - bOf w from rfl,
    d₂_sub ((regB h).one hp) ((regB k).one hp)]

lemma errA_smul (h : Reg I v) (hp : p ∈ iSlab I) (c : ℝ) :
    errA (c • v) p = c • errA v p := by
  unfold errA
  rw [show aOf (c • v) = c • aOf v from rfl,
    show fOf (c • v) p = c • fOf v p from rfl,
    d₁_smul ((regA h).one hp), (sealP_lin _).map_smul, smul_sub]

lemma errB_smul (h : Reg I v) (hp : p ∈ iSlab I) (c : ℝ) :
    errB (c • v) p = c • errB v p := by
  unfold errB
  rw [show bOf (c • v) = c • bOf v from rfl, d₂_smul ((regB h).one hp)]

end

def loss (t : ℝ) (v w : ESU → Phase) :=
  (northL2 t (fOf w) + northL2 t (errA w)) * northL2 t (fOf v) +
    northL2 t (aOf w) * northL2 t (errB v)

lemma loss_nonneg : 0 ≤ loss t v w :=
  add_nonneg (mul_nonneg (add_nonneg north_nonneg north_nonneg) north_nonneg)
    (mul_nonneg north_nonneg north_nonneg)

lemma swing_bound [GeoExterior] [GeoCart] [TractorAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ {t a}, Reg {t} a → ∀ x,
      northL2 t (swing x a) ≤ C * ‖x‖ * northL2 t a ∧
      northL2 t (D₁ (swing x a)) ≤ C * ‖x‖ * northL2 t (D₁ a) := by
  obtain ⟨B, hB, b⟩ := gen_bound
  let A := max 1 (max ‖bil on₁_bil‖ ‖bil on₂_bil‖)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨A*B, by positivity, fun {t a} h x =>
    ⟨north_le (by positivity) h.cont ?_, north_le (by positivity) h.d₁.cont ?_⟩⟩
  · intro p hp
    refine (bil_bound on₁_bil ..).trans ?_
    rw [mul_assoc A, mul_assoc A]
    gcongr
    · exact le_max_of_le_right (le_max_left ..)
    · exact b x p
  · intro p hp
    rw [swing_d h _ hp]
    refine (bil_bound on₂_bil ..).trans ?_
    rw [mul_assoc A, mul_assoc A]
    gcongr
    · exact le_max_of_le_right (le_max_right ..)
    · exact b x p

theorem beta_bound [GeoExterior] [GeoCart] [PairingAPI] [EulerLagrangeAPI] [TractorAPI] :
    ∃ C : ℝ, 0 < C ∧ ∀ {t v w}, Paper {t} v → Paper {t} w →
      ∀ x, |beta t x v w| ≤ C * ‖x‖ * loss t v w := by
  obtain ⟨C, hC, c⟩ := compensation
  obtain ⟨D, hD, d⟩ := swing_bound
  obtain ⟨E, hE, e⟩ := seal_bound
  let K := max E 1
  have h₁ : 1 ≤ K := le_max_right ..
  have hK : 0 < K := zero_lt_one.trans_le h₁
  refine ⟨C * (D * K^2), by positivity, fun {t v w} h g x => ?_⟩
  have b : northL2 t (bOf v) ≤ K * northL2 t (fOf v) := by
    refine north_le hK.le (regF h.reg).cont fun p hp => ?_
    rw [h.dual _ hp]
    exact (e ..).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  have a : northL2 t (D₁ (aOf w)) ≤ K * (northL2 t (fOf w) + northL2 t (errA w)) := by
    let s p := sealP p (fOf w p)
    have eq : s + errA w = D₁ (aOf w) := funext fun _ => add_sub_cancel ..
    rw [← eq, mul_add]
    refine (north_add g.reg.sealP.cont g.reg.errA.cont).trans (add_le_add
      (north_le hK.le (regF g.reg).cont ?_) (le_mul_of_one_le_left north_nonneg h₁))
    exact fun _ _ => (e ..).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))

  obtain ⟨d₁, d₂⟩ := d (regA g.reg) x
  rw [mul_assoc C, mul_assoc C]
  refine (c (g.wire.swing x) (regB h.reg)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [loss, mul_add]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul
      (d₂.trans (mul_le_mul_of_nonneg_left a (by positivity)))
      b north_nonneg (mul_nonneg (by positivity)
        (mul_nonneg hK.le (add_nonneg north_nonneg north_nonneg)))).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right d₁ north_nonneg).trans ?_
    unfold errB
    rw [mul_assoc _ (northL2 t _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le (one_le_pow₀ h₁)) (norm_nonneg _))
      (mul_nonneg north_nonneg north_nonneg)

/-! ## Actual fields -/

structure Actual (I : Set ℝ) (v : ESU → Phase) : Prop where
  op : IsOpen I
  reg : Reg I v
  wall : ∀ p ∈ iSlab I, ESU.z p = 0 → pull₁ (tangent p) (v p).a = 0
  good : ∀ p ∈ iSlab I, (v p).Good p
  plain : ∀ p ∈ iSlab I, (v p).c = 0
  res : ∀ p ∈ iSlab I, residual v p = 0

lemma jun {u : Phase} (h : u.c = 0) : (u.split p).J = 0 := by
  have l (b) : IsLinearMap ℝ (fun c => w12 pairCurrent c b) := by
    unfold pairCurrent
    poly_fam
  change (2:ℝ)⁻¹ • w12 pairCurrent u.c _ = 0
  rw [h, (l _).map_zero, smul_zero]

lemma Actual.paper (h : Actual I v) : Paper I v where
  reg := h.reg
  wire := ⟨regA h.reg, h.wall⟩
  dual p hp := by
    rw [bOf, good_dual (h.good p hp), momenta, plane_unsplit (h.plain p hp)]
    rfl

section
variable [GeoExterior]

lemma Actual.liveA (h : Actual I v) (hp : p ∈ iSlab I) :
    errA v p + tSquare (aOf v p) = 0 := by
  have e := p_eq (h.reg.one hp)
  rw [h.res p hp, momenta, plane_unsplit (h.plain p hp)] at e
  show D₁ _ _ - (-_) + _ = 0
  rw [sub_neg_eq_add, add_right_comm]
  exact e.symm

lemma Actual.liveB [PairingAPI] (h : Actual I v) :
    ∀ p ∈ iSlab I, errB v p + w12 TAlg.br (aOf v p) (bOf v p) = 0 := by
  have k := h.reg.errB.add ((regA h.reg).map₂ (regB h.reg) w12_br_bil)
  apply fun (e : EqOn _ 0 _) => (show ∀ p ∈ iSlab I, _ from fun _ hp => e hp)
  refine EqOn.of_subset_closure ?_ k.cont continuousOn_const interior_subset
    (SlabLaw.thick_iSlab (by rw [h.op.interior_eq]; exact subset_closure))
  intro p hp
  have hi := interior_subset hp
  have e := defectB_residual (h.reg.one hi)
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hp) (fun q => h.good q))
  have z : defectB p 0 = 0 :=
    (bil PairingAPI.defectB_bil (ESU.I₀ p)).map_zero
  have l : IsLinearMap ℝ (feed (ESU.I₀ p)) := by unfold feed; poly_fam
  have j : (toSplit v p).J = 0 := jun (h.plain p hi)
  rw [h.res p hi, z, j] at e
  simp only [Pi.zero_apply, l.map_zero, (bCouple_lin _).map_zero] at e
  rw [show (fun _ : Fin 4 => (0:TAlg)) = 0 from rfl, add_zero] at e
  exact e.symm

end

/-! ## Exact transgression -/

def color (X : TAlg) := map₂ (algPair X)

lemma color_bil : IsBilinearMap ℝ color := by unfold color; poly_fam

def paint (x : ChargeVec) (v : ESU → Phase) (p : ESU) :=
  color (genAt x p) (bOf v p)

lemma Reg.paint [TractorAPI] (h : Reg I v) (x) : Reg I (Charge.paint x v) :=
  (reg_gen x).map₂ (regB h) color_bil

section
variable [PairingAPI]

lemma color_br (X : TAlg) (u : TA) (b : TB) (i) :
    algPair X (w12 TAlg.br u b i) = -moment (on₁ X u) b i := by
  rw [moment, ← Pi.neg_apply, ← w12_neg_left PairingAPI.algPair_bil]
  rw [w12, cyc_map (f := algPair X) (bil PairingAPI.algPair_bil X).isLinear, w12]
  refine congrArg (cyc · i) (funext fun j => funext fun k => funext fun l => ?_)
  rw [← algPair_br, br_skew X]
  rfl

variable [TractorAPI] [GeoExterior]

lemma Actual.paint (h : Actual I v) (hp : p ∈ iSlab I) (x) :
    Ed₂ (Charge.paint x v) p = moment (swing x (aOf v) p) (bOf v p) := by
  let X := genAt x p
  have g : Ed (genAt x) p = -on₁ X ESU.A₀ :=
    funext fun i => eq_neg_of_add_eq_zero_left (TractorAPI.parallel ..)
  have b : Ed₂ (bOf v) p =
      -w12 TAlg.br (aOf v p) (bOf v p) - w12 TAlg.br ESU.A₀ (bOf v p) :=
    eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (h.liveB p hp))
  have l : IsLinearMap ℝ (algPair (genAt x p)) := (bil PairingAPI.algPair_bil _).isLinear
  unfold Charge.paint color
  funext i
  rw [GeoExterior.Ed₂_bilinear PairingAPI.algPair_bil ((reg_gen x).one hp)
      ((regB h.reg).one hp),
    g, b, w12_neg_left PairingAPI.algPair_bil]
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  rw [l.map_sub, l.map_neg, color_br, color_br, neg_neg, sub_neg_eq_add]
  unfold swing moment
  dsimp only [X]
  abel

lemma transgress (h : Actual I v) (ht : t ∈ I) (x : ChargeVec) :
    beta t x v v = ∫ u, flux u (paint x v (rim t u)) ∂area2 := by
  rw [← stokes₂ ((h.reg.paint x).atSlice ht)]
  unfold beta slicePair
  apply integral_congr_ae
  filter_upwards [aeH] with q hq
  rw [h.paint (p := (t, q)) ⟨ht, hq⟩]

end

section

/-! ## Symmetry under inversion -/

open Reflection

lemma on₁_turn (q : S3) (X : TAlg) (a : TA) :
    on₁ (turnAlg q X) (turnOne turnAlg q a) = turnOne turnAlg q (on₁ X a) := by
  have l : IsLinearMap ℝ (bracket (turnAlg q X)) := (bil bracket_bil _).isLinear
  unfold turnOne
  change bracket (turnAlg q X) ∘ _ = _
  rw [← Sym.pull₁_map l]
  exact congrArg _ (funext fun i => Sym.br_turn ..)

lemma pull_moment_zero (q : S3) (x : Tri ℝ) : pull₃ (rot4 q) x 0 = -x 0 := by
  rw [Sym.pull₃_rot4, Pi.neg_apply]
  simp only [pull₁, push, sum4_eq]
  rw [Fin.sum_univ_succ]
  simp [rot4, ESU.spatialBlock_zero_zero, ESU.spatialBlock_succ_zero]

variable [PairingAPI]

lemma kernel_turn (q X v w) :
    kernel (turnAlg q X) (viaPhase .inversion q v) (viaPhase .inversion q w) =
      kernel X v w := by
  unfold kernel
  change moment (on₁ _ ((1:ℝ) • turnOne turnAlg q w.a)) ((-1:ℝ) • turnTwo turnAlg q v.b) 0 = _
  rw [one_smul, on₁_turn, PairingAPI.moment_bil.smul_right, Sym.moment_turn, neg_one_smul,
    Pi.neg_apply, pull_moment_zero, neg_neg]

lemma beta_theta [TractorAPI] (x : ChargeVec)
    (h : EqOn (pullPhase .inversion v) v (slice t))
    (k : EqOn (pullPhase .inversion w) w (slice t)) :
    beta t (theta x) v w = beta t x v w := by
  rw [beta_eq, beta_eq]
  let i : S3 ≃ᵐ S3 := {
    toFun := (·⁻¹)
    invFun := (·⁻¹)
    left_inv := inv_inv
    right_inv := inv_inv
    measurable_toFun := S3.half_mp_inv.measurable
    measurable_invFun := S3.half_mp_inv.measurable }
  refine Eq.trans ?_ (S3.half_mp_inv.integral_comp i.measurableEmbedding _)
  refine integral_congr_ae (aeH.mono fun q hq => ?_)
  dsimp only
  rw [← h (on_slice hq), ← k (on_slice hq), ← TractorAPI.inversion]
  exact kernel_turn ..

/-! ## Slice integration by parts -/

lemma moment_br (a u c) :
    moment a (w11 TAlg.br u c) = moment c (w11 TAlg.br u a) := by
  rw [w11_br_comm u a]
  exact w12_rotate PairingAPI.algPair_bil PairingAPI.algPair_bil
    (fun x y z => by rw [← algPair_br, PairingAPI.algPair_comm]) a u c

lemma reversed (a c) : w21 algPair a c = moment c a := by
  unfold moment w12 w21
  rw [show (fun i j k => algPair (a.get i j) (c k)) =
    (fun i j k => algPair (c k) (a.get i j)) from
    funext fun i => funext fun j => funext fun k => PairingAPI.algPair_comm ..]
  unfold cyc
  congr 1
  funext i j k
  abel

omit [PairingAPI] in
lemma flux_eq (u : S2) (x : Two ℝ) :
    w12 (· • ·) (-normal u) x 0 = -flux u x := by
  rw [flux, Fin.sum_univ_three]
  change -(u.val 0) • x.2 0 + -(u.val 1) • x.2 1 + -(u.val 2) • x.2 2 = _
  rw [neg_smul, neg_smul, neg_smul, neg_add, neg_add]

lemma flux_vanish (u : S2) {A : TA}
    (ha : pull₁ (tangent (rim t u)) A = 0) (C) :
    flux u (w11 algPair A C) = 0 := by
  rw [← neg_eq_zero, ← flux_eq, ← inward t u,
    w12_rotate (k := (· • ·)) Sym.smul_bil PairingAPI.algPair_bil
      (fun r a c => by rw [PairingAPI.algPair_bil.smul_right, PairingAPI.algPair_comm]),
    Sym.normal_wedge (z_rim ..) ha]
  have e : w12 algPair C 0 = 0 := (bil PairingAPI.moment_bil C).map_zero
  rw [e]
  rfl

section
variable [GeoExterior] {c : ESU → TA}

lemma ibp_local (h : CmAt ESU 1 a p) (k : CmAt ESU 1 c p) :
    Ed₂ (fun q => w11 algPair (a q) (c q)) p =
      moment (c p) (D₁ a p) - moment (a p) (D₁ c p) := by
  unfold D₁ connDiff
  rw [GeoExterior.Ed₂_w11 PairingAPI.algPair_bil h k, reversed,
    PairingAPI.moment_bil.add_right, PairingAPI.moment_bil.add_right,
    moment_br, add_sub_add_right_eq_sub]
  rfl

lemma slice_ibp (h : Wire {t} a) (k : Reg {t} c) :
    slicePair t a (D₁ c) = slicePair t c (D₁ a) := by
  have s := stokes₂ (h.reg.map₂ (B := w11 algPair) k (by poly_fam))
  have zero (u) := flux_vanish u (h.wall _ (rim_mem (by rfl) u) (z_rim ..))
  simp only [zero, integral_zero] at s
  symm
  rw [← sub_eq_zero, slicePair, slicePair,
    ← integral_sub (int_moment k h.reg.d₁) (int_moment h.reg k.d₁)]
  apply Eq.trans _ s
  refine integral_congr_ae (aeH.mono fun q hq => ?_)
  dsimp only
  rw [ibp_local (h.reg.one (on_slice hq)) (k.one (on_slice hq))]
  rfl

end

end

/-! ## Ward calculation for plain linear fields -/

def touch (Y : V 4) (r : TB) : TA := fun i => ∑ j, Y j • r.get j i

lemma touch_bil : IsBilinearMap ℝ touch := by unfold touch; poly_fam

lemma insP (I : Tcr) (x : LorAlg) : -couple I (x, 0) = insertJ I x := by vring
lemma insB (I : Tcr) (x : LorAlg) : bCouple I (x, 0) = -insertJ I x.dual := by vring

lemma sealP_eq (p W) : sealP p W = map₂ (insertJ (ESU.I₀ p)) W :=
  Prod.ext (funext fun _ => insP ..) (funext fun _ => insP ..)

lemma sealB_eq (p W) : sealB p W =
    -map₂ (insertJ (ESU.I₀ p)) (map₂ LorAlg.dual W) :=
  Prod.ext (funext fun _ => insB ..) (funext fun _ => insB ..)

lemma pair_ins (I : Tcr) (x y : LorAlg) :
    algPair (-insertJ I x.dual) (insertJ I y) =
    algPair (insertJ I x) (-insertJ I y.dual) := by vring

lemma sealP_get (p W i j) :
    (sealP p W).get i j = insertJ (ESU.I₀ p) (W.get i j) := by
  rw [sealP_eq, get_map₂ (by poly_fam)]

lemma sealB_get (p W i j) :
    (sealB p W).get i j = -insertJ (ESU.I₀ p) (W.get i j).dual :=
  Eq.trans (congrArg (fun x : TB => x.get i j) (sealB_eq _ _))
    (get_map₂ (f := fun x : LorAlg => -insertJ (ESU.I₀ p) x.dual) (by poly_fam) ..)

section
variable [PairingAPI]

lemma alg_touch (Y B i x) :
    algPair (touch Y B i) x = ∑ j, Y j • algPair (B.get j i) x := by
  let L := (bil PairingAPI.algPair_bil).flip x
  change L (∑ j, Y j • _) = ∑ j, Y j • L _
  simp only [map_sum, map_smul]

lemma touch_swap (p Y u v) :
    moment (touch Y (sealB p u)) (sealP p v) =
      moment (touch Y (sealP p u)) (sealB p v) := by
  simp only [moment, w12, alg_touch, sealP_get, sealB_get, pair_ins]

lemma moment_on₂ (a X b) :
    moment a (on₂ X b) = -moment (on₁ X a) b := by
  rw [moment, moment, ← w12_neg_left PairingAPI.algPair_bil]
  unfold w12
  refine congrArg _ (funext fun i => funext fun j => funext fun k => ?_)
  have l : IsLinearMap ℝ (bracket X) := (bil bracket_bil X).isLinear
  rw [on₂, get_map₂ l, Pi.neg_apply, on₁, bracket, bracket, ← algPair_br,
    PairingAPI.algPair_comm, ← algPair_br, br_skew X]
end

lemma touch_pull (Y r P) :
    touch Y (pull₂ P r) = pull₁ P (touch (P *ᵥ Y) r) := by
  funext i
  simp only [touch, pull₂_get, pull₁, push, sum4_eq, Matrix.mulVec, dotProduct,
    Finset.sum_smul, Finset.smul_sum]

  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Matrix.transpose_apply, smul_smul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg (· • _) (by ring)

lemma wallD [GeoExterior] (ha : Wire univ a) (hz : ESU.z p = 0) :
    pull₂ (tangent p) (D₁ a p) = 0 := by
  have hp : p ∈ iSlab univ := ⟨trivial, hz.ge⟩
  have h : pull₂ (tangent p) (Ed₁ a p) = 0 :=
    GeoExterior.tangent_Ed₁ (ha.reg.one hp) hz
      (.of_forall fun _ hz => ha.wall _ ⟨trivial, hz.ge⟩ hz)
  rw [D₁, connDiff, (Sym.pull₂_lin _).map_add, h, ← w11_pull _ br_bil, ha.wall p hp hz, zero_add]
  exact (bil w11_br_bil _).map_zero

lemma tangentY [TractorAPI] (hz : ESU.z p = 0) (x) :
    tangent p *ᵥ (genAt x p).e = (genAt x p).e := by
  have h := TractorAPI.mirror x p
  rw [ESU.mirror_eq_self_iff.mpr hz] at h
  have e : (Reflection.rot4 p.2)ᵀ *ᵥ (genAt x p).e = (genAt x p).e := congrArg TAlg.e h
  rw [Sym.rot4_symm hz] at e
  rw [tangent, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, e, ← two_smul ℝ,
    smul_smul, show 1/2 * (2:ℝ) = 1 by norm_num, one_smul]

def tap (x : ChargeVec) (r : ESU → TB) (p : ESU) := touch (genAt x p).e (r p)

/-- Lie action on two-forms which are closed in the flat background. -/
def roll (x : ChargeVec) (r : ESU → TB) (p : ESU) :=
  D₁ (tap x r) p + on₂ (genAt x p) (r p)

section
variable [TractorAPI]

lemma Reg.tap {b : ESU → TB} (hb : Reg I b) (x) : Reg I (Charge.tap x b) := by
  have l : IsLinearMap ℝ TAlg.e := by poly_fam
  exact ((reg_gen x).map l).map₂ hb touch_bil

variable [GeoExterior]

lemma Reg.roll {b : ESU → TB} (hb : Reg I b) (x) : Reg I (Charge.roll x b) :=
  (hb.tap x).d₁.add ((reg_gen x).map₂ hb on₂_bil)

lemma tap_wire (ha : Wire univ a) (x) : Wire univ (tap x (D₁ a)) where
  reg := ha.reg.d₁.tap x
  wall p hp hz := by
    rw [tap, ← tangentY hz, ← touch_pull, wallD ha hz]
    exact (bil touch_bil _).map_zero

variable [PairingAPI]

lemma roll_ibp (h : Wire {t} a) {b : ESU → TB} (k : Reg {t} b) (x) :
    slicePair t a (roll x b) =
      slicePair t (tap x b) (D₁ a) - slicePair t (swing x a) b := by
  have e : roll x b = D₁ (tap x b) + fun p => on₂ (genAt x p) (b p) := rfl
  rw [e, slicePair.add_right h.reg (k.tap x).d₁ ((reg_gen x).map₂ k on₂_bil),
    slice_ibp h (k.tap x), sub_eq_add_neg]
  congr 1
  rw [slicePair, slicePair, ← integral_neg]
  simp only [moment_on₂, Pi.neg_apply, swing]

omit [TractorAPI] [GeoExterior] in
lemma tap_swap (h : Plain {t} v) (k : Plain {t} w) (x) :
    slicePair t (tap x (bOf v)) (D₁ (aOf w)) =
      slicePair t (tap x (D₁ (aOf v))) (bOf w) := by
  refine integral_congr_ae (aeH.mono fun q hq => ?_)
  obtain ⟨e, b⟩ := plain_seal h (on_slice hq)
  obtain ⟨e', b'⟩ := plain_seal k (on_slice hq)
  dsimp only [tap]
  rw [e', e, b', b, touch_swap]

variable [GeoCart] [EulerLagrangeAPI]

omit [TractorAPI] in
lemma gauge {c : ESU → TA} (h : Wire {t} a) (k : Wire {t} c)
    (hd : EqOn (D₁ a) (D₁ c) (slice t)) (g : Plain {t} w) :
    slicePair t a (bOf w) = slicePair t c (bOf w) := by
  obtain ⟨C, _, r⟩ := compensation
  have u := r (h.sub k) (legB g.1)
  have e : EqOn (D₁ (a-c)) 0 (slice t) :=
    fun _ hp => by rw [d₁_sub (h.reg.one hp) (k.reg.one hp), hd hp, sub_self]; rfl
  have f : EqOn (D₂ (bOf w)) 0 (slice t) := fun p hp => g.closed p hp
  rw [slicePair.sub_left h.reg k.reg (legB g.1),
    north_zero e, north_zero f, zero_mul, mul_zero, zero_add, mul_zero,
    abs_nonpos_iff, sub_eq_zero] at u
  exact u

omit [TractorAPI] [PairingAPI] [GeoExterior] [GeoCart] [EulerLagrangeAPI] in
lemma Wire.slice (h : Wire univ a) : Wire {t} a :=
  ⟨h.reg.on (subset_univ _), fun p hp => h.wall p ⟨trivial, hp.2⟩⟩

lemma ward (h : Plain univ v) (g : Plain {t} w) (k : Plain {t} y)
    (x : ChargeVec)
    (ha : EqOn (D₁ (aOf y)) (roll x (D₁ (aOf v))) (slice t))
    (hb : EqOn (bOf y) (roll x (bOf v)) (slice t)) :
    sympl t y w = -(2 * bias) * (beta t x v w + beta t x w v) := by
  have r := h.mono (subset_univ ({t} : Set ℝ))
  have s := (wire r.1).swing x
  have m := (tap_wire (wire h.1) x).slice (t := t)
  have he : EqOn (D₁ (aOf y))
      (D₁ (tap x (D₁ (aOf v)) + swing x (aOf v))) (slice t) := by
    intro p hp
    rw [ha hp, d₁_add (m.reg.one hp) (s.reg.one hp), swing_d (legA r.1) x hp, roll]
  have e : slicePair t (aOf w) (bOf y) = slicePair t (aOf w) (roll x (bOf v)) := by
    refine integral_congr_ae (aeH.mono fun q hq => ?_)
    dsimp only
    rw [hb (on_slice hq)]
  rw [sympl_eq (legReg k.1) (legReg g.1), e, gauge (wire k.1) (m.add s) he g,
      slicePair.add_left m.reg s.reg (legB g.1),
      roll_ibp (wire g.1) (legB r.1), tap_swap r g, beta, beta]
  ring

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
