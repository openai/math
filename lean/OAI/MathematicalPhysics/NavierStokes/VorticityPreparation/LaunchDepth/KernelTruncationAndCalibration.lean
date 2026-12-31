module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.Shell.ShellAnnulus
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Geometry
public import OAI.Analysis.AsymptoticField.GridCutoff.Window
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Physical profile: kernel truncation and calibration

Low-frequency approximate Newton Hessian at scale `r`: use the
smooth-kernel machinery from `Base.Kernel.Shell`, setting
the `cFar` radius to `r / 2`. Differences give compact annuli.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Trunc

open Filter
open scoped Topology

/-- Low-frequency Newton Hessian. -/
def K (r : 𝓡) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  Matrix.of fun i j => cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
    (NearlyInternal.cFar (r / 2)) x

/-- An annulus of the Newton Hessian. Arguments: outer then inner. -/
def ann (r s : 𝓡) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  K s x - K r x

/-- Regular-scale gradient correction in Leray. -/
def low (r : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  spaceIntegral fun y => K r (x - y) *ᵥ f y

variable {x : AsymptoticVector3} {r s : 𝓡}

theorem inner (hr : 0 < r) (h : clen x < r / 2) :
    NearlyInternal.cFar (r / 2) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(continuous_clen.tendsto x) (gt_mem_nhds h)] with y (hy : clen y < r / 2)
  exact NearlyInternal.cFar_before (half_pos hr) hy.le

def c : 𝓡 := fixed ((4 * Real.pi)⁻¹)

def N (x : AsymptoticVector3) := c * (clen x)⁻¹

theorem outer (hr : 0 < r) (h : r < clen x) :
    NearlyInternal.cFar (r / 2) =ᶠ[𝓝 x] N := by
  filter_upwards [(continuous_clen.tendsto x) (lt_mem_nhds h)] with y (hy : r < clen y)
  exact NearlyInternal.cFar_after (half_pos hr) (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hy.le)

theorem inner_K (hr : 0 < r) (h : cmag x ≤ r / 8) :
    K r x = 0 := by
  ext i j
  exact cds_zero_near (inner hr (by tiny_linarith only [h, clen_le_two_mul_cmag x, hr])) _

theorem outer_ann (hs : 0 < s) (le : s ≤ r) (h : r < clen x) :
    ann r s x = 0 := by
  rw [ann, sub_eq_zero]
  ext i j
  exact cds_congr_nhds ((outer hs (le.trans_lt h)).trans
    (outer (hs.trans_le le) h).symm) _

theorem ann_support (hs : 0 < s) (le : s ≤ r) (h : ann r s x ≠ 0) :
    cmag x ≤ r :=
  (cmag_le_clen x).trans (le_of_not_gt fun lt => h (outer_ann hs le lt))

section Slow

theorem jet_far (hr : 0 < r) (ur : ‖r‖ = 1) (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (NearlyInternal.cFar (r / 2)) x 1 := by
  have u : ‖r / 2‖ = 1 := by simp [ur]
  simpa only [u, inv_one] using NearlyInternal.cjet_cFar (half_pos hr) (u.symm ▸ hx)

theorem jet_K (hr : 0 < r) (ur : ‖r‖ = 1) (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (K r) x 1 := by
  have ce_mem (i : Fin 3) : ‖asymptoticUnitVec i‖ ≤ 1 := (norm_asymptoticUnitVec _).le
  change JetBound {v | ‖v‖ ≤ 1} (fun y i j => K r y i j) x 1
  exact JetBound.pi zero_le_one fun i => JetBound.pi zero_le_one fun j =>
    ((jet_far hr ur hx).cd (ce_mem j)).cd (ce_mem i)

theorem jet_ann (hs : 0 < s) (us : ‖s‖ = 1) (le : s ≤ 1) (x) :
    JetBound {v | ‖v‖ ≤ 1} (ann 1 s) x 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact ((jet_K hs us hx).sub (jet_K one_pos norm_one hx)).mono (max_le le_rfl le_rfl)
  have h : 1 < clen x := by
    by_contra! h
    exact hx.not_ge (by simpa using norm_mono (clen_nonneg x) h)
  exact ((JetBound.const 0).mono (by simp)).congr
    (((continuous_clen.tendsto x).eventually (lt_mem_nhds h)).mono
      (fun y hy => outer_ann hs le hy))

end Slow

theorem far_scale {a : 𝓡} (ha : 0 < a) (r x) :
    NearlyInternal.cFar (a * r / 2) (a • x) = a⁻¹ * NearlyInternal.cFar (r / 2) x := by
  rw [NearlyInternal.Shell.formula_cFar, NearlyInternal.Shell.formula_cFar, ← sq_clen, ← sq_clen,
    clen_smul, abs_of_pos ha, mul_inv a, mul_pow, mul_div_assoc a r,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
  ac_rfl

theorem affine {F : AsymptoticVector3 → 𝓡} (hF : Regular F) (vs) (b) (a : 𝓡) (x) :
    cds univ vs (fun y => F (b + a • y)) x =
      a ^ vs.length * cds univ vs F (b + a • x) := by
  have h := (hF.regAt (x := b + a • x) univ_mem).cdr
  exact (CDR.cds_comp_affine (x := x) b (a • ContinuousLinearMap.id 𝓡 AsymptoticVector3)
    h vs).trans (h.cds_smul_dirs vs a)

theorem regular_K (hr : 0 < r) : Regular (K r) := by
  change Regular (fun y i j => K r y i j)
  exact RegularOn.pi fun _ => RegularOn.pi fun _ =>
    (NearlyInternal.regular_cFar (half_pos hr)).cds uniqueDiffOn_univ _

theorem regular_ann (hr : 0 < r) (hs : 0 < s) : Regular (ann r s) :=
  (regular_K hs).sub (regular_K hr)

theorem K_scale {a : 𝓡} (ha : 0 < a) (hr : 0 < r) (x) :
    a ^ 3 • K (a * r) (a • x) = K r x := by
  ext i j
  let vs : List AsymptoticVector3 := [asymptoticUnitVec i, asymptoticUnitVec j]
  let F := NearlyInternal.cFar (a * r / 2)
  have e : cds univ vs (fun y => F (a • y)) x = a ^ 2 * cds univ vs F (a • x) := by
    simpa [F, vs] using
      affine (NearlyInternal.regular_cFar (half_pos (mul_pos ha hr))) vs 0 a x
  unfold F at e
  rw [funext (far_scale ha r),
    ((NearlyInternal.regular_cFar (half_pos hr)).cdr uniqueDiffOn_univ trivial).cds_const_mul] at e
  change a ^ 3 * cds univ vs (NearlyInternal.cFar (a * r / 2))
    (a • x) = cds univ vs (NearlyInternal.cFar (r / 2)) x
  rw [pow_succ', mul_assoc, ← e, mul_inv_cancel_left₀ ha.ne']

section
variable (hs : 0 < s) (le : s ≤ r)
include hs le

omit hs le in
theorem bounded {Y : Type} [Zero Y] {f : AsymptoticVector3 → Y} (r x)
    (h : ∀ y, r < clen (x - y) → f y = 0) :
    BoundedSupport f := by
  refine ⟨‖x‖ + ‖r‖, fun y hy => h y ?_⟩
  by_contra! he
  apply hy.not_ge
  rw [← sub_sub_cancel x y]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    (by simpa using norm_mono (clen_nonneg _) he))

theorem ann_ok (x) : Spaceable (fun y => ann r s (x - y)) :=
  ⟨(regular_ann (hs.trans_le le) hs).ni.after ((NearlyInternalOn.const _).sub NearlyInternalOn.id),
    bounded r x fun _ => outer_ann hs le⟩

theorem cancel (x i j) : spaceIntegral (fun y => ann r s (x - y) i j) = 0 := by
  have gs := NearlyInternal.regular_cFar (half_pos hs)
  have gr := NearlyInternal.regular_cFar (half_pos (hs.trans_le le))
  let F d := NearlyInternal.cFar (s / 2) d - NearlyInternal.cFar (r / 2) d
  let G y := F (x - y)
  have g := gs.sub gr
  have c : BoundedSupport G :=
    bounded r x fun y hy => sub_eq_zero.mpr
      (((outer hs (le.trans_lt hy)).trans (outer (hs.trans_le le) hy).symm).self_of_nhds)
  let vs : List AsymptoticVector3 := [asymptoticUnitVec i, asymptoticUnitVec j]
  have e y : cds univ vs G y = ann r s (x - y) i j := by
    have eq : cds univ vs G y = cds univ vs F (x - y) := by
      simpa [G, F, sub_eq_add_neg, vs] using affine g vs x (-1) y
    exact eq.trans ((gs.cdr uniqueDiffOn_univ trivial).cds_sub
      (gr.cdr uniqueDiffOn_univ trivial) vs)
  rw [← funext e]
  exact spaceIntegral_cds (g.after ((RegularOn.const _).sub RegularOn.id)) c (by simp [vs])

end

section Mul
variable {A : AsymptoticVector3 → AsymptoticMatrix3}
  {f : AsymptoticVector3 → AsymptoticVector3} (ma : NearlyInternal A) (nf : NearlyInternal f)
  (cp : BoundedSupport A ∨ BoundedSupport f)
include ma nf cp

theorem space_mul : Spaceable (fun y => A y *ᵥ f y) := by
  refine ⟨ma.mulVec nf, ?_⟩
  rcases cp with cp | cp
  · exact cp.of_support fun y h => by rw [h, Matrix.zero_mulVec]
  · exact cp.of_support fun y h => by rw [h, Matrix.mulVec_zero]

theorem entry_mul (i) : spaceIntegral (fun y => A y *ᵥ f y) i =
    ∑ j, spaceIntegral (fun y => A y i j * f y j) := by
  calc
    _ = spaceIntegral (fun y => (A y *ᵥ f y) i) :=
      (spaceIntegral_clm (space_mul ma nf cp)
        (ContinuousLinearMap.proj i : AsymptoticVector3 →L[𝓡] 𝓡)).symm
    _ = _ := spaceIntegral_sum (s := Finset.univ)
      (f := fun j y => A y i j * f y j) fun j _ => by
      refine ⟨(ma.entry i j).mul (nf.apply j), ?_⟩
      rcases cp with cp | cp
      · exact (cp.entry i j).mul_right _
      · exact (cp.apply j).mul_left _

end Mul

theorem ann_const (hs : 0 < s) (le : s ≤ r) (x d) :
    spaceIntegral (fun y => ann r s (x - y) *ᵥ d) = 0 := by
  have h := ann_ok hs le x
  ext i
  rw [entry_mul h.ni (NearlyInternalOn.const d) (.inl h.supp), Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [mul_comm _ (d j), ← smul_eq_mul]
  have ok : Spaceable (fun y => ann r s (x - y) i j) := ⟨h.ni.entry i j, h.supp.entry i j⟩
  rw [spaceIntegral_smul ok, cancel hs le, smul_zero]

theorem low_zero (hr : 0 < r) {f : AsymptoticVector3 → AsymptoticVector3} {x}
    (h : ∀ y, f y ≠ 0 → cmag (x - y) ≤ r / 8) :
    low r f x = 0 := by
  have z y : K r (x - y) *ᵥ f y = 0 := by
    by_cases hy : f y = 0
    · rw [hy, Matrix.mulVec_zero]
    · rw [inner_K hr (h y hy), Matrix.zero_mulVec]
  simp [low, z]

theorem K_obs (hr : 0 < r) (x) : NearlyInternal (fun y => K r (x - y)) :=
  (regular_K hr).ni.after ((NearlyInternalOn.const _).sub NearlyInternalOn.id)

section

variable {f : AsymptoticVector3 → AsymptoticVector3} (hf : Regular f) (hc : BoundedSupport f)
include hf hc

/-- Annular representation of an increment. The compensation is free. -/
theorem low_sub (hs : 0 < s) (le : s ≤ r) (x d) :
    low s f x - low r f x =
      spaceIntegral (fun y => ann r s (x - y) *ᵥ (f y - d)) := by
  have h := ann_ok hs le x
  simp only [Matrix.mulVec_sub]
  rw [spaceIntegral_sub (space_mul h.ni hf.ni (.inl h.supp))
    (space_mul h.ni (NearlyInternalOn.const d) (.inl h.supp)), ann_const hs le, sub_zero]
  rw [low, low, ← spaceIntegral_sub (space_mul (K_obs hs x) hf.ni (.inr hc))
    (space_mul (K_obs (hs.trans_le le) x) hf.ni (.inr hc))]
  simp only [ann, Matrix.sub_mulVec]

theorem low_apply (hr : 0 < r) (x i) :
    low r f x i = ∑ j, cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
      (NearlyInternal.cLo (r / 2) (fun y => f y j)) x := by
  rw [low, entry_mul (K_obs hr x) hf.ni (.inr hc)]
  exact Finset.sum_congr rfl fun j _ =>
    (NearlyInternal.cds_cLo_eq (half_pos hr) (hf.apply j)
      (hc.apply j) [asymptoticUnitVec i, asymptoticUnitVec j] x).symm

theorem low_ni (x) : NearlyInternalOn (fun r => low r f x) (Ioi 0) := by
  refine NearlyInternalOn.pi fun i => ?_
  have b (j) : NearlyInternalOn (fun r => cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
    (NearlyInternal.cLo (r / 2) (fun y => f y j)) x) (Ioi 0) := by
    obtain ⟨R, h⟩ := hc.apply j
    exact NearlyInternal.niOn_cds_cLo (f := fun p => f p.2 j) (h := fun r => r / 2)
      (by simp only [div_eq_mul_inv]; exact NearlyInternalOn.id.mul (NearlyInternalOn.const _))
      (fun _ hr => half_pos hr) ((hf.apply j).ni.after NearlyInternalOn.id.snd)
      (fun _ _ => hf.apply j) ⟨R, fun _ _ => h⟩ (NearlyInternalOn.const x) _
  exact (NearlyInternalOn.sum (s := Finset.univ)
    (fun j _ => b j)).congr fun _ hr => low_apply hf hc hr x i

variable [NearlyInternal.ColKernelTheory]
theorem proj (x i) :
    NearlyInternal.cLeray f x i = f x i + ∑ j, cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
      (NearlyInternal.cNewton (fun y => f y j)) x := by
  have rg j := (NearlyInternal.cPDNewton_op j).reg (hf.apply j) (hc.apply j)
  unfold NearlyInternal.cLeray NearlyInternal.cNewtonDiv
  rw [dirDerivWithin_sum (fun j _ => (rg j).cdr uniqueDiffOn_univ trivial)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← NearlyInternal.dirDerivWithin_cNewton (hf.apply j) (hc.apply j)]
  rfl

theorem converge (x) :
    Tendsto (fun r => f x + low r f x) (𝓝[>] 0) (𝓝 (NearlyInternal.cLeray f x)) := by
  have hr : Tendsto (fun r : 𝓡 => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [div_eq_mul_inv] using NearlyInternal.tendsto_mul_nhdsGT_zero (inv_pos.mpr zero_lt_two)
  rw [tendsto_pi_nhds]
  intro i
  rw [proj hf hc]
  have h (j) : Tendsto (fun s => cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
    (NearlyInternal.cLo s (fun y => f y j)) x)
      (𝓝[>] 0) (𝓝 (cds univ [asymptoticUnitVec i, asymptoticUnitVec j]
        (NearlyInternal.cNewton (fun y => f y j)) x)) :=
    NearlyInternal.Shell.low_small (hf.apply j) (hc.apply j) _ x
  apply tendsto_const_nhds.add
  refine (tendsto_finsetSum _ (fun j _ => (h j).comp hr)).congr' ?_
  exact eventually_mem_nhdsWithin.mono fun _ hs => (low_apply hf hc hs x i).symm

end
end Trunc

/-!
## Actual profile

We construct the physical profile and prove that the synthetic kernel
is pointwise the physical kernel, up to a scale factor and the aperture
cutoffs.
-/

open LaunchDepth.Trunc Asymptotic.Wind Geo

namespace Flap

open GridCutoff

def cut (r : 𝓡) (p : AsymptoticVector2) := pane r r p

theorem ni (r) : NearlyInternal (cut r) :=
  (regular_pane r r).ni

theorem disc (r p) {v : AsymptoticVector2} (hv : ‖v‖ ≤ 1) :
    BDisc (fun z : 𝓡 => cut r (p + z • v)) 1 :=
  DiscMap.of_cjet (.univ_norm zero_lt_one) (regular_pane r r)
    (fun _ _ => jetNorm_pane ..) (mem_univ p) hv

theorem cap {r p} (hp : cut r p ≠ 0) : cmag p ≤ r :=
  cmag_le_iff_of_nonempty.mpr (Fin.forall_fin_two.mpr (pane_support hp))

theorem one {r p} (hp : cmag p ≤ r - 1 / 100) : cut r p = 1 := by
  rw [show (1 : 𝓡) / 100 = 0.01 by norm_num] at hp
  exact pane_one ((abs_le_cmag p _).trans hp) ((abs_le_cmag p _).trans hp)

theorem bound (r p) : |cut r p| ≤ 1 := by
  rw [cut, pane, abs_mul]
  exact ProductBound.le_one (cgate.abs_le ..) (abs_nonneg _) (cgate.abs_le ..)

def sat (p : AsymptoticVector2) := cut 1 p • p

theorem sat_mem (p) : cmag (sat p) ≤ 1 := by
  rw [sat, cmag_smul]
  by_cases h : cut 1 p = 0
  · simp [h]
  · exact (mul_le_of_le_one_left (cmag_nonneg _) (bound ..)).trans (cap h)

theorem sat_disc : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} sat 1 := by
  have hb p : ‖sat p‖ ≤ 1 := (norm_mono_cmag (sat_mem p)).trans_eq norm_one
  exact fun p _ v hv => ((disc 1 p hv).disc.smul
    ((Disc.const p).add (Disc.id.smul (Disc.const v)))).bdisc (fun _ _ => hb _)

end Flap

namespace Memory

def wt (inner box : 𝓡) (p : WeightArg) :=
  (Flap.cut (4 / 5) p.1.1 * Flap.cut box p.1.2) •
    ann 1 inner (-p.2)

def ratio (M : Memory) (bro : Bool) : 𝓡 :=
  if bro then M.P.R / M.P.U else M.s.wid 1

structure Actual (M : Memory) : Prop extends M.Calibration where
  weight (bro) : M.P.weight bro = wt (M.ratio bro) M.P.box

variable {M : Memory}

private theorem ratio_bounds (hu : 1 ≤ M.P.U) (rp : 0 < M.P.R) (rl : M.P.R ≤ 1) (bro) :
    0 < M.ratio bro ∧ M.ratio bro ≤ 1 := by
  cases bro
  · exact ⟨M.s.wid_pos M.s.fits_one, M.s.wid_le _⟩
  · have up := one_pos.trans_le hu
    exact ⟨div_pos rp up, (div_le_one up).mpr (rl.trans hu)⟩

private theorem Good.ratio (g : M.Good) (bro) : 0 < M.ratio bro ∧ M.ratio bro ≤ 1 :=
  ratio_bounds g.profile.one_le_U g.profile.R_pos g.profile.R_le bro

section
theorem wt_ni {inner} (pos : 0 < inner) (box) : NearlyInternal (wt inner box) :=
  (((Flap.ni _).after NearlyInternalOn.id.fst.fst).mul
    ((Flap.ni _).after NearlyInternalOn.id.fst.snd)).smul
    ((regular_ann one_pos pos).ni.after NearlyInternalOn.id.snd.neg)

theorem wt_disc {inner} (pos : 0 < inner) (le : inner ≤ 1) (un : ‖inner‖ = 1) (box) :
    DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} (wt inner box) 1 := by
  intro p _ v hv
  have da : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} (ann 1 inner) 1 :=
    DiscMap.of_cjet region (regular_ann one_pos pos) (fun _ _ => jet_ann pos un le _)
  obtain ⟨v1, v2⟩ := max_le_iff.mp (show max ‖v.1‖ ‖v.2‖ ≤ 1 from hv)
  obtain ⟨v11, v12⟩ := max_le_iff.mp (show max ‖v.1.1‖ ‖v.1.2‖ ≤ 1 from v1)
  have d : BDisc (fun z : 𝓡 => ann 1 inner (-(p.2 + z • v.2))) 1 := by
    simpa only [smul_neg, neg_add] using da (mem_univ (-p.2))
      (show ‖-v.2‖ ≤ 1 by simpa)
  exact (((Flap.disc (4 / 5) p.1.1 v11).mul (Flap.disc box p.1.2 v12)).smul d).weaken (by simp)

theorem make (s : Single) (b : Backdrop) (law : s.Law) (h : b.Good)
    (U R box : 𝓡) (hu : 1 ≤ U) (un : ‖U‖ = 1)
    (rp : 0 < R) (rn : ‖R‖ = 1) (rl : R ≤ 1)
    (hb : 4 ≤ box) (bn : ‖box‖ = 1) (sl : box * R ≤ 1 / 2)
    (sep : Bound s b (box / 2))
    (diam : ∀ i t p, cmag (b.ψ i t p) ≤ U / 16) :
    ∃ P, (Memory.mk s P b).Actual := by
  have ge : 1 ≤ box := (by tiny_linarith only [hb])
  let q (bro : Bool) := if bro then R / U else s.wid 1
  have qn bro : ‖q bro‖ = 1 := by
    cases bro
    · have := s.balance s.fits_one
      rw [s.norm_len_one, mul_one] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (this.trans (one_pow _).symm)
    · simp [q, rn, un]
  let P : Profile := ⟨U, R, box, Flap.sat, fun bro => wt (q bro) box⟩
  suffices hp : P.Good from ⟨P, ⟨⟨hp, h⟩, law, sep, diam, hb, sl⟩, fun _ => rfl⟩
  have qp (bro) : 0 < q bro ∧ q bro ≤ 1 :=
    ratio_bounds (M := ⟨s, P, b⟩) hu rp rl bro
  refine ⟨un, hu, rp, rn, rl, one_pos.trans_le ge, bn, ?_, fun y =>
      cmag_le_iff_of_nonempty.mp (Flap.sat_mem y),
    (Flap.ni 1).smul NearlyInternalOn.id, Flap.sat_disc,
    fun bro => wt_ni (qp bro).1 box, fun bro => wt_disc (qp bro).1 (qp bro).2 (qn bro) box, ?_⟩
  · intro y hy
    have hv := cmag_le_iff_of_nonempty.mpr hy
    change Flap.cut 1 y • y = y
    rw [Flap.one (by tiny_linarith only [hv]), one_smul]
  · intro bro y' hh v ne
    change wt (q bro) box _ ≠ 0 at ne
    unfold wt at ne
    exact cmag_le_iff_of_nonempty.mp (Flap.cap (right_ne_zero_of_mul (left_ne_zero_of_smul ne)))

theorem exists_actual (s : Single) (b : Backdrop) (law : s.Law) (h : b.Good) :
    ∃ P, (Memory.mk s P b).Actual := by
  obtain ⟨d, hd, dn, diam⟩ := diameter h
  obtain ⟨k, hk, kn, sep⟩ := exists_bound law h
  have hb : 4 ≤ 4 * k := by tiny_linarith only [hk]
  have hp : 0 < 4 * k := by tiny_linarith only [hb]
  have un : ‖4 * k‖ = 1 := by rw [norm_mul, kn, mul_one]; exact norm_ofNat_col _
  refine make s b law h (16 * d) (1 / 2 / (4 * k)) (4 * k) (by tiny_linarith only [hd])
    (by rw [norm_mul, dn, mul_one]; exact norm_ofNat_col _) (div_pos (half_pos one_pos) hp)
    (by rw [norm_div, un, div_one, norm_div, norm_one, norm_ofNat_col, div_one])
    ((div_le_one hp).mpr (by tiny_linarith only [hb])) hb un
    (mul_div_cancel₀ (1 / 2) hp.ne').le ?_ ?_
  · intro l fit θ t i j p q hpq
    exact (sep fit θ t i j hpq).trans
      (mul_le_mul_of_nonneg_right (by tiny_linarith only [hk]) (cmag_nonneg _))
  · intro i t p
    exact (diam i t p).trans (by tiny_linarith)

end

namespace Photo

/-- Source aperture. -/
def aperture (p : AsymptoticVector3) := Flap.cut (4 / 5) (hor p)

theorem aperture_mem {p} (h : aperture p ≠ 0) : p ∈ tube (4 / 5) :=
  mem_strip.mpr (Flap.cap h)

theorem aperture_one {p} (hp : p ∈ tube (77 / 100)) : aperture p = 1 :=
  Flap.one ((mem_strip.mp hp).trans (by tiny_linarith))

theorem aperture_ni : NearlyInternal aperture :=
  (Flap.ni _).after (NearlyInternalOn.id.clm hor)

theorem aperture_periodic (n p) : aperture (shift n p) = aperture p := by
  rw [aperture, aperture, hor_shift]

theorem edge_obs : tube (17 / 20) ⊆ tube edge :=
  tube_mono (by unfold edge; tiny_linarith)

theorem src_obs : tube (4 / 5) ⊆ tube (17 / 20) :=
  tube_mono (by tiny_linarith)

variable (w : M.Photo)

def rad (j : Lens) := w.H * j.rho M.s w.a

def annular (bro : Bool) (j : Lens) :=
  ann (w.rad j) (w.rad j * M.ratio bro)

/-- Physical side of pointwise comparison. -/
def physical (bro obs src : Bool) (j : Lens) (p q : AsymptoticVector3) :=
  aperture q • w.annular bro j (w.Y obs p - w.Y src q)

/-- Synthetic side of pointwise comparison. -/
def echoK (bro obs src : Bool) (j : Lens) (p : AsymptoticVector3) (z τ : 𝓡) (h : AsymptoticVector2) :=
  M.kernel Mask.clear (w.v.atZ M.s (p 2)) bro obs src j
    (Lens.gridPhase M.s w.a z) (hor p) h τ

section
open scoped Asymptotic.Hyper

/-- Radius at offset i from the start of the non-broad shells. -/
def stage (w : M.Photo) (i : Hyper ℕ) := w.H * M.P.R * M.s.wid i

theorem stage_ni : NearlyInternal (stage w) :=
  (NearlyInternalOn.const _).mul M.s.ni_wid

theorem stage_pos {i} (hi : M.s.fits i) : 0 < stage w i :=
  mul_pos (mul_pos w.Hpos w.prop.R_pos) (M.s.wid_pos hi)

theorem stage_succ (i) : stage w i * M.ratio false = stage w (i + 1) := by
  rw [stage, stage, M.s.wid_add, ← mul_assoc]
  rfl

theorem stage_far (b) :
    w.rad (Lens.far M.P b) = stage w (w.a - b) := by
  simp [rad, Lens.rho, Lens.far, Lens.r, Lens.d, Lens.b, stage, mul_assoc]

theorem stage_near (i) :
    w.rad (M.nearLens i) = stage w (w.a + i) := by
  simp [rad, Lens.rho, nearLens, Lens.near, Lens.r, Lens.d, Lens.b, stage,
    M.s.wid_add]
  ring

theorem stage_broad : w.rad (Lens.broad M.P w.a) * M.ratio true = stage w 0 := by
  rw [rad, Lens.broad_rho, mul_assoc, stage, M.s.wid_zero, mul_one]
  exact congrArg _ (mul_div_cancel₀ _ w.prop.U_pos.ne')

theorem diam_broad (i j p q) :
    cmag (w.Y i p - w.Y j q) ≤ w.rad (Lens.broad M.P w.a) / 8 := by
  rw [rad, Lens.broad_rho, mul_div_assoc]
  exact w.diam ..

open Filter Topology in
theorem radii {stride} (hs : M.Steps stride) :
    Tendsto (fun n : ℕ => stage w (w.a + (stride + n * stride))) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have e (n : ℕ) := M.s.wid_add (w.a + stride) (n * stride)
    have q := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs.small
    simp only [stage, ← add_assoc, e, M.s.wid_natMul]
    simpa only [mul_zero] using (q.const_mul (M.s.wid (w.a + stride))).const_mul (w.H * M.P.R)
  · exact Eventually.of_forall fun n =>
      w.stage_pos (w.fit.add (hs.fits.add (hs.fits.natMul n)))

end

variable {bro obs src : Bool} {j : Lens} (hj : j.RealFit M.P bro w.a)
include hj

theorem rad_pos : 0 < w.rad j :=
  mul_pos w.Hpos (hj.rho_pos w.prop w.fit)

theorem next_pos : 0 < w.rad j * M.ratio bro :=
  mul_pos (w.rad_pos hj) (w.good.ratio bro).1

theorem next_le : w.rad j * M.ratio bro ≤ w.rad j :=
  mul_le_of_le_one_right (w.rad_pos hj).le (w.good.ratio bro).2

theorem support {x} (h : w.annular bro j x ≠ 0) : cmag x ≤ w.rad j :=
  ann_support (w.next_pos hj) (w.next_le hj) h

section

variable {p q : AsymptoticVector3} (hp : p ∈ tube (17 / 20))
  {z} (hz : M.s.len j.b * z ∈ cInt)
  {τ} (ht : |τ| ≤ j.half M.s w.a) {h}
  (he : q = j.source M.s w.a p z τ h)

include hp hz ht he

theorem physical_restrict (ne : w.physical bro obs src j p q ≠ 0) :
    (bro = true ∨ obs = src) ∧ |τ| ≤ M.P.span bro ∧ Flap.cut M.P.box h = 1 := by
  have hq := aperture_mem (left_ne_zero_of_smul ne)
  have hd := w.support hj (right_ne_zero_of_smul ne)
  rw [cmag_sub_rev, w.Y_eq, w.Y_eq, ← smul_sub, cmag_smul, abs_of_pos w.Hpos, rad,
    mul_le_mul_iff_right₀ w.Hpos] at hd
  obtain ⟨a, b, c⟩ := w.localize hj hz ht he (edge_obs hp) (edge_obs (src_obs hq)) hd
  exact ⟨a, b, Flap.one (c.trans (by tiny_linarith only [w.cal.box]))⟩

omit ht in
theorem physical_eq_cut (hq : q ∈ tube (4 / 5)) (ho : bro = true ∨ obs = src) :
    w.rad j ^ 3 • w.annular bro j (w.Y obs p - w.Y src q) =
      ann 1 (M.ratio bro)
        (-M.disp Mask.clear (w.v.atZ M.s (p 2)) bro obs src j
          (Lens.gridPhase M.s w.a z) (hor p) h τ) := by
  let d := -(j.rho M.s w.a)⁻¹ • (w.Y₀ src q - w.Y₀ obs p)
  have e : w.Y obs p - w.Y src q = w.rad j • d := by
    have hr := hj.rho_pos w.prop w.fit
    rw [w.Y_eq, w.Y_eq, ← smul_sub, rad, mul_smul]
    unfold d
    rw [neg_smul, smul_neg, smul_inv_smul₀ hr.ne', neg_sub]
  rw [e, annular, ann, ann, w.displacement hj ho hz he (edge_obs hp)
      (edge_obs (src_obs hq)), ← neg_smul]
  have f := K_scale (w.rad_pos hj) one_pos d
  rw [mul_one] at f
  rw [smul_sub, f, K_scale (w.rad_pos hj) (w.good.ratio _).1]

/-- Pointwise formula, on the *full* cell. -/
theorem physical_eq (act : M.Actual) (ho : bro = true ∨ obs = src) :
    w.rad j ^ 3 • w.physical bro obs src j p q = w.echoK bro obs src j p z τ h := by
  rw [echoK, kernel, act.weight, wt,
    ← Lens.hor_source j M.s w.a p z τ h, ← he]
  dsimp only
  rw [← aperture]
  by_cases a : aperture q = 0
  · rw [physical, a, zero_smul, smul_zero, zero_mul, zero_smul]
  rw [← w.physical_eq_cut hj hp hz he (aperture_mem a) ho,
    smul_comm (aperture q * _), mul_comm (aperture q), mul_smul, ← physical]
  by_cases b : w.physical bro obs src j p q = 0
  · rw [b, smul_zero, smul_zero, smul_zero]
  · rw [(w.physical_restrict hj hp hz ht he b).2.2, one_smul]

end
end Photo
end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
