module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.BuildPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FarStability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Vac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Est
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strip assembly: proof of FarAPI

Here we prove the far evolution theorem
(compare CLK W2), given the patch problem and the two transport identities.
Three parts:

1. A temporal barrier; obtaining physicality and gluing solutions;
   iterating steps in √Y.
2. Estimates from a solved strip.
3. Trace improvement and final assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

sb_fix_matrix

open _root_.Set _root_.Filter Topology Vac
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

/-!
# The strip core: temporal barrier and patch gluing

From the patch candidates we produce a global solution on a strip of a
certain width, measured in √Y. For each target point we only need a
vertical band on the sphere containing the target; we construct inside
it a roughly past-directed truncated cone to the gate. The compactness of
that cone and the local propagation and uniqueness properties of PatchAPI
suffice, via first failure, to produce a well-defined physical solution
at the target.
-/

section

variable {b d : Bool} {x q z : V 4} {G T C R ε : ℝ}

/-! ## Bands -/

def belt (b : Bool) (x : V 4) := sph.denom b (dir (sp x))

theorem belt_stereo (b : Bool) (z : V 4) :
    belt b (stereo b z) = sph.factor (sp (sp z)) := by
  rw [belt, dir_stereo, sph.denom_param]

theorem continuousAt_belt (b : Bool) (hx : sp x ≠ 0) : ContinuousAt (belt b) x :=
  ((sph.contDiff_denom b 0).contDiffAt.comp x
    ((contDiffAt_dir hx).comp x contDiff_sp.contDiffAt)).continuousAt

theorem factor_lower {a : V 2} (ha : ‖a‖ < 2) : 2 / 9 ≤ sph.factor a := by
  rw [sph.factor, le_div_iff₀ (sph.one_add_dot_pos a)]
  have h : rad a ≤ √(2 : ℝ) * 2 := by
    have h := rad_le a
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_left ha.le (Real.sqrt_nonneg _))
  rarith [rad_sq a, pow_le_pow_left₀ (rad_nonneg a) h 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem factor_upper {a : V 2} (ha : 3 / 32 ≤ sph.factor a) : ‖a‖ < 6 := by
  rw [sph.factor, le_div_iff₀ (sph.one_add_dot_pos a)] at ha
  rarith [ha, rad_sq a, norm_le_rad a, sq_nonneg (rad a - 5)]

/-! ## Truncated pasts -/

structure Past (q : V 4) (d : Bool) (G T C R ε : ℝ) where
  zone : Set (V 4)
  H : V 4 → ℝ
  target : q ∈ zone
  valid {x : V 4} : x ∈ zone → sp x ≠ 0 ∧ x 0 ∈ Ioc 0 G ∧ t x < T
  shift (b : Bool) {x : V 4} : x ∈ zone → belt b q ≤ belt b x + 1 / 32
  compact {b : Bool} : 1 / 8 < belt b q → IsCompact (stereo b ⁻¹' zone)
  below {x : V 4} : x ∈ zone → x 0 ≠ G → ∀ᶠ y in 𝓝 x, H y < H x → y ∈ zone
  margin {b : Bool} : 1 / 8 < belt b q → ∀ {z}, stereo b z ∈ zone → ∀ {m},
    ‖bsh m‖ ≤ C * z 0 + ε * wt d (z 1) → CutMargin R m (H ∘ stereo b) z
  continuousOn (b : Bool) : ContinuousOn (H ∘ stereo b) (stereo b ⁻¹' zone)

section
variable (P : Past q d G T C R ε)

theorem Past.domain (hb : 1 / 8 < belt b q) (hx : x ∈ P.zone) : x ∈ stereoDom b :=
  ⟨(P.valid hx).1, (show 0 < belt b x by rarith [hb, P.shift b hx]).ne'⟩

theorem Past.mem (hb : 1 / 8 < belt b q) (hz : stereo b z ∈ P.zone) : z ∈ patch G T :=
  have h := P.valid hz
  ⟨h.2.1, (t_stereo b z).ge.trans_lt h.2.2, factor_upper (by
    rw [← belt_stereo b z]; rarith [hb, P.shift b hz])⟩

theorem Past.lower (hz : stereo b z ∈ P.zone) (he : z 0 ≠ G) :
    ∀ᶠ w in 𝓝 z, P.H (stereo b w) < P.H (stereo b z) → stereo b w ∈ P.zone :=
  (contDiff_stereo (k := 0) b).continuous.continuousAt.eventually (P.below hz he)

/-- First failure. -/
theorem Past.induct (hb : 1 / 8 < belt b q) (p : V 4 → Prop) (ho : IsOpen {z | p z})
    (hstep : ∀ z, stereo b z ∈ P.zone →
      (z 0 ≠ G → ∀ᶠ w in 𝓝 z, P.H (stereo b w) < P.H (stereo b z) → p w) → p z) :
    ∀ z, stereo b z ∈ P.zone → p z := by
  by_contra! h
  obtain ⟨z, hz, hp⟩ := h
  obtain ⟨u, ⟨hu, hn⟩, hmin⟩ :=
    ((P.compact hb).inter_right ho.isClosed_compl).exists_isMinOn ⟨z, hz, hp⟩
      ((P.continuousOn b).mono inter_subset_left)
  apply hn
  apply hstep u hu
  intro he
  filter_upwards [P.lower hu he] with w hw hlt
  exact of_not_not fun hn' => hlt.not_ge (hmin ⟨hw hlt, hn'⟩)

end

/-! ## Barrier construction

For target q, use height (Z is the last coordinate on the sphere)

    M (√G - √Y) + (32 Z - 32 Z(q))²
    + κ w(t) + β (1 / Y + T - t + 1 / (T - t)).

Here M is large; κ = 1 / (3 w(T)) (make ε sufficiently small
compared with κ); take β sufficiently small after q.
-/

def Z (x : V 4) : ℝ := 32 * dir (sp x) (Fin.last 2)
def Zloc (b : Bool) (a : V 2) : ℝ := 32 * sph.param b a (Fin.last 2)

theorem cd_Z (b : Bool) : ContDiff ℝ ∞ (Zloc b) :=
  contDiff_const.mul ((contDiff_apply ..).comp (sph.contDiff_param ..))

theorem Z_stereo (b : Bool) (z : V 4) : Z (stereo b z) = Zloc b (sp (sp z)) := by
  rw [Z, dir_stereo, Zloc]

theorem bound_Z :
    ∃ A : ℝ, 0 < A ∧ ∀ b a, ‖a‖ ≤ 6 → ‖fderiv ℝ (Zloc b) a‖ ≤ A := by
  choose B h using fun b => (isCompact_closedBall 0 6).exists_bound_of_continuousOn
    ((cd_Z b).continuous_fderiv (by decide)).continuousOn
  obtain ⟨b', hb⟩ := Finite.exists_max B
  exact ⟨max 1 (B b'), zero_lt_one.trans_le (le_max_left ..),
    fun b a ha => (h b a (mem_closedBall_zero_iff.mpr ha)).trans ((hb b).trans (le_max_right ..))⟩

structure Bowl where
  q : V 4
  d : Bool
  G : ℝ
  T : ℝ
  M : ℝ
  κ : ℝ
  β : ℝ
  hM : 0 < M
  hκ : 0 < κ
  hβ : 0 < β

namespace Bowl
variable (B : Bowl)

def cost (T Y t : ℝ) := Y⁻¹ + (T - t) + (T - t)⁻¹

def total (Y t Z' : ℝ) : ℝ :=
  B.M * (√B.G - √Y) + (Z' - Z B.q) ^ 2 +
    B.κ * wt B.d t + B.β * cost B.T Y t

def H (x : V 4) := B.total (x 0) (t x) (Z x)

def zone : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 ∈ Ioc 0 B.G ∧ t x < B.T ∧ B.H x ≤ 1}

theorem loc (b : Bool) :
    B.H ∘ stereo b = fun z => B.total (z 0) (z 1) (Zloc b (sp (sp z))) := by
  ext z; rw [Function.comp_apply, H, t_stereo, stereo_zero, Z_stereo]

theorem pos_cost {Y t : ℝ} (hy : 0 < Y) (ht : t < T) : 0 < cost T Y t :=
  add_pos (add_pos (inv_pos.mpr hy) (sub_pos.mpr ht)) (inv_pos.mpr (sub_pos.mpr ht))

theorem caps (hx : x ∈ B.zone) :
    |Z x - Z B.q| ≤ 1 ∧ cost B.T (x 0) (t x) ≤ B.β⁻¹ := by
  obtain ⟨_, ⟨hy, hg⟩, ht, h⟩ := hx
  have hc := pos_cost hy ht
  unfold H total at h
  have he : (Z x - Z B.q) ^ 2 + B.β * cost B.T (x 0) (t x) ≤ 1 := by
    rarith [h, B.hM * (Real.sqrt_le_sqrt hg), B.hκ * (wt_pos B.d (t x))]
  constructor
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]; rarith [he, B.hβ * hc]
  · rw [← one_div, le_div_iff₀ B.hβ]; rarith [he, sq_nonneg (Z x - Z B.q)]

theorem shift (b : Bool) (hx : x ∈ B.zone) :
    belt b B.q ≤ belt b x + 1 / 32 := by
  have h := (B.caps hx).1
  unfold Z at h
  cases b <;> simp only [belt, sph.denom, sph.sign, Bool.false_eq_true, ↓reduceIte]
  · rarith [(abs_le.mp h).2]
  · rarith [(abs_le.mp h).1]

theorem safe (hz : stereo b z ∈ B.zone) :
    z 0 ∈ Ioc 0 B.G ∧ z 1 < B.T := ⟨hz.2.1, (t_stereo b z) ▸ hz.2.2.1⟩

theorem small (hb : 1 / 8 < belt b B.q) (hz : stereo b z ∈ B.zone) :
    ‖sp (sp z)‖ < 6 :=
  factor_upper (by rw [← belt_stereo b z]; rarith [hb, B.shift b hz])

theorem cd (b : Bool) (hy : 0 < z 0) (ht : z 1 < B.T) :
    ContDiffAt ℝ ∞ (B.H ∘ stereo b) z := by
  rw [B.loc]
  have hy' : ContDiffAt ℝ ∞ (fun w : V 4 => w 0) z := (contDiff_apply ..).contDiffAt
  have ht' : ContDiffAt ℝ ∞ (fun w : V 4 => w 1) z := (contDiff_apply ..).contDiffAt
  have hT : ContDiffAt ℝ ∞ (fun w : V 4 => B.T - w 1) z := contDiffAt_const.sub ht'
  have hZ := ((cd_Z b).comp (contDiff_sp.sp (n := 2))).contDiffAt (x := z)
  exact (((contDiffAt_const.mul (contDiffAt_const.sub (hy'.sqrt hy.ne'))).add
    ((hZ.sub contDiffAt_const).pow 2)).add
    (contDiffAt_const.mul ((contDiff_wt _).contDiffAt.comp z ht'))).add
    (contDiffAt_const.mul (((hy'.inv hy.ne').add hT).add (hT.inv (sub_pos.mpr ht).ne')))

theorem boxCompact {n : ℕ} {s : Set ℝ} {t : Set (V n)}
    (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact {x : V (n + 1) | x 0 ∈ s ∧ sp x ∈ t} := by
  have he : (fun p => tx p.1 p.2) '' (s ×ˢ t) = {x | x 0 ∈ s ∧ sp x ∈ t} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp.1, by rw [sp_tx]; exact hp.2⟩
    · exact fun hx => ⟨(x 0, sp x), hx, tx_sp x⟩
  rw [← he]
  exact (hs.prod ht).image (continuous_fst.tx continuous_snd)

theorem compact (hb : 1 / 8 < belt b B.q) : IsCompact (stereo b ⁻¹' B.zone) := by
  let S := {z : V 4 | z 0 ∈ Icc B.β B.G ∧ z 1 ∈ Icc (B.T - B.β⁻¹) (B.T - B.β) ∧ ‖sp (sp z)‖ ≤ 6}
  have hball : IsCompact {a : V 2 | ‖a‖ ≤ 6} :=
    by simpa [Metric.closedBall] using (isCompact_closedBall (0 : V 2) 6)
  have hc : IsCompact S := boxCompact isCompact_Icc (boxCompact isCompact_Icc hball)
  have hpos {z} (hz : z ∈ S) : 0 < z 0 ∧ z 1 < B.T :=
    ⟨B.hβ.trans_le hz.1.1, hz.2.1.2.trans_lt (sub_lt_self _ B.hβ)⟩
  have hcont : ContinuousOn (B.H ∘ stereo b) S := fun _ hz =>
    (B.cd b (hpos hz).1 (hpos hz).2).continuousAt.continuousWithinAt
  have he : stereo b ⁻¹' B.zone = S ∩ (B.H ∘ stereo b) ⁻¹' Iic 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨hy, hg⟩, ht⟩ := B.safe hz
      have ht' := sub_pos.mpr ht
      have h := (B.caps hz).2
      rw [stereo_zero, t_stereo, cost] at h
      have hy' := (inv_le_inv₀ hy B.hβ).mp (by rarith [h, ht', inv_pos.mpr ht'])
      have ht'' := (inv_le_inv₀ ht' B.hβ).mp (by rarith [h, ht', inv_pos.mpr hy])
      exact ⟨⟨⟨hy', hg⟩,
        ⟨by rarith [h, inv_pos.mpr ht', inv_pos.mpr hy], by rarith [ht'']⟩,
        (B.small hb hz).le⟩, hz.2.2.2⟩
    · exact fun hz => ⟨sp_stereo_ne_zero _ _, ⟨(hpos hz.1).1, hz.1.1.2⟩,
        (t_stereo b z).trans_lt (hpos hz.1).2, hz.2⟩
  rw [he]
  exact hc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic) inter_subset_left

theorem below (hx : x ∈ B.zone) (he : x 0 ≠ B.G) :
    ∀ᶠ y in 𝓝 x, B.H y < B.H x → y ∈ B.zone := by
  obtain ⟨hn, ⟨hy, hg⟩, ht, hl⟩ := hx
  filter_upwards [isOpen_domain.mem_nhds hn,
    (continuous_apply _).continuousAt (Ioc_mem_nhds hy (hg.lt_of_ne he)),
    (differentiableAt_t hn).continuousAt (gt_mem_nhds ht)] with y hy₀ hy₁ hy₂ hy₃
  exact ⟨hy₀, hy₁, hy₂, hy₃.le.trans hl⟩

def out (z : V 4) : ℝ := -B.M * (2 * √(z 0))⁻¹ - B.β * ((z 0)⁻¹) ^ 2
def up (z : V 4) : ℝ := B.κ * wt B.d (z 1) * rate B.d / 2 +
  B.β * (((B.T - z 1)⁻¹) ^ 2 - 1)
def side (b : Bool) (z : V 4) (v : V 2) : ℝ :=
  2 * (Z (stereo b z) - Z B.q) * fderiv ℝ (Zloc b) (sp (sp z)) v

theorem deriv (b : Bool) (hy : 0 < z 0) (ht : z 1 < B.T) (v : V 4) :
    fderiv ℝ (B.H ∘ stereo b) z v =
      B.out z * v 0 + B.up z * v 1 + B.side b z (sp (sp v)) := by
  rw [B.loc, out, up, side, Z_stereo]
  have hY := hasFDerivAt_apply (𝕜 := ℝ) 0 z
  have ht' := hasFDerivAt_apply (𝕜 := ℝ) 1 z
  have hi := (hasDerivAt_inv hy.ne').comp_hasFDerivAt z hY
  have hT := ht'.const_sub B.T
  have hi' := (hasDerivAt_inv (sub_pos.mpr ht).ne').comp_hasFDerivAt z hT
  have hs := ((hY.sqrt hy.ne').const_sub √B.G).const_mul B.M
  have hZ := ((cd_Z b).differentiable (by decide) (sp (sp z))).hasFDerivAt.comp z
    ((spCLM 2).hasFDerivAt.comp z (spCLM 3).hasFDerivAt)
  have hw := ((((hasDerivAt_id' (z 1)).const_mul (rate B.d)).div_const 2).exp).comp_hasFDerivAt z ht'
  have h := (((hs.add ((hZ.sub_const (Z B.q)).pow 2)).add (hw.const_mul B.κ)).add
    (((hi.add hT).add hi').const_mul B.β)).fderiv
  change fderiv ℝ (fun z => B.total (z 0) (z 1) (Zloc b (sp (sp z)))) z = _ at h
  rw [h]
  simp [wt, spCLM_apply, ← inv_pow]
  rarith

theorem temporal (hy : 0 < z 0) (hg : z 0 ≤ 1) :
    B.M * √(z 0) / 2 + B.β ≤ -(z 0) * B.out z ∧
    B.κ * wt B.d (z 1) / 2 - B.β ≤ B.up z := by
  have h : z 0 * (2 * √(z 0))⁻¹ = √(z 0) / 2 := by
    rw [← div_eq_mul_inv, div_eq_iff (by positivity)]
    rarith [Real.sq_sqrt hy.le]
  have h' : z 0 * ((z 0)⁻¹) ^ 2 = (z 0)⁻¹ := by rw [sq, mul_inv_cancel_left₀ hy.ne']
  have hi : 1 ≤ (z 0)⁻¹ := (one_le_inv₀ hy).mpr hg
  constructor
  · unfold out; rarith [h * B.M, h' * B.β, B.hβ * hi]
  · unfold up
    rarith [B.hκ * (wt_pos B.d (z 1)) * (rate_ge B.d), B.hβ * (sq_nonneg (B.T - z 1)⁻¹)]

theorem margin {A : ℝ} (hR : 0 < R) (hC : 0 < C) (hA : 0 < A)
    (hG : B.G ≤ 1) (hM : 4 * A * (R + C) < B.M) (hε : 4 * A * ε ≤ B.κ)
    (ha : ∀ b a, ‖a‖ ≤ 6 → ‖fderiv ℝ (Zloc b) a‖ ≤ A)
    (hb : 1 / 8 < belt b B.q) (hz : stereo b z ∈ B.zone)
    {m : Mat 4 4} (hm : ‖bsh m‖ ≤ C * z 0 + ε * wt B.d (z 1)) :
    CutMargin R m (B.H ∘ stereo b) z := by
  obtain ⟨⟨hy, hg⟩, ht⟩ := B.safe hz
  have hy1 := hg.trans hG
  obtain ⟨hout, hup⟩ := B.temporal hy hy1
  have hs := Real.sqrt_pos.mpr hy
  have hside (v : V 2) : |B.side b z v| ≤ 2 * A * ‖v‖ := by
    rw [side, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc 2 A]
    refine mul_le_mul (by rarith [(B.caps hz).1]) ?_ (abs_nonneg _) (by norm_num)
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (ha b _ (B.small hb hz).le) (norm_nonneg _))
  have hgrad : ‖angGrad (B.H ∘ stereo b) z‖ ≤ 2 * A := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * A)).mpr fun i => ?_
    have h1 : (1 : Fin 4) ≠ i.succ.succ := by fin_cases i <;> decide
    rw [angGrad, pd, B.deriv b hy ht, sp_single_succ, sp_single_succ]
    simpa [h1, Pi.norm_single] using hside (Pi.single i 1)
  refine ⟨B.cd b hy ht, ?_, ?_⟩
  · have he : pd 0 (B.H ∘ stereo b) z = B.out z := by
      rw [pd, B.deriv b hy ht]
      simp [sp_single_zero, side]
    rw [he]
    rarith [hR * hs * hgrad, hM * hs, hs * hA * hC, hout, B.hβ]
  · rw [B.deriv b hy ht, nvec_zero, nvec_one, nvec, sp_tx, sp_tx]
    have hy' : z 0 ≤ √(z 0) := (Real.le_sqrt hy.le hy.le).mpr (by rarith [hy * hy1])
    rarith [hR * hs * hgrad, hM * hs, hA * hC * hy', hout, hup, hA * hm,
      hε * (wt_pos B.d (z 1)), (abs_le.mp (hside (bsh m))).1]

end Bowl

theorem barrier (hR : 0 < R) (hC : 0 < C) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ d G T, G ≤ 1 → ∃ ε : ℝ, 0 < ε ∧
      ∀ q : V 4, sp q ≠ 0 → q 0 ∈ Ioc 0 G → t q < T → √G - √(q 0) ≤ Δ →
        Nonempty (Past q d G T C R ε) := by
  obtain ⟨A, hA, ha⟩ := bound_Z
  obtain ⟨M, hM⟩ := exists_gt (4 * A * (R + C))
  have hM' : 0 < M := (by positivity : 0 < 4 * A * (R + C)).trans hM
  refine ⟨(1 / 3) / M, by positivity, fun d G T hg => ?_⟩
  let κ := (1 / 3) / wt d T
  have hw := wt_pos d T
  have hκ : 0 < κ := by unfold κ; positivity
  let ε := κ / (4 * A)
  refine ⟨ε, by unfold ε; positivity, fun q hn hy ht hd => ?_⟩
  let β := (1 / 3) / Bowl.cost T (q 0) (t q)
  have hc := Bowl.pos_cost hy.1 ht
  have hβ : 0 < β := by unfold β; positivity
  have hε : 4 * A * ε ≤ κ := by rw [mul_comm, ← le_div_iff₀ (by positivity)]
  let B : Bowl := ⟨q, d, G, T, M, κ, β, hM', hκ, hβ⟩
  have hq : q ∈ B.zone := by
    refine ⟨hn, hy, ht, ?_⟩
    change M * (√G - √(q 0)) + (Z q - Z q) ^ 2 + κ * wt d (t q) + β * Bowl.cost T (q 0) (t q) ≤ 1
    have hκ' : κ * wt d T = 1 / 3 := div_mul_cancel₀ _ hw.ne'
    have hβ' : β * Bowl.cost T (q 0) (t q) = 1 / 3 := div_mul_cancel₀ _ hc.ne'
    rarith [(le_div_iff₀ hM').mp hd, hκ', hβ', hκ * (wt_mono d ht.le)]
  exact ⟨⟨B.zone, B.H, hq, fun hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩,
    fun b _ hx => B.shift b hx, B.compact,
    B.below, fun hb _ hz => B.margin hR hC hA hg hM hε ha hb hz,
    fun b _ hz => (B.cd b (B.safe hz).1.1 (B.safe hz).2).continuousAt.continuousWithinAt⟩⟩

/-! ## Vacuum and error locality -/

abbrev Field := V 4 → Mat 4 4

variable {k k' : ℕ} {h h' : Field}

variable {h₀ hg : Field} {e e' : ℝ}

theorem error_mono (he : PatchError k d h₀ h z e)
    (hk : k' ≤ k) (hle : e ≤ e') (hz : 0 < z 0) : PatchError k' d h₀ h z e' where
  jet := (cnorm_mono hk).trans (he.jet.trans hle)
  normal := (mul_le_mul_of_nonneg_left (cnorm_mono hk) (Real.sqrt_nonneg _)).trans
    (he.normal.trans hle)
  shift := (cnorm_mono hk).trans (he.shift.trans hle)
  normal_shift := (cnorm_mono hk).trans (he.normal_shift.trans hle)
  yy := (mul_le_mul_of_nonneg_left (cnorm_mono hk)
      (mul_nonneg hz.le (Real.sqrt_nonneg _))).trans (he.yy.trans hle)
  ya := (mul_le_mul_of_nonneg_left (cnorm_mono hk)
      (pow_nonneg (η_pos _).le _)).trans (he.ya.trans hle)
  aa := (cnorm_mono hk).trans (he.aa.trans hle)
  strong hd := (he.strong hd).trans hle

theorem cost_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v w : V 4 → E} (hz : 0 < z 0) (h : u =ᶠ[𝓝 z] v) :
    cnorm k (u - w) z = cnorm k (v - w) z := cnorm_congr hz (h.sub (EventuallyEq.refl ..))

theorem error_congr (hz : 0 < z 0) (he : PatchError k d h₀ h z e)
    (eq : h' =ᶠ[𝓝 z] h) : PatchError k d h₀ h' z e := by
  have es : Coord.schouten h' =ᶠ[𝓝 z] Coord.schouten h := by
    filter_upwards [eventually_eventually_nhds.mpr eq] with w ew
    unfold Coord.schouten
    rw [Coord.ricci_congr ew, Coord.scalar_congr ew, ew.self_of_nhds]
  have eyy : Syy h' =ᶠ[𝓝 z] Syy h := es.fun_comp fun m => m 0 0
  have eya : Sya h' =ᶠ[𝓝 z] Sya h := es.fun_comp fun m => sp (sp (m 0))
  have eaa : Saa h' =ᶠ[𝓝 z] Saa h := es.fun_comp σ
  exact {
    jet := by rw [cost_eq hz eq]; exact he.jet
    normal := by rw [cost_eq hz (eq.pd 0)]; exact he.normal
    shift := by rw [cost_eq hz (eq.fun_comp bsh)]; exact he.shift
    normal_shift := by rw [cost_eq hz ((eq.fun_comp bsh).pd 0)]; exact he.normal_shift
    yy := by rw [cost_eq hz eyy]; exact he.yy
    ya := by rw [cost_eq hz eya]; exact he.ya
    aa := by rw [cost_eq hz eaa]; exact he.aa
    strong := by rw [((eq.pd 0).pd 0).self_of_nhds]; exact he.strong
  }

variable {L M U T' : ℝ}

theorem ref_mono (hr : Ref k h₀ M T) (hk : k' ≤ k) : Ref k' h₀ M T where
  cd x hx hy ht := (hr.cd x hx hy ht).of_le (by exact_mod_cast hk)
  dn := hr.dn
  vacuum := hr.vacuum
  bounds := by
    obtain ⟨C, hc, h⟩ := hr.bounds
    refine ⟨C, hc, fun b z hy ht ha => ?_⟩
    have hb := h b z hy ht ha
    exact {hb with jet := (jnorm_mono hk).trans hb.jet}

theorem ref_vac (hr : Ref k h₀ M T) (hx : sp x ≠ 0) (hy : x 0 ∈ Ioo 0 M) (ht : t x < T) :
    StripVac k h₀ x := by
  have hn : ∀ᶠ x' in 𝓝 x, sp x' ≠ 0 ∧ x' 0 ∈ Ioo 0 M ∧ t x' < T := by
    filter_upwards [isOpen_domain.mem_nhds hx, (continuous_apply _).continuousAt
      (isOpen_Ioo.mem_nhds hy), (differentiableAt_t hx).continuousAt (gt_mem_nhds ht)]
      with w h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  exact ⟨hr.cd x hx ⟨hy.1.le, hy.2⟩ ht,
    hn.mono (fun w h => hr.dn w h.1 ⟨h.2.1.1.le, h.2.1.2⟩ h.2.2),
    hn.mono (fun w h => hr.vacuum w h.1 h.2.1 h.2.2)⟩

theorem ref_patch [CurvatureAPI] (hr : Ref k h₀ M T) (hk : 2 ≤ k) (hu : U ≤ T)
    (b : Bool) : RefPatch k (localMetric b h₀) M U where
  cd z hy ht _ := cd_localMetric (hr.cd _ (sp_stereo_ne_zero b z) hy
    ((t_stereo b z).trans_lt (ht.trans_le hu)))
  shape z hy ht _ := dn_iff_shape.mp (hr.dn _ (sp_stereo_ne_zero b z) hy
    ((t_stereo b z).trans_lt (ht.trans_le hu)))
  vacuum z hy ht _ := ((vac_iff hk hy.1).mp (ref_vac hr (sp_stereo_ne_zero b z) hy
    ((t_stereo b z).trans_lt (ht.trans_le hu)))).vacuum.self_of_nhds
  bounds := by
    obtain ⟨C, hc, h⟩ := hr.bounds
    exact ⟨C, hc, fun z hy ht => h b z hy (ht.trans_le hu)⟩

theorem gate_patch [CurvatureAPI] (hi : GateInput k d h₀ hg G T e)
    (hk : 2 ≤ k) (hG : 0 < G) (he : e ≤ e') (b : Bool) :
    GatePatch k d (localMetric b h₀) (localMetric b hg) G T e' where
  vac z hy ht _ := (vac_iff hk (hy.symm ▸ hG)).mp
    (hi.vac _ (sp_stereo_ne_zero b z) hy ((t_stereo b z).trans_lt ht))
  error z hy ht ha := (hi.error b z hy ht ha).trans
    (mul_le_mul_of_nonneg_right he (wt_pos _ _).le)

/-! ## Step formulation -/

structure Point (k : ℕ) (d : Bool) (h₀ h : Field) (e : ℝ) (x : V 4) : Prop where
  vac : StripVac (k + 5) h x
  error : ∀ b, 1 / 8 < belt b x → ∀ z, stereo b z = x →
    PatchError k d (localMetric b h₀) (localMetric b h) z (e * wt d (z 1))

theorem Point.move (hp : Point k d h₀ h e x) (hy : 0 < x 0) (hk : k' ≤ k) (he : e ≤ e')
    (eq : h' =ᶠ[𝓝 x] h) : Point k' d h₀ h' e' x where
  vac := vac_congr (vac_mono hp.vac (by omega)) eq
  error := by
    rintro b hb z rfl
    exact error_mono
      (error_congr hy (hp.error b hb z rfl) (localMetric_germ_iff.mpr eq)) hk
      (mul_le_mul_of_nonneg_right he (wt_pos _ _).le) hy

def slab (G L T : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 ∈ Ioc 0 G ∧ L ≤ x 0 ∧ t x < T}

structure Step (k : ℕ) (d : Bool) (h₀ hg h : Field) (G L T e : ℝ) : Prop where
  result (x : V 4) : x ∈ slab G L T → Point k d h₀ h e x
  agree (x : V 4) : sp x ≠ 0 → x 0 = G → t x < T → h =ᶠ[𝓝 x] hg

def CanStep (j k : ℕ) (h₀ : Field) (T G L : ℝ) : Prop :=
  ∀ (d : Bool) (U T' : ℝ), U ≤ T → T' < U → ∀ e : ℝ, 0 < e →
    ∃ δ : ℝ, 0 < δ ∧ ∀ hg, GateInput j d h₀ hg G U δ →
      ∃ h, Step k d h₀ hg h G L T' e

theorem self_step (hr : Ref (k + 5) h₀ M T) (hg : G < M) :
    Step k d h₀ h₀ h₀ G L T 0 where
  result x hx := by
    obtain ⟨hn, ⟨hy, hy'⟩, _, ht⟩ := hx
    refine ⟨ref_vac hr hn ⟨hy, hy'.trans_lt hg⟩ ht, fun _ _ _ _ => ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩ <;> simp [cnorm_zero_fun]
  agree _ _ _ _ := EventuallyEq.refl ..

/-! ## Patch team and gluing -/

/-- Two candidates in global coordinates, with coarse bounds,
gate and local uniqueness. -/
structure Crew (k : ℕ) (d : Bool) (h₀ hg : Field) (G T C R ε e : ℝ) where
  hk : 100 ≤ k
  hG : G ≤ 1
  g : Bool → Field
  good : Bool → V 4 → Prop
  S : Set (Mat 4 4)
  step : PatchStep S R
  candidate (b : Bool) : Candidate S R k d (localMetric b h₀) (localMetric b hg)
    (localMetric b (g b)) G T e (good b)
  mem (b : Bool) : ∀ z ∈ patch G T, localMetric b (g b) z ∈ S
  shift (b : Bool) : ∀ z ∈ patch G T,
    ‖bsh (localMetric b (g b) z)‖ ≤ C * z 0 + ε * wt d (z 1)

namespace Crew

variable (A : Crew k d h₀ hg G T C R ε e)
variable (P : Past q d G T C R ε)

theorem zone_good (hb : 1 / 8 < belt b q) :
    ∀ z, stereo b z ∈ P.zone → A.good b z := by
  refine P.induct hb (A.good b) (A.candidate b).isOpen ?_
  intro z hz ih
  have h := P.mem hb hz
  by_cases he : z 0 = G
  · exact ((A.candidate b).initial _ h he).1
  · exact (A.candidate b).propagate _ h (A.mem b _ h) _
      (P.margin hb hz (A.shift b _ h)) (ih he)

theorem zone_gate (hb : 1 / 8 < belt b q) (hx : x ∈ P.zone)
    (he : x 0 = G) : A.g b =ᶠ[𝓝 x] hg := by
  obtain ⟨z, rfl⟩ : ∃ z, stereo b z = x := ⟨_, stereo_toStereo (P.domain hb hx)⟩
  exact localMetric_germ_iff.mp ((A.candidate b).initial _ (P.mem hb hx) he).2

variable [CurvatureAPI]

theorem zone_vac (hb : 1 / 8 < belt b q) (hx : x ∈ P.zone) :
    StripVac (k + 5) (A.g b) x := by
  obtain ⟨z, rfl⟩ : ∃ z, stereo b z = x := ⟨_, stereo_toStereo (P.domain hb hx)⟩
  have h := P.mem hb hx
  exact (vac_iff (by omega) h.1.1).mpr ((A.candidate b).vac _ h (A.zone_good P hb _ hx))

theorem zone_compat {b' : Bool} (hb : 1 / 8 < belt b q) (hb' : 1 / 8 < belt b' q)
    (hx : x ∈ P.zone) : A.g b =ᶠ[𝓝 x] A.g b' := by
  obtain ⟨z, rfl⟩ : ∃ z, stereo b z = x := ⟨_, stereo_toStereo (P.domain hb hx)⟩
  let p (z : V 4) := localMetric b (A.g b) =ᶠ[𝓝 z] localMetric b (A.g b')
  refine localMetric_germ_iff.mp (P.induct hb p
    (isOpen_iff_mem_nhds.mpr fun _ h => eventually_eventually_nhds.mpr h) ?_ z hx)
  intro u hu ih
  have h := P.mem hb hu
  by_cases he : u 0 = G
  · exact localMetric_germ_iff.mpr
      ((A.zone_gate P hb hu he).trans (A.zone_gate P hb' hu he).symm)
  have hv (i) (hi : 1 / 8 < belt i q) : LocalVac 100 (localMetric b (A.g i)) u :=
    (vac_iff (by decide) h.1.1).mp
      (vac_mono (A.zone_vac P hi hu) (A.hk.trans (by omega)))
  exact A.step.unique ⟨h.1.1, h.1.2.trans A.hG⟩ (hv b hb) (hv b' hb') (A.mem b _ h)
    (P.margin hb hu (A.shift b _ h)) ((ih he).mono fun w hw hl => (hw hl).self_of_nhds)

include A in
theorem glue (hG : 0 < G) (hl : L ≤ G)
    (hp : ∀ x ∈ slab G L T, Nonempty (Past x d G T C R ε)) :
    ∃ h, Step k d h₀ hg h G L T e := by
  let s (b : Bool) := {x : V 4 | sp x ≠ 0 ∧ 1 / 8 < belt b x}
  have ho (b) : IsOpen (s b) :=
    isOpen_iff_mem_nhds.mpr fun _ hx =>
      inter_mem (isOpen_domain.mem_nhds hx.1)
        ((continuousAt_belt b hx.1) (lt_mem_nhds hx.2))
  have hc : slab G L T ⊆ ⋃ b, s b := by
    intro x hx
    obtain ⟨b, _, hb⟩ := exists_major hx.1
    exact mem_iUnion.mpr ⟨b, hx.1, lt_of_lt_of_le (by norm_num) hb⟩
  obtain ⟨h, hh⟩ := glue_germs_cover (f := A.g) ho hc (by
    intro x hx b b' hb hb'
    obtain ⟨P⟩ := hp x hx
    exact A.zone_compat P hb.2 hb'.2 P.target)
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    obtain ⟨P⟩ := hp x hx
    constructor
    · obtain ⟨b, hb⟩ := mem_iUnion.mp (hc hx)
      exact vac_congr (A.zone_vac P hb.2 P.target) (hh x hx b hb)
    · rintro b hb z rfl
      have hz := P.mem hb P.target
      exact error_congr hz.1.1
        ((A.candidate b).error z hz (A.zone_good P hb z P.target))
        (localMetric_germ_iff.mpr (hh _ hx b ⟨hx.1, hb⟩))
  · intro x hn he ht
    have hx : x ∈ slab G L T := ⟨hn, ⟨hG.trans_eq he.symm, he.le⟩, hl.trans he.ge, ht⟩
    obtain ⟨P⟩ := hp x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hc hx)
    exact (hh x hx b hb).trans (A.zone_gate P hb.2 P.target he)

end Crew

/-! ## One uniform step -/

/-- Compact containment with room, and a coarse shift bound.
This is all we need to choose step sizes. -/
structure Anchor (h₀ : Field) (M T : ℝ) where
  S : Set (Mat 4 4)
  compact : IsCompact S
  positive : ∀ m ∈ S, 0 < (σ m).det ∧ 0 < f m
  room : ℝ
  room_pos : 0 < room
  C : ℝ
  C_pos : 0 < C
  bounds (b : Bool) (z : V 4) :
    z 0 ∈ Ioo 0 M → z 0 ≤ 1 → z 1 < T → ‖sp (sp z)‖ < 8 →
      ‖bsh (localMetric b h₀ z)‖ ≤ C * z 0 ∧
      ∀ m, ‖m - localMetric b h₀ z‖ ≤ room → m ∈ S

theorem short_step [PatchAPI] [CurvatureAPI] (A : Anchor h₀ M T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ {G L : ℝ}, 0 < G → G ≤ 1 → G < M → L ≤ G → √G - √L ≤ Δ →
      ∀ k, 100 ≤ k → Ref (k + 100) h₀ M T → CanStep (k + 100) k h₀ T G L := by
  obtain ⟨R, hR, hs⟩ := PatchAPI.speed A.compact A.positive
  obtain ⟨Δ, hΔ, hbar⟩ := barrier hR A.C_pos
  refine ⟨Δ, hΔ, ?_⟩
  intro G L hG hg hm hl hdist k hk hr d U T' hu ht e he
  obtain ⟨ε, hε, hpast⟩ := hbar d G T' hg
  let e' := min (min e ε) (A.room / wt d T')
  have he' : 0 < e' := lt_min (lt_min he hε) (div_pos A.room_pos (wt_pos ..))
  have hk' : 2 ≤ k + 100 := by omega
  choose δ hδ hc using fun b => hs.candidate d hk hG hg hm ht he' (ref_patch hr hk' hu b)
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min δ
  refine ⟨δ b₀, hδ _, fun gate hi => ?_⟩
  choose K good hK using fun b => hc b _ (gate_patch hi hk' hG (hb₀ b) b)
  have bound (b : Bool) (z) (hz : z ∈ patch G T') := A.bounds b z
    ⟨hz.1.1, hz.1.2.trans_lt hm⟩ (hz.1.2.trans hg)
    ((hz.2.1.trans ht).trans_le hu) (hz.2.2.trans (by norm_num))
  let crew : Crew k d h₀ gate G T' A.C R ε e' :=
    { hk, hG := hg, g := fun b => pushMetric b (K b), good, S := A.S, step := hs
      candidate := by simpa only [local_push] using hK
      mem := by
        intro b z hz
        rw [local_push]
        apply (bound b z hz).2
        exact ((hK b).close z hz).trans
          ((mul_le_mul_of_nonneg_left (wt_mono d hz.2.1.le) he'.le).trans
            ((le_div_iff₀ (wt_pos ..)).mp (min_le_right ..)))
      shift := by
        intro b z hz
        rw [local_push, add_comm]
        have hε' : e' ≤ ε := min_le_of_left_le (min_le_right ..)
        exact (norm_le_norm_sub_add _ _).trans (add_le_add
          (((hK b).shift z hz).trans (mul_le_mul_of_nonneg_right hε' (wt_pos ..).le))
          (bound b z hz).1) }
  obtain ⟨h, step⟩ := crew.glue hG hl (by
    rintro x ⟨hn, hy, hL, ht'⟩
    exact hpast x hn hy ht' ((sub_le_sub_left (Real.sqrt_le_sqrt hL) _).trans hdist))
  exact ⟨h, fun x hx => (step.result x hx).move hx.2.1.1 le_rfl
    (min_le_of_left_le (min_le_left ..)) (EventuallyEq.refl ..), step.agree⟩

/-! ## Layering steps -/

theorem restart (hr : Ref k h₀ M T) (hu : U ≤ T)
    (hL : 0 < L) (hG : L ≤ G) (hm : L < M) (d : Bool) (he : 0 < e) (hε : 0 < ε) :
    ∃ e' : ℝ, 0 < e' ∧ e' ≤ e ∧ ∀ hg h,
      Step k d h₀ hg h G L U e' → GateInput k d h₀ h L U ε := by
  obtain ⟨C, hC, hcmp⟩ := estimate_from_major k 8
  let a := unzoomFee k L L
  have ha : 0 < a := unzoomFee_pos ..
  let e' := min e (ε / (C * a))
  refine ⟨e', lt_min he (by positivity), min_le_left .., fun hg h step => ?_⟩
  have top (x : V 4) (hn : sp x ≠ 0) (hy : x 0 = L) (ht : t x < U) :=
    step.result x ⟨hn, ⟨hL.trans_eq hy.symm, hy.le.trans hG⟩, hy.ge, ht⟩
  have hk : k ≤ k + 5 := by omega
  refine ⟨fun x hn hy ht => vac_mono (top x hn hy ht).vac hk, ?_⟩
  intro b z hy ht hang
  obtain ⟨b', w, eq, hyw, htw, hbelt, hw⟩ := hcmp b z hang.le
  have hw0 := hyw.trans hy
  have hb : 1 / 8 < belt b' (stereo b z) := by
    rw [← eq, belt_stereo]; exact (by norm_num : (1 : ℝ) / 8 < 1).trans_le hbelt
  have ht' := (t_stereo b z).trans_lt ht
  have p := top _ (sp_stereo_ne_zero b z) hy ht'
  have cd := (vac_mono p.vac hk).cd.sub (hr.cd _ (sp_stereo_ne_zero b z)
    (show z 0 ∈ Ico 0 M by rw [hy]; exact ⟨hL.le, hm⟩) (ht'.trans_le hu))
  have cd' : ContDiffAt ℝ k (localMetric b' (h - h₀)) w := cd_localMetric (by rwa [eq])
  have bound : jnorm k (localMetric b' (h - h₀)) w ≤ a * (e' * wt d (z 1)) := by
    refine (jnorm_le_cnorm hL ⟨hw0.ge, hw0.le⟩ cd').trans ?_
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [localMetric_sub, ← htw]
    exact (p.error b' hb w eq).jet
  rw [← localMetric_sub]
  have hsmall : e' * (C * a) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  exact ((hw cd).trans (mul_le_mul_of_nonneg_left bound hC.le)).trans (by
    rarith [hsmall * (wt_pos d (z 1))])

variable {j : ℕ} {Y : ℝ}

theorem CanStep.trans (s₁ : CanStep j k' h₀ T G Y) (s₂ : CanStep k' k h₀ T Y L)
    (hk : k ≤ k') (hr : Ref k' h₀ M T)
    (hy : 0 < Y) (hG : Y ≤ G) (hm : Y < M) :
    CanStep j k h₀ T G L := by
  intro d U T' hu ht e he
  obtain ⟨V', hv, hv'⟩ := exists_between ht
  obtain ⟨ε, hε, q₂⟩ := s₂ d V' T' (hv'.le.trans hu) hv e he
  obtain ⟨e', he', hle, hrst⟩ := restart hr (hv'.le.trans hu) hy hG hm d he hε
  obtain ⟨δ, hδ, q₁⟩ := s₁ d U V' hu hv' e' he'
  refine ⟨δ, hδ, fun hg hi => ?_⟩
  obtain ⟨h₁, t₁⟩ := q₁ hg hi
  obtain ⟨h₂, t₂⟩ := q₂ h₁ (hrst _ _ t₁)
  let h (x : V 4) := if x 0 < Y then h₂ x else h₁ x
  have near (x : V 4) (hn : sp x ≠ 0) (hY : Y ≤ x 0) (ht : t x < T') : h =ᶠ[𝓝 x] h₁ := by
    rcases hY.lt_or_eq with hY | hY
    · filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds hY)]
        with x hx using ite_eq_right (show ¬x 0 < Y from not_lt_of_ge (le_of_lt hx))
    · filter_upwards [t₂.agree x hn hY.symm ht] with x hx
      simp [h, hx]
  refine ⟨h, ?_, fun x hn hg ht => (near x hn (hG.trans hg.ge) ht).trans
    (t₁.agree x hn hg (ht.trans hv))⟩
  rintro x ⟨hn, hg, hl, ht⟩
  rcases lt_or_ge (x 0) Y with hY | hY
  · refine (t₂.result x ⟨hn, ⟨hg.1, hY.le⟩, hl, ht⟩).move hg.1 le_rfl le_rfl ?_
    filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds hY)]
      with x hx using ite_eq_left hx
  · exact (t₁.result x ⟨hn, hg, hY, ht.trans hv⟩).move hg.1 hk hle (near x hn hY ht)

section

variable [PatchAPI] [CurvatureAPI]

theorem small_step (A : Anchor h₀ M T) (hm : 0 < M)
    (hk : 100 ≤ k) (hr : Ref (k + 100) h₀ M T) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), CanStep (k + 100) k h₀ T G 0 := by
  obtain ⟨Δ, hΔ, s⟩ := short_step A
  have hd : ∀ᶠ G in 𝓝 (0 : ℝ), √G < Δ :=
    Real.continuous_sqrt.continuousAt.eventually (gt_mem_nhds (by simpa using hΔ))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hd,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hm),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with G hg hd hm h1
  exact s hg (le_of_lt h1) hm (le_of_lt hg) (by simpa using hd.le) _ hk hr

theorem large_step (A : Anchor h₀ M T) (hk : 100 ≤ k)
    (hr : ∀ k', Ref k' h₀ M T) (hG : 0 < G) (hg : G ≤ 1) (hm : G < M) :
    ∃ j, k ≤ j ∧ CanStep j k h₀ T G 0 := by
  obtain ⟨Δ, hΔ, s⟩ := short_step A
  obtain ⟨n, hn⟩ := exists_nat_gt (√G / Δ)
  rw [div_lt_iff₀ hΔ] at hn
  induction n generalizing G with
  | zero => simp at hn; exact (hn.not_ge (Real.sqrt_nonneg _)).elim
  | succ n ih =>
    rcases le_or_gt √G Δ with h | h
    · exact ⟨_, Nat.le_add_right k 100, s hG hg hm hG.le (by simpa) _ hk (hr _)⟩
    let Y := (√G - Δ) ^ 2
    have hy : 0 < Y := pow_pos (sub_pos.mpr h) _
    have hs : √Y = √G - Δ := Real.sqrt_sq (sub_nonneg.mpr h.le)
    have hYG : Y ≤ G := (Real.sqrt_le_sqrt_iff hG.le).mp (by rw [hs]; rarith [hΔ])
    push_cast at hn
    obtain ⟨j, hj, t⟩ := ih hy (hYG.trans hg) (hYG.trans_lt hm) (by rw [hs]; rarith [hn])
    exact ⟨j + 100, hj.trans (Nat.le_add_right ..),
      (s hG hg hm hYG (by rw [hs]; rarith) j (hk.trans hj) (hr _)).trans
        t hj (hr j) hy hYG (hYG.trans_lt hm)⟩

end

end

/-!
# Far strip bounds

Consolidate uniform estimates on the strip and deduce the hypotheses
for attaching the sky (CLK W3). We also prepare the local transport RHS
estimates for sharpening the trace on radial-reference backgrounds.
-/

section

variable {b d : Bool} {k : ℕ} {z : V 4} {C D e : ℝ} {K K₀ : Field}

/-- Principal bounds, plus a lower price `L` for shift and roundness error. -/
structure Control (k : ℕ) (d : Bool) (K : Field) (z : V 4) (C L : ℝ) : Prop where
  jet : cnorm k K z ≤ C
  normal : √(z 0) * cnorm k (pd 0 K) z ≤ C
  shift : cnorm k (bsh ∘ K) z ≤ L
  normal_shift : ‖pd 0 (bsh ∘ K) z‖ ≤ C
  aa : cnorm k (Saa K) z ≤ C
  round : ‖σ (K z) - sph.factor (sp (sp z)) ^ 2 • (1 : Mat 2 2)‖ ≤ L
  strong : d = true → √(z 0) * ‖pd 0 (pd 0 K) z‖ ≤ C

/-! ## Regularity -/

variable {r : ℕ∞ω}

theorem cd_sigma : ContDiff ℝ r σ := by
  unfold σ
  exact contDiff_matrix.mpr fun i j => (entryL i.succ.succ j.succ.succ).contDiff

theorem cd_f : ContDiff ℝ r f := (entryL (0 : Fin 4) (1 : Fin 4)).contDiff

theorem cd_b {m : Mat 4 4} (hm : (σ m).det ≠ 0) : ContDiffAt ℝ r bsh m :=
  ((cd_sigma.contDiffAt.matrix_inv hm).matrix_mulVec
    (contDiffAt_pi.mpr fun i => (entryL 1 i.succ.succ).contDiff.contDiffAt)).neg

section
variable (v : LocalVac (k + 5) K z)
include v

theorem det_ne : (σ (K z)).det ≠ 0 := v.shape.self_of_nhds.posDef.det_ne

theorem cd_K : ContDiffAt ℝ k K z := v.cd.of_le (by exact_mod_cast Nat.le_add_right k 5)

theorem cd_KY : ContDiffAt ℝ k (pd 0 K) z :=
  v.cd.pd _ (by exact_mod_cast (by omega : k + 1 ≤ k + 5))

theorem cd_shift : ContDiffAt ℝ k (bsh ∘ K) z :=
  (cd_b (det_ne v)).comp z (cd_K v)

theorem cd_aa_higher : ContDiffAt ℝ (k + 1) (Saa K) z := by
  have hm : Coord.IsMetricAt (k + 5 : ℕ) K z :=
    ⟨v.cd, v.shape.mono fun _ h => h.isSymm, v.shape.self_of_nhds.lorentz.det_ne⟩
  exact cd_sigma.contDiffAt.comp z (hm.schouten_contDiffAt
    (by exact_mod_cast (by omega : k + 1 + 2 ≤ k + 5)))

theorem cd_aa : ContDiffAt ℝ k (Saa K) z := (cd_aa_higher v).of_le (le_self_add ..)

end

theorem entry_le {n : ℕ} (m : Mat n n) (i j) : ‖m i j‖ ≤ ‖m‖ :=
  (norm_le_pi_norm (m i) j).trans (norm_le_pi_norm m i)

theorem sigma_le (m : Mat 4 4) : ‖σ m‖ ≤ ‖m‖ := by
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg m)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg m)).mpr fun j => entry_le m i.succ.succ j.succ.succ

variable {L L' : ℝ}

theorem Control.transport (h : Control k true K₀ z C L)
    (hy : 0 < z 0) (v₀ : LocalVac (k + 5) K₀ z) (v : LocalVac (k + 5) K z)
    (err : PatchError k d K₀ K z e)
    (hD : e + C ≤ D) (hL : e + L ≤ L') :
    Control k d K z D L' where
  jet := (cnorm_le_sub_add hy (cd_K v) (cd_K v₀)).trans
    ((add_le_add err.jet h.jet).trans hD)
  normal := by
    refine (mul_le_mul_of_nonneg_left (cnorm_le_sub_add hy (cd_KY v) (cd_KY v₀))
      (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add err.normal h.normal).trans hD
  shift := (cnorm_le_sub_add hy (cd_shift v) (cd_shift v₀)).trans
    ((add_le_add err.shift h.shift).trans hL)
  normal_shift := (norm_le_norm_sub_add _ _).trans
    ((add_le_add ((norm_le_cnorm _ _ hy).trans err.normal_shift) h.normal_shift).trans hD)
  aa := (cnorm_le_sub_add hy (cd_aa v) (cd_aa v₀)).trans
    ((add_le_add err.aa h.aa).trans hD)
  round := by
    rw [← sub_add_sub_cancel (σ (K z)) (σ (K₀ z))]
    exact (norm_add_le _ _).trans
      ((add_le_add ((sigma_le _).trans ((norm_le_cnorm _ _ hy).trans err.jet)) h.round).trans hL)
  strong hd := by
    refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (pd 0 (pd 0 K₀) z))
      (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add (err.strong hd) (h.strong rfl)).trans hD

/-! ## Returning to coordinate derivatives -/

theorem tangential {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} (hy : 0 < z 0) (hu : ContDiffAt ℝ k u z) :
    jnorm k (u ∘ tx (z 0)) (sp z) ≤ cnorm k u z := by
  let i := (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 3))
  have hi : ‖i‖ ≤ 1 := i.opNorm_le_bound zero_le_one fun v => by
    change ‖tx 0 v‖ ≤ _
    rw [norm_tx, norm_zero, max_eq_right (norm_nonneg v), one_mul]
  let a : V 4 := tx (Y2s (z 0)) 0
  have he (v) : a + i v = tx (Y2s (z 0)) v := by
    change tx _ _ + tx 0 v = _
    rw [← tx_add, add_zero, zero_add]
  have h : a + i (sp z) = toLog z := he _
  let w (p) := (u ∘ fromLog) (a + p)
  have hw : ContDiffAt ℝ k w (i (sp z)) :=
    (show ContDiffAt ℝ k (u ∘ fromLog) (a + i (sp z)) from
      h.symm ▸ cd_fromLog hy hu).comp _ (contDiffAt_const.add contDiffAt_id)
  have he' : u ∘ tx (z 0) = fun v => w (i v) := by
    funext v
    unfold w
    rw [Function.comp_apply, Function.comp_apply, he, fromLog, sp_tx]
    change _ = u (tx (s2Y (Y2s (z 0))) v)
    rw [s2Y_Y2s hy]
  rw [he']
  refine (jnorm_comp_clm i hw).trans ?_
  unfold w
  rw [max_eq_left hi, one_pow, one_mul, jnorm_comp_add_left, h]
  exact le_rfl

theorem Control.second (h : Control k d K z C L) (v : LocalVac (k + 5) K z)
    (hk : 2 ≤ k) (hd : d = true) (hy : z 0 ∈ Ioc 0 1) :
    √(z 0) * ‖fderiv ℝ (fderiv ℝ K) z‖ ≤ 16 * C := by
  have hs := Real.sqrt_pos.mpr hy.1
  have hc : ContDiffAt ℝ 2 K z := (cd_K v).of_le (by exact_mod_cast hk)
  have he (i : Fin 3) (j : Fin 4) : ‖pd i.succ (pd j K) z‖ ≤ cnorm 1 (pd j K) z :=
    (norm_le_cnorm _ _ hy.1).trans
      (cnorm_pd_succ (k := 0) hy.1 (hc.pd j (by norm_num)) i)
  have hm (i : Fin 3) : √(z 0) * ‖pd i.succ (pd 0 K) z‖ ≤ C :=
    (mul_le_mul_of_nonneg_left ((he i 0).trans (cnorm_mono (by omega : 1 ≤ k))) hs.le).trans
      h.normal
  have hp (i j : Fin 4) : √(z 0) * ‖pd i (pd j K) z‖ ≤ C := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact h.strong hd
    · rw [pd_comm hc]; apply hm
    · apply hm
    · rename_i i j
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hy.2)).trans ?_
      exact (he i _).trans ((cnorm_pd_succ hy.1 (hc.of_le (by norm_num)) j).trans
        ((cnorm_mono hk).trans h.jet))
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← le_div_iff₀' hs, mul_div_assoc]
  have e : (Fintype.card (Fin 4) : ℝ) ^ (1 + 1 : ℕ) = 16 := by norm_num
  rw [← e]
  refine norm_iteratedFDeriv_le_of_pds (hc.of_le (by norm_num)) ?_
  rintro (_|⟨i, _|⟨j, _|_⟩⟩) hl <;> simp at hl
  exact (le_div_iff₀' hs).mpr (hp i j)

theorem Control.sky (h : Control k d K z C L) (v : LocalVac (k + 5) K z)
    (hy : 0 < z 0) (hL : L ≤ C * (√(z 0) + Real.exp (z 1 / 2)))
    (hd : C⁻¹ ≤ (σ (K z)).det) (hf : C⁻¹ ≤ f (K z)) :
    SkyEstAt k K z C where
  jet := (tangential hy (cd_K v)).trans h.jet
  normal := (mul_le_mul_of_nonneg_left (norm_le_cnorm _ _ hy) (Real.sqrt_nonneg _)).trans h.normal
  shift := ((tangential hy (cd_shift v)).trans h.shift).trans hL
  normal_shift := h.normal_shift
  det := hd
  lapse := hf
  round := h.round.trans hL

theorem Control.lie [TransportAPI] (C : ℝ) (hC : 0 ≤ C) (u w : V 2) :
    ∃ B : ℝ, ∀ {k d K z L}, Control k d K z C L → LocalVac (k + 5) K z →
      100 ≤ k → z 0 ∈ Ioc 0 1 → |lie K z u w| ≤ B * √(z 0) := by
  let g : Mat 2 2 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun m => bil m u w
        map_add' := fun _ _ => add_bil ..
        map_smul' := fun _ _ => smul_bil .. }
  refine ⟨‖g‖ * C + 2 * C * (‖g‖ * C), ?_⟩
  intro k d K z L h v hk hy
  rw [TransportAPI.lie_eq hy.1 (local_mono v (by omega)), abs_mul, abs_of_pos hy.1]
  change _ * |g _ - _ * g _| ≤ _
  have hs := Real.sqrt_pos.mpr hy.1
  have ha : |g (Saa K z)| ≤ ‖g‖ * C := (g.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_le_cnorm _ _ hy.1).trans h.aa) (norm_nonneg _))
  have hf : |f (K z)| ≤ C :=
    (entry_le _ _ _).trans ((norm_le_cnorm _ _ hy.1).trans h.jet)
  have he : |2 * f (K z) * g (Saa K z)| ≤ 2 * C * (‖g‖ * C) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hn : |g (σ (pd 0 K z))| ≤ ‖g‖ * cnorm k (pd 0 K) z :=
    (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((sigma_le _).trans (norm_le_cnorm _ _ hy.1)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hn he)) hy.1.le).trans ?_
  conv_lhs => lhs; rw [← Real.sq_sqrt hy.1.le]
  rarith [hs * (norm_nonneg g) * h.normal,
    hs * (Real.sqrt_le_one.mpr hy.2) * hC * hC * (norm_nonneg g)]

/-! ## Global estimates from a prepared reference -/

structure Prepared (k : ℕ) (h₀ : Field) (M T : ℝ) extends Anchor h₀ M T where
  order : 100 ≤ k
  ref : Ref (k + 5) h₀ M T
  det : ∀ m ∈ S, C⁻¹ ≤ (σ m).det
  lapse : ∀ m ∈ S, C⁻¹ ≤ f m
  control : ∀ b (z : V 4), z 0 ∈ Ioo 0 M → z 0 ≤ 1 → z 1 < T → ‖sp (sp z)‖ < 8 →
    Control k true (localMetric b h₀) z C (C * z 0)

variable {G M T U : ℝ} {h₀ hg h : Field}

namespace Prepared

variable (A : Prepared k h₀ M T)

/-- A step covering the strip, with our smallness and range conditions. -/
structure Done (A : Prepared k h₀ M T) (d : Bool) (G U e : ℝ) (hg h : Field) : Prop
    extends Step k d h₀ hg h G 0 U e where
  top : U ≤ T
  pos : 0 < G
  unit : G ≤ 1
  lt : G < M
  nonneg : 0 ≤ e
  small : ∀ t < U, e * wt d t ≤ min (min 1 A.room) (Real.exp (t / 2))

theorem small (d : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ≤ δ, ∀ t < T,
      e * wt d t ≤ min (min 1 A.room) (Real.exp (t / 2)) := by
  let a := rate d - 1
  have ha : 0 ≤ a := sub_nonneg.mpr (rate_ge d)
  let D := min 1 A.room / wt d T
  let E := (Real.exp (a * T / 2))⁻¹
  have hD : 0 < D := div_pos (lt_min zero_lt_one A.room_pos) (wt_pos ..)
  have hE : 0 < E := inv_pos.mpr (Real.exp_pos _)
  refine ⟨min D E, lt_min hD hE, fun e he t ht => ?_⟩
  refine le_min ((mul_le_mul (le_min_iff.mp he).1 (wt_mono d ht.le)
    (wt_pos ..).le hD.le).trans (div_mul_cancel₀ _ (wt_pos d T).ne').le) ?_
  refine (mul_le_mul_of_nonneg_right (le_min_iff.mp he).2 (wt_pos d t).le).trans ?_
  unfold E wt
  rw [← Real.exp_neg, ← Real.exp_add]
  unfold a at *
  exact Real.exp_le_exp.mpr (by rarith [ha * ht])

variable {A : Prepared k h₀ M T}

namespace Done

variable (s : A.Done d G U e hg h)
include s

theorem sqr (hy : z 0 ∈ Ioc 0 G) :
    z 0 ∈ Ioc 0 1 := ⟨hy.1, hy.2.trans s.unit⟩

theorem point (b : Bool) (hy : z 0 ∈ Ioc 0 G) (ht : z 1 < U) :
    Point k d h₀ h e (stereo b z) :=
  s.result _ ⟨sp_stereo_ne_zero _ _, hy, hy.1.le, (t_stereo b z).trans_lt ht⟩

section

variable [CurvatureAPI]

theorem vac0 (b : Bool) (hy : z 0 ∈ Ioc 0 G) (ht : z 1 < U) :
    LocalVac (k + 5) (localMetric b h₀) z :=
  (vac_iff (by omega) hy.1).mp (ref_vac A.ref (sp_stereo_ne_zero _ _)
    ⟨hy.1, hy.2.trans_lt s.lt⟩ ((t_stereo b z).trans_lt (ht.trans_le s.top)))

theorem vac (b : Bool) (hy : z 0 ∈ Ioc 0 G) (ht : z 1 < U) :
    LocalVac (k + 5) (localMetric b h) z :=
  (vac_iff (by omega) hy.1).mp (s.point b hy ht).vac

end

section
variable (b : Bool) (hy : z 0 ∈ Ioc 0 G) (ht : z 1 < U) (ha : 1 / 8 < sph.factor (sp (sp z)))
include hy ht ha

theorem error :
    PatchError k d (localMetric b h₀) (localMetric b h) z (e * wt d (z 1)) :=
  (s.point b hy ht).error b (by rwa [belt_stereo]) z rfl

theorem control0 :
    Control k true (localMetric b h₀) z A.C (A.C * z 0) :=
  A.control _ _ ⟨hy.1, hy.2.trans_lt s.lt⟩ (s.sqr hy).2 (ht.trans_le s.top)
    ((factor_upper (by rarith [ha])).trans (by norm_num))

theorem room : ∀ m, ‖m - localMetric b h₀ z‖ ≤ A.room → m ∈ A.S :=
  (A.bounds b z ⟨hy.1, hy.2.trans_lt s.lt⟩ (s.sqr hy).2 (ht.trans_le s.top)
    ((factor_upper (by rarith [ha])).trans (by norm_num))).2

theorem mem0 : localMetric b h₀ z ∈ A.S :=
  s.room b hy ht ha _ (by simpa using A.room_pos.le)

theorem mem : localMetric b h z ∈ A.S :=
  s.room b hy ht ha _
    (((norm_le_cnorm _ _ hy.1).trans (s.error b hy ht ha).jet).trans
      ((s.small _ ht).trans ((min_le_left ..).trans (min_le_right ..))))

theorem control [CurvatureAPI] :
    Control k d (localMetric b h) z (1 + A.C) (e * wt d (z 1) + A.C * z 0) :=
  (s.control0 b hy ht ha).transport hy.1 (s.vac0 b hy ht) (s.vac b hy ht) (s.error b hy ht ha)
    (add_le_add_left ((s.small _ ht).trans ((min_le_left ..).trans (min_le_left ..))) _) le_rfl

end

theorem sky [CurvatureAPI] [TransportAPI] :
    SkyEst k h G U (1 + A.C) where
  G_pos := s.pos
  C_pos := add_pos zero_lt_one A.C_pos
  dn x hx hy ht := (s.result x ⟨hx, ⟨hy.1, hy.2.le⟩, hy.1.le, ht⟩).vac.dn.self_of_nhds
  cd x hx hy ht := (vac_mono (s.result x ⟨hx, ⟨hy.1, hy.2.le⟩, hy.1.le, ht⟩).vac (by omega)).cd
  bounds b z hy ht ha := by
    have ha' : 1 / 8 < sph.factor (sp (sp z)) := by rarith [factor_lower ha]
    have hy' : z 0 ∈ Ioc 0 G := ⟨hy.1, hy.2.le⟩
    have hs : z 0 ≤ √(z 0) :=
      (Real.le_sqrt hy.1.le hy.1.le).mpr (by rarith [hy.1 * (s.sqr hy').2])
    have he : e * wt d (z 1) ≤ Real.exp (z 1 / 2) := (s.small _ ht).trans (min_le_right ..)
    have hc : (1 + A.C)⁻¹ ≤ A.C⁻¹ := inv_anti₀ A.C_pos (by rarith)
    exact (s.control b hy' ht ha').sky (s.vac b hy' ht) hy.1
      (by rarith [he, A.C_pos * hs, A.C_pos * (Real.exp_pos (z 1 / 2)), hy.1, hs])
      (hc.trans (A.det _ (s.mem b hy' ht ha'))) (hc.trans (A.lapse _ (s.mem b hy' ht ha')))
  tendsto_lie b t a ht ha u w := by
    obtain ⟨B, hB⟩ := Control.lie (1 + A.C) (by rarith [A.C_pos]) u w
    have ht' : Tendsto (fun Y : ℝ => B * √Y) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun Y : ℝ => B * √Y) (𝓝 0) (𝓝 (B * √0)) :=
        tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0)
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using ht
    refine squeeze_zero_norm' ?_ ht'
    filter_upwards [Ioc_mem_nhdsGT s.pos] with Y hy
    have ha' : 1 / 8 < sph.factor (sp (sp (tx Y (tx t a)))) := by
      rw [sp_tx, sp_tx]; rarith [factor_lower ha]
    exact hB (s.control b hy ht ha') (s.vac b hy ht) A.order (s.sqr hy)

/-- All that remains to obtain the output is the trace estimate. -/
theorem finish [CurvatureAPI] [TransportAPI] {ε : ℝ} (he : e ≤ ε)
    (htr : ∀ b, RadialTrace (localMetric b h₀) G U →
      ∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < U → ‖sp (sp z)‖ < 2 →
        cnorm k (trS (localMetric b h) - trS (localMetric b h₀)) z ≤
          ε * wt d (z 1) * √(z 0)) :
    FarOutput k d h₀ hg h G U ε (16 * (1 + A.C)) where
  vac x hx hy ht := (s.result x ⟨hx, hy, hy.1.le, ht⟩).vac
  agree := s.agree
  error b z hy ht ha := (error_mono (s.error b hy ht (by rarith [factor_lower ha])) le_rfl
    (mul_le_mul_of_nonneg_right he (wt_pos ..).le) hy.1).toFarError
  trace := htr
  sky := s.sky.mono le_rfl s.pos le_rfl le_rfl (by rarith [A.C_pos])
  strong hd b z hy ht ha := (s.control b hy ht (by rarith [factor_lower ha])).second
    (s.vac b hy ht) ((by decide : 2 ≤ 100).trans A.order) hd (s.sqr hy)

end Done

end Prepared

/-! ## Transport of the trace -/

abbrev PairIn := Mat 4 4 × Mat 2 2
def pair (K : Field) (z : V 4) : PairIn := (K z, Saa K z)
def raised (x : PairIn) := (σ x.1)⁻¹ * x.2
def trace (x : PairIn) := (raised x).trace
def source (x : PairIn) := f x.1 * (raised x ^ 2).trace

theorem cd_raised {x : PairIn} (hx : (σ x.1).det ≠ 0) :
    ContDiffAt ℝ r raised x :=
  ((cd_sigma.contDiffAt.comp x contDiffAt_fst).matrix_inv hx).matrix_mul contDiffAt_snd

theorem trace_cd : ContDiff ℝ r (fun m : Mat 2 2 => m.trace) := by
  simp only [Matrix.trace, Fin.sum_univ_two]
  exact (entryL (0 : Fin 2) (0 : Fin 2)).contDiff.add (entryL (1 : Fin 2) (1 : Fin 2)).contDiff

theorem cd_trace {x : PairIn} (hx : (σ x.1).det ≠ 0) :
    ContDiffAt ℝ r trace x :=
  trace_cd.contDiffAt.comp x (cd_raised hx)

theorem cd_source {x : PairIn} (hx : (σ x.1).det ≠ 0) :
    ContDiffAt ℝ r source x := by
  unfold source
  simp only [pow_two]
  exact (cd_f.contDiffAt.comp x contDiffAt_fst).mul
    (trace_cd.contDiffAt.comp x ((cd_raised hx).matrix_mul (cd_raised hx)))

theorem cd_trS (v : LocalVac (k + 5) K z) :
    ContDiffAt ℝ (k + 1) (trS K) z :=
  (cd_trace (x := pair K z) (det_ne v)).comp z
    ((v.cd.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 5))).prodMk (cd_aa_higher v))

namespace Prepared

variable (A : Prepared k h₀ M T)

theorem est_pair [CurvatureAPI] (g : PairIn → ℝ)
    (hcd : ∀ x : PairIn, (σ x.1).det ≠ 0 → ContDiffAt ℝ (k + 1) g x) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d G U e hg h}, A.Done d G U e hg h →
      ∀ b (z : V 4), z 0 ∈ Ioc 0 G → z 1 < U → 1 / 8 < sph.factor (sp (sp z)) →
      cnorm k (g ∘ pair (localMetric b h) - g ∘ pair (localMetric b h₀)) z ≤
        B * (e * wt d (z 1)) := by
  let D := 1 + A.C
  have hD : A.C ≤ D := by unfold D; rarith
  obtain ⟨B, hB, h⟩ := cnorm_comp_sub (A.compact.prod (isCompact_closedBall 0 D))
    (fun x hx => hcd x (A.positive _ hx.1).1.ne') D
  refine ⟨B, hB, ?_⟩
  intro d G U e hg h' s b z hy ht ha
  have v := s.vac b hy ht
  have v₀ := s.vac0 b hy ht
  have c := s.control b hy ht ha
  have c₀ := s.control0 b hy ht ha
  have err := s.error b hy ht ha
  have cu : ContDiffAt ℝ k (pair (localMetric b h')) z := (cd_K v).prodMk (cd_aa v)
  have cv : ContDiffAt ℝ k (pair (localMetric b h₀)) z := (cd_K v₀).prodMk (cd_aa v₀)
  refine (h hy.1 cu cv
    ⟨s.mem b hy ht ha, mem_closedBall_zero_iff.mpr ((norm_le_cnorm _ _ hy.1).trans c.aa)⟩
    ⟨s.mem0 b hy ht ha, mem_closedBall_zero_iff.mpr ((norm_le_cnorm _ _ hy.1).trans (c₀.aa.trans hD))⟩
    ((cnorm_prod hy.1 cu).trans_le (max_le c.jet c.aa))
    ((cnorm_prod hy.1 cv).trans_le ((max_le c₀.jet c₀.aa).trans hD))).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((cnorm_prod hy.1 (cu.sub cv)).trans_le (max_le err.jet err.aa)) hB.le

theorem crude_trace [CurvatureAPI] :
    ∃ B : ℝ, 0 < B ∧ ∀ {d G U e hg h}, A.Done d G U e hg h →
      ∀ b (z : V 4), z 0 ∈ Ioc 0 G → z 1 < U → 1 / 8 < sph.factor (sp (sp z)) →
      cnorm k (trS (localMetric b h) - trS (localMetric b h₀)) z ≤
        B * (e * wt d (z 1)) :=
  A.est_pair trace (fun _ => cd_trace)

def along (b : V 4 → V 2) (u : V 4 → ℝ) (z : V 4) :=
  fderiv ℝ u z (nvec (z 0) (b z))

theorem along_sub {u u₀ : V 4 → ℝ} {b b₀ : V 4 → V 2} {f f₀ : ℝ}
    (hu : DifferentiableAt ℝ u z) (hu₀ : DifferentiableAt ℝ u₀ z)
    (hr : ∀ i : Fin 2, pd i.succ.succ u₀ z = 0)
    (h : along b u z = z 0 * f) (h₀ : along b₀ u₀ z = z 0 * f₀) :
    along b (u - u₀) z = z 0 * (f - f₀) := by
  rw [along, fderiv_sub hu hu₀, sub_apply, mul_sub, ← h, ← h₀]
  congr 1
  rw [along, fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  clear hi
  cases i using Fin.cases
  · rfl
  rename_i i
  cases i using Fin.cases
  · rfl
  · rw [hr, smul_zero, smul_zero]

theorem transport_single [TransportAPI] (hy : 0 < z 0) (v : LocalVac 10 K z) :
    along (bsh ∘ K) (trS K) z = z 0 * source (pair K z) :=
  (TransportAPI.trace_eq hy v).trans (mul_assoc ..)

theorem transport [TransportAPI] (hk : 100 ≤ k) (hy : 0 < z 0)
    (v : LocalVac (k + 5) K z) (v₀ : LocalVac (k + 5) K₀ z)
    (hr : ∀ i : Fin 2, pd i.succ.succ (trS K₀) z = 0) :
    along (bsh ∘ K) (trS K - trS K₀) z =
      z 0 * (source (pair K z) - source (pair K₀ z)) := by
  exact along_sub ((cd_trS v).differentiableAt (by simp))
    ((cd_trS v₀).differentiableAt (by simp)) hr
    (transport_single hy (local_mono v (by omega)))
    (transport_single hy (local_mono v₀ (by omega)))

theorem cd_term (v : LocalVac (k + 5) K z) :
    ContDiffAt ℝ k (source ∘ pair K) z :=
  have h : ContDiffAt ℝ k (pair K) z := (cd_K v).prodMk (cd_aa v)
  (cd_source (x := pair K z) (det_ne v)).comp z h

theorem transport_bound [CurvatureAPI] [TransportAPI] :
    ∃ B : ℝ, 0 < B ∧ ∀ {d G U e hg h}, A.Done d G U e hg h →
      ∀ b, RadialTrace (localMetric b h₀) G U →
      ∀ z : V 4, z 0 ∈ Ioo 0 G → z 1 < U → 1 / 8 < sph.factor (sp (sp z)) →
        cnorm k (along (bsh ∘ localMetric b h)
          (trS (localMetric b h) - trS (localMetric b h₀))) z ≤
          B * z 0 * e * wt d (z 1) := by
  obtain ⟨B, hB, h⟩ := A.est_pair source (fun _ => cd_source)
  have hη := etaFee_pos k 16
  refine ⟨2 ^ k * etaFee k 16 * B, by positivity, ?_⟩
  intro d G U e hg g s b hr z hy ht ha
  let K := localMetric b g
  let K₀ := localMetric b h₀
  have ha' : ‖sp (sp z)‖ < 8 := (factor_upper (by rarith [ha])).trans (by norm_num)
  have he : along (bsh ∘ K) (trS K - trS K₀) =ᶠ[𝓝 z]
      (fun z => z 0) * (source ∘ pair K - source ∘ pair K₀) := by
    filter_upwards [(continuous_apply _).continuousAt (isOpen_Ioo.mem_nhds hy),
      (continuous_apply _).continuousAt (gt_mem_nhds ht),
      continuous_sp.sp.norm.continuousAt (gt_mem_nhds ha')] with w hy ht ha
    exact transport A.order hy.1 (s.vac b ⟨hy.1, hy.2.le⟩ ht)
      (s.vac0 b ⟨hy.1, hy.2.le⟩ ht) (hr w hy ht ha)
  have hy' : z 0 ∈ Ioc 0 G := ⟨hy.1, hy.2.le⟩
  refine (cnorm_congr hy.1 he).trans_le
    ((cnorm_mul hy.1 (contDiff_apply ..).contDiffAt
      ((cd_term (s.vac b hy' ht)).sub (cd_term (s.vac0 b hy' ht)))).trans ?_)
  rw [cnorm_Y k hy.1]
  refine (mul_le_mul_of_nonneg_left (h s b z hy' ht ha) (by have := hy.1; positivity)).trans ?_
  rarith

end Prepared

end

/-!
# The far evolution theorem

Final assembly for `FarAPI`. Sharpening the trace bound via transport
at a borderline weight; checking reference estimates; collecting results.
-/

section

open Prepared

variable {k : ℕ} {z p : V 4}

/-! ## Transport maximum principle in conormal norms -/

def vLog (b : V 2) : V 4 := tx (1 / 2) (tx 1 b)

theorem v_along {b : V 4 → V 2} {u : V 4 → ℝ}
    (hu : DifferentiableAt ℝ u (fromLog p)) :
    fderiv ℝ (u ∘ fromLog) p (vLog (b (fromLog p))) = along b u (fromLog p) := by
  rw [along, fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  clear hi
  cases i using Fin.cases
  · rw [pd_zero_comp_fromLog hu, smul_smul, nvec_zero, fromLog_zero]
    change (1 / 2 * _) • _ = _
    congr 1
    ring
  · rw [pd_succ_comp_fromLog hu, vLog, nvec, tx_succ, tx_succ]

theorem follow {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f p) {v : V 4}
    (h : 0 < fderiv ℝ f p v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f (p - t • v) < f p := by
  let g (t : ℝ) := p - t • v
  have e : g 0 = p := by simp [g]
  have hg : HasDerivAt g (-v) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub p
  have hf' : HasFDerivAt f (fderiv ℝ f p) (g 0) := by rw [e]; exact hf.hasFDerivAt
  have L := hf'.comp_hasDerivAt _ hg
  rw [map_neg] at L
  filter_upwards [L.tendsto_slope_zero_right.eventually (gt_mem_nhds (neg_lt_zero.mpr h)),
    self_mem_nhdsWithin] with t ht ht'
  simpa only [zero_add, Function.comp_apply, e, smul_eq_mul,
    inv_mul_lt_iff₀ (show 0 < t from ht'), mul_zero, sub_neg] using ht

structure Check (k : ℕ) (c : ℝ) (K : Set (V 4)) (u ρ : V 4 → ℝ) (z : V 4) : Prop where
  y : 0 < z 0
  pos : 0 < ρ z
  diff : DifferentiableAt ℝ ρ z
  cd : ContDiffAt ℝ (k + 1) u z
  step : cnorm k u z ≤ ρ z ∨
    ∃ (b : V 4 → V 2) (H : V 4 → ℝ) (a : ℝ),
      0 < a ∧ ContDiffAt ℝ k b z ∧ DifferentiableAt ℝ H z ∧
      (∀ᶠ w in 𝓝 z, H w < H z → w ∈ K) ∧ 0 < along b H z ∧
      c * a * ρ z ≤ along b ρ z ∧ cnorm k b z ≤ a ∧
      cnorm k (along b u) z ≤ a * ρ z

def MP (k : ℕ) (c : ℝ) : Prop :=
  ∀ {K u ρ}, IsCompact K → (∀ z ∈ K, Check k c K u ρ z) →
    ∀ z ∈ K, cnorm k u z ≤ c * ρ z

theorem max_principle (k : ℕ) : ∃ c ≥ 1, MP k c := by
  obtain ⟨c, hc, mp⟩ := Est.Transport.max_principle (Fin 4) k
  refine ⟨c, hc, ?_⟩
  intro K u ρ hK chk z hz
  have hK' : IsCompact (fromLog ⁻¹' K) := by
    have : fromLog ⁻¹' K = toLog '' K :=
      Subset.antisymm (fun p hp => ⟨_, hp, toLog_fromLog _⟩) (by
        rintro _ ⟨z, h, rfl⟩
        rwa [mem_preimage, fromLog_toLog (chk _ h).y])
    rw [this]
    exact hK.image_of_continuousOn (fun _ h =>
      (contDiffAt_toLog (k := 0) (chk _ h).y).continuousAt.continuousWithinAt)
  have hz' : toLog z ∈ fromLog ⁻¹' K := by rwa [mem_preimage, fromLog_toLog (chk _ hz).y]
  have e : (ρ ∘ fromLog) (toLog z) = ρ z := by rw [Function.comp_apply,
    fromLog_toLog (chk _ hz).y]
  rw [← e]
  refine mp (u := fun _ : Unit => u ∘ fromLog) hK' (fun p hp => (chk _ hp).pos)
    (fun p hp => (chk _ hp).diff.comp p (differentiable_fromLog p))
    (fun _ p hp => (by simpa using (chk _ hp).cd.comp p contDiff_fromLog.contDiffAt))
    ?_ () _ hz'
  intro _ p hp
  rcases (chk _ hp).step with h | ⟨b, H, a, ha, cb, dH, lo, inc, grow, v, src⟩
  · exact Or.inl ((cnorm_fromLog ..).symm.trans_le h)
  let b' := b ∘ fromLog
  let v' := vLog ∘ b'
  have cb' : ContDiffAt ℝ k b' p := cb.comp p contDiff_fromLog.contDiffAt
  have cv : ContDiffAt ℝ k v' p := contDiffAt_const.tx (contDiffAt_const.tx cb')
  refine Or.inr ⟨v', vLog 0, 0, a, cv, ha, ?_, ?_, ?_, ?_⟩
  · apply Eventually.frequently
    have hv : 0 < fderiv ℝ (H ∘ fromLog) p (v' p) := (v_along dH).symm ▸ inc
    have L : Tendsto (fun t : ℝ => p - t • v' p) (𝓝[>] 0) (𝓝 p) := by
      simpa using tendsto_const_nhds (x := p) |>.sub
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ)) |>.smul
          (tendsto_const_nhds (x := v' p)))
    filter_upwards [((differentiable_fromLog p).continuousAt.tendsto.comp L).eventually lo,
      follow (dH.comp p (differentiable_fromLog p)) hv] with t h h'
    exact h h'
  · rw [zero_mul, add_zero]
    exact grow.trans_eq (v_along (chk _ hp).diff).symm
  · apply (jnorm_pi_le_iff (cv.sub contDiffAt_const) ha.le).mpr
    intro i
    cases i using Fin.cases
    · simpa [v', vLog, jnorm_const] using ha.le
    rename_i i
    cases i using Fin.cases
    · change jnorm k (fun _ => (1 : ℝ) - 1) p ≤ a
      simpa [jnorm_const] using ha.le
    rename_i i
    simpa [v', vLog] using (jnorm_apply cb' i).trans ((cnorm_fromLog ..).symm.trans_le v)
  · intro M hM _
    have he : (fun q => fderiv ℝ (u ∘ fromLog) q (v' q) + 0 * (u ∘ fromLog) q)
        =ᶠ[𝓝 p] along b u ∘ fromLog := by
      have hu : ContDiffAt ℝ 1 u (fromLog p) := (chk _ hp).cd.of_le (le_add_self)
      filter_upwards [(differentiable_fromLog p).continuousAt.eventually
        (hu.eventually (by decide))] with q hq
      rw [zero_mul, add_zero]
      exact v_along (hq.differentiableAt one_ne_zero)
    rw [jnorm_congr he, ← cnorm_fromLog]
    exact src.trans (mul_le_mul_of_nonneg_left hM ha.le)

/-! ## Sharpening

A borderline weight `w √Y`: its derivative along the transport
is nonnegative but not necessarily positive. Introduce a bounded
monotone factor which absorbs errors at the better scale `w + √Y`.
-/

structure Scale where
  d : Bool
  c : ℝ
  hc : 1 ≤ c
  B : ℝ
  hB : 1 ≤ B

variable {e G U C : ℝ}

namespace Scale

variable (S : Scale)

def fee (z : V 4) := S.B * (wt S.d (z 1) + √(z 0))

def rho (e : ℝ) (z : V 4) :=
  S.B * e * wt S.d (z 1) * √(z 0) *
    Real.exp (2 * S.c * S.B * (1 + wt S.d (z 1) - √(z 0)))

theorem fee_pos (z : V 4) : 0 < S.fee z :=
  mul_pos (zero_lt_one.trans_le S.hB) (add_pos_of_pos_of_nonneg (wt_pos ..) (Real.sqrt_nonneg _))

theorem pos (he : 0 < e) (hy : 0 < z 0) : 0 < S.rho e z := by
  have hB : 0 < S.B := zero_lt_one.trans_le S.hB
  have hw := wt_pos S.d (z 1)
  unfold rho; positivity

theorem deriv (e : ℝ) (hy : 0 < z 0) :
    DifferentiableAt ℝ (S.rho e) z ∧ ∀ b, along b (S.rho e) z =
      ((rate S.d - 1) / 2 + S.c * S.B * (rate S.d * wt S.d (z 1) + √(z 0))) * S.rho e z := by
  have hs := (hasFDerivAt_apply (𝕜 := ℝ) 0 z).sqrt hy.ne'
  have hw := ((((hasDerivAt_id' (z 1)).const_mul (rate S.d)).div_const 2).exp).comp_hasFDerivAt z
    (hasFDerivAt_apply (𝕜 := ℝ) 1 z)
  have h := ((hw.const_mul (S.B * e)).mul hs).mul
    ((((hw.const_add (1 : ℝ)).sub hs).const_mul (2 * S.c * S.B)).exp)
  change HasFDerivAt (S.rho e) _ z at h
  refine ⟨h.differentiableAt, fun b => ?_⟩
  rw [along, h.fderiv]
  simp [rho, wt, nvec_zero, nvec_one]
  have : (√(z 0))⁻¹ * 2⁻¹ * z 0 = √(z 0) / 2 := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ (by positivity)]
    rarith [Real.sq_sqrt hy.le]
  rw [this]
  rarith

theorem c_pos : 0 < S.c := zero_lt_one.trans_le S.hc
theorem B_pos : 0 < S.B := zero_lt_one.trans_le S.hB

theorem inc (he : 0 < e) (hy : 0 < z 0) (b : V 4 → V 2) :
    S.c * S.fee z * S.rho e z ≤ along b (S.rho e) z := by
  rw [(S.deriv e hy).2]
  refine mul_le_mul_of_nonneg_right ?_ (S.pos he hy).le
  unfold fee
  rarith [rate_ge S.d, S.c_pos * S.B_pos * (rate_ge S.d) * (wt_pos S.d (z 1))]

theorem lower (he : 0 < e) (hy : z 0 ≤ 1) :
    S.B * e * wt S.d (z 1) * √(z 0) ≤ S.rho e z := by
  have hw := wt_pos S.d (z 1)
  have hb := S.B_pos
  have hc := S.c_pos
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity)
    (by rarith [hw, Real.sqrt_le_one.mpr hy]))

theorem upper (U : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {e} {z : V 4}, 0 < e → z 1 < U →
      S.c * S.rho e z ≤ D * e * wt S.d (z 1) * √(z 0) := by
  have hb := S.B_pos
  have hc := S.c_pos
  refine ⟨S.c * S.B * Real.exp (2 * S.c * S.B * (1 + wt S.d U)), by positivity,
    fun {e z} he ht => ?_⟩
  have hx : Real.exp (2 * S.c * S.B * (1 + wt S.d (z 1) - √(z 0))) ≤
      Real.exp (2 * S.c * S.B * (1 + wt S.d U)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by rarith [wt_mono S.d ht.le, Real.sqrt_nonneg (z 0)]) (by positivity))
  unfold rho
  rarith [hx * hc * hb * he * (wt_pos S.d (z 1)) * (Real.sqrt_nonneg (z 0))]

theorem fee_shift (he : e ≤ 1) (hy : z 0 ∈ Ioc 0 1) (hC : C ≤ S.B) :
    e * wt S.d (z 1) + C * z 0 ≤ S.fee z := by
  have hs : z 0 ≤ √(z 0) :=
    (Real.le_sqrt hy.1.le hy.1.le).mpr (by rarith [hy.1 * hy.2])
  unfold fee
  rarith [(he.trans S.hB) * (wt_pos S.d (z 1)), hC * hy.1, hs * S.B_pos]

theorem fee_src (he : 0 < e) (hy : z 0 ∈ Ioc 0 1) (hC : C ≤ S.B) :
    C * z 0 * e * wt S.d (z 1) ≤ S.fee z * S.rho e z := by
  have hw := wt_pos S.d (z 1)
  have hs := Real.sqrt_nonneg (z 0)
  have hf : √(z 0) ≤ S.fee z := by unfold fee; rarith [S.B_pos * hw, S.hB * hs]
  rarith [hf * (S.pos he hy.1), (S.lower he hy.2) * hs, hC * hy.1 * he * hw,
    (Real.sq_sqrt hy.1.le) * (S.B * e * wt S.d (z 1))]

theorem data (he : 0 < e) (hy : z 0 ≤ 1) {Y : ℝ} (hY : Y ≤ z 0)
    (hC : C ≤ S.B * √Y) :
    C * (e * wt S.d (z 1)) ≤ S.rho e z := by
  have hb : C ≤ S.B * √(z 0) :=
    hC.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY) S.B_pos.le)
  rarith [S.lower he hy, hb * he * (wt_pos S.d (z 1))]

end Scale

variable {h₀ : Field} {M T : ℝ}

section
variable [CurvatureAPI] [TransportAPI]

/-- Trade a small error budget for the sharpened trace bound. -/
theorem Prepared.close (A : Prepared k h₀ M T)
    (d : Bool) (hG : 0 < G) (hg : G ≤ 1) (U ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {e hg h}, 0 < e → e ≤ δ → A.Done d G U e hg h →
      FarOutput k d h₀ hg h G U ε (16 * (1 + A.C)) := by
  obtain ⟨D, hD, crude⟩ := A.crude_trace
  obtain ⟨F, hF, source⟩ := A.transport_bound
  obtain ⟨Δ, hΔ, bowl⟩ := barrier zero_lt_one A.C_pos
  let Y := min G (Δ ^ 2)
  have hY : 0 < Y := lt_min hG (pow_pos hΔ 2)
  have hYG : Y ≤ G := min_le_left ..
  have hd : √Y ≤ Δ := (Real.sqrt_le_sqrt (min_le_right ..)).trans_eq (Real.sqrt_sq hΔ.le)
  obtain ⟨η, hη, past⟩ := bowl d Y U (hYG.trans hg)
  obtain ⟨c, hc, mp⟩ := max_principle k
  let S : Scale := ⟨d, c, hc, max (max 1 A.C) (max F (D / √Y)),
    (le_max_left ..).trans (le_max_left ..)⟩
  have bC : A.C ≤ S.B := (le_max_right ..).trans (le_max_left ..)
  have bF : F ≤ S.B := (le_max_left ..).trans (le_max_right ..)
  have bD : D ≤ S.B * √Y := (div_le_iff₀ (Real.sqrt_pos.mpr hY)).mp
    ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨L, hL, upper⟩ := S.upper U
  refine ⟨min (min ε 1) (min η (ε / L)), by positivity, ?_⟩
  intro e g h he small s
  simp only [le_min_iff, le_div_iff₀' hL] at small
  obtain ⟨⟨es, e1⟩, em, eb⟩ := small
  refine s.finish es ?_
  intro b hr q hy ht ha
  have hw := factor_lower ha
  have ha' : 1 / 8 < sph.factor (sp (sp q)) := by rarith [hw]
  let u := trS (localMetric b h) - trS (localMetric b h₀)
  suffices H : cnorm k u q ≤ S.c * S.rho e q from
    H.trans ((upper he ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right eb (wt_pos ..).le) (Real.sqrt_nonneg _)))
  rcases le_or_gt Y (q 0) with hy' | hy'
  · exact (crude s b q hy ht ha').trans ((S.data he (hy.2.trans hg) hy' bD).trans
      (le_mul_of_one_le_left (S.pos he hy.1).le S.hc))
  obtain ⟨P⟩ := past _ (sp_stereo_ne_zero b q) ⟨hy.1, hy'.le⟩ ((t_stereo b q).trans_lt ht)
    ((sub_le_self _ (Real.sqrt_nonneg _)).trans hd)
  have hb : 1 / 8 < belt b (stereo b q) := by rwa [belt_stereo]
  refine mp (P.compact hb) ?_ q P.target
  intro z hz
  obtain ⟨⟨zy, zY⟩, zt, _⟩ := P.mem hb hz
  have zy' : z 0 ∈ Ioc 0 G := ⟨zy, zY.trans hYG⟩
  have z1 := s.sqr zy'
  have za : 1 / 8 < sph.factor (sp (sp z)) := by
    have h := P.shift b hz
    rw [belt_stereo, belt_stereo] at h
    rarith [hw, h]
  have v := s.vac b zy' zt
  refine ⟨zy, S.pos he zy, (S.deriv e zy).1,
    (cd_trS v).sub (cd_trS (s.vac0 b zy' zt)), ?_⟩
  rcases zY.eq_or_lt with eq | lt
  · exact Or.inl ((crude s b z zy' zt za).trans (S.data he z1.2 eq.ge bD))
  have shift := (s.control b zy' zt za).shift
  have cheap : e * wt d (z 1) + A.C * z 0 ≤ A.C * z 0 + η * wt d (z 1) :=
    (add_comm ..).trans_le (add_le_add_right (mul_le_mul_of_nonneg_right em (wt_pos ..).le) _)
  have cm := P.margin hb hz ((norm_le_cnorm _ _ zy).trans (shift.trans cheap))
  refine Or.inr ⟨bsh ∘ localMetric b h, P.H ∘ stereo b, S.fee z,
    S.fee_pos z, cd_shift v, cm.cd.differentiableAt (by decide), P.lower hz lt.ne,
    lt_of_le_of_lt ?_ cm.inc, S.inc he zy _, shift.trans (S.fee_shift e1 z1 bC),
    (source s b hr z ⟨zy, lt.trans_le hYG⟩ zt za).trans (S.fee_src he z1 bF)⟩
  positivity

theorem Prepared.solve (A : Prepared k h₀ M T) {j : ℕ}
    (hG : 0 < G) (hg : G ≤ 1) (hm : G < M) (step : CanStep j k h₀ T G 0) :
    FarSolvable j k h₀ T G where
  self := by
    obtain ⟨δ, hδ, s⟩ := A.small true
    have h : A.Done true G T 0 h₀ h₀ :=
      ⟨self_step A.ref hm, le_rfl, hG, hg, hm, le_rfl, s 0 hδ.le⟩
    exact ⟨_, h.finish le_rfl (by intros; simp [cnorm_zero_fun])⟩
  solve d U T' hu ht := by
    have hC := A.C_pos
    refine ⟨16 * (1 + A.C), by positivity, fun ε hε => ?_⟩
    obtain ⟨e₁, he₁, close⟩ := A.close d hG hg T' ε hε
    obtain ⟨e₂, he₂, s⟩ := A.small d
    have he := lt_min he₁ he₂
    obtain ⟨δ, hδ, sol⟩ := step d U T' hu ht _ he
    refine ⟨δ, hδ, fun g hgs => ?_⟩
    obtain ⟨h, sh⟩ := sol g hgs
    have ht' := ht.trans_le hu
    exact ⟨h, close he (min_le_left ..)
      ⟨sh, ht'.le, hG, hg, hm, he.le, fun t h => s _ (min_le_right ..) t (h.trans ht')⟩⟩

end

/-! ## Preparing the reference -/

variable {K : Field} {B : ℝ}

theorem buffer (hB : 0 < B) :
    ∃ S : Set (Mat 4 4), IsCompact S ∧
      (∀ m ∈ S, (2 * B)⁻¹ ≤ (σ m).det ∧ (2 * B)⁻¹ ≤ f m) ∧
      ∃ r > (0 : ℝ), ∀ {k K z}, RefBoundsAt k K z B → ∀ m, ‖m - K z‖ ≤ r → m ∈ S := by
  let a (m : Mat 4 4) := min (σ m).det (f m)
  have ha : Continuous a :=
    (cd_sigma (r := 0)).continuous.matrix_det.min (cd_f (r := 0)).continuous
  let L := Metric.closedBall 0 B ∩ {m | B⁻¹ ≤ a m}
  have hL : IsCompact L :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const ha)
  have hs : L ⊆ {m | (2 * B)⁻¹ < a m} := fun _ h =>
    lt_of_lt_of_le ((inv_lt_inv₀ (by positivity) hB).mpr (by rarith [hB])) h.2
  obtain ⟨r, hr, sub⟩ := hL.exists_cthickening_subset_open
    (isOpen_lt continuous_const ha) hs
  refine ⟨Metric.cthickening r L, hL.cthickening, fun m hm => ?_, r, hr, ?_⟩
  · exact le_min_iff.mp (show _ < a m from sub hm).le
  · intro k K z h m hm
    exact Metric.mem_cthickening_of_dist_le _ (K z) _ _
      ⟨mem_closedBall_zero_iff.mpr ((norm_le_jnorm _ _ _).trans h.jet), le_min h.det h.lapse⟩
      (by rwa [dist_eq_norm])

theorem normal_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V 4 → E}
    (hu : ContDiffAt ℝ (k + 1) u z) :
    ‖pd 0 u z‖ ≤ jnorm (k + 1) u z :=
  (norm_le_jnorm _ _ _).trans (jnorm_pd hu _)

theorem ref_round (hp : RefPatch (k + 5) K M T)
    (bounds : ∀ z : V 4, z 0 ∈ Ico 0 M → z 1 < T → ‖sp (sp z)‖ < 8 →
      RefBoundsAt (k + 5) K z B)
    (hy : z 0 ∈ Ioo 0 M) (ht : z 1 < T) (ha : ‖sp (sp z)‖ < 8) :
    ‖σ (K z) - sph.factor (sp (sp z)) ^ 2 • (1 : Mat 2 2)‖ ≤ B * z 0 := by
  have ha' (y) : ‖sp (sp (tx y (sp z)))‖ < 8 := by rwa [sp_tx]
  have h0 : (0 : ℝ) ∈ Ico 0 M := ⟨le_rfl, hy.1.trans hy.2⟩
  have hc y (h : y ∈ Ico 0 M) : ContDiffAt ℝ ((k + 4 : ℕ) + 1) K (tx y (sp z)) :=
    (hp.cd (tx y (sp z)) h ht (ha' y)).of_le (by norm_cast)
  have h := (convex_Ico (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y h => (hasDerivAt_tx_left ((hc y h).differentiableAt (by simp))).hasDerivWithinAt)
    (fun y h => (normal_bound (hc y h)).trans (bounds (tx y (sp z)) h ht (ha' y)).jet)
    h0 (show z 0 ∈ _ from ⟨hy.1.le, hy.2⟩)
  rw [tx_sp, sub_zero, Real.norm_eq_abs, abs_of_pos hy.1] at h
  have e := (bounds (tx 0 (sp z)) h0 ht (ha' 0)).round rfl
  rw [sp_tx] at e
  rw [← e]
  have he (m m' : Mat 4 4) : σ m - σ m' = σ (m - m') := rfl
  rw [he]
  exact (sigma_le _).trans h

theorem patch_control (hp : RefPatch (k + 5) K M T) :
    ∃ A : ℝ, ∀ C ≥ A, ∀ z : V 4, z 0 ∈ Ioo 0 M → z 0 ≤ 1 → z 1 < T → ‖sp (sp z)‖ < 8 →
      Control k true K z C (C * z 0) := by
  obtain ⟨B, hB, bound⟩ := hp.bounds
  obtain ⟨S, hS, det, r, hr, room⟩ := buffer hB
  have cb (m) (hm : m ∈ S) : ContDiffAt ℝ (k + 5 : ℕ) bsh m :=
    cd_b (ne_of_gt (lt_of_lt_of_le (by positivity) (det m hm).1))
  obtain ⟨D, _, shift⟩ := jnorm_comp_compact (E := V 4) hS cb B
  obtain ⟨F, _, ctl⟩ := Physical.ref_shift hp
  refine ⟨max (max B (zoomFee k 1 * B)) (max D F), fun C hC z hy h1 ht ha => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨Bc, Zc⟩, Dc, Fc⟩ := hC
  have hy' : z 0 ∈ Ico 0 M := ⟨hy.1.le, hy.2⟩
  have h := bound z hy' ht ha
  have hm : K z ∈ S := room h _ (by simpa using hr.le)
  have c := hp.cd z hy' ht ha
  obtain ⟨bc, ac⟩ := ctl z hy ht ha
  have cz : ContDiffAt ℝ (↑(k + 4 : ℕ) + 1) K z := c.of_le (by norm_cast)
  have by' : jnorm (k + 4) (pd 0 K) z ≤ B := (jnorm_pd cz _).trans h.jet
  have go {g : Field} (d : ContDiffAt ℝ k g z) (b : jnorm k g z ≤ B) : cnorm k g z ≤ C :=
    (cnorm_le_jnorm hy.1 h1 d).trans
      ((mul_le_mul_of_nonneg_left b (zoomFee_pos ..).le).trans Zc)
  exact {
    jet := go (c.of_le (by exact_mod_cast Nat.le_add_right k 5))
      ((jnorm_mono (Nat.le_add_right ..)).trans h.jet)
    normal := (mul_le_of_le_one_left (cnorm_nonneg ..) (Real.sqrt_le_one.mpr h1)).trans
      (go (c.pd _ (by exact_mod_cast (by omega : k + 1 ≤ k + 5)))
        ((jnorm_mono (Nat.le_add_right ..)).trans by'))
    shift := bc.trans (mul_le_mul_of_nonneg_right Fc hy.1.le)
    normal_shift := (normal_bound (k := k + 4) (((cb _ hm).comp z c).of_le (by norm_cast))).trans
      ((shift c hm h.jet).trans Dc)
    aa := ac.trans Fc
    round := (ref_round hp bound hy ht ha).trans (mul_le_mul_of_nonneg_right Bc hy.1.le)
    strong := fun _ => (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr h1)).trans
      ((normal_bound (k := k + 3) (c.pd _ (by norm_cast))).trans (by'.trans Bc))
  }

theorem prepare [CurvatureAPI] (hk : 100 ≤ k) (hr : Ref (k + 5) h₀ M T) :
    Nonempty (Prepared k h₀ M T) := by
  choose A ctl using fun b => patch_control (ref_patch hr (by omega) le_rfl b)
  obtain ⟨B, hB, bd⟩ := hr.bounds
  obtain ⟨S, hS, det, r, hp, room⟩ := buffer hB
  let C := max (2 * B) (max (A false) (A true))
  have hB' : 0 < 2 * B := by positivity
  have hc : 2 * B ≤ C := le_max_left ..
  have hc' := inv_anti₀ hB' hc
  have ha : ∀ b, A b ≤ C := fun
    | false => (le_max_left ..).trans (le_max_right ..)
    | true => (le_max_right ..).trans (le_max_right ..)
  have h := inv_pos.mpr hB'
  exact ⟨{
    S := S
    compact := hS
    positive := fun m hm => ⟨h.trans_le (det m hm).1, h.trans_le (det m hm).2⟩
    room := r
    room_pos := hp
    C := C
    C_pos := hB'.trans_le hc
    bounds := fun b z y y1 t a =>
      ⟨(norm_le_cnorm _ _ y.1).trans (ctl b C (ha b) z y y1 t a).shift,
        room (bd b z ⟨y.1.le, y.2⟩ t a)⟩
    order := hk
    ref := hr
    det := fun m hm => hc'.trans (det m hm).1
    lapse := fun m hm => hc'.trans (det m hm).2
    control := fun b => ctl b C (ha b)
  }⟩

public theorem buildFar [CurvatureAPI] [TransportAPI] [PatchAPI] : FarAPI where
  small {k h M T} hk hm hr := by
    obtain ⟨A⟩ := prepare hk (ref_mono hr (by omega))
    filter_upwards [small_step A.toAnchor hm hk hr,
      Ioc_mem_nhdsGT zero_lt_one, Ioo_mem_nhdsGT hm] with G step hy hy'
    exact A.solve hy.1 hy.2 hy'.2 step
  large hk hG hg hm hr := by
    obtain ⟨A⟩ := prepare hk (hr _)
    obtain ⟨j, _, step⟩ := large_step A.toAnchor hk hr hG hg hm
    exact ⟨j, A.solve hG hg hm step⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Strip.buildFar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip
