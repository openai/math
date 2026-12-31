module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.WeightedFrameEstimate
import OAI.Analysis.Calculus.JetBounds.Special


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.LP

open Filter Set
open scoped Topology ContDiff FastVector

open scoped RealInnerProductSpace FastVorticity FastLens

variable {K : Type} [RCLike K]

/-! ## Frame algebra -/

lemma dual_symm {B C : Mat 3 3} (h : C * B = 1) : B * C = 1 := by
  have h' : (C.toLinearMap : Module.End ℝ R3) * B.toLinearMap = 1 := by
    exact congrArg ContinuousLinearMap.toLinearMap h
  have := mul_eq_one_comm.mp h'
  exact ContinuousLinearMap.coe_injective this

namespace Kind

variable (k : Kind)

variable (K)

/-- Action of basis and dual. Allow a scalar multiplier in the scalar
case (1 for the basis itself, 0 for its derivative). -/
def induced (B C : Mat 3 3) (s : K →L[K] K) : k.Op K :=
  match k with
  | impulse => ofRealMat K (transp B)
  | vorts => ofRealMat K C
  | scalar => s

private lemma norm_induced {B C : Mat 3 3} {s : K →L[K] K} {A : ℝ}
    (hB : ‖B‖ ≤ A) (hC : ‖C‖ ≤ A) (h : ‖s‖ ≤ A) : ‖k.induced K B C s‖ ≤ A := by
  cases k
  · change ‖ofRealMat K (transp B)‖ ≤ _; simpa using hB
  · change ‖ofRealMat K C‖ ≤ _; simpa using hC
  · exact h

def frame (B C : Mat 3 3) : k.Op K := k.induced K B C 1

lemma norm_frame (B C : Mat 3 3) {A : ℝ} (h : 1 ≤ A) (hB : ‖B‖ ≤ A) (hC : ‖C‖ ≤ A) :
    ‖k.frame K B C‖ ≤ A :=
  k.norm_induced K hB hC (by simpa using h)

lemma frame_inv {B C} (h : C * B = 1) :
    k.frame K C B * k.frame K B C = 1 := by
  have hb := dual_symm h
  cases k
  · change ofRealMat K (transp C) * ofRealMat K (transp B) = 1
    rw [← ofRealMat_mul, ← transp_mul, hb, transp_one, ofRealMat_one]
  · change ofRealMat K B * ofRealMat K C = 1
    rw [← ofRealMat_mul, hb, ofRealMat_one]
  · exact one_mul _

/-- Moving-frame action taking physical to frame components. -/
def basis (d : Reed) : Field (k.Op K) :=
  fun t x => k.frame K (d.B t x) (d.C t x)

lemma norm_basis (d : Reed) (t x y) : ‖k.basis K d t x y‖ = k.size d t x y := by
  cases k <;> rfl

variable {K}

/-- In the frame, `stretch P` acts by stretching along the
conjugated generator C P B. -/
lemma intertwine {d : Reed} {t x} (h : d.C t x * d.B t x = 1) (P : Mat 3 3 K) :
    k.basis K d t x * k.stretch P =
      k.stretch (ofRealMat K (d.C t x) * P * ofRealMat K (d.B t x)) *
        k.basis K d t x := by
  have h' : ofRealMat K (d.B t x) * ofRealMat K (d.C t x) = 1 := by
    rw [← ofRealMat_mul, dual_symm h, ofRealMat_one]
  cases k
  · suffices ofRealMat K (transp (d.B t x)) * (-transp P) =
      (-transp (ofRealMat K (d.C t x) * P * ofRealMat K (d.B t x))) *
        ofRealMat K (transp (d.B t x)) from this
    rw [ofRealMat_transp, mul_neg (α := Mat 3 3 K), neg_mul (α := Mat 3 3 K),
      ← transp_mul, ← transp_mul, ← mul_assoc, ← mul_assoc, h', one_mul]
  · suffices ofRealMat K (d.C t x) * P = ofRealMat K (d.C t x) * P *
        ofRealMat K (d.B t x) * ofRealMat K (d.C t x) from this
    rw [mul_assoc (_ * P), h', mul_one]
  · change (1 : K →L[K] K) * 0 = 0 * 1; simp

variable (K) {d : Reed} {t : ℝ} {x : R3}

private lemma sweep_induced (hB : Reads d.B t x) (hC : Reads d.C t x) (c v) :
    sweep (k.basis K d) t x c v =
      k.induced K (sweep d.B t x c v) (sweep d.C t x c v) 0 := by
  cases k
  · exact sweep_map hB ((ofRealMatCLM K).comp (transpCLM ℝ)) c v
  · exact sweep_map hC (ofRealMatCLM K) c v
  · exact sweep_const (1 : K →L[K] K) t x c v

private lemma transp_sub (P Q : Mat 3 3 K) : transp (P - Q) = transp P - transp Q :=
  map_sub (transpCLM K) _ _

/-- Transform the basis and dual evolutions to one on the
induced action. We'll use this along the reference drift (`G`
diagonal) and in coordinate directions (`pd_basis`). -/
lemma sweep_basis (hB : Reads d.B t x) (hC : Reads d.C t x)
    {F G : Mat 3 3} {c v}
    (hb : sweep d.B t x c v = F * d.B t x - d.B t x * G)
    (hc : sweep d.C t x c v = G * d.C t x - d.C t x * F) :
    sweep (k.basis K d) t x c v =
      k.stretch (ofRealMat K G) * k.basis K d t x -
      k.basis K d t x * k.stretch (ofRealMat K F) := by
  rw [k.sweep_induced K hB hC, hb, hc]
  cases k
  · suffices ofRealMat K (transp (F * d.B t x - d.B t x * G)) =
        -transp (ofRealMat K G) * ofRealMat K (transp (d.B t x)) -
        ofRealMat K (transp (d.B t x)) * -transp (ofRealMat K F) from this
    rw [mul_neg (α := Mat 3 3 K), neg_mul (α := Mat 3 3 K), neg_sub_neg]
    simp only [ofRealMat_transp, ofRealMat_sub, ofRealMat_mul, transp_sub, transp_mul]
  · change ofRealMat K _ = _
    rw [ofRealMat_sub, ofRealMat_mul, ofRealMat_mul]
    rfl
  · change (0 : K →L[K] K) = 0 * 1 - 1 * 0
    simp

lemma pd_basis_raw (hB : Reads d.B t x) (hC : Reads d.C t x)
    (i) {A : ℝ} (hb : ‖partialDeriv i (d.B t) x‖ ≤ A) (hc : ‖partialDeriv i (d.C t) x‖ ≤ A) :
    ‖partialDeriv i (k.basis K d t) x‖ ≤ A := by
  rw [← sweep_pd, k.sweep_induced K hB hC, sweep_pd, sweep_pd]
  exact k.norm_induced K hb hc (by rw [norm_zero]; exact (norm_nonneg _).trans hc)

/-- Spatial derivative of the frame action inherits the connection
matrix −C∂B. In particular, this costs no extra factor of `B,C`. -/
lemma pd_basis (hB : Reads d.B t x) (hC : Reads d.C t x)
    (hd : ∀ᶠ y in 𝓝 x, d.C t y * d.B t y = 1) (i) :
    partialDeriv i (k.basis K d t) x =
      k.stretch (ofRealMat K (-(d.C t x * partialDeriv i (d.B t) x))) * k.basis K d t x := by
  have h := dual_symm hd.self_of_nhds
  let G := -(d.C t x * partialDeriv i (d.B t) x)
  have hb : sweep d.B t x 0 (unitVec i) = 0 * d.B t x - d.B t x * G := by
    unfold G
    rw [sweep_pd, zero_mul, mul_neg (α := Mat 3 3), ← mul_assoc, h, one_mul]
    abel
  have hc : sweep d.C t x 0 (unitVec i) = G * d.C t x - d.C t x * 0 := by
    have h₁ : partialDeriv i (fun y => d.C t y * d.B t y) x =
        partialDeriv i (d.C t) x * d.B t x + d.C t x * partialDeriv i (d.B t) x := by
      simpa only [sweep_pd] using! sweep_bilin hC hB
        (ContinuousLinearMap.mul ℝ (Mat 3 3)) 0 (unitVec i)
    have he : (fun y => d.C t y * d.B t y) =ᶠ[𝓝 x] fun _ => 1 := hd
    rw [partialDeriv_eq_of_eventuallyEq he, partialDeriv_const] at h₁
    have hm : partialDeriv i (d.C t) x * d.B t x = G := eq_neg_of_add_eq_zero_left h₁.symm
    rw [sweep_pd, ← hm, mul_assoc, h, mul_one, mul_zero, sub_zero]
  rw [← sweep_pd, k.sweep_basis K hB hC hb hc, ofRealMat_zero, map_zero, mul_zero, sub_zero]

variable {K}

private lemma dissipate (v : V 3 K) (M : Mat 3 3 K) (q : Fin 3 → ℝ)
    (hm : ∀ i j, mentry M i j = if i = j then (q i : K) else 0)
    {z} (hq : ∀ i, q i ≤ z) : ⟪v, M v⟫ ≤ z * ‖v‖ ^ 2 := by
  have hi (i) : M v i = q i • (v i) := by
    simp [mat_apply, hm, RCLike.real_smul_eq_coe_mul]
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hi, inner_smul_right]
  exact mul_le_mul_of_nonneg_right (hq i) real_inner_self_nonneg

/-- Upper bound by the top stretching rate (including its sign). -/
lemma damping (v : k.E K) (ρ : R3) {z} (hq : ∀ i, k.growth (ρ i) ≤ z) :
    ⟪v, k.stretch (ofRealMat K (diagonal ρ)) v⟫ ≤ z * ‖v‖ ^ 2 := by
  cases k
  · refine dissipate v (-transp (ofRealMat K (diagonal ρ))) (fun i => -ρ i) ?_ hq
    rintro i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  · refine dissipate v (ofRealMat K (diagonal ρ)) ρ ?_ hq
    intro i j
    by_cases h : i = j <;> simp [h]
  · suffices ⟪v, 0⟫ ≤ z * ‖v‖ ^ 2 from this
    rw [inner_zero_right]
    exact mul_nonneg (hq 0) (sq_nonneg _)

end Kind

/-! ## Regularity -/

section

variable {p : TierBudgets} {r : Arena} {s : Segment} {L : ℝ}

lemma Track.time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : HasDerivR f g s.I) (hg : ContinuousOn g s.I) :
    Track s L (fun t _ => f t) :=
  have ⟨_, hb⟩ := (BRCOn.of_continuousOn hg isCompact_Icc).2
  ⟨.of_time h.cont, _, ⟨_, fun _ ht _ => hb _ (Ico_subset_Icc_self ht)⟩, fun _ => h⟩

lemma Track.const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Track s L (fun _ _ => x) :=
  .time (.const ..) continuousOn_const

lemma Reed.Good.tracks {d : Reed} (hd : d.Good p r s) (hr : r.Good p s) :
    Track s r.L d.B ∧ Track s r.L d.C := by
  have hL := zero_lt_one.trans_le hr.lo
  have hJ := hr.reg.lin (l := 0) hL .jacobian (by decide)
  have hρ : CxRPer 0 r.L (fun t (_ : R3) => d.ρ t) s.I :=
    .of_time ⟨hd.regρ, _, hd.smallρ⟩
  have hD := hρ.lin0 hL (.map diagonal)
  have hB := hd.regB.cxRPer hL isCompact_Icc
  have hC := hd.regC.cxRPer hL isCompact_Icc
  have hB₀ := hB.of_le zero_le_one
  have hC₀ := hC.of_le zero_le_one
  have hm := BUCBil.bilin (d := 3) (ContinuousLinearMap.mul ℝ (Mat 3 3))
  refine ⟨⟨hd.regB, _, limited hL ?_, hd.eqB⟩, ⟨hd.regC, _, limited hL ?_, hd.eqC⟩⟩
  · exact ((hJ.bil0 hB₀ hL hm).sub (hB₀.bil0 hD hL hm) hL).sub
      (hr.reg.bil hB hL .advect (by decide) (by decide)) hL
  · exact ((hD.bil0 hC₀ hL hm).sub (hC₀.bil0 hJ hL hm) hL).sub
      (hr.reg.bil hC hL .advect (by decide) (by decide)) hL

lemma Kind.track_basis (K : Type) [RCLike K] (k : Kind) {d : Reed}
    (hd : d.Good p r s) (hr : r.Good p s) :
    Track s r.L (k.basis K d) := by
  have hL := zero_lt_one.trans_le hr.lo
  obtain ⟨hb, hc⟩ := hd.tracks hr
  cases k
  · exact hb.map hL ((ofRealMatCLM K).comp (transpCLM ℝ))
  · exact hc.map hL (ofRealMatCLM K)
  · have h := Track.const (s := s) (L := r.L) (1 : K →L[K] K)
    exact h

variable {χ : Field ℝ}

lemma track_mask (h : Mask r s χ) (hr : r.Good p s) :
    Track s r.L χ := by
  have hL := zero_lt_one.trans_le hr.lo
  have ha := hr.reg.bil (l := 0) (h.reg.cxRPer hL isCompact_Icc) hL .advect
    (by decide) (by decide)
  refine ⟨h.reg.of_le (by decide), _, limited hL ?_, h.passive⟩
  simpa only [zero_sub] using ha.neg hL

end

/-! ## Constructing lenses -/

namespace Weighted

variable (p : TierBudgets) (r : Arena) (s : Segment) (a : Air K)
  (χ : Field ℝ) {k : Kind}

/-- Pointwise conditions on frame N (in the region of interest).
It pays for stretching up to growth rate z, plus tiny error. -/
structure Sharp (N : Field (k.Op K)) (z : ℝ) (t : ℝ) (x : R3) : Prop where
  grad (i) (y) : ‖partialDeriv i (N t) x y‖ *
    (a.σ * p.tierBudget 159000 + ‖a.err r t x‖) ≤
      (p.tierBudget 0)⁻¹ * ‖N t x y‖
  damp (y) :
    ⟪N t x y,
      sweep N t x 1 (r.H t x) y + N t x (k.stretch (jacobian (a.v t) x) y)⟫ ≤
        z * ‖N t x y‖ ^ 2 + (p.tierBudget 0)⁻¹ * ‖N t x y‖ ^ 2
  strain' (y) :
    ‖N t x (k.stretch (jacobian (a.v' t) x) y)‖ ≤ (p.tierBudget 0)⁻¹ * ‖N t x y‖

abbrev Gauge (K : Type) (k : Kind) := Field (k.E K → ℝ)

def Matches (s : Segment) (O : Zone) (P : Gauge K k) (C : ℝ)
    (N : Field (k.Op K)) : Prop :=
  ∀ t ∈ s.I, ∀ x, O t x → ∀ y, ‖N t x y‖ ≤ C * P t x y ∧ P t x y ≤ C * ‖N t x y‖

structure Viable (p : TierBudgets) (σ : ℝ) (x : ℝ) : Prop where
  pos : 0 < x
  floor : σ ≠ 0 → (p.bond 156000)⁻¹ ≤ x

/-- To measure in gauge `P` relative to amplitude `A`, we need a comparable
frame `N`, sharp at interior points. -/
structure Focus (O : Zone) (P : Gauge K k) (C : ℝ) (A : ℝ → ℝ) : Prop where
  viable (t) : t ∈ s.I → Viable p a.σ (A t)
  cost : 1 ≤ C
  frame : ∃ N, Matches s O P C N ∧ Track s r.L N ∧
    (∀ t ∈ Ico s.a s.b, ∀ x, First (N t) x (p.bond 155000)) ∧
    ∃ g, HasDerivR A g s.I ∧ ContinuousOn g s.I ∧
      ∀ t ∈ Ico s.a s.b, ∀ x, (∀ᶠ y in 𝓝 x, O t y) →
        Sharp p r a N (g t / A t) t x

variable {p r s a χ} {t : ℝ} {x : R3} {d : Reed}

private lemma intertwine_le (h : d.C t x * d.B t x = 1) (P : Mat 3 3 K) (y) :
    ‖k.basis K d t x (k.stretch P y)‖ ≤
      ‖ofRealMat K (d.C t x) * P * ofRealMat K (d.B t x)‖ * ‖k.basis K d t x y‖ := by
  rw [← mul_apply_eq_comp, k.intertwine h, mul_apply_eq_comp]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right (k.norm_stretch _) (norm_nonneg _))

attribute [local trop_rule] Kind.norm_stretch norm_ofRealMat

/-- The sharp conditions follow from frame evolution, affordability
of spatial variations and of wind errors, and bounding the diagonal rates. -/
lemma sharp_basis (hr : r.Good p s) (ha : a.Good p r s)
    (hd : d.Good p r s) (ht : t ∈ Ico s.a s.b)
    (hb : ∀ᶠ y in 𝓝 x, BalanceAt p r a d t y)
    {z} (hz : ∀ i, k.growth (d.ρ t i) ≤ z) :
    Sharp p r a (k.basis K d) z t x := by
  have h := hb.self_of_nhds
  have hB := (hd.tracks hr).1.read ht x
  have hC := (hd.tracks hr).2.read ht x
  constructor
  · intro i y
    rw [k.pd_basis K hB hC (hb.mono fun _ h => h.dual), mul_apply_eq_comp]
    payfund [h.grad i, ha.diff.1]
  · intro y
    have hb' := swept hd.eqB ht (r.H t) x
    rw [sub_add_cancel] at hb'
    have hc' := swept hd.eqC ht (r.H t) x
    rw [sub_add_cancel] at hc'
    rw [k.sweep_basis K hB hC hb' hc', ha.jac_eq hr (Ico_subset_Icc_self ht),
      map_add, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, add_apply, map_add]
    rw [add_comm (k.basis K d t x (k.stretch (jacobian (a.err r t) x) y)), ← add_assoc,
      sub_add_cancel, inner_add_right]
    refine add_le_add (k.damping _ _ hz) ((real_inner_le_norm _ _).trans ?_)
    payfund [intertwine_le (k := k) h.dual (jacobian (a.err r t) x) y, h.strain]
  · exact fun y => (intertwine_le h.dual _ y).trans
      (mul_le_mul_of_nonneg_right h.strain' (norm_nonneg _))

/-- A coarse choice: don't change frame; allow a large growth rate. -/
lemma sharp_one (hr : r.Good p s) (ha : a.Good p r s)
    (ht : t ∈ s.I) (hm : MildAt p r a t x) :
    Sharp p r a (fun _ _ => (1 : k.Op K)) (p.tierBudget 111100) t x := by
  have hv : ‖jacobian (a.v t) x‖ ≤ p.tierBudget 111100 := by
    rw [ha.jac_eq hr ht x]
    have hH : SpatiallyPeriodic (1 : ℕ) r.L (r.H t) := (hr.reg.slice t ht).of_le (by decide)
    have hf := (hH.jetOn (zero_lt_one.trans_le hr.lo) x (mem_univ _)).fderiv_le one_pos le_rfl
    payfund [hm.strain, norm_jacobian_le (r.H t) x, hf, hr.bound t ht]
  constructor
  · intro i y; simp only [partialDeriv_const, zero_apply, norm_zero, zero_mul]; payfund []
  · intro y
    rw [sweep_const, zero_apply, zero_add]
    change ⟪y, k.stretch (jacobian (a.v t) x) y⟫ ≤ p.tierBudget 111100 * ‖y‖ ^ 2 + _
    payfund [real_inner_le_norm y (k.stretch (jacobian (a.v t) x) y), hv]
  · intro y
    change ‖k.stretch (jacobian (a.v' t) x) y‖ ≤ _ * ‖y‖
    payfund [hm.strain']

variable {O I : Zone} {P : Gauge K k} {C : ℝ} {A : ℝ → ℝ}

lemma focus_basis (h : Office p r s a) (hd : d.Good p r s)
    (hb : ∀ t ∈ s.I, ∀ x, O t x → BalanceAt p r a d t x)
    (hA : ∀ t ∈ s.I, Viable p a.σ (A t))
    (pace : KeepsPace s k d.ρ A) (hc : 1 ≤ C)
    (hm : Matches s O P C (k.basis K d)) :
    Focus p r s a O P C A := by
  have hr := h.arena
  obtain ⟨g, hg, hg', hz⟩ := pace
  refine ⟨hA, hc, _, hm, k.track_basis K hd hr, ?_, g, hg, hg', ?_⟩
  · intro t ht x
    have hL := zero_lt_one.trans_le hr.lo
    have hb := hd.smallB.first hd.regB hL (Ico_subset_Icc_self ht) x
    have hc := hd.smallC.first hd.regC hL (Ico_subset_Icc_self ht) x
    exact ⟨k.norm_frame K _ _ (by payfund []) hb.norm hc.norm,
      fun i => k.pd_basis_raw K ((hd.tracks hr).1.read ht x)
        ((hd.tracks hr).2.read ht x) i (hb.grad i) (hc.grad i)⟩
  · intro t ht x hx
    have ht' := Ico_subset_Icc_self ht
    refine sharp_basis hr h.air hd ht (hx.mono (hb _ ht')) (fun i => ?_)
    rw [le_div_iff₀ (hA _ ht').pos, mul_comm]
    exact hz _ ht' i

/-! The heat mask. Before exponentiating we trim to a slightly narrower
zone as time advances, for exact support even with inviscid drift errors. -/

def heat (p : TierBudgets) (x : ℝ) :=
  (Real.exp (p.tierBudget 157000 * Real.smoothTransition x) - 1) / (p.bond 157000 - 1)

private lemma den (p : TierBudgets) : 0 < p.bond 157000 - 1 :=
  sub_pos.mpr (by payfund [])

lemma heat_zero {x} (hx : x ≤ 0) : heat p x = 0 := by
  simp [heat, Real.smoothTransition.zero_of_nonpos hx]

lemma heat_nonneg (x) : 0 ≤ heat p x :=
  div_nonneg (sub_nonneg.mpr <| Real.one_le_exp <|
    mul_nonneg (p.pos _).le (Real.smoothTransition.nonneg x)) (den p).le

lemma heat_le (x) : heat p x ≤ 1 := by
  rw [heat, div_le_one (den p), sub_le_sub_iff_right, p.bond_eq, Real.exp_le_exp]
  exact mul_le_of_le_one_right (p.pos _).le (Real.smoothTransition.le_one x)

lemma heat_one {x} (hx : 1 ≤ x) : heat p x = 1 := by
  rw [heat, Real.smoothTransition.one_of_one_le hx, mul_one, ← p.bond_eq, div_self (den p).ne']

def glow (p : TierBudgets) (χ : Field ℝ) : Field ℝ :=
  fun t x => heat p (2 * χ t x - t)

private lemma glow_zero (ht : 0 ≤ t) (hx : ¬0 < χ t x) : glow p χ t x = 0 :=
  heat_zero (by linarith only [ht, not_lt.mp hx])

private lemma heat_diff (p : TierBudgets) (y : ℝ) : ∃ l : ℝ,
    HasDerivAt (heat p) l y ∧ 0 ≤ l ∧
    l ≤ p.tierBudget 157001 * (heat p y + 1 / (p.bond 157000 - 1)) := by
  have j := jetAt_smoothTransition (k := 1) y
  refine ⟨_, (((j.smooth.differentiableAt (by simp)).hasDerivAt.const_mul
    (p.tierBudget 157000)).exp.sub_const _).div_const _, ?_, ?_⟩
  · payfund [den p, Real.smoothTransition.monotone.deriv_nonneg (x := y)]
  · rw [heat, ← add_div, sub_add_cancel]
    have h := j.fderiv_le (by norm_num) le_rfl
    rw [← norm_deriv_eq_norm_fderiv] at h
    payfund [den p, h]

private lemma glow_sweep (p : TierBudgets) {L} (hL : 0 < L) (h : Track s L χ) :
    Track s L (glow p χ) ∧
      ∀ t ∈ Ico s.a s.b, ∀ x, ∃ l : ℝ,
        0 ≤ l ∧ l ≤ p.tierBudget 157001 * (glow p χ t x + 1 / (p.bond 157000 - 1)) ∧
        ∀ c v, sweep (glow p χ) t x c v = (2 * sweep χ t x c v - c) * l := by
  let T : Field ℝ := fun t _ => t
  let d : ℝ × ℝ →L[ℝ] ℝ := (2 : ℝ) • .fst ℝ ℝ ℝ - .snd ℝ ℝ ℝ
  have ht : Track s L T := .time (g := fun _ => 1)
    ⟨continuousOn_id, fun _ _ => (hasDerivAt_id' _).hasDerivWithinAt⟩
    continuousOn_const
  have hw := h.prod ht hL
  have hd := hw.map hL d
  refine ⟨hd.comp hL (A := heat p) (by unfold heat; fun_prop), fun t hu x => ?_⟩
  obtain ⟨l, hl, lo, hi⟩ := heat_diff p (d (χ t x, T t x))
  refine ⟨l, lo, hi, fun c v => (sweep_comp (hd.read hu x) hl.hasFDerivAt c v).trans ?_⟩
  rw [sweep_map (hw.read hu x), sweep_prod (h.read hu x) (ht.read hu x),
    show sweep T t x c v = c by
      simp [T, sweep, (hasDerivAt_id' t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)]]
  rfl

/-- The other half of the lens: a scalar weight opposing the
allowed growth rate z and confining the region. -/
structure Weight (p : TierBudgets) (a : Air K) (χ w : Field ℝ)
    (t : ℝ) (x : R3) (z : ℝ) : Prop where
  nonneg : 0 ≤ w t x
  crude : a.σ ≠ 0 → First (w t) x (p.bond 156500)
  shut : ¬0 < χ t x → w t x = 0
  rate : sweep w t x 1 (drift (a.v t) x) ≤ -w t x * z
  grad (i) : ‖partialDeriv i (w t) x‖ * (a.σ * p.tierBudget 158500) ≤
    (p.tierBudget 100)⁻¹ * w t x + (p.bond 156950)⁻¹

def weight (p : TierBudgets) (χ : Field ℝ) (A : ℝ → ℝ) (c : ℝ) : Field ℝ :=
  fun t x => c / A t * glow p χ t x

/-- Weight by glow (trimmed exponential heat mask) divided by
amplitude A, up to constant; then we get to oppose growth z = A'/A. -/
private lemma weighting (hs0 : s.Good) (hr : r.Good p s) (hσ : 0 ≤ a.σ)
    (hχ : Shelter p r s a χ)
    (hA : ∀ t ∈ s.I, Viable p a.σ (A t)) {g}
    (hg : HasDerivR A g s.I) (hc : ContinuousOn g s.I) {c} (hc' : c ∈ Icc (0 : ℝ) 1) :
    Track s r.L (weight p χ A c) ∧
    ∀ t ∈ Ico s.a s.b, ∀ x, Weight p a χ (weight p χ A c) t x (g t / A t) := by
  have hL := zero_lt_one.trans_le hr.lo
  have hn t (ht : t ∈ s.I) : A t ≠ 0 := (hA t ht).pos.ne'
  have hd : HasDerivR (fun t => c / A t) (fun t => (-c / (A t) ^ 2) * g t) s.I := by
    refine ⟨continuousOn_const.div hg.cont hn, fun t ht => ?_⟩
    exact ((hasDerivWithinAt_const t _ c).div (hg.deriv t ht) (hn t ht)).congr_deriv (by ring)
  have hT : Track s r.L (fun t _ => c / A t) :=
    .time hd ((continuousOn_const.div (hg.cont.pow 2)
      (fun t h => pow_ne_zero _ (hn t h))).mul hc)
  have hM := track_mask hχ.mask hr
  obtain ⟨hE, hsweep⟩ := glow_sweep p hL hM
  refine ⟨hT.bilin hE hL (.mul ℝ ℝ), fun t ht x => ?_⟩
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨l, lo, hi, hl⟩ := hsweep _ ht x
  have hs d v : sweep (weight p χ A c) t x d v =
      (d * ((-c / (A t) ^ 2) * g t)) * glow p χ t x +
      c / A t * ((2 * sweep χ t x d v - d) * l) := by
    rw [← hl]
    have hd' : sweep (fun t _ => c / A t) t x d v = d * ((-c / (A t) ^ 2) * g t) := by
      simp [sweep, (hd.right ht).derivWithin (uniqueDiffWithinAt_Ici t)]
    rw [← hd']
    exact sweep_bilin (hT.read ht x) (hE.read ht x) (.mul ℝ ℝ) d v
  have hp i : partialDeriv i (weight p χ A c t) x =
      c / A t * (2 * partialDeriv i (χ t) x * l) := by
    simpa [sweep_pd] using hs 0 (unitVec i)
  have he : 0 ≤ glow p χ t x := heat_nonneg _
  have he' : glow p χ t x ≤ 1 := heat_le _
  obtain ⟨ha, floor⟩ := hA t ht'
  obtain ⟨hc₀, hc₁⟩ := hc'
  have fee : p.bond 156999 ≤ p.bond 157000 - 1 :=
    le_sub_iff_add_le.mpr (by payfund [])
  have grad := hχ.grad _ ht' x
  constructor
  · unfold weight
    positivity
  · intro wet
    constructor
    · unfold weight
      payfund [floor wet, hc₀, hc₁, he, he']
    · intro i
      rw [hp]
      payfund [floor wet, hc₀, hc₁, he, he', lo, hi, fee, (hχ.small.first hM.reg hL ht' x).grad i]
  · intro hx
    rw [weight, glow_zero (hs0.lo.trans ht.1) hx, mul_zero]
  · -- It suffices to make the glow derivative nonpositive; this is
    -- why we advance the mask (the -t). Errors in χ advection cost <1/2.
    rw [hs, weight]
    refine (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) lo))).trans (by apply le_of_eq; ring)
    rw [swept hχ.mask.passive ht, advect_eq_fderiv, advect_eq_fderiv, zero_sub,
      neg_add_eq_sub, ← map_sub]
    apply le_trans (le_abs_self _)
    payfund [grad, hσ, drift_err a r t x]
  · intro i
    rw [hp, weight]
    by_cases e : a.σ = 0
    · payfund [e, hc₀, he, ha]
    payfund [floor e, hc₀, hc₁, he, hσ, lo, hi, fee, norm_partialDeriv_le (f := χ t) (x := x) i, grad]

/-! ## Combine the two into a lens -/

private lemma damping {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w b z ε : ℝ} (hw : 0 ≤ w) (hb : b ≤ -w * z) {v A B : E}
    (h : ⟪v, A + B⟫ ≤ z * ‖v‖ ^ 2 + ε * ‖v‖ ^ 2) :
    ⟪w • v, b • v + w • A + w • B⟫ ≤ ε * ‖w • v‖ ^ 2 := by
  rw [add_assoc, ← smul_add, real_inner_smul_left, inner_add_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  linear_combination (w ^ 2) * h + (w * ‖v‖ ^ 2) * hb

variable {N : Field (k.Op K)}

/-- Sharpness also pays for changing drift H→actual, thanks
to the gradient bound. -/
private lemma Sharp.actual {z} (h : Sharp p r a N z t x) (hσ : 0 ≤ a.σ) (y) :
    ⟪N t x y, sweep N t x 1 (drift (a.v t) x) y + N t x (k.stretch (jacobian (a.v t) x) y)⟫ ≤
      z * ‖N t x y‖ ^ 2 + 1e-20 * ‖N t x y‖ ^ 2 := by
  let D := sweep N t x 1 (drift (a.v t) x) y
  let H := sweep N t x 1 (r.H t x) y
  have hsmall : ‖D - H‖ ≤ 1e-21 * ‖N t x y‖ := by
    let e := drift (a.v t) x - r.H t x
    unfold D H sweep
    rw [← sub_apply, add_sub_add_left_eq_sub, ← map_sub, ← advect_eq_fderiv (fun _ => e)]
    unfold advect
    rw [sum_apply]
    refine (norm_sum_le_of_le Finset.univ (n := fun _ => 1e-22 * ‖N t x y‖) ?_).trans ?_
    · intro i _
      rw [smul_apply]
      payfund [PiLp.norm_apply_le e i, show ‖e‖ ≤ _ from drift_err a r t x, h.grad i y, hσ]
    · rw [Fin.sum_univ_three]; pay []
  change ⟪_, D + _⟫ ≤ _
  rw [← sub_add_cancel D H, add_assoc, inner_add_right]
  refine (add_le_add (real_inner_le_norm _ _) (h.damp y)).trans ?_
  rw [add_left_comm]
  exact add_le_add le_rfl (by payfund [hsmall])

/-- Weight × sharp frame (sharp wherever χ>0) satisfies all
pointwise lens conditions. -/
private lemma clear {w : Field ℝ} {z} (hσ : 0 ≤ a.σ)
    (hw : Weight p a χ w t x z) (hr : Reads w t x)
    (hN : Reads N t x) (hc : First (N t) x (p.bond 155000))
    (h : 0 < χ t x → Sharp p r a N z t x) :
    Lens.Clears p a χ (fun t x => w t x • N t x) t x := by
  have hs c v : sweep (fun t x => w t x • N t x) t x c v =
      sweep w t x c v • N t x + w t x • sweep N t x c v :=
    sweep_bilin hr hN (.lsmul ℝ ℝ) c v
  have hp i : partialDeriv i (fun x => w t x • N t x) x =
      partialDeriv i (w t) x • N t x + w t x • partialDeriv i (N t) x := by
    simpa only [sweep_pd] using hs 0 (unitVec i)
  constructor
  · intro hx
    rw [hw.shut hx, zero_smul]
  · intro i y
    simp only [hp, add_apply, smul_apply]
    by_cases hx : 0 < χ t x
    · payfund [hσ, hw.nonneg, hw.grad i, (h hx).grad i y, hc.norm]
    · payfund [hσ, hw.shut hx, hw.grad i, hc.norm]
  · intro y
    simp only [hs, add_apply, smul_apply]
    by_cases hx : 0 < χ t x
    · exact damping hw.nonneg hw.rate ((h hx).actual hσ y)
    · simp [hw.shut hx]
  · intro y
    rw [smul_apply, smul_apply]
    by_cases hx : 0 < χ t x
    · payfund [(h hx).strain' y]
    · simp [hw.shut hx]
  · intro wet
    constructor
    · payfund [(hw.crude wet).norm, hc.norm]
    · intro i
      rw [hp]
      payfund [(hw.crude wet).norm, (hw.crude wet).grad i, hc.norm, hc.grad i]

/-! ## Apply the lens law -/

def Priced (O : Zone) (P : Gauge K k) (f g : Field (k.E K)) (t : ℝ) (b : ℝ) : Prop :=
  ∀ x, O t x → P t x (f t x) ≤ b ∧ P t x (g t x) ≤ b

/-- Price in the gauge, including glow weight. Good for retaining
localization in a chain of estimates, even in different frames. -/
def Holds (p : TierBudgets) (O : Zone) (χ : Field ℝ) (P : Gauge K k)
    (f g : Field (k.E K)) : ℝ → ℝ → Prop :=
  Priced O (fun t x y => glow p χ t x * P t x y) f g

omit [RCLike K] in
lemma holds_mono {f g : Field (k.E K)} : Monotone (Holds p O χ P f g t) :=
  fun _ _ h u x hx => ⟨(u x hx).1.trans h, (u x hx).2.trans h⟩

omit [RCLike K] in
lemma holds {f g : Field (k.E K)} {b} (hb : 0 ≤ b) (h : Priced O P f g t b) :
    Holds p O χ P f g t b := by
  intro x hx
  have lo : 0 ≤ glow p χ t x := heat_nonneg _
  have hi : glow p χ t x ≤ 1 := heat_le _
  dsimp only
  constructor <;> pay [hb, h x hx, lo, hi]

variable {u : Load K k} (h : Carries p r s a O I χ u)
include h

lemma finish (ht : t ∈ s.I) {b d : ℝ} (hh : Holds p O χ P u.f u.g t b)
    (hd : b ≤ d) :
    Priced I P u.f u.g t d := by
  intro x hx
  have hi := h.cuts.2 _ ht _ hx
  have hg : glow p χ t x = 1 := heat_one (by rw [hi]; linarith only [ht.2, h.segment.hi])
  have hx' := h.cuts.1 _ ht x (by rw [hi]; exact zero_lt_one)
  simpa only [hg, one_mul] using holds_mono hd hh x hx'

/-- The sharp estimate at cost C per gauge conversion. By `finish`,
this gives an unweighted estimate (on the inner zone). -/
lemma law (hp : Focus p r s a O P C A)
    (hi : Holds p O χ P u.f u.g s.a (A s.a))
    (hf : ∀ t ∈ s.I, Priced O P u.F u.G t (A t))
    (ht : t ∈ s.I) :
    Holds p O χ P u.f u.g t (1e30 * C ^ 2 * A t) := by
  obtain ⟨ha, hc, N, comp, track, crude, g, hg, brc, sharp⟩ := hp
  obtain ⟨hw, hw'⟩ := weighting h.segment h.arena h.air.diff.1 h.shelter ha hg brc
    (show 1e-24 / C ∈ Icc (0 : ℝ) 1 by constructor <;> pay [hc])
  let M t x := weight p χ A (1e-24 / C) t x • N t x
  have hm : Lens.Valid p r s a χ M := by
    refine ⟨hw.bilin track (zero_lt_one.trans_le h.arena.lo) (.lsmul ℝ ℝ), fun t ht x =>
      clear h.air.diff.1 (hw' _ ht _) (hw.read ht x) (track.read ht x)
        (crude _ ht _) (fun hx => sharp _ ht _ ?_)⟩
    have ht' := Ico_subset_Icc_self ht
    filter_upwards [(h.shelter.mask.reg.slice _ ht').smooth.continuous.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    exact h.cuts.1 _ ht' _ hy
  have low t x : 0 ≤ glow p χ t x := heat_nonneg _
  have fee {f g} {t} (ht : t ∈ s.I) (z : Holds p O χ P f g t (A t)) {b} (hb : 1e-20 ≤ b) (x) :
      ‖Lens.image M f t x‖ ≤ b ∧ ‖Lens.image M g t x‖ ≤ b := by
    by_cases hx : 0 < χ t x
    · have ho := h.cuts.1 _ ht _ hx
      have scale {y} (z : glow p χ t x * P t x y ≤ A t) : ‖M t x y‖ ≤ b := by
        simp only [M, weight, smul_apply]
        pay [z, comp _ ht _ ho y, (ha t ht).pos, low t x, hc, hb]
      exact (z x ho).imp scale scale
    · simp only [Lens.image, M, weight, glow_zero (h.segment.lo.trans ht.1) hx,
        mul_zero, zero_smul, zero_apply, norm_zero, and_self]
      pay [hb]
  intro x hx
  have scale {y} (z : ‖M t x y‖ ≤ 1) :
      glow p χ t x * P t x y ≤ 1e30 * C ^ 2 * A t := by
    simp only [M, weight, smul_apply] at z
    pay [z, comp _ ht _ hx y, hc, (ha t ht).pos, low t x]
  exact (Lens.law h hm (fee ⟨le_rfl, h.segment.le⟩ hi (by pay))
    (fun t ht => fee ht (holds (ha t ht).pos.le (hf _ ht)) le_rfl) t ht x).imp scale scale

end Weighted
end VorticityPreparation.LayerGeneration.Phys.LP

end

end OAI.MathematicalPhysics.NavierStokes
