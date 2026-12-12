module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingFrameEstimates
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-!
# Primitive decay via the turn z ↦ z+1 up on the half-plane
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Matrix Set FiberVariation
open scoped Matrix.Norms.Operator

variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

lemma DecaysOnStrip.turn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E}
    (df : ∀ᶠ z in sky, DifferentiableAt ℝ f z)
    (h : DecaysOnStrip 2 (fun z => fderiv ℝ f z 1)) :
    DecaysOnStrip 1 (fun z => f z - f (z+1)) := by
  obtain ⟨r,K,hr,h1,hK,h⟩ := h
  obtain ⟨d,-,hd⟩ := sky_basis.mem_iff.mp (df.and (strip_iff.mp h))
  refine ⟨_,_,hr,h1,hK,strip_iff.mpr ?_⟩
  filter_upwards [in_sky d] with z hz hz'
  let l (t : ℝ) := z + t
  have im (t) : (l t).im = z.im := by simp [l]
  have hi (t) : l t ∈ plane d := by
    change d < (l t).im
    rw [im]
    exact hz
  have g (t) : HasDerivAt (f ∘ l) (fderiv ℝ f (l t) 1) t := by
    apply (hd (hi t)).1.hasFDerivAt.comp_hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_add _
  have b (t) (ht : t ∈ Ico 0 1) : ‖fderiv ℝ f (l t) 1‖ ≤ K * r ^ level z := by
    have e : level (l t) = level z := by rw [level, im]; rfl
    rw [← e]
    apply (hd (hi t)).2
    simp [l]
    rw [abs_le] at *
    rcases ht with ⟨a,b⟩
    constructor <;> linarith
  rw [norm_sub_rev]
  simpa [l] using norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun t _ => (g t).continuousAt.continuousWithinAt)
    (fun t _ => (g t).hasDerivWithinAt) b 1 (right_mem_Icc.mpr zero_le_one)

variable {o : Option ℂ} {y : ℂ → Y} {f a b : Y → n → ℂ}

def wrap (C : FiberVariation n Y) (o : Option ℂ) (a : Y → n → ℂ) (x) :=
  (C.z x - place o) • a x

def Sail (C : FiberVariation n Y) (o : Option ℂ) (f : Y → n → ℂ) : Prop :=
  ∃ K : ℝ, ∀ᶠ x in comap C.z (tide o),
    ‖(mast C o x)⁻¹.val *ᵥ f x‖ ≤ K

variable [TopologicalSpace Y]

lemma Wing.dom (w : Wing C o y) (h : Sail C o f) :
    ∃ K : ℝ, ∀ᶠ z in sky, ‖f (y z)‖ ≤ K * ‖(mast C o (y z)).val‖ := by
  obtain ⟨K,k⟩ := h
  refine ⟨K, ?_⟩
  filter_upwards [(tendsto_comap_iff.mpr w.tendsto).eventually k] with z hz
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  refine le_trans ?_ (linfty_opNorm_mulVec ..)
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma Wing.sail (w : Wing C o y) (fa : DecaysOnStrip 2 (fun z => (mast C o (y z)).val))
    (h : Sail C o f) : DecaysOnStrip 1 (f ∘ y) := by
  obtain ⟨K,k⟩ := w.dom h
  exact (fa.mono (by norm_num)).of_mul K (k.filter_mono (strip_le _))

lemma Wing.turn (w : Wing C o y) (m : Mild C o y) (hf : C.Agrees f) :
    ∃ A : Matrix n n ℂ, ∀ᶠ z in sky,
      f (y z) = A *ᵥ (f (y z) - f (y (z+1))) := by
  obtain ⟨M,u,e⟩ := m.mon
  refine ⟨u.unit⁻¹.val, ?_⟩
  filter_upwards [e,w.round] with z e hz
  rw [hf _ _ hz, e]
  have p := congrArg (fun N => N *ᵥ f (y z)) u.unit.inv_mul
  simp only [← mulVec_mulVec, IsUnit.unit_spec, sub_mulVec, one_mulVec] at p
  exact p.symm

structure Air (C : FiberVariation n Y) (o : Option ℂ) (f a b : Y → n → ℂ) : Prop where
  agrees : C.Agrees f
  wa : Sail C o (wrap C o a)
  wb : Sail C o (wrap C o b)
  d {x t} : Branch C.z x t →
    DifferentiableAt ℝ (f ∘ x) t ∧
    ∀ v, fderiv ℝ (f ∘ x) t v =
      v • a (x t) - star (v • b (x t))

lemma Air.wind (h : Air C o f a b) (w : Wing C o y) :
    ∀ᶠ z in sky, DifferentiableAt ℝ (f ∘ y) z ∧
      fderiv ℝ (f ∘ y) z 1 =
      signTau o • wrap C o a (y z) - star (signTau o • wrap C o b (y z)) := by
  filter_upwards [w.factor, w.eq] with z hx e
  obtain ⟨x,hx,e'⟩ := hx
  have eg : f ∘ y =ᶠ[𝓝 z] (f ∘ x) ∘ base o :=
    e'.mono (fun _ h => congrArg f h)
  obtain ⟨dx,hx⟩ := h.d hx
  have d := (dx.hasFDerivAt.comp z ((base_der o z).hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq eg
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.fderiv, ContinuousLinearMap.comp_apply, hx]
  unfold wrap
  rw [show C.z (y z) = _ from e, e'.self_of_nhds]
  simp [smul_smul]

lemma Air.fades (h : Air C o f a b) (w : Wing C o y)
    (m : Mild C o y) (fa : DecaysOnStrip 2 (fun z => (mast C o (y z)).val)) : DecaysOnStrip 1 (f ∘ y) := by
  have hw := h.wind w
  have d : DecaysOnStrip 2 (fun z => fderiv ℝ (f ∘ y) z 1) := by
    obtain ⟨K,k⟩ := w.dom h.wa
    obtain ⟨L,l⟩ := w.dom h.wb
    apply fa.of_mul (‖signTau o‖ * (K + L))
    apply Eventually.filter_mono (strip_le _)
    filter_upwards [hw,k,l] with z hz k l
    rw [hz.2, mul_assoc, add_mul]
    refine (norm_sub_le ..).trans ?_
    rw [norm_star, norm_smul, norm_smul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add k l) (norm_nonneg _)
  obtain ⟨A,e⟩ := w.turn m h.agrees
  apply (d.turn (hw.mono (fun _ => And.left))).of_mul ‖A‖
  filter_upwards [e.filter_mono (strip_le _)] with z hz
  conv_lhs => rw [Function.comp_apply, hz]
  exact linfty_opNorm_mulVec ..

/-- A smallness conclusion after converting back to the puncture lattice. -/
def WithinBound (C : FiberVariation n Y) (o : Option ℂ) (f : Y → n → ℂ) : Prop :=
  ∃ l : Filter Y, map C.z l = tide o ∧
    Tendsto (fun x => coord C o x • ((mast C o x)⁻¹.val *ᵥ f x)) l (𝓝 0)

lemma Wing.light (w : Wing C o y) (m : Mild C o y) (f0 : DecaysOnStrip 1 (f ∘ y)) : WithinBound C o f := by
  refine ⟨_, w.full, tendsto_map'_iff.mpr ?_⟩
  have t := m.inv.norm.mul f0.zero.norm
  rw [norm_zero, zero_mul] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [w.factor_coord.filter_mono (strip_le _)] with z hz
  obtain ⟨x,hx,e⟩ := hz
  have eq : coord C o (y z) = q z := e.self_of_nhds.symm ▸ hx.2.self_of_nhds
  rw [Function.comp_apply, eq, ← smul_mulVec]
  exact linfty_opNorm_mulVec ..

lemma Wing.cold (w : Wing C o y) (h : C.Good)
    (f0 : DecaysOnStrip 1 (f ∘ y)) (b0 : DecaysOnStrip 1 (wrap C o b ∘ y)) :
    Cold C (place o) (tide o) f b := by
  refine ⟨_, w.full.ge, tendsto_map'_iff.mpr f0.zero, tendsto_map'_iff.mpr b0.zero, fun p => ?_⟩
  apply tendsto_map'_iff.mpr
  apply (f0.lower (B := C.B) (f := C.F ∘ y) _ p).zero
  filter_upwards [w.factor] with z hx
  obtain ⟨x,hx,e⟩ := hx
  exact ⟨(h.anti _).1, ((h.horizontal hx).comp (base_an o z)).congr
    (e.symm.mono (fun _ h => congrArg C.F h))⟩

lemma Air.calm {R} (h : Air C o f a b) (g : C.Good)
    (log : LogAt (coord C o) (mast C o) R) (band : Band R) :
    Cold C (place o) (tide o) f b ∧ WithinBound C o f := by
  obtain ⟨y,w⟩ := lift g o
  have m := w.mild log band
  have fa := w.fades log (residueStrip_band band)
  have f0 := h.fades w m fa
  exact ⟨w.cold g f0 (w.sail fa h.wb), w.light m f0⟩
