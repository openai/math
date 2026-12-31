module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignQuant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Requant: polished quantization
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Function

variable {n : ℕ} {I J : Type}

lemma skin_apply (a : MSym n I J) (z : PS n) :
    skinPhase a z = min 1 (max 0 (rad z.2 - 2)) • a z := by
  exact Complex.coe_smul ..

lemma skin_zero (a : MSym n I J) {z : PS n} (hz : rad z.2 ≤ 2) : skinPhase a z = 0 := by
  rw [skin_apply, max_eq_left (sub_nonpos.mpr hz), min_eq_right zero_le_one, zero_smul]

lemma skin_one (a : MSym n I J) {z : PS n} (hz : 3 ≤ rad z.2) : skinPhase a z = a z := by
  rw [skin_apply, min_eq_left (le_max_of_le_right (by linarith)), one_smul]

lemma skin_star (a : MSym n I J) (z : PS n) :
    skinPhase (fun y => (a y)ᴴ) z = (skinPhase a z)ᴴ := by simp [skin_apply]

lemma polishAt_star (a : MSym n I J) (δ N) (z : PS n) :
    polishAt δ N (fun y => (a y)ᴴ) z = (polishAt δ N a z)ᴴ := by
  simp only [polishAt, LinearMap.comp_apply]
  rw [funext (skin_star a)]
  exact moll_conjTranspose ..

variable [Fintype I] [Fintype J]

section Param

variable {P : Type*} [TopologicalSpace P] {T : Set P} {a : P → MSym n I J}

lemma continuousOn_skin
    (ha : ContinuousOn (uncurry a) (T ×ˢ freqExterior n)) :
    ContinuousOn (uncurry fun p => skinPhase (a p)) (T ×ˢ univ) := by
  have hr : Continuous (fun x : P × PS n => rad x.2.2) := continuous_rad.comp continuous_snd.snd
  intro x hx
  by_cases h : 1 < rad x.2.2
  · unfold uncurry
    simp only [skin_apply]
    refine (continuous_const.min
      (continuous_const.max (hr.sub continuous_const))).continuousWithinAt.smul
        ((ha x ⟨hx.1, h⟩).mono_of_mem_nhdsWithin ?_)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hr.continuousAt.eventually (lt_mem_nhds h))]
      with y hy hy'
    exact ⟨hy.1, hy'⟩
  · have hx : rad x.2.2 < 2 := by linarith
    exact (continuousAt_const (y := 0)).congr
      ((hr.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => (skin_zero _ hy.le).symm)
      |>.continuousWithinAt

lemma continuousOn_polish
    (ha : ContinuousOn (uncurry a) (T ×ˢ freqExterior n)) (δ N) :
    ContinuousOn (uncurry fun p => polishAt δ N (a p)) (T ×ˢ univ) :=
  continuousOn_moll (continuousOn_skin ha) _ _ _

end Param

lemma deriv_polish {T : Set ℝ} {a a' : ℝ → MSym n I J} (hT : IsPreconnected T)
    (hc : ContinuousOn (uncurry a) (T ×ˢ freqExterior n))
    (hc' : ContinuousOn (uncurry a') (T ×ˢ freqExterior n))
    (hd : ∀ t ∈ T, ∀ z ∈ freqExterior n, HasDerivWithinAt (fun s => a s z) (a' t z) T t)
    (δ N) (t) (ht : t ∈ T) (z) :
    HasDerivWithinAt (fun s => polishAt δ N (a s) z) (polishAt δ N (a' t) z) T t := by
  refine moll_deriv hT (continuousOn_skin hc) (continuousOn_skin hc')
    (fun t ht z => ?_) ht (1-δ) δ N z
  by_cases hz : rad z.2 ≤ 2
  · simp only [skin_zero _ hz]
    exact hasDerivWithinAt_const ..
  · simp only [skin_apply]
    exact (hd t ht z (show 1 < rad z.2 by linarith)) |>.const_smul (min 1 (max 0 (rad z.2 - 2)))

private lemma cont_joint {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {a : X → Y} (h : ContinuousOn a S) {F : (X → Y) → (X → Y)}
    (hF : ∀ b : Unit → X → Y, ContinuousOn (uncurry b) (univ ×ˢ S) →
      ContinuousOn (uncurry fun p => F (b p)) (univ ×ˢ univ)) :
    Continuous (F a) :=
  continuousOn_univ.mp
    ((hF (fun _ => a)
      (h.comp continuous_snd.continuousOn (fun _ hz => hz.2))).comp
        ((continuous_const (y := ())).prodMk continuous_id).continuousOn
        (fun _ _ => ⟨trivial,trivial⟩))

lemma continuous_skin {a : MSym n I J} (h : ContinuousOn a (freqExterior n)) :
    Continuous (skinPhase a) :=
  cont_joint h (F := skinPhase) (fun _ => continuousOn_skin)

variable {b : Budget} {m : ℝ} {a : Hy (MSym n I J)}

lemma norm_skin (a : MSym n I J) (z : PS n) : ‖skinPhase a z‖ ≤ ‖a z‖ := by
  rw [skin_apply, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (le_max_left ..))]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)

lemma ExteriorSym.skin (ha : ExteriorSym b m a) (ρ δ : ℝ) :
    RawSym b ρ δ m 0 (skinPhase a) := by
  refine .of_continuous (fun _ => ha.per.mono fun h ξ x q => ?_)
    (ha.cont.mono fun hc => continuous_skin hc) (fun z _ => ?_)
  · by_cases hz : rad ξ ≤ 2
    · dsimp only
      rw [skin_zero, skin_zero] <;> exact hz
    · simp only [skin_apply]
      exact congrArg (_ • ·) (h ξ (by linarith) x q)
  · by_cases hz : Ev (z ∈ freqExterior n)
    · exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_skin a z))) (ha.bd _ hz)
    · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) .zero
      filter_upwards [ev_not.mpr hz] with i hi
      rw [skin_zero, norm_zero]
      exact (le_of_not_gt hi).trans (by norm_num)

variable [QTAPI] {δ : ℝ}

lemma ExteriorSym.polish (ha : ExteriorSym b m a) (good : QTGood (1-δ) δ) (N) :
    Symb b (1-δ) δ m (polishAt δ N a) :=
  QTAPI.moll_symbol (ha.skin 1 0) good N

lemma polish_error {δ' : ℝ} {N k : ℕ} (ja : HighJet b (1-δ') δ' m k a)
    (good : QTGood (1-δ) δ) (hk : k ≤ N) :
    HighBd b (m - k * (δ - δ')) (polishAt δ N a - a) := by
  have e : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z = skinPhase a z) :=
    fun z hz => (rad_gt_high hz 3).mono fun h => (skin_one _ h.le).symm
  exact (QTAPI.moll_error (ε := δ - δ') (ja.congr_high e) good
    (by rarith) (by rarith) hk).congr_high fun z hz =>
      (e z hz).mono fun h => congrArg (_ - ·) h.symm

variable [QuantBaseAPI]

private lemma via_polish (ha : ExteriorSym b m a) (hδ : 0 ≤ δ) (hs : δ < 1/200)
    (N) {g : ℝ} (hg : 0 ≤ g) :
    Quant b m g (polishAt δ N a) (requantAt δ N a) true := by
  simp only [requantAt, LinearMap.comp_apply]
  exact .ofWeyl ⟨_, hδ, hs, ha.polish ⟨hδ, by linarith, by linarith⟩ N⟩ hg

theorem requantAPI : RequantAPI where
  ps_requantAt ha hδ hs N := (via_polish ha hδ hs N (g := 0) le_rfl).ps
  quant_requantAt ha ja hδ' hle hs hk :=
    (via_polish ha (hδ'.trans hle) hs _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
      |>.congrRaw (polish_error ja ⟨hδ'.trans hle, by linarith, by linarith⟩ hk)
  entryContinuousOn_requantAt hc δ N j i := by
    simp only [requantAt, LinearMap.comp_apply]
    exact qt_param_cont (continuousOn_polish hc δ N) _ j i
  entryDerivOn_requantAt hT hc hc' hd δ N j i t ht := by
    simp only [requantAt, LinearMap.comp_apply]
    exact qt_param_deriv hT (continuousOn_polish hc δ N)
      (continuousOn_polish hc' δ N) (deriv_polish hT hc hc' hd δ N) ht _ j i
  mat_requantAt_star a δ N j i := by
    simp only [requantAt, LinearMap.comp_apply]
    rw [funext (polishAt_star a δ N), ← mat_adjoint_weyl, mat_adj]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
