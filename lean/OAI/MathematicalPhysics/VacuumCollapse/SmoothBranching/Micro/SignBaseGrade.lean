module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homogeneous symbol estimates for wave coefficients and rates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {b : Budget} {k n : ℕ} {I E : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace UnitGrade

variable {m l : ℝ}

protected lemma rpow {a : Hy (PS n → ℝ)}
    (ha : UnitGrade b k m a) (hp : Ev (∀ z, z.2 ≠ 0 → 0 < a z))
    (hl : ∀ z : Hy (PS n), Ev (rad z.2 = 1) → a z ≐[b] 1) (r : ℝ) :
    UnitGrade b k (m*r) (fun z => a z ^ r) := by
  constructor
  · filter_upwards [ha.1, hp] with j h hp
    refine ⟨fun hz => (h.cd hz).rpow_const_of_ne (hp _ hz).ne', ?_, ?_⟩
    · intro z hz c hc
      rw [h.dil hz hc, smul_eq_mul, smul_eq_mul,
        Real.mul_rpow (Real.rpow_nonneg hc.le _) (hp _ hz).le, Real.rpow_mul hc.le]
    · intro z hz i
      rw [h.deck hz]
  intro z hz
  have h := hl z hz
  have hp' : Ev (0 < a z) := (hp.and hz).mono fun p =>
    p.1 z (rad_eq_zero.not.mp (ne_zero_of_eq_one p.2))
  apply (jetAt_rpow ((ha.2 _ hz).mono h.2) hp' r).mono
  simpa only [Real.one_rpow] using (rpow_same h hp' (.of_forall zero_lt_one) r).1

lemma congr {a c : Hy (PS n → E)} (ha : UnitGrade b k m a)
    (he : Ev (a = c)) : UnitGrade b k m c :=
  ⟨(ha.1.and he).mono (fun ⟨h,e⟩ => Eq.mp (congrArg (HClass k m) e) h), fun z hz =>
    (ha.2 z hz).congr (he.mono fun e => .of_forall (congrFun e.symm))⟩

lemma freq (i : Fin n) : UnitGrade b k 1 (fun z : PS n => z.2 i) := by
  refine of_hClass ⟨fun _ => ?_, fun _ _ _ => ?_, fun _ _ => rfl⟩
  · exact ((ContinuousLinearMap.proj i).comp (.snd ℝ (V n) (V n))).contDiff.contDiffAt
  · rw [Real.rpow_one]; rfl

protected lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    {a c : Hy (PS n → R)}
    (ha : UnitGrade b k m a) (hc : UnitGrade b k l c) :
    UnitGrade b k (m+l) (fun z => a z * c z) :=
  ha.smul hc

lemma ofReal {a : Hy (PS n → ℝ)} (ha : UnitGrade b k m a) :
    UnitGrade b k m (fun z => (a z : ℂ)) :=
  ha.map Complex.ofRealCLM

end UnitGrade

/-! ## Space coefficients -/

section

variable [FiniteDimensional ℝ E] {f : Hy (V n → E)}

lemma space_rawSym {l : ℕ∞}
    (hf : ∀ j : ℕ, j ≤ l → ∃ s : ℝ, f ≲g[b, torGauge (sob s)] 1 ∧ ↑j + n/2 < s) :
    RawSym b 1 0 0 l (fun z => f z.1) where
  periodic _ := by
    obtain ⟨s, h, -⟩ := hf 0 (by simp)
    exact h.mem.mono fun h _ => (torGauge_mem_iff.mp h).1
  jetAt z _ j hj := by
    obtain ⟨s, h, hs⟩ := hf j hj
    simp only [symZoom, zoom, neg_zero, Real.rpow_zero, one_smul]
    have t := (h.tor_jet hs (z.1 + 0)).comp_add_left z.1
    have p : JetAt b j 1 (fun z : PS n => z.1) 0 := (JetAt.id (.const _)).fst
    exact p.comp_left t (.const _)

lemma tor_space_raw {s : ℝ} (hf : f ≲g[b, torGauge (sob s)] 1) (hs : ↑k + n/2 < s) :
    RawSym b 1 0 0 k (fun z => f z.1) :=
  space_rawSym fun _ hj => ⟨s, hf, lt_of_le_of_lt (by gcongr; exact_mod_cast hj) hs⟩

lemma tor_space {s : ℝ} (hf : f ≲g[b, torGauge (sob s)] 1) (hs : ↑k + n/2 < s) :
    UnitGrade b k 0 (fun z => f z.1) := by
  constructor
  · have h : Ev (∀ x, ContDiffAt ℝ k f x) := ev_forall.mpr fun x => (hf.tor_jet hs x).cd
    exact (hf.mem.and h).mono fun p =>
      .space (torGauge_mem_iff.mp p.1).1 (contDiff_iff_contDiffAt.mpr p.2)
  · intro z _
    have e : Ev (zoom 1 1 0 z = z) := .of_forall (by simp [zoom])
    have h := (tor_space_raw hf hs).zoom_at trivial le_rfl e
      (by simp only [neg_zero, Real.rpow_zero]; exact .rfl)
      (by
        simp only [Real.rpow_one]
        exact .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _)))
    simpa only [zoom, Real.rpow_zero, one_smul, Prod.fst_zero, zero_add] using h

end

lemma fderiv_space (f : V n → E) (z v : PS n) :
    fderiv ℝ (fun z : PS n => f z.1) z v = fderiv ℝ f z.1 v.1 := by
  by_cases h : DifferentiableAt ℝ f z.1
  · change fderiv ℝ (f ∘ Prod.fst) z v = _
    rw [(h.hasFDerivAt.comp z hasFDerivAt_fst).fderiv]
    rfl
  · have h' : ¬DifferentiableAt ℝ (fun z : PS n => f z.1) z :=
      fun g => h (DifferentiableAt.comp (g := fun z : PS n => f z.1)
        (f := fun x => (x,z.2)) z.1 g (differentiableAt_id.prodMk (differentiableAt_const z.2)))
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]
    rfl

lemma px_space (f : V n → E) (i : Fin n) :
    px i (fun z => f z.1) = fun z => pd i f z.1 :=
  funext fun z => fderiv_space f z _

lemma pξ_space (f : V n → E) (i : Fin n) :
    pξ i (fun z => f z.1) = 0 :=
  funext fun z => by rw [pξ, fderiv_space, map_zero]; rfl

lemma UnitGrade.space_pd {f : Hy (V n → E)}
    (hf : UnitGrade b (k+1) 0 (fun z => f z.1)) (i : Fin n) :
    UnitGrade b k 0 (fun z => pd i f z.1) := by
  simpa only [px_space] using hf.px i

namespace UnitGrade

protected lemma radialRate {p : Hy (PS n → ℝ)} (hp : UnitGrade b (k+1) 1 p) :
    UnitGrade b k 0 (radialRate p) := by
  have h : UnitGrade b k (-1) (fun z : PS n => (rad z.2)⁻¹) := by
    simp only [← Real.rpow_neg_one]
    exact .freqRad (-1)
  unfold Micro.radialRate
  simp only [div_eq_mul_inv]
  refine UnitGrade.order (UnitGrade.mul (m := 1) (.sum ?_) h) (by norm_num)
  intro i _
  exact (((h.mul (.freq i)).order (neg_add_cancel _)).mul (hp.px i).neg).order (zero_add _)

protected lemma sobShift [Fintype I] [DecidableEq I] {p : Hy (PS n → ℝ)}
    {a : Hy (MSym n I I)} (hp : UnitGrade b (k+1) 1 p)
    (ha : UnitGrade b k 0 a) (s : ℝ) :
    UnitGrade b k 0 (sobShift s p a) := by
  unfold Micro.sobShift
  simp only [freqRad_rate]
  exact ha.add (((hp.radialRate.const_smul s).smul (.const 1)).order (zero_add _))

end UnitGrade

/-! ## Wave coefficients -/

variable [Fintype I]

namespace WC

def pickA (i j : Fin (n+1)) : WCVal n I →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def pickB (i : Fin (n+1)) : WCVal n I →L[ℝ] Matrix I I ℂ :=
  .comp (.proj i) (.comp (.fst ..) (.snd ..))

end WC

/-- Space coefficients as homogeneous symbols. -/
def SpaceGrade (b : Budget) (k : ℕ) (w : Hy (WC n I)) : Prop :=
  UnitGrade b k 0 (fun z => w z.1)

namespace SpaceGrade

variable {w : Hy (WC n I)}

lemma of_tor (hn : n ≤ 4) (hf : w ≲g[b, torGauge (sob 50000)] 1) :
    SpaceGrade b 1002 w :=
  tor_space hf (by have : (n:ℝ) ≤ 4 := (by exact_mod_cast hn); push_cast; linarith)

lemma grade (hw : SpaceGrade b k w) : UnitGrade b k 0 (fun z => w z.1) := hw

lemma c (hw : SpaceGrade b k w) (i j : Fin n) :
    UnitGrade b k 0 (fun z => w.c z.1 i j) :=
  hw.grade.map (WC.pickA i.succ j.succ)

lemma d (hw : SpaceGrade b k w) (i : Fin n) :
    UnitGrade b k 0 (fun z => w.d z.1 i) :=
  hw.grade.map (WC.pickA 0 i.succ)

lemma L (hw : SpaceGrade b k w) (i : Fin n) :
    UnitGrade b k 0 (fun z => w.L z.1 i) :=
  hw.grade.map (WC.pickB i.succ)

lemma L0 (hw : SpaceGrade b k w) : UnitGrade b k 0 (fun z => w.L0 z.1) :=
  hw.grade.map (WC.pickB 0)

lemma D (hw : SpaceGrade b k w) : UnitGrade b k 1 w.D := by
  unfold WC.D dotProduct
  exact .sum fun i _ => ((hw.d i).mul (.freq i)).order (zero_add _)

lemma cFreq (hw : SpaceGrade b k w) :
    UnitGrade b k 2 (fun z => z.2 ⬝ᵥ (w.c z.1 *ᵥ z.2)) := by
  unfold Matrix.mulVec dotProduct
  refine .sum fun i _ =>
    ((UnitGrade.freq i).mul (l := 1) (.sum fun j _ => ?_)).order (by norm_num)
  exact ((hw.c i j).mul (.freq j)).order (zero_add _)

lemma Hsq (hw : SpaceGrade b k w) : UnitGrade b k 2 w.Hsq := by
  unfold WC.Hsq
  simp only [sq]
  exact ((hw.D.mul hw.D).order (by norm_num)).add hw.cFreq

variable [DecidableEq I]

lemma correctedTime (hw : SpaceGrade b (k+1) w) :
    UnitGrade b k 0 (fun z => w.correctedTime z.1) :=
  (hw.L0.of_le (Nat.le_succ _)).sub
    (((UnitGrade.sum fun j _ => (hw.d j).space_pd j).smul (.const 1)).order (zero_add _))

lemma correctedSpace (hw : SpaceGrade b (k+1) w) {w' : Hy (WC n I)}
    (hw' : SpaceGrade b (k+1) w') (i : Fin n) :
    UnitGrade b k 0 (fun z => w.correctedSpace w' z.1 i) :=
  ((hw.L i).of_le (Nat.le_succ _)).sub
    ((((hw'.d i).of_le (Nat.le_succ _)).add (.sum fun j _ =>
      (hw.c j i).space_pd j)).smul (.const 1) |>.order (zero_add _))

end SpaceGrade

namespace SignBase
open scoped Ultra.Grow

variable {w : Hy (WC n I)}

lemma spaceGrade (hw : SignBase b w) : SpaceGrade b 1002 w := .of_tor hw.dim hw.tor

lemma gradeHpow (hw : SignBase b w) (r : ℝ) : UnitGrade b 1002 r (fun z => w.H z ^ r) := by
  obtain ⟨M,hb,hM⟩ := hw.hyp
  have hp : Ev (∀ z, z.2 ≠ 0 → 0 < w.Hsq z) :=
    hM.mono fun h _ hz => Real.sqrt_pos.mp (h.H_pos hz)
  have g := hw.spaceGrade.Hsq
  have t : UnitGrade b 1002 r (fun z => w.Hsq z ^ ((1:ℝ)/2 * r)) := by
    refine (g.rpow hp ?_ _).order (by ring)
    intro z hz
    constructor
    · have := (g.2 _ hz).val
      ugrow [this]
    · have e : Ev (1 ≤ M * w.Hsq z) :=
        (hM.and hz).mono fun h => by simpa only [h.2, one_pow] using h.1.rad_sq_le z
      ugrow [e, hb]
  have he : Ev ((fun z => w.H z ^ r) = fun z => w.Hsq z ^ ((1:ℝ)/2 * r)) :=
    hM.mono fun h => funext fun z => by
      rw [WC.H, Real.sqrt_eq_rpow, Real.rpow_mul (h.Hsq_nonneg _)]
  exact t.congr (he.mono fun e => e.symm)

lemma gradeH (hw : SignBase b w) : UnitGrade b 1002 1 w.H := by
  simpa only [Real.rpow_one] using hw.gradeHpow 1

lemma gradeP (hw : SignBase b w) (σ : Bool) : UnitGrade b 1002 1 (w.p σ) :=
  hw.spaceGrade.D.neg.sub (hw.gradeH.const_smul (pol σ))

lemma gradeLead (hw : SignBase b w) (σ : Bool) :
    UnitGrade b 1002 (-1) (fun z => (2 * (pol σ * w.H z))⁻¹) := by
  simp only [mul_inv]
  have h := hw.gradeHpow (-1)
  simp only [Real.rpow_neg_one] at h
  exact (h.const_smul (pol σ)⁻¹).const_smul (2:ℝ)⁻¹

lemma gradeY (hw : SignBase b w) :
    UnitGrade b 1002 (-(1/2)) (fun z => (Real.sqrt (w.H z))⁻¹) := by
  refine (hw.gradeHpow _).congr (.of_forall ?_)
  intro
  funext z
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (show 0 ≤ w.H z from Real.sqrt_nonneg _)]

lemma gradeEnc (hw : SignBase b w) (s : ℝ) (σ v : Bool) :
    UnitGrade b 1002 (signLevel s v) (w.encSym s σ v) := by
  have h := (((UnitGrade.freqRad (s - 1/2)).mul (.const (pol σ))).mul
    (hw.gradeY.const_smul (2:ℝ)⁻¹)).ofReal
  unfold WC.encSym
  simp only [div_eq_mul_inv, mul_inv]
  cases v
  · exact (h.mul (hw.gradeP _).ofReal).order (by rw [signLevel_false]; ring)
  · exact (h.mul (.const _)).order (by rw [signLevel_true]; ring)

lemma gradeDec (hw : SignBase b w) (s : ℝ) (v σ : Bool) :
    UnitGrade b 1002 (-signLevel s v) (w.decSym s v σ) := by
  have h := ((UnitGrade.freqRad (1/2-s)).mul hw.gradeY).ofReal
  unfold WC.decSym
  simp only [div_eq_mul_inv]
  cases v
  · exact (h.mul (.const _)).order (by rw [signLevel_false]; ring)
  · exact (h.mul ((hw.gradeP σ).ofReal.const_smul (-Complex.I))).order
      (by rw [signLevel_true]; ring)

lemma cleanAdd (hw : SignBase b w) {m0 m1 : Hy (MSym n I I)}
    (h0 : CleanSym b 1 m0) (h1 : CleanSym b 0 m1) (σ : Bool) :
    CleanSym b 0 (w.addRate m0 m1 σ) :=
  (((hw.gradeLead σ).clean (by decide)).smul
    (h0.sub ((((hw.gradeP σ).clean (by decide)).smul h1).order (add_zero _)))).order
    (neg_add_cancel _)

variable [DecidableEq I] {w' : Hy (WC n I)}

lemma gradeRay (hw : SignBase b w) (hw' : SpaceGrade b 1002 w') (σ : Bool) :
    UnitGrade b 1001 0 (w.rayRate w' σ) :=
  (((hw.gradeLead σ).of_le (by decide)).smul
    ((UnitGrade.sum fun i _ =>
      (UnitGrade.freq i).smul (hw.spaceGrade.correctedSpace hw' i)).sub
      (((hw.gradeP σ).of_le (by decide)).smul hw.spaceGrade.correctedTime))).order
      (by norm_num)

lemma gradeRate (hw : SignBase b w) (hw' : SpaceGrade b 1002 w') (s : ℝ) (σ : Bool) :
    UnitGrade b 1001 0 (w.rate w' s σ) :=
  (hw.gradeP σ).sobShift (hw.gradeRay hw' σ) _

end SignBase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
