module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Pairs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Vec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Points
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Sharp
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.CacheSpace

/-!
# Evaluation in phase coordinates

## Poisson tensor in normalized offsets

Local formulas for the phase tensor on base × offset coordinates z. It is the
pushforward of the product Poisson tensor in base × canonical positions x by the
change z = x/s(base). Then lift these formulas to analytic germs
(`Tensor.phase_rep`).

On phase germs, write `a.onPh d` to evaluate a base germ. A phase tensor
extends the base tensor and adds canonical variables `xpos s axis`, although
the domain filter uses offsets z normalized by the unit s: x=s·z.
-/

@[expose] public section
noncomputable section

/-! ### Local formulas -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Symp Filter ContinuousLinearMap
open scoped Topology ContDiff

local notation:max "Z" d:max => Pairs d ℝ

open scoped FastNormed

/- Optional instance shorthand for working with the large CLM types here
(standard structures only). -/
namespace FastCLM
variable (E : Type*) (F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
cache_space (priority := 1002) (E →L[ℝ] F)
end FastCLM
open scoped FastCLM

/-- Canonical Poisson tensor in the last pairs. -/
def pairsTensor (d : ℕ) : Bivec (Z d) :=
  (pairsForm d).inverse

theorem pairsTensor_skew (d : ℕ) : Sharp.IsSkew (pairsTensor d) :=
  (pairsForm_isSymp d).inverse_skew

@[simp] theorem pairsTensor_proj {d : ℕ} (a : Axis d) :
    pairsTensor d (proj a) = a.vec :=
  (pairsForm_isSymp d).inverse_eq_iff.mpr (ContinuousLinearMap.ext fun x => Pairs.bracket_vec_left a x)

theorem pairsTensor_apply {d : ℕ} (l : Z d →L[ℝ] ℝ) (a : Axis d) :
    pairsTensor d l a = -l a.vec := by
  rw [← pairsTensor_proj]
  exact pairsTensor_skew d (proj a) l

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

namespace UnitsChart

/-- From normalized offset to canonical. -/
def toX (s : E → ℝ) (y : E × Z d) : E × Z d :=
  (y.1, s y.1 • y.2)

/-- From canonical to normalized offset. -/
def toZ (s : E → ℝ) (y : E × Z d) : E × Z d :=
  (y.1, (s y.1)⁻¹ • y.2)

end UnitsChart
open UnitsChart

/-- Phase tensor in normalized offset units s. -/
def phaseTensor (P : E → Bivec E) (d : ℕ) (s : E → ℝ)
    (y : E × Z d) : Bivec (E × Z d) :=
  Sharp.push (Sharp.prod (P y.1) (pairsTensor d))
    (fderiv ℝ (toZ s) (toX s y))

namespace UnitsChart

variable {P : E → Bivec E} {s : E → ℝ}
variable {y : E × Z d}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem toX_toZ (hs : s y.1 ≠ 0) : toX s (toZ s y) = y :=
  Prod.ext rfl (smul_inv_smul₀ hs y.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem toZ_toX (hs : s y.1 ≠ 0) : toZ s (toX s y) = y :=
  Prod.ext rfl (inv_smul_smul₀ hs y.2)

theorem analyticAt_toX (hs : AnalyticAt ℝ s y.1) : AnalyticAt ℝ (toX s) y :=
  analyticAt_fst.prod ((hs.comp analyticAt_fst).smul analyticAt_snd)

theorem analyticAt_toZ (hs : AnalyticAt ℝ s y.1) (hs0 : s y.1 ≠ 0) :
    AnalyticAt ℝ (toZ s) y :=
  analyticAt_toX (hs.inv hs0)

omit [NormedSpace ℝ E] in
theorem toX_toZ_nhds (hs : ContinuousAt s y.1) (hs0 : s y.1 ≠ 0) :
    ∀ᶠ x in 𝓝 y, toX s (toZ s x) = x :=
  (continuous_fst.continuousAt.eventually (hs.eventually_ne hs0)).mono fun _ => toX_toZ

omit [NormedSpace ℝ E] in
theorem toZ_toX_nhds (hs : ContinuousAt s y.1) (hs0 : s y.1 ≠ 0) :
    ∀ᶠ x in 𝓝 y, toZ s (toX s x) = x :=
  (continuous_fst.continuousAt.eventually (hs.eventually_ne hs0)).mono fun _ => toZ_toX

theorem analyticAt_tensor [CompleteSpace E]
    (hp : AnalyticAt ℝ P y.1) (hs : AnalyticAt ℝ s y.1) (hs0 : s y.1 ≠ 0) :
    AnalyticAt ℝ (phaseTensor P d s) y :=
  ContDiffAt.analyticAt <| Sharp.contDiffAt_push
    (Sharp.contDiffAt_prod (hp.comp analyticAt_fst).contDiffAt contDiffAt_const)
    ((analyticAt_toZ (y := toX s y) hs hs0).fderiv.comp (analyticAt_toX hs)).contDiffAt

theorem isPoissonAt_tensor [CompleteSpace E]
    (hp : Sharp.IsPoissonAt P y.1) (hs : AnalyticAt ℝ s y.1) (hs0 : s y.1 ≠ 0) :
    Sharp.IsPoissonAt (phaseTensor P d s) y :=
  (hp.prod (Sharp.isPoissonAt_const (pairsTensor_skew d) (toX s y).2)).push (g := toX s) (y := y)
    (analyticAt_toZ (y := toX s y) hs hs0).contDiffAt
    (analyticAt_toX hs).differentiableAt (toX_toZ_nhds hs.continuousAt hs0) (toZ_toX hs0)

theorem fderiv_toX (hs : DifferentiableAt ℝ s y.1) (w : E × Z d) :
    fderiv ℝ (toX s) y w =
      (w.1, s y.1 • w.2 + fderiv ℝ s y.1 w.1 • y.2) := by
  have h := hasFDerivAt_fst.prodMk ((hs.hasFDerivAt.comp y hasFDerivAt_fst).smul hasFDerivAt_snd)
  exact DFunLike.congr_fun h.fderiv w

theorem fderiv_toZ (hs : AnalyticAt ℝ s y.1) (h : s y.1 ≠ 0) (w : E × Z d) :
    fderiv ℝ (toZ s) (toX s y) w =
      (w.1, (s y.1)⁻¹ • (w.2 - fderiv ℝ s y.1 w.1 • y.2)) := by
  let u := ((w.1, (s y.1)⁻¹ • (w.2 - fderiv ℝ s y.1 w.1 • y.2)) : E × Z d)
  have e : (toZ s) ∘ (toX s) =ᶠ[𝓝 y] id := toZ_toX_nhds hs.continuousAt h
  have a := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (analyticAt_toZ (y := toX s y) hs h).differentiableAt
    (analyticAt_toX hs).differentiableAt,
    fderiv_id] at a
  have b : fderiv ℝ (toX s) y u = w := by
    rw [fderiv_toX hs.differentiableAt]
    exact Prod.ext rfl (by simp [u, smul_inv_smul₀ h])
  nth_rw 1 [← b]
  exact DFunLike.congr_fun a u

/-- Covector formula. Here `l_b` is the base component in x coordinates.
Thus take the differential along `(u, -(s⁻¹ ds u) • z)`, not along `(u, 0)`. -/
theorem apply_tensor (P : E → Bivec E) (hs : AnalyticAt ℝ s y.1) (h : s y.1 ≠ 0)
    (l : E × Z d →L[ℝ] ℝ) (lb : E →L[ℝ] ℝ) (lz : Z d →L[ℝ] ℝ)
    (hb : ∀ u, lb u = l (u, (s y.1)⁻¹ • -(fderiv ℝ s y.1 u • y.2)))
    (hz : ∀ v, lz v = l (0, (s y.1)⁻¹ • v)) :
    phaseTensor P d s y l = (P y.1 lb,
      (s y.1)⁻¹ • (pairsTensor d lz - fderiv ℝ s y.1 (P y.1 lb) • y.2)) := by
  let a := l.comp (fderiv ℝ (toZ s) (toX s y))
  have h1 : a.comp (inl ℝ _ _) = lb := ContinuousLinearMap.ext fun u => by
    change l (fderiv ℝ (toZ s) (toX s y) (u, 0)) = _
    rw [fderiv_toZ hs h, zero_sub]
    exact (hb u).symm
  have h2 : a.comp (inr ℝ _ _) = lz := ContinuousLinearMap.ext fun v => by
    change l (fderiv ℝ (toZ s) (toX s y) (0, v)) = _
    rw [fderiv_toZ hs h, map_zero, zero_smul, sub_zero]
    exact (hz v).symm
  rw [phaseTensor, Sharp.push_apply, Sharp.prod_apply, h1, h2]
  exact fderiv_toZ hs h _

theorem apply_tensor' (P : E → Bivec E) (hs : AnalyticAt ℝ s y.1) (h : s y.1 ≠ 0)
    (l : E × Z d →L[ℝ] ℝ) (lb : E →L[ℝ] ℝ) (v : Z d)
    (hb : ∀ u, l (u, (s y.1)⁻¹ • -(fderiv ℝ s y.1 u • y.2)) = lb u)
    (hz : ∀ z, l (0, (s y.1)⁻¹ • z) = Pairs.bracket v z) :
    phaseTensor P d s y l = (P y.1 lb,
      (s y.1)⁻¹ • (v - fderiv ℝ s y.1 (P y.1 lb) • y.2)) := by
  have e : pairsTensor d (pairsForm d v) = v := (pairsForm_isSymp d).inverse_apply v
  rw [apply_tensor P hs h l lb (pairsForm d v) (fun u => (hb u).symm) (fun z => (hz z).symm), e]

theorem ham_base (P : E → Bivec E) {f : E → ℝ}
    (hs : AnalyticAt ℝ s y.1) (h : s y.1 ≠ 0) (hf : DifferentiableAt ℝ f y.1) :
    Sharp.ham (phaseTensor P d s) (fun p => f p.1) y =
      (Sharp.ham P f y.1, -((s y.1)⁻¹ * Sharp.poisson P s f y.1) • y.2) := by
  have hfd := (hf.hasFDerivAt.comp y hasFDerivAt_fst).fderiv
  change phaseTensor P d s y (fderiv ℝ (f ∘ _) y) = _
  rw [hfd, apply_tensor' P hs h _ (fderiv ℝ f y.1) 0 (fun _ => rfl)]
  · simp [Sharp.ham, Sharp.poisson, mul_smul]
  · simp

theorem fderiv_x (hs : DifferentiableAt ℝ s y.1) (a : Axis d) (w : E × Z d) :
    fderiv ℝ (fun p : E × Z d => s p.1 * p.2 a) y w =
      s y.1 * w.2 a + fderiv ℝ s y.1 w.1 * y.2 a := by
  let p : Z d →L[ℝ] ℝ := proj a
  rw [mul_comm _ (y.2 a)]
  exact DFunLike.congr_fun ((hs.hasFDerivAt.comp y hasFDerivAt_fst).mul
    (p.hasFDerivAt.comp y hasFDerivAt_snd)).fderiv w

theorem ham_x (P : E → Bivec E)
    (hs : AnalyticAt ℝ s y.1) (h : s y.1 ≠ 0) (a : Axis d) :
    Sharp.ham (phaseTensor P d s) (fun p => s p.1 * p.2 a) y =
      (0, (s y.1)⁻¹ • a.vec) := by
  rw [Sharp.ham, apply_tensor' P hs h _ 0 a.vec]
  · rw [map_zero, map_zero, zero_smul, sub_zero]
  · intro u
    rw [fderiv_x hs.differentiableAt a]
    simp [← mul_assoc, h]
  · intro z
    rw [fderiv_x hs.differentiableAt a]
    simp [h]

end UnitsChart
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ### Germ-level phase tensor -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Symp
open scoped Topology FastNormed FastCLM

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {S : Set E}

abbrev ph (S : Set E) (d : ℕ) : Set (E × Pairs d ℝ) := S ×ˢ Set.univ
abbrev PhGerm (l : Filter ι) (S : Set E) (d : ℕ) := LGerm l (ph S d)

omit [NormedSpace ℝ E] in
theorem ph_tendsto (d : ℕ) :
    Tendsto (fun z => (z.1, z.2.1)) (ADom.local l (ph S d)).filter (ADom.local l S).filter :=
  ADom.tendsto_local_map (S := ph S d) (T := S) (l := l) (u := l) (ρ := id)
    (g := Prod.fst) tendsto_id
    (fun _ _ => continuous_fst.continuousAt) (fun _ hx => hx.1)

namespace AGerm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ph_into (d : ℕ) :
    ((ident (ADom.local l (ph S d))).map (ContinuousLinearMap.fst ..)).Into id (.local l S) :=
  (ident_rep.map _).into_iff.mpr (ph_tendsto d)

/-- Base germ evaluated on phase space. -/
def onPh (d : ℕ) (a : LGerm l S F) : PhGerm l S d F :=
  a.pull _ _ (ph_into d)

theorem Rep.onPh (d : ℕ) {a : LGerm l S F} {f} (h : a.Rep f) :
    (a.onPh d).Rep (fun i y => f i y.1) :=
  h.pull (ident_rep.map _) _

def onPhAlg (d : ℕ) : LGerm l S ℝ →ₐ[ℝ] PhGerm l S d ℝ :=
  pullAlg (ph_into d)

theorem onPhAlg_apply (d : ℕ) (a : LGerm l S ℝ) : onPhAlg d a = a.onPh d := rfl

theorem Rep.unitOK {base : ADom ι E} {s : (AGerm base ℝ)ˣ} {f}
    (h : s.val.Rep f) :
    ∀ᶠ z in base.filter, f z.1 z.2 ≠ 0 ∧ (f z.1 z.2)⁻¹ = (s⁻¹).val.rep z.1 z.2 := by
  have h' := h.mul (s⁻¹).val.rep_ok
  rw [Units.mul_inv] at h'
  exact (h'.eventually one_rep).mono fun _ he =>
    ⟨left_ne_zero_of_mul_eq_one he, inv_eq_of_mul_eq_one_right he⟩

end AGerm

variable {d : ℕ}

def offsets : PhGerm l S d (Pairs d ℝ) :=
  (AGerm.ident _).map (ContinuousLinearMap.snd ..)

theorem offsets_rep : (offsets : PhGerm l S d _).Rep (fun _ y => y.2) :=
  AGerm.ident_rep.map _

def zpos (a : Axis d) : PhGerm l S d ℝ :=
  offsets.map (ContinuousLinearMap.proj a)

theorem zpos_rep (a : Axis d) : (zpos a : PhGerm l S d ℝ).Rep (fun _ y => y.2 a) :=
  offsets_rep.map _

/-- Canonical pair position. -/
def xpos (s : (LGerm l S ℝ)ˣ) (a : Axis d) : PhGerm l S d ℝ :=
  (s.val.onPh d) * zpos a

theorem AGerm.Rep.xpos {s : (LGerm l S ℝ)ˣ} {f} (h : s.val.Rep f) (a : Axis d) :
    (xpos s a).Rep (fun i y => f i y.1 * y.2 a) :=
  (h.onPh d).mul (zpos_rep a)

/-- Phase tensor with offset normalized by s as unit. -/
def Tensor.phase (p : Tensor (.local l S)) (d : ℕ) (s : (LGerm l S ℝ)ˣ) :
    Tensor (.local l (ph S d)) :=
  Tensor.safe (fun i => phaseTensor (p.tensor.rep i) d (s.val.rep i))

private theorem phaseTensor_congr {P Q : E → Bivec E} {s t : E → ℝ} {y : E × Pairs d ℝ}
    (hp : P y.1 = Q y.1) (hs : s =ᶠ[𝓝 y.1] t) :
    phaseTensor P d s y = phaseTensor Q d t y := by
  open UnitsChart in
  have hz : toZ s =ᶠ[𝓝 (toX s y)] toZ t :=
    ((continuous_fst.continuousAt (x := toX s y)).eventually hs).mono fun w hw =>
      Prod.ext rfl (congrArg (fun r : ℝ => r⁻¹ • w.2) hw)
  rw [phaseTensor, phaseTensor, hp, hz.fderiv_eq]
  rw [UnitsChart.toX, UnitsChart.toX, hs.eq_of_nhds]

private theorem flag (s : (LGerm l S ℝ)ˣ) (d : ℕ) :
    ∀ᶠ y in (ADom.local l (ph S d)).filter,
    AnalyticAt ℝ (s.val.rep y.1) y.2.1 ∧
    s.val.rep y.1 y.2.1 ≠ 0 ∧
    (s.val.rep y.1 y.2.1)⁻¹ = (s⁻¹).val.rep y.1 y.2.1 :=
  (ph_tendsto d).eventually (s.val.analytic_rep.and s.val.rep_ok.unitOK)

variable [CompleteSpace E]

theorem Tensor.phase_rep (p : Tensor (.local l S)) (d : ℕ) (s : (LGerm l S ℝ)ˣ) :
    (p.phase d s).tensor.Rep (fun i => phaseTensor (p.tensor.rep i) d (s.val.rep i)) :=
  Tensor.safe_rep
    (((ph_tendsto d).eventually p.tensor.analytic_rep).mp <|
      (flag s d).mono fun _ h hp => UnitsChart.analyticAt_tensor hp h.1 h.2.1)
    (((ph_tendsto d).eventually p.poiss).mp <|
      (flag s d).mono fun _ h hp => UnitsChart.isPoissonAt_tensor hp h.1 h.2.1)

theorem AGerm.Rep.phase {p : Tensor (.local l S)} {P} (hp : p.tensor.Rep P) (d : ℕ)
    {s : (LGerm l S ℝ)ˣ} {f} (hs : s.val.Rep f) :
    (p.phase d s).tensor.Rep (fun i => phaseTensor (P i) d (f i)) :=
  (p.phase_rep d s).congr <|
    ((ph_tendsto d).eventually (hp.rep_eq.and hs.rep_nhds)).mono fun _ h =>
      phaseTensor_congr h.1 h.2

namespace Tensor
variable (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)

theorem ham_onPh (d : ℕ) (f : LGerm l S ℝ) :
    (p.phase d s).ham (f.onPh d) =
      ((p.ham f).onPh d).pair
        ((-((s⁻¹).val * p.pb s.val f)).onPh d • offsets) := by
  let hb := p.tensor.rep_ok.pb s.val.rep_ok f.rep_ok
  apply ((p.phase_rep d s).ham (f.rep_ok.onPh d)).eq <|
    ((p.tensor.rep_ok.ham f.rep_ok).onPh d).pair
      ((((s⁻¹).val.rep_ok.mul hb).neg.onPh d).smul offsets_rep)
  filter_upwards [flag s d, (ph_tendsto d).eventually f.analytic_rep] with y h hf
  rw [UnitsChart.ham_base _ h.1 h.2.1 hf.differentiableAt, h.2.2]

theorem ham_xpos (a : Axis d) :
    (p.phase d s).ham (xpos s a) =
      (0 : PhGerm l S d E).pair
        (((s⁻¹).val.onPh d) • AGerm.const (fun _ => a.vec)) := by
  apply ((p.phase_rep d s).ham (s.val.rep_ok.xpos a)).eq <|
    AGerm.zero_rep.pair (((s⁻¹).val.rep_ok.onPh d).smul (AGerm.const_rep _))
  filter_upwards [flag s d] with y h
  rw [UnitsChart.ham_x _ h.1 h.2.1, h.2.2]

theorem pb_onPh (d : ℕ) (f g : LGerm l S ℝ) :
    (p.phase d s).pb (f.onPh d) (g.onPh d) = (p.pb f g).onPh d := by
  apply ((p.phase_rep d s).pb (f.rep_ok.onPh d) (g.rep_ok.onPh d)).eq <|
    (p.tensor.rep_ok.pb f.rep_ok g.rep_ok).onPh d
  filter_upwards [flag s d, (ph_tendsto d).eventually f.analytic_rep,
    (ph_tendsto d).eventually g.analytic_rep] with y h hf hg
  rw [Sharp.poisson, UnitsChart.ham_base _ h.1 h.2.1 hg.differentiableAt]
  exact DFunLike.congr_fun
    (hf.differentiableAt.hasFDerivAt.comp y.2 hasFDerivAt_fst).fderiv _

theorem pb_onPh_xpos (f : LGerm l S ℝ) (a : Axis d) :
    (p.phase d s).pb (f.onPh d) (xpos s a) = 0 := by
  apply ((p.phase_rep d s).pb (f.rep_ok.onPh d) (s.val.rep_ok.xpos a)).eq AGerm.zero_rep
  filter_upwards [flag s d, (ph_tendsto d).eventually f.analytic_rep] with y h hf
  rw [Sharp.poisson, UnitsChart.ham_x _ h.1 h.2.1]
  exact (DFunLike.congr_fun
    (hf.differentiableAt.hasFDerivAt.comp y.2 hasFDerivAt_fst).fderiv _).trans
      (map_zero (fderiv ℝ (f.rep y.1) y.2.1))

theorem pb_xpos (a b : Axis d) :
    (p.phase d s).pb (xpos s a) (xpos s b) =
      AGerm.const (fun _ => b.vec a) := by
  apply ((p.phase_rep d s).pb (s.val.rep_ok.xpos a) (s.val.rep_ok.xpos b)).eq (AGerm.const_rep _)
  filter_upwards [flag s d] with y h
  rw [Sharp.poisson, UnitsChart.ham_x _ h.1 h.2.1, UnitsChart.fderiv_x h.1.differentiableAt]
  simp [h.2.1]

end Tensor

namespace PolyHam

variable (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)

/-- Evaluate polynomial Hamiltonians at phase coordinates. -/
def evalPh : PolyHam d (LGerm l S ℝ) →ₐ[ℝ] PhGerm l S d ℝ :=
  MvPolynomial.aevalTower (AGerm.onPhAlg d) (xpos s)

omit [CompleteSpace E] in
theorem evalPh_C (f : LGerm l S ℝ) :
    evalPh s (MvPolynomial.C f) = f.onPh d :=
  MvPolynomial.aevalTower_C (AGerm.onPhAlg d) (xpos s) f

omit [CompleteSpace E] in
theorem evalPh_X (a : Axis d) :
    evalPh s (MvPolynomial.X a) = xpos s a :=
  MvPolynomial.aevalTower_X (AGerm.onPhAlg d) (xpos s) a

/-- Corresponding Hamiltonian field in normalized coordinates. -/
def fieldPh : PolyHam d (LGerm l S ℝ) →ₗ[ℝ] PhGerm l S d (E × Pairs d ℝ) :=
  (p.phase d s).ham.comp (evalPh s).toLinearMap

omit [CompleteSpace E] in
theorem fieldPh_def (f : PolyHam d (LGerm l S ℝ)) :
    fieldPh p s f = (p.phase d s).ham (evalPh s f) := rfl

end PolyHam

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Evaluation of polynomial Hamiltonians

With `p : Tensor (.local l S)`, use `letI := p.poisson` locally for the
Poisson instance on base coefficients (`LGerm l S ℝ`); this also induces one on
polynomials (`PolyHam d ...`). `evalPh_pb` then says that substitution of
canonical variables x=s·z respects brackets, and `fieldPh_pb` is the
corresponding formula on vector fields.

We also transfer Lie operations (e.g., `fieldPh_pbTrunc`), handle reindexing
and finite aggregates, and evaluate vector fields on normalized monomials.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Symp AGerm
open scoped FastNormed FastCLM

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Tensor
variable {base : ADom ι E}
variable (p : Tensor base)

theorem ham_pb [CompleteSpace E] (a b : AGerm base ℝ) :
    p.ham (p.pb a b) = vb (p.ham a) (p.ham b) := by
  have hp := p.tensor.rep_ok
  refine (hp.ham (hp.pb a.rep_ok b.rep_ok)).eq
    ((hp.ham a.rep_ok).vb (hp.ham b.rep_ok)) ?_
  filter_upwards [p.poiss, a.analytic_rep, b.analytic_rep] with z h ha hb
  exact h.ham_poisson ha.contDiffAt hb.contDiffAt

theorem ham_const_mul (r : ι → ℝ) (a : AGerm base ℝ) :
    p.ham (const r * a) = (const r : AGerm base ℝ) • p.ham a := by
  rw [ham_mul, ham_const, smul_zero, add_zero]

end Tensor

variable {l : Filter ι} {S : Set E} {d : ℕ}

namespace PolyHam
open MvPolynomial

variable (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)

theorem evalPh_const_mul (r : ι → ℝ) (f : PolyHam d (LGerm l S ℝ)) :
    evalPh s (C (const r) * f) = const r * evalPh s f := by
  rw [map_mul, evalPh_C,
    ((const_rep r).onPh d (S := S) (l := l)).eq' (const_rep r)]

theorem fieldPh_const_mul (r : ι → ℝ) (f : PolyHam d (LGerm l S ℝ)) :
    fieldPh p s (C (const r) * f) =
      (const r : PhGerm l S d ℝ) • fieldPh p s f := by
  rw [fieldPh_def, evalPh_const_mul, Tensor.ham_const_mul]; rfl

theorem evalPh_nmono (m : Index d) (a : LGerm l S ℝ) :
    evalPh s (nmono s m a) =
      (s.val.onPh d) ^ 2 * a.onPh d * ∏ i, (zpos i) ^ (m i) :=
  eval_nmono s (onPhAlg d).toRingHom zpos m a

theorem fieldPh_rat_smul (q : ℚ) (f : PolyHam d (LGerm l S ℝ)) :
    fieldPh p s (q • f) = (q : ℝ) • fieldPh p s f := by
  rw [← Rat.cast_smul_eq_qsmul ℝ q f, map_smul]

section Bracket

variable [CompleteSpace E]

theorem evalPh_pb (f g : PolyHam d (LGerm l S ℝ)) :
    letI := p.poisson
    evalPh s (pb f g) = (p.phase d s).pb (evalPh s f) (evalPh s g) := by
  let := p.poisson
  let := (p.phase d s).poisson
  refine eval_pb (onPhAlg d).toRingHom (xpos s)
    (fun _ _ => (p.pb_onPh s d _ _).symm)
    (p.pb_onPh_xpos s) ?_ ?_ f g
  · intro i j
    refine (p.pb_xpos s _ j).trans ?_
    cases j <;> simp [Axis.vec, Axis.sign, Pi.single_apply, eq_comm]
    · exact (const_rep _).eq' zero_rep
    · split
      · exact (const_rep _).eq' one_rep
      · exact (const_rep _).eq' zero_rep
  · intro i j
    refine (p.pb_xpos s _ j).trans ?_
    cases j <;> simp [Axis.vec, Axis.sign, Pi.single_apply, eq_comm]
    · split
      · exact (const_rep _).eq' one_rep.neg
      · rw [neg_zero]; exact (const_rep _).eq' zero_rep
    · exact (const_rep _).eq' zero_rep

theorem fieldPh_pb (f g : PolyHam d (LGerm l S ℝ)) :
    letI := p.poisson
    fieldPh p s (pb f g) = vb (fieldPh p s f) (fieldPh p s g) := by
  rw [fieldPh_def, evalPh_pb p, Tensor.ham_pb]; rfl

open Poisson

def fieldPhLie :
    letI := p.poisson
    AsLie (PolyHam d (LGerm l S ℝ)) →ₗ⁅ℚ⁆ Vec (ADom.local l (ph S d)) :=
  letI := p.poisson
  { toFun := fieldPh p s
    map_add' := map_add (fieldPh p s)
    map_smul' := fieldPh_rat_smul p s
    map_lie' := fun {x y} => fieldPh_pb p s x y }

theorem fieldPh_pbNest (n : ℕ) (x : Fin n → PolyHam d (LGerm l S ℝ)) :
    letI := p.poisson
    fieldPh p s (pbNest n x) = BCH.vecNest n (fieldPh p s ∘ x) := by
  let := p.poisson
  exact BCH.lieHom_nest (fieldPhLie p s) n x

theorem fieldPh_pbTrunc (n : ℕ) (x : List (PolyHam d (LGerm l S ℝ))) :
    letI := p.poisson
    fieldPh p s (pbTrunc n x) = BCH.vecTrunc n (x.map (fieldPh p s)) := by
  let := p.poisson
  exact BCH.lieHom_trunc (fieldPhLie p s) n x

theorem fieldPh_pbIter (n : ℕ) (x y : PolyHam d (LGerm l S ℝ)) :
    letI := p.poisson
    fieldPh p s (pbIter n x y) = BCH.vecIter n (fieldPh p s x) (fieldPh p s y) := by
  let := p.poisson
  exact BCH.lieHom_ad_pow (fieldPhLie p s) x y n

theorem fieldPh_pbExp (n : ℕ) (x y : PolyHam d (LGerm l S ℝ)) :
    letI := p.poisson
    fieldPh p s (pbExp n x y) = BCH.vecExp n (fieldPh p s x) (fieldPh p s y) := by
  let := p.poisson
  exact BCH.lieHom_cut (fieldPhLie p s) x y n

end Bracket
end PolyHam

/-! ### Naturality -/

section Reidx
variable {κ : Type} {u : Filter κ} {ρ : κ → ι} (h : Tendsto ρ u l)
  (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)

theorem AGerm.reidx_onPh {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (a : LGerm l S F) : (a.onPh d).reidx h = (a.reidx h).onPh d :=
  ((a.rep_ok.onPh d).reidx h).eq' ((a.rep_ok.reidx h).onPh d)

theorem reidx_zpos (i : Axis d) :
    (zpos i : PhGerm l S d ℝ).reidx h = zpos i :=
  ((zpos_rep i).reidx h).eq' (zpos_rep i)

local notation "s'" => Units.map (AlgHom.toMonoidHom' (AGerm.reidxHom h)) s

theorem reidx_xpos (i : Axis d) : (xpos s i).reidx h = xpos s' i := by
  rw [xpos, reidx_mul, reidx_onPh, reidx_zpos]; rfl

open MvPolynomial in
theorem PolyHam.reidx_evalPh (f : PolyHam d (LGerm l S ℝ)) :
    (evalPh s f).reidx h = evalPh s' (f.reidx h) := by
  refine (map_eval₂Hom (onPhAlg d).toRingHom (xpos s) (AGerm.reidxHom h).toRingHom f).trans
    (Eq.trans ?_ (eval₂_map (AGerm.reidxHom h).toRingHom (xpos s') (onPhAlg d).toRingHom f).symm)
  exact eval₂Hom_congr (RingHom.ext (reidx_onPh h d)) (funext (reidx_xpos h s)) rfl

variable [CompleteSpace E]

theorem Tensor.reidx_phase (d : ℕ) :
    (p.phase d s).reidx h = (p.reidx h).phase d s' :=
  Tensor.ext (((p.phase_rep d s).reidx h).eq'
    (AGerm.Rep.phase (p := p.reidx h) (s := s') (p.tensor.rep_ok.reidx h) d
      (s.val.rep_ok.reidx h)))

theorem PolyHam.reidx_fieldPh (f : PolyHam d (LGerm l S ℝ)) :
    (fieldPh p s f).reidx h = fieldPh (p.reidx h) s' (f.reidx h) := by
  rw [fieldPh_def, fieldPh_def, Tensor.reidx_ham, Tensor.reidx_phase, reidx_evalPh]

end Reidx

section Aggregate

variable (J : ι → Type) [∀ i, Fintype (J i)] (w : ι → ℝ)

theorem AGerm.aggregate_onPh {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (a : LGerm (widen l J) S F) :
    (a.onPh d).aggregate J w = (a.aggregate J w).onPh d :=
  ((a.rep_ok.onPh d).aggregate J w).eq' ((a.rep_ok.aggregate J w).onPh d)

namespace PolyHam
open MvPolynomial

theorem evalPh_monomial (s : (LGerm l S ℝ)ˣ) (m : Index d) (a : LGerm l S ℝ) :
    evalPh s (monomial m a) = a.onPh d * m.prod (fun i k => xpos s i ^ k) :=
  eval₂_monomial (onPhAlg d).toRingHom (xpos s)

variable (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)
  (f : PolyHam d (LGerm (widen l J) S ℝ))

local notation "π" => tendsto_widen_fst (l := l) (J := J)
local notation "s'" => Units.map (AlgHom.toMonoidHom' (AGerm.reidxHom π)) s

theorem aggregate_evalPh :
    (evalPh s' f).aggregate J w = evalPh s (f.aggregate J w) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    have hm : AGerm.reidxHom π (m.prod (fun i k => xpos s i ^ k)) =
        m.prod (fun i k => xpos s' i ^ k) :=
      (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (map_pow _ _ _).trans
        (congrArg (· ^ m i) (reidx_xpos _ s i)))
    rw [aggregate_monomial, evalPh_monomial, evalPh_monomial, ← hm, AGerm.reidxHom_apply,
      aggregate_mul_left, aggregate_onPh]
  | add _ _ h₁ h₂ =>
    rw [aggregate_add, map_add, map_add, AGerm.aggregate_add, h₁, h₂]

theorem aggregate_fieldPh [CompleteSpace E] :
    (fieldPh (p.reidx π) s' f).aggregate J w = fieldPh p s (f.aggregate J w) := by
  rw [fieldPh_def, ← Tensor.reidx_phase]
  change (((p.phase d s).tensor.reidx π).app (evalPh s' f).der).aggregate J w = _
  rw [aggregate_app_right, aggregate_der, aggregate_evalPh]; rfl

end PolyHam
end Aggregate

/-! ### Vector field formulas -/

namespace Tensor
open Finset

section
variable {A M σ : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup M] [Module ℝ M] [Module A M]
  (D : Derivation ℝ A M)

private theorem deriv_prod [DecidableEq σ] (t : Finset σ) (f : σ → A) :
    D (∏ i ∈ t, f i) = ∑ i ∈ t, (∏ j ∈ t.erase i, f j) • D (f i) := by
  induction t using Finset.induction with
  | empty => simp
  | @insert a t h ih =>
    rw [prod_insert h, sum_insert h, erase_insert h, D.leibniz, add_comm, ih, smul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi h).symm, prod_insert
      (fun hh => h (mem_of_mem_erase hh)), mul_smul]

private theorem deriv_powerProd [DecidableEq σ] [Fintype σ] (m : σ →₀ ℕ) (z : σ → A) (c : A) :
    c • D (∏ i, (z i) ^ (m i)) = ∑ i, (m i) •
      (∏ j, (z j) ^ ((m - Finsupp.single i 1 : σ →₀ ℕ) j)) • c • D (z i) := by
  rw [deriv_prod, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [D.leibniz_pow, smul_comm _ (m i), smul_comm _ (m i), ← mul_smul _ ((z i) ^ _), smul_comm c]
  congr 2
  symm
  rw [← prod_erase_mul _ _ (mem_univ i), Finsupp.tsub_apply, Finsupp.single_eq_same]
  exact congrArg (· * _) (prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1.symm])

end

theorem ham_pow {base : ADom ι E} (p : Tensor base) (a : AGerm base ℝ) (n : ℕ) :
    p.ham (a ^ n) = n • a ^ (n - 1) • p.ham a :=
  (Derivation.mk' p.ham p.ham_mul).leibniz_pow a n

variable [CompleteSpace E] (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)

/-- The unit-scaled field of a single offset coordinate. -/
theorem ham_zpos (i : Axis d) :
    (s.val.onPh d) ^ 2 • (p.phase d s).ham (zpos i) =
      ((-zpos i : PhGerm l S d ℝ) • (s.val • p.ham s.val).onPh d).pair (const (fun _ => i.vec)) := by
  have hx := p.ham_xpos s i
  rw [xpos, Tensor.ham_mul, Tensor.ham_onPh, p.pb_self, mul_zero, neg_zero] at hx
  have h0 : (0 : LGerm l S ℝ).onPh d = 0 := map_zero (onPhAlg d)
  rw [h0, zero_smul] at hx
  rw [sq, mul_smul, eq_sub_of_add_eq hx]
  refine ((s.val.rep_ok.onPh d).smul
    ((zero_rep.pair (((s⁻¹).val.rep_ok.onPh d).smul (const_rep _))).sub
      ((zpos_rep i).smul (((p.ham s.val).rep_ok.onPh d).pair zero_rep)))).eq
    (((zpos_rep i).neg.smul ((s.val.rep_ok.smul (p.ham s.val).rep_ok).onPh d)).pair (const_rep _)) ?_
  filter_upwards [(ph_tendsto d).eventually s.val.rep_ok.unitOK] with y h
  simp [← h.2, smul_inv_smul₀ h.1, smul_comm (s.val.rep _ _)]

end Tensor

namespace PolyHam

/-- A monomial in the offset coordinates. -/
def zprod (m : Index d) : PhGerm l S d ℝ :=
  ∏ i, (zpos i) ^ (m i)

variable [CompleteSpace E] (p : Tensor (.local l S)) (s : (LGerm l S ℝ)ˣ)

theorem fieldPh_C (a : LGerm l S ℝ) :
    fieldPh p s (MvPolynomial.C a) =
      ((p.ham a).onPh d).pair
        ((-((s⁻¹).val * p.pb s.val a)).onPh d • offsets) := by
  rw [fieldPh_def, evalPh_C, Tensor.ham_onPh]

/-- No inverse powers of s or division by offset coordinates in the sum over i.
The first summand uses the simpler field formula `fieldPh_C`. -/
theorem fieldPh_nmono (m : Index d) (a : LGerm l S ℝ) :
    fieldPh p s (nmono s m a) =
      (zprod m : PhGerm l S d ℝ) • fieldPh p s (MvPolynomial.C (s.val ^ 2 * a)) +
      a.onPh d • ∑ i, (m i) • (zprod (m - Finsupp.single i 1) : PhGerm l S d ℝ) •
        (((-zpos i : PhGerm l S d ℝ) • (s.val • p.ham s.val).onPh d).pair (const (fun _ => i.vec))) := by
  rw [fieldPh_def, evalPh_nmono, Tensor.ham_mul, add_comm,
    fieldPh_def, evalPh_C]
  have he : (s.val ^ 2 * a).onPh d = (s.val.onPh d) ^ 2 * a.onPh d :=
    (map_mul (onPhAlg d) _ _).trans (congrArg (· * _) (map_pow (onPhAlg d) _ 2))
  rw [he, mul_comm _ (a.onPh d), mul_smul]
  refine congrArg (_ + ·) (congrArg (_ • ·) ?_)
  simp_rw [← Tensor.ham_zpos]
  exact Tensor.deriv_powerProd (Derivation.mk' _ (p.phase d s).ham_mul) m zpos _

end PolyHam
end OAI.MathematicalPhysics.NewtonianGravity.Three
