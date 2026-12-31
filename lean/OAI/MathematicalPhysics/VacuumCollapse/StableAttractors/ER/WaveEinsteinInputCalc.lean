module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTangent -- internal
import Mathlib.Analysis.Calculus.Deriv.Abs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import Mathlib.Analysis.Calculus.LineDeriv.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

-- internal

/-!
# Local regularity and differentiation

Here we work over ℝ. We show:
* `Inp` functions of the local jet: smooth on `Good` (invertible
  metric and nonzero inverse time component), differential agrees with
  dual-number linearization. We verify the inverse, density and normalizer
  first; then reuse the polynomiality rules (PolyRaw) with TangentAt.
* `Frozen`: regularity for operators on fields (fixed settings).
* `Frozen.deriv_F`, `Frozen.deriv_C`: the linearizations in field form.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped PolyRel.Tactic

open Filter Topology

lemma temporal_eventually {v : Ten ℝ} (h : Temporal (unpack v)) :
    ∀ᶠ w in 𝓝 v, Temporal (unpack w) := /-impl-/
  ((continuous_unpack.tendsto v).eventually h.eventually).mono fun _ t => t (unpack_symm _)

section
open scoped Tensor
variable {v : Ten ℝ} (hd : Mat.det (unpack v) ≠ 0)
include hd

lemma invTen_cAt : CAt ⊤ invTen v := /-impl-/
  ((CAt.unpack contDiffAt_id).matInv hd).pack

lemma fderiv_invTen (h : Ten ℝ) :
    fderiv ℝ invTen v h = -Raw.raiseBoth (invTen v) h := /-impl-/ by
  have t := TangentAt.of_fderiv ((Mat.smoothAt_inv hd).diff le_top) (Mat.fderiv_inv hd (unpack h))
  have c := (TangentAt.clm packCLM).comp (t.comp (s := Set.univ) (TangentAt.clm unpackCLM))
  refine c.fderiv_eq.trans ?_
  rw [packCLM_apply, Mat.dInv, ← invTen_unpack]
  ein_tensor [Mat.mm, Raw.raiseBoth]

-- begin internal

private lemma dens_smooth : CAt ⊤ Mat.dens (unpack v) :=
  (Mat.smooth_det.contDiffAt.abs hd).sqrt (abs_ne_zero.mpr hd)

-- end internal

lemma density_cAt : CAt ⊤ density v := /-impl-/
  (dens_smooth hd).comp v (CAt.unpack contDiffAt_id)

lemma fderiv_density (h : Ten ℝ) :
    fderiv ℝ density v h = density v * half * Raw.tr (invTen v) h := /-impl-/ by
  have t := TangentAt.of_fderiv ((dens_smooth hd).diff le_top) (Mat.fderiv_dens hd (unpack h))
  have c := t.comp (s := Set.univ) (TangentAt.clm unpackCLM)
  refine c.fderiv_eq.trans ?_
  rw [← invTen_unpack]
  change density v * _ / 2 = _
  ein_tensor [Mat.tr, Mat.mm, Raw.tr]

variable (hr : unpack (invTen v) 0 0 ≠ 0)
include hr

lemma normalizer_cAt : CAt ⊤ normalizer v := /-impl-/
  (contDiffAt_pi.mp (invTen_cAt hd) s(0, 0)).inv hr

lemma fderiv_normalizer (h : Ten ℝ) :
    fderiv ℝ normalizer v h =
      (normalizer v)^2 * unpack (Raw.raiseBoth (invTen v) h) 0 0 := /-impl-/ by
  have t := TangentAt.of_fderiv ((invTen_cAt hd).diff le_top) (fderiv_invTen hd h)
  have c := (TangentAt.of_fderiv (differentiableAt_inv hr) rfl).comp (t.proj s(0, 0))
  refine c.fderiv_eq.trans ?_
  rw [fderiv_inv' hr, neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  change -(normalizer v * (-_) * normalizer v) = _
  unfold unpack
  ring

lemma accel_cAt (f : Ten ℝ) : CAt ⊤ (Function.uncurry accel) (v, f) := /-impl-/ by
  delta Function.uncurry accel Raw.stressToF
  polysmooth
  · exact (normalizer_cAt hd hr).comp (v, f) (f := Prod.fst) contDiffAt_fst
  · exact (invTen_cAt hd).comp (v, f) (f := Prod.fst) contDiffAt_fst

omit hr in
lemma unaccel_cAt (f : Ten ℝ) : CAt ⊤ (Function.uncurry unaccel) (v, f) := /-impl-/ by
  delta Function.uncurry unaccel Raw.FToStress
  polysmooth
  all_goals exact (invTen_cAt hd).comp (v, f) (f := Prod.fst) contDiffAt_fst

end

namespace Inp
variable {j : Inp ℝ}

lemma good_of_temporal (ht : Temporal (unpack j.g)) : j.Good := /-impl-/ by
  refine ⟨ht.lorentz.det, ?_⟩
  rw [uTime, u, invTen_unpack]
  exact ht.inv_zero_neg.ne

lemma smooth_g (j : Inp ℝ) : CAt ⊤ g j := /-impl-/ by
  delta g; polysmooth

lemma smooth_u (hj : Mat.det (unpack j.g) ≠ 0) : CAt ⊤ u j := /-impl-/
  (invTen_cAt hj).comp j (smooth_g j)

lemma smooth_r (hj : j.Good) : CAt ⊤ r j := /-impl-/
  (normalizer_cAt hj.1 hj.2).comp j (smooth_g j)

-- begin internal

private lemma tangent_g {δ : Inp ℝ} : TangentAt Set.univ j δ g j.g δ.g :=
  TangentAt.pi fun _ => TangentAt.id.proj _

-- end internal

lemma fderiv_u (hj : Mat.det (unpack j.g) ≠ 0) (δ : Inp ℝ) :
    fderiv ℝ u j δ = -Raw.raiseBoth j.u δ.g := /-impl-/ by
  have t := TangentAt.of_fderiv ((invTen_cAt hj).diff le_top) (fderiv_invTen hj δ.g)
  exact (t.comp tangent_g).fderiv_eq

lemma fderiv_r (hj : j.Good) (δ : Inp ℝ) :
    fderiv ℝ r j δ = j.r^2 * unpack (Raw.raiseBoth j.u δ.g) 0 0 := /-impl-/ by
  have t := TangentAt.of_fderiv ((normalizer_cAt hj.1 hj.2).diff le_top)
    (fderiv_normalizer hj.1 hj.2 δ.g)
  exact (t.comp tangent_g).fderiv_eq

lemma good_eventually (hj : j.Good) : ∀ᶠ k in 𝓝 j, Good k := /-impl-/ by
  have sd := (smooth_g j).unpack.det
  have su := contDiffAt_pi.mp (smooth_u hj.1) s(0, 0)
  exact (sd.continuousAt.eventually_ne hj.1).and (su.continuousAt.eventually_ne hj.2)

-- begin internal

private lemma apply_tangent (hj : Mat.det (unpack j.g) ≠ 0) {δ : Inp ℝ}
    {ι : Type} [Fintype ι] {f : Inp ℝ → ι → ℝ} {a : ι → DualNumber ℝ}
    (h : let R := PolyRel.tangent ℝ Set.univ j δ
         (∀ i, R.rel 0 (fun k => k i) (withVar j δ i)) →
         (∀ i, R.rel 0 (fun k => k.u i) (withU j.u δ.g i)) →
         ∀ i, R.rel 0 (fun k => f k i) (a i)) :
    fderiv ℝ f j δ = getVar a := by
  have t := TangentAt.of_fderiv ((smooth_u hj).diff le_top) (fderiv_u hj δ)
  exact (TangentAt.of_poly _ (h TangentAt.id.poly t.poly)).fderiv_eq

-- end internal

lemma localF_cAt (hj : j.Good) :
    CAt ⊤ localF j := /-impl-/ by
  delta localF
  polysmooth
  · exact smooth_u hj.1
  · exact smooth_r hj

lemma fderiv_localF (hj : j.Good) (δ : Inp ℝ) :
    fderiv ℝ localF j δ = j.linF j.u j.r δ := /-impl-/ by
  have hr := (TangentAt.of_fderiv ((smooth_r hj).diff le_top) (fderiv_r hj δ)).rel
  delta localF linF
  refine apply_tangent hj.1 ?_
  intro _ h hu
  polyrel0
  rw [sq] at hr
  exact hr

lemma localC_cAt (hj : Mat.det (unpack j.g) ≠ 0) :
    CAt ⊤ localC j := /-impl-/ by
  delta localC
  polysmooth
  exact smooth_u hj

lemma fderiv_localC (hj : Mat.det (unpack j.g) ≠ 0) (δ : Inp ℝ) :
    fderiv ℝ localC j δ = j.linC j.u δ := /-impl-/ by
  delta localC linC
  exact apply_tangent hj (by intro _ h hu; polyrel0)

lemma reduced_cAt (hj : Mat.det (unpack j.g) ≠ 0) :
    CAt ⊤ (fun k => reduced k k.u) j := /-impl-/ by
  polysmooth
  exact smooth_u hj

lemma fderiv_reduced (hj : Mat.det (unpack j.g) ≠ 0) (δ : Inp ℝ) :
    fderiv ℝ (fun k => reduced k k.u) j δ = j.linReduced j.u δ := /-impl-/ by
  delta linReduced
  exact apply_tangent hj (by intro _ h hu; polyrel0)

lemma localEin_cAt (hj : Mat.det (unpack j.g) ≠ 0) :
    CAt ⊤ localEin j := /-impl-/ by
  delta localEin
  polysmooth
  exact smooth_u hj

lemma fderiv_localEin (hj : Mat.det (unpack j.g) ≠ 0) (δ : Inp ℝ) :
    fderiv ℝ localEin j δ = j.linEin j.u δ := /-impl-/ by
  delta localEin linEin
  exact apply_tangent hj (by intro _ h hu; polyrel0)

lemma stress_cAt (hj : Mat.det (unpack j.g) ≠ 0) :
    CAt ⊤ (fun k => stress k k.u) j := /-impl-/ by
  polysmooth
  exact smooth_u hj

lemma fderiv_stress (hj : Mat.det (unpack j.g) ≠ 0) (δ : Inp ℝ) :
    fderiv ℝ (fun k => stress k k.u) j δ = j.linStress j.u δ := /-impl-/ by
  delta linStress
  exact apply_tangent hj (by intro _ h hu; polyrel0)

end Inp

/-! ## Field regularity -/

variable {k : ℕ∞} {x : X 4}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}

lemma grad4_cAt (hf : CAt (k+1) f x) : CAt k (grad4 f) x := /-impl-/
  contDiffAt_pi.mpr fun i => hf.pd i le_rfl

lemma hes4_cAt (hf : CAt (k+2) f x) : CAt k (hes4 f) x := /-impl-/ by
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (hf.pd (l := k+1) j (by rw [add_assoc]; exact le_rfl)).pd i le_rfl

lemma hes4_comm (hf : CAt 2 f x) (i j : Fin 4) :
    hes4 f x i j = hes4 f x j i := /-impl-/
  pd_comm i j hf

lemma grad4_smul (c : ℝ) : grad4 (c • f) = c • grad4 f := /-impl-/ by
  funext y i
  exact congrFun (pd_const_real_smul i c f) y

lemma hes4_smul (c : ℝ) : hes4 (c • f) = c • hes4 f := /-impl-/ by
  funext y i j
  exact congrFun (pds_const_real_smul [i, j] c f) y

lemma grad4_zero : grad4 (0 : X 4 → E) = 0 := /-impl-/ by
  simpa using grad4_smul (f := (0 : X 4 → E)) 0

lemma hes4_zero : hes4 (0 : X 4 → E) = 0 := /-impl-/ by
  simpa using hes4_smul (f := (0 : X 4 → E)) 0

variable {g : X 4 → E}

lemma grad4_add (hf : CAt 1 f x) (hg : CAt 1 g x) :
    grad4 (f+g) x = grad4 f x + grad4 g x := /-impl-/
  funext fun i => pd_add i hf.diff1 hg.diff1

lemma hes4_add (hf : CAt 2 f x) (hg : CAt 2 g x) :
    hes4 (f+g) x = hes4 f x + hes4 g x := /-impl-/ by
  funext i j
  exact pds_add [i, j] hf hg

end

namespace Frozen
variable {s : Frozen} {g h : TenF}

lemma data_cAt (ha : CAt (k+1) s.a x) (hl : CAt k s.lam x) (hf : CAt k s.f x) :
    CAt k s.data x := /-impl-/ by
  delta data
  polysmooth
  · exact ha.lower le_self_add
  · exact grad4_cAt ha

lemma input_cAt (hg : CAt (k+2) g x) (hs : CAt k s.data x) :
    CAt k (s.input g) x := /-impl-/ by
  delta input
  polysmooth
  · exact hg.lower le_self_add
  · exact grad4_cAt (hg.lower (by gcongr; simp))
  · exact hes4_cAt hg

lemma F_cAt (hg : CAt (k+2) g x) (ht : Temporal (unpack (g x)))
    (hs : CAt k s.data x) :
    CAt k (s.F g) x := /-impl-/ by
  have hj : (s.input g x).Good := Inp.good_of_temporal ht
  exact ((Inp.localF_cAt hj).lower le_top).comp x (input_cAt hg hs)

lemma stress_cAt_det (hg : CAt (k+2) g x) (hd : (tensor g x).det ≠ 0)
    (hs : CAt k s.data x) :
    CAt k (s.stress g) x := /-impl-/ by
  have hd' : Mat.det (unpack (s.input g x).g) ≠ 0 := hd
  exact ((Inp.stress_cAt hd').lower le_top).comp x (input_cAt hg hs)

lemma stress_cAt (hg : CAt (k+2) g x) (ht : Temporal (unpack (g x)))
    (hs : CAt k s.data x) :
    CAt k (s.stress g) x := /-impl-/
  stress_cAt_det hg ht.lorentz.det hs

lemma C_cAt_det (hg : CAt (k+1) g x) (hd : (tensor g x).det ≠ 0)
    (ha : CAt k s.a x) :
    CAt k (s.C g) x := /-impl-/ by
  delta C
  polysmooth
  · exact hg.lower le_self_add
  · exact ((invTen_cAt hd).lower le_top).comp x (f := g) (hg.lower le_self_add)
  · exact grad4_cAt hg

lemma C_cAt (hg : CAt (k+1) g x) (ht : Temporal (unpack (g x)))
    (ha : CAt k s.a x) :
    CAt k (s.C g) x := /-impl-/
  C_cAt_det hg ht.lorentz.det ha

lemma varC_cAt_det {ds : Frozen} (hg : CAt (k+1) g x) (hd : (tensor g x).det ≠ 0)
    (hh : CAt (k+1) h x) (ha : CAt k s.a x) (hda : CAt k ds.a x) :
    CAt k (s.varC g ds h) x := /-impl-/ by
  let j (s : Frozen) (g : TenF) y :=
    Inp.mk (g y) (grad4 g y) 0 (Data.mk (s.a y) 0 0 0)
  change CAt k (fun y => (j s g y).linC (invTen (g y)) (j ds h y)) x
  unfold j
  polysmooth
  · exact hg.lower le_self_add
  · exact grad4_cAt hg
  · exact ((invTen_cAt hd).lower le_top).comp x (f := g) (hg.lower le_self_add)
  · exact hh.lower le_self_add
  · exact grad4_cAt hh

lemma varC_cAt {ds : Frozen} (hg : CAt (k+1) g x) (ht : Temporal (unpack (g x)))
    (hh : CAt (k+1) h x) (ha : CAt k s.a x) (hda : CAt k ds.a x) :
    CAt k (s.varC g ds h) x := /-impl-/
  varC_cAt_det hg ht.lorentz.det hh ha hda

lemma linC_cAt (hg : CAt (k+1) g x) (ht : Temporal (unpack (g x)))
    (hh : CAt (k+1) h x) (ha : CAt k s.a x) :
    CAt k (s.linC g h) x := /-impl-/
  varC_cAt hg ht hh ha contDiffAt_const

lemma J_cAt {v : VecF} (hg : CAt (k+1) g x)
    (ha : CAt k s.a x) (hv : CAt (k+1) v x) :
    CAt k (s.J g v) x := /-impl-/ by
  delta J
  polysmooth
  · exact hg.lower le_self_add
  · exact grad4_cAt hg
  · exact hv.lower le_self_add
  · exact grad4_cAt hv

lemma B_cAt_det {c : VecF} (hg : CAt k g x) (hd : (tensor g x).det ≠ 0)
    (ha : CAt k s.a x) (hc : CAt (k+1) c x) :
    CAt k (s.B g c) x := /-impl-/ by
  delta B
  polysmooth
  · exact ((invTen_cAt hd).lower le_top).comp x (f := g) hg
  · exact hc.lower le_self_add
  · exact grad4_cAt hc

lemma B_cAt {c : VecF} (hg : CAt k g x) (ht : Temporal (unpack (g x)))
    (ha : CAt k s.a x) (hc : CAt (k+1) c x) :
    CAt k (s.B g c) x := /-impl-/
  B_cAt_det hg ht.lorentz.det ha hc

/-! ## Linearity on regular fields -/

lemma data_zero : (0 : Frozen).data = 0 := /-impl-/ by
  funext x
  unfold data
  rw [show (0 : Frozen).a = 0 from rfl, grad4_zero]
  exact funext fun i => by cases i <;> rfl

lemma input_zero : (0 : Frozen).input 0 = 0 := /-impl-/ by
  funext x
  rw [input, data_zero, grad4_zero, hes4_zero]
  exact funext fun i => by cases i <;> rfl

lemma input_add (s : Frozen) (hg : CAt 2 g x) (hh : CAt 2 h x) :
    s.input (g+h) x = s.input g x + (0 : Frozen).input h x := /-impl-/ by
  rw [input, input, input, data_zero, grad4_add (hg.lower (by simp)) (hh.lower (by simp)),
    hes4_add hg hh]
  funext i
  cases i
  case data => exact (add_zero _).symm
  all_goals rfl

lemma input_smul (c : ℝ) (g : TenF) :
    (0 : Frozen).input (c • g) = c • (0 : Frozen).input g := /-impl-/ by
  funext y
  rw [Pi.smul_apply, input, input, data_zero, grad4_smul, hes4_smul]
  funext i
  cases i
  case data => exact (mul_zero _).symm
  all_goals rfl

/-! ## Field variations -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E}

lemma deriv_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → E}
    {j δ : V} (hf : CAt ⊤ f j) (df : fderiv ℝ f j δ = v) :
    HasDerivAt (fun t : ℝ => f (j + t • δ)) v 0 := /-impl-/ by
  rw [← df]
  exact (hf.diff le_top).hasFDerivAt.hasLineDerivAt δ

lemma deriv_local {f : Inp ℝ → E} (hg : CAt 2 g x) (hh : CAt 2 h x)
    (hf : CAt ⊤ f (s.input g x))
    (df : fderiv ℝ f (s.input g x) ((0 : Frozen).input h x) = v) :
    HasDerivAt (fun t : ℝ => f (s.input (g + t • h) x)) v 0 := /-impl-/ by
  refine (deriv_line hf df).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only
  rw [input_add (h := t • h) s hg (hh.const_smul t), input_smul]
  rfl

end

lemma deriv_stress (s : Frozen) (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => s.stress (g + t • h) x) (s.linStress g h x) 0 := /-impl-/ by
  have d : Mat.det (unpack (s.input g x).g) ≠ 0 := hd
  exact deriv_local hg hh (Inp.stress_cAt d) (Inp.fderiv_stress d _)

lemma deriv_reduced (s : Frozen) (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => let j := s.input (g + t • h) x; j.reduced j.u)
      ((s.input g x).linReduced (invTen (g x)) ((0 : Frozen).input h x)) 0 := /-impl-/ by
  have d : Mat.det (unpack (s.input g x).g) ≠ 0 := hd
  exact deriv_local hg hh (Inp.reduced_cAt d) (Inp.fderiv_reduced d _)

lemma deriv_F_good (s : Frozen) (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (hr : normalizer (g x) ≠ 0) (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => s.F (g + t • h) x) (s.linF g h x) 0 := /-impl-/ by
  have n : unpack (invTen (g x)) 0 0 ≠ 0 := by simpa [normalizer] using hr
  have hj : (s.input g x).Good := ⟨hd, n⟩
  exact deriv_local hg hh (Inp.localF_cAt hj) (Inp.fderiv_localF hj _)

lemma deriv_F (s : Frozen) (hg : CAt 2 g x) (ht : Temporal (unpack (g x)))
    (hh : CAt 2 h x) :
    HasDerivAt (fun t : ℝ => s.F (g + t • h) x) (s.linF g h x) 0 := /-impl-/
  deriv_F_good s hg ht.lorentz.det (normalizer_ne ht) hh

lemma deriv_C_det (s : Frozen) (hg : CAt 1 g x) (hd : (tensor g x).det ≠ 0)
    (hh : CAt 1 h x) :
    HasDerivAt (fun t : ℝ => s.C (g + t • h) x) (s.linC g h x) 0 := /-impl-/ by
  have hd' : Mat.det (unpack (s.input g x).g) ≠ 0 := hd
  have d := deriv_line (Inp.localC_cAt hd') (Inp.fderiv_localC hd' ((0 : Frozen).input h x))
  refine d.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [C]
  rw [grad4_add (g := t • h) hg (hh.const_smul t), grad4_smul]
  change _ = Raw.C ((g + t • h) x) (invTen ((g + t • h) x))
    (grad4 g x + (t • grad4 h) x) (s.a x + t • 0)
  rw [smul_zero, add_zero]

lemma deriv_C (s : Frozen) (hg : CAt 1 g x) (ht : Temporal (unpack (g x)))
    (hh : CAt 1 h x) :
    HasDerivAt (fun t : ℝ => s.C (g + t • h) x) (s.linC g h x) 0 := /-impl-/
  deriv_C_det s hg ht.lorentz.det hh

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
