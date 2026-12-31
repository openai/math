module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.ComplexTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Algebra of the linearized operator on jets

In radar coordinates, `shade` takes in a `Canvas` (jet of coordinate
change, scalar normalization, settings, and jet of the metric in radar)
and outputs the transformed operator. We check the chain rule for the
operator as well as for its transport term, the weight homogeneity, and
a collinear cancellation for the first variation, at frozen jets, of
the transformed operator itself. This last calculation is expressed via
the Hessian of the local equation in lab jets.

Main results:

* `shade_wave`: the chain rule for the linear operator, `Depicts` an
  abstraction to conveniently formulate the rule locally.
* `shade_beam`: similar transformation of the transport equation
  for leading amplitudes that comes with our input `Spec`.
* `glint_potential`, `glint_cancel`: key linearization calculations.
  Use these when comparing operator on the full metric to operator
  on mean only. `glint` has as its arguments the background
  `Canvas` (here, from `ice`: frozen, only weight-zero slots populated)
  and the fast stripe jet inserted for the perturbation of the
  metric. Get an operator (again acting on jets). Its potential
  column acts as a rank-at-most-one source. And it annihilates the stripe
  jet shifted by a quarter cycle, by circular polarization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped ER.PolyRel.Tactic ER.Tensor Est

open ER

open scoped Accelerate FastAdditive Fly
set_option synthInstance.maxSize 512
open Topology _root_.Filter
open scoped _root_.ContDiff

/-! ## The operator in radar coordinates -/

abbrev Jac := Four Pt
abbrev Hes := Four Jac

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chain₁ (J : Jac) (p : Four E) (i : Fin 4) : E :=
  ∑ m, J i m • p m

def chain₂ (J : Jac) (L : Hes) (p : Four E) (q : Four (Four E)) (i j : Fin 4) : E :=
  (∑ m, ∑ n, (J i m * J j n) • q m n) + (∑ m, L i j m • p m)

def pull (J : Jac) (L : Hes) (a : Jet E) : Jet E :=
  (a.1, chain₁ J a.2.1, chain₂ J L a.2.1 a.2.2)

lemma jet_one (u : Pt → E) (x) : jet 1 u x = (u x, grad4 u x, hes4 u x) := by
  simp only [jet, inv_one, one_pow, one_smul]

end

def warp₂ (J M : Jac) (m n : Fin 4) : ℝ :=
  ∑ i, ∑ j, M i j * (J i m * J j n)

/-- Operator acting after pulling back jets. -/
def warp (J : Jac) (L : Hes) (b : Op) : Op :=
  (b.1,
   fun m => (∑ i, J i m • b.2.1 i) + (∑ i, ∑ j, b.2.2 i j * L i j m) • eye,
   warp₂ J b.2.2)

/-- Principal part in lab (without the added radar normalization). -/
def labMat (b : Val) : Jac :=
  fun i j => normalizer b * unpack (invTen b) i j

/-- Principal part in radar (still without added normalization). -/
def radarMat (b : Val) (J : Jac) : Jac :=
  warp₂ J (labMat b)

def labOp (j : Inp ℝ) : Op :=
  (-j.eCoeff.2 none, fun i => -j.eCoeff.2 (some i), labMat j.g)

/-- Settings, scalar multiplication factor, Jacobian and Hessian of
radar coordinates (in lab), and radar jet. -/
abbrev Canvas := (Data ℝ × ℝ × Jac × Hes) × Jet Val

namespace Fly
open scoped SpaceMemo
memo_space Canvas
end Fly
open scoped Fly

def feed (d : Data ℝ) (J : Jac) (L : Hes) (j : Jet Val) : Inp ℝ :=
  let a := pull J L j
  Inp.mk a.1 a.2.1 a.2.2 d

/-- Full operator in radar coordinates, components still in lab basis. -/
def shade (c : Canvas) : Op :=
  let J := c.1.2.2.1
  let L := c.1.2.2.2
  c.1.2.1 • warp J L (labOp (feed c.1.1 J L c.2))

lemma shade_factor (d : Data ℝ) (σ : ℝ) (J : Jac) (L : Hes) (j : Jet Val) (r : ℝ) :
    shade ((d, r * σ, J, L), j) = r • shade ((d, σ, J, L), j) :=
  mul_smul ..

lemma shade_mat (c : Canvas) :
    (shade c).2.2 = c.1.2.1 • radarMat c.2.1 c.1.2.2.1 := rfl

lemma radarMat_symm (b : Val) (J : Jac) (i j : Fin 4) :
    radarMat b J i j = radarMat b J j i := by
  ein_tensor [radarMat, warp₂, labMat]

lemma shade_symm (c : Canvas) (i j : Fin 4) :
    (shade c).2.2 i j = (shade c).2.2 j i := by
  simp only [shade_mat, Pi.smul_apply]
  rw [radarMat_symm _ _ i j]

/-! ## Action on jets -/

lemma warp_run (J : Jac) (L : Hes) (b : Op) (j : Jet Val) :
    (warp J L b).run j = b.run (pull J L j) := by
  simp only [Op.run, warp, add_mulV, smul_mulV, eye_mulV]
  ein_tensor [mulV, dotProduct, warp₂, pull, chain₁, chain₂]

lemma labOp_split (j : Inp ℝ) (i : Jet Val) :
    (labOp j).run i = j.r •
      (Raw.wave j.u i.2.2 + Raw.eFirst j.g j.u j.p j.a i.2.1) +
      j.linF j.u j.r (Inp.mk i.1 0 0 0) := by
  have first :
      mulV (labOp j).1 i.1 + (∑ k, mulV ((labOp j).2.1 k) (i.2.1 k)) =
      -j.eCoeff.lower (lo i.1 i.2.1) := by
    funext ix
    simp only [mulV, labOp, Pi.add_apply, Pi.neg_apply, neg_dotProduct, Finset.sum_apply,
      Wave.Coeff.lower, Fintype.sum_option, Finset.sum_neg_distrib, neg_add]
    rfl
  have second :
      (∑ k, ∑ l, (labOp j).2.2 k l • i.2.2 k l) = j.r • Raw.wave j.u i.2.2 := by
    ein_tensor [labOp, labMat, Inp.u, Inp.r, Raw.wave]
  rw [Op.run, first, second, Inp.eCoeff_lower, neg_smul, smul_add]
  abel

lemma labOp_run {j : Inp ℝ} (ht : Temporal (unpack j.g)) (i : Jet Val) :
    (labOp j).run i = j.linF j.u j.r (Inp.mk i.1 i.2.1 i.2.2 0) := by
  rw [labOp_split]
  exact (Inp.linF_decomp (j := j)
    (invTen_isInv_temporal ht) j.r (Inp.mk i.1 i.2.1 i.2.2 0)).symm

lemma labOp_rest (j : Inp ℝ) (p : Four Val) (q : Four (Four Val)) :
    (labOp j).run (0, p, q) = j.r •
      (Raw.wave j.u q + Raw.eFirst j.g j.u j.p j.a p) := by
  have hz : Inp.mk (0:Val) 0 0 0 = 0 := funext fun i => by cases i <;> rfl
  simp only [labOp_split, hz, (Inp.linF_linear ..).map_zero, add_zero]

lemma shade_run (d : Data ℝ) (σ : ℝ) (J : Jac) (L : Hes) {j : Jet Val}
    (ht : Temporal (unpack j.1)) (i : Jet Val) :
    let z := feed d J L j
    (shade ((d, σ, J, L), j)).run i = σ • z.linF z.u z.r (feed 0 J L i) := by
  rw [shade, Op.smul_run, warp_run, labOp_run (j := feed d J L j) ht]
  rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x z : Pt} {u v : Pt → E} {ψ : Pt → Pt}

/-- `v` is the lab field, `u` the radar field, `ψ` the radar coordinates. -/
structure Depicts (ψ : Pt → Pt) (z x : Pt) (v u : Pt → E) : Prop where
  smooth : CAt ⊤ ψ z
  here : ψ z = x
  radar : CAt ⊤ u x
  lab : v =ᶠ[𝓝 z] u ∘ ψ

variable (h : Depicts ψ z x v u)
include h

lemma Depicts.value : v z = u x :=
  h.lab.self_of_nhds.trans (congrArg _ h.here)

lemma Depicts.at_lab : CAt ⊤ v z := by
  obtain ⟨hψ, rfl, hu, he⟩ := h
  exact (hu.comp z hψ).congr_of_eventuallyEq he

lemma Depicts.grad :
    grad4 v z = chain₁ (grad4 ψ z) (grad4 u x) := by
  obtain ⟨hψ, rfl, hu, he⟩ := h
  rw [grad_congr he]
  funext i
  exact pd_comp (f := ψ) (g := u) i (hu.diff le_top) (hψ.diff le_top)

lemma Depicts.hes :
    hes4 v z = chain₂ (grad4 ψ z) (hes4 ψ z) (grad4 u x) (hes4 u x) := by
  obtain ⟨hψ, rfl, hu, he⟩ := h
  rw [hes_congr he]
  funext i j
  exact (pd_pd_comp (hu.lower le_top) (hψ.lower le_top) i j).trans (add_comm ..)

lemma Depicts.pull :
    pull (grad4 ψ z) (hes4 ψ z) (jet 1 u x) = jet 1 v z := by
  simp only [jet_one, h.value, h.grad, h.hes, Radar.pull]

end

/-- `Canvas` from a radar field at a radar point. -/
def canvas (d : Data ℝ) (σ : ℝ) (J : Jac) (L : Hes) (u : TenF) (x : Pt) : Canvas :=
  ((d, σ, J, L), jet 1 u x)

lemma Depicts.feed {ψ : Pt → Pt} {x z : Pt} {g g' : TenF}
    (hg : Depicts ψ z x g g') (s : Frozen) :
    feed (s.data z) (grad4 ψ z) (hes4 ψ z) (jet 1 g' x) = s.input g z := by
  rw [Radar.feed, hg.pull, jet_one]
  rfl

/-- Transformation of the linear wave operator. -/
lemma shade_wave {ψ : Pt → Pt} {x z : Pt} {g g' h h' : TenF} (s : Frozen) (σ : ℝ)
    (hg : Depicts ψ z x g g') (ht : Temporal (unpack (g' x))) (hh : Depicts ψ z x h h') :
    (shade (canvas (s.data z) σ (grad4 ψ z) (hes4 ψ z) g' x)).run (jet 1 h' x) =
    σ • s.linF g h z := by
  have e := hh.feed 0
  rw [Frozen.data_zero, Pi.zero_apply] at e
  rw [canvas, shade_run _ _ _ _ (j := jet 1 g' x) ht, hg.feed, e]
  rfl

/-- For transport part: extracting as a jet makes the coordinate
change transparent (Hessian here not symmetrized). -/
def fringe (φ : ScalF) (u : TenF) (x : Pt) : Jet Val :=
  (0,
   fun i => grad4 φ x i • u x,
   fun i j => (2 * grad4 φ x i) • grad4 u x j + hes4 φ x i j • u x)

lemma run_fringe (b : Pt → Op) (φ : ScalF) (u : TenF) (x : Pt) :
    (b x).run (fringe φ u x) =
    front (fun y => (b y).2.2) (fun y => (b y).2.1) φ u x := by
  simp only [Op.run, fringe, mulV_zero, mulV_smul, zero_add]
  exact add_comm ..

lemma fringe_pull {ψ : Pt → Pt} {x z : Pt} {φ φ' : ScalF} {u u' : TenF}
    (hp : Depicts ψ z x φ φ') (hu : Depicts ψ z x u u') :
    pull (grad4 ψ z) (hes4 ψ z) (fringe φ' u' x) = fringe φ u z := by
  simp only [pull, fringe, hu.value, hu.grad, hp.grad, hp.hes, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> ein_tensor [chain₁, chain₂]

lemma lab_fringe (s : Frozen) (g : TenF) (φ : ScalF) (u : TenF) (z : Pt) :
    (labOp (s.input g z)).run (fringe φ u z) =
    normalizer (g z) • s.front g φ u z := by
  rw [fringe, labOp_rest, Frozen.front, Raw.front]
  refine congrArg (normalizer (g z) • ·) (congrArg (· + _) ?_)
  change Raw.wave (invTen (g z)) _ = _
  ein_tensor [Raw.wave, Raw.mv]

lemma shade_fringe {ψ : Pt → Pt} {x z : Pt} {g g' u u' : TenF} {φ φ' : ScalF}
    (s : Frozen) (σ : ℝ) (hg : Depicts ψ z x g g')
    (hp : Depicts ψ z x φ φ') (hu : Depicts ψ z x u u') :
    (shade (canvas (s.data z) σ (grad4 ψ z) (hes4 ψ z) g' x)).run (fringe φ' u' x) =
    σ • normalizer (g z) • s.front g φ u z := by
  simp only [canvas, shade, Op.smul_run, warp_run, hg.feed, fringe_pull hp hu, lab_fringe]

lemma radarMat_form (b : Val) (J : Jac) (q : Pt) :
    (∑ i, ∑ j, radarMat b J i j * q i * q j) =
      normalizer b * nullForm b (chain₁ J q) := by
  ein_tensor [radarMat, warp₂, labMat, nullForm, chain₁]

/-! ## Smoothness -/

lemma normalizer_reg {v : Val} (ht : Temporal (unpack v)) :
    CAt ⊤ normalizer v :=
  normalizer_cAt ht.lorentz.det (left_ne_zero_of_mul_eq_one (mul_normalizer ht))

lemma labMat_reg {v : Val} (ht : Temporal (unpack v)) :
    CAt ⊤ labMat v := by
  unfold labMat unpack
  est [normalizer_reg ht, invTen_cAt ht.lorentz.det]

lemma radarMat_reg {v : Val} (ht : Temporal (unpack v)) (J : Jac) :
    CAt ⊤ (fun p : Val × Jac => radarMat p.1 p.2) (v, J) := by
  unfold radarMat warp₂
  est [labMat_reg ht]

lemma labOp_reg {j : Inp ℝ} (ht : Temporal (unpack j.g)) :
    CAt ⊤ labOp j := by
  have hg : CAt ⊤ Inp.g j := by unfold Inp.g; est
  unfold labOp
  est [labMat_reg ht, Inp.eCoeff_cAt ht, hg]

lemma feed_reg (c : Canvas) :
    CAt ⊤ (fun w => feed w.1.1 w.1.2.2.1 w.1.2.2.2 w.2) c := by
  simp only [feed, pull]
  unfold chain₁ chain₂
  polysmooth

lemma shade_reg {c : Canvas} (ht : Temporal (unpack c.2.1)) :
    CAt ⊤ shade c := by
  have hb : CAt ⊤ (fun w => labOp (feed w.1.1 w.1.2.2.1 w.1.2.2.2 w.2)) c :=
    ContDiffAt.comp (g := labOp) c (labOp_reg ht) (feed_reg c)
  unfold shade
  simp only [warp]
  unfold warp₂
  est [hb]

/-! ## Scaling

The weights count derivatives. Each input slot and each coefficient
of the operator has its own weight. For the operator it's the
complementary weight to the one in the jet test slot, so the result
of running the operator scales quadratically (`run_weight`).
-/

def Op.weight (ℓ : ℝ) (b : Op) : Op :=
  (ℓ^2 • b.1, ℓ • b.2.1, b.2.2)

def Jet.weight {E : Type} [SMul ℝ E] (ℓ : ℝ) (j : Jet E) : Jet E :=
  (j.1, ℓ • j.2.1, ℓ^2 • j.2.2)

lemma run_weight (ℓ : ℝ) (b : Op) (j : Jet Val) :
    (b.weight ℓ).run (j.weight ℓ) = ℓ^2 • b.run j := by
  ein_tensor [Op.run, Op.weight, Jet.weight, mulV, dotProduct]

lemma jet_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (f : Pt → E) (x : Pt) :
    (jet 1 f x).weight k⁻¹ = jet k f x := by
  rw [jet_one]
  rfl

/-- Coefficients to act on `jet k`. -/
def Op.tune (k : ℝ) (b : Op) : Op :=
  (b.1, k • b.2.1, k^2 • b.2.2)

lemma Op.tune_eq {k : ℝ} (hk : k ≠ 0) (b : Op) :
    b.tune k = k^2 • b.weight k⁻¹ := by
  rw [Op.tune, Op.weight, Prod.smul_mk, Prod.smul_mk, smul_smul, smul_smul,
    ← mul_pow, mul_inv_cancel₀ hk, one_pow, one_smul, sq, mul_assoc k k k⁻¹,
    mul_inv_cancel₀ hk, mul_one]

lemma run_tune {k : ℝ} (hk : k ≠ 0) (b : Op) (f : TenF) (x : Pt) :
    (b.tune k).run (jet k f x) = b.run (jet 1 f x) := by
  rw [Op.tune_eq hk, ← jet_weight, Op.smul_run, run_weight, smul_smul,
    ← mul_pow, mul_inv_cancel₀ hk, one_pow, one_smul]

def dweight (ℓ : ℝ) (d : Data ℝ) : Data ℝ :=
  fun i => ℓ ^ i.weight * d i

lemma dweight_zero (d : Data ℝ) : dweight 0 d = 0 :=
  funext fun i => by cases i <;> simp [dweight, IdD.weight]

def Canvas.weight (ℓ : ℝ) (c : Canvas) : Canvas :=
  ((dweight ℓ c.1.1, c.1.2.1, c.1.2.2.1, ℓ • c.1.2.2.2), c.2.weight ℓ)

lemma labOp_scale (ℓ : ℝ) (j : Inp ℝ) :
    labOp (j.scale ℓ) = (labOp j).weight ℓ := by
  have eg : (j.scale ℓ).g = j.g :=
    funext fun i => by simp [Inp.g, Inp.scale, IdI.weight]
  simp only [labOp, Inp.eCoeff_scale, eg, rescale, Op.weight, smul_neg]
  congr 2
  funext i
  simp only [Pi.smul_apply, smul_neg]

lemma warp_scale (J : Jac) (L : Hes) (ℓ : ℝ) (b : Op) :
    warp J (ℓ • L) (b.weight ℓ) = (warp J L b).weight ℓ := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [warp, Op.weight]
  ein_tensor

lemma pull_scale (J : Jac) (L : Hes) (ℓ : ℝ) (j : Jet Val) :
    pull J (ℓ • L) (j.weight ℓ) = (pull J L j).weight ℓ := by
  simp only [pull, Jet.weight]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ein_tensor [chain₁, chain₂]

lemma feed_scale (d : Data ℝ) (J : Jac) (L : Hes) (ℓ : ℝ) (j : Jet Val) :
    feed (dweight ℓ d) J (ℓ • L) (j.weight ℓ) =
      (feed d J L j).scale ℓ := by
  simp only [feed, pull_scale]
  funext i
  cases i <;> simp only [Inp.scale, Inp.mk, IdI.weight, pow_zero, pow_one, one_mul] <;> rfl

lemma shade_scale (ℓ : ℝ) (c : Canvas) :
    shade (c.weight ℓ) = (shade c).weight ℓ := by
  simp only [Canvas.weight, shade, feed_scale, labOp_scale, warp_scale]
  simp only [Op.weight, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd]
  rw [smul_comm _ (ℓ^2), smul_comm _ ℓ]

/-! ## Linearizing the operator itself

The directional derivative in a radar jet slot is symmetric when
tested on another jet. Indeed this is a Hessian in jet variables,
with the same change of coordinates on each argument.
-/

/-- Variation in jet input (keep settings, scalar factor and transition fixed). -/
def glint (c : Canvas) : Jet Val →L[ℝ] Op :=
  (fderiv ℝ shade c).comp (ContinuousLinearMap.inr ℝ _ _)

lemma run_deriv {c : Canvas} (ht : Temporal (unpack c.2.1)) (i j : Jet Val) :
    HasDerivAt (fun t : ℝ => (shade (c.1, c.2 + t • i)).run j)
      ((glint c i).run j) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (c.1, c.2 + t • i)) (0, i) 0 :=
    (hasDerivAt_const ..).prodMk (hasDerivAt_affine ..)
  have hg := ((shade_reg ht).diff le_top).along_path hd (by simp)
  exact without_expected_type (Op.clm.flip j).hasFDerivAt.comp_hasDerivAt _ hg

lemma feed_line (d : Data ℝ) (J : Jac) (L : Hes) (j i : Jet Val) (t : ℝ) :
    feed d J L (j + t • i) = feed d J L j + t • feed 0 J L i := by
  have hp : pull J L (j + t • i) = pull J L j + t • pull J L i := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      simp only [pull, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst] <;>
      ein_tensor [chain₁, chain₂]
  simp only [feed, hp]
  funext m
  cases m <;> try rfl
  simp [Inp.mk]

private lemma glint_hess (d : Data ℝ) (σ : ℝ) (J : Jac) (L : Hes)
    {b : Jet Val} (ht : Temporal (unpack b.1)) (i j : Jet Val) :
    (glint ((d, σ, J, L), b) i).run j =
    σ • (feed d J L b).hessF (feed 0 J L i) (feed 0 J L j) := by
  let z := feed d J L b
  let a := feed 0 J L i
  let e := feed 0 J L j
  have hs : CAt 1 (fderiv ℝ Inp.localF) z :=
    (Inp.localF_cAt (Inp.good_of_temporal (j := z) ht)).fderiv_right
      (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + 1 ≤ ⊤ from le_top))
  have hd := hs.diff1.along_line a
  have hg : HasDerivAt (fun t : ℝ => fderiv ℝ Inp.localF (z + t • a) e)
      (z.hessF a e) 0 := without_expected_type
    (ContinuousLinearMap.apply ℝ (Ten ℝ) e).hasFDerivAt.comp_hasDerivAt _ hd
  refine (run_deriv (c := ((d, σ, J, L), b)) ht i j).unique
    ((hg.const_smul σ).congr_of_eventuallyEq ?_)
  have hc : Tendsto (fun t : ℝ => (b + t • i).1) (𝓝 0) (𝓝 b.1) := by
    simpa using (hasDerivAt_affine b i 0).continuousAt.fst.tendsto
  filter_upwards [hc.eventually (temporal_eventually ht)] with t ht
  have hz : z + t • a = feed d J L (b + t • i) := (feed_line ..).symm
  rw [shade_run d σ J L ht, Pi.smul_apply, hz,
    Inp.fderiv_localF (Inp.good_of_temporal (j := feed d J L (b + t • i)) ht)]

lemma glint_symm {c : Canvas} (ht : Temporal (unpack c.2.1)) (i j : Jet Val) :
    (glint c i).run j = (glint c j).run i := by
  obtain ⟨⟨d, σ, J, L⟩, b⟩ := c
  change Temporal (unpack b.1) at ht
  rw [glint_hess d σ J L ht, glint_hess d σ J L ht]
  have hs := Inp.localF_cAt (Inp.good_of_temporal (j := feed d J L b) ht)
  have hh : IsSymmSndFDerivAt ℝ Inp.localF (feed d J L b) :=
    (hs.lower (show (2:ℕ∞) ≤ ⊤ from le_top)).isSymmSndFDerivAt (by simp)
  exact congrArg _ (hh _ _)

/-! ### The potential column at frozen jets

By symmetry test instead on the oscillatory jet,
varying only the metric value, so only the principal part enters.
-/

/-- Constant field jet. -/
def plain (v : Val) : Jet Val := (v, 0, 0)

/-- Frozen input (`weight 0`). -/
def ice (b : Val) (σ : ℝ) (J : Jac) : Canvas :=
  ((0, σ, J, 0), plain b)

lemma Canvas.weight_zero (c : Canvas) :
    c.weight 0 = ice c.2.1 c.1.2.1 c.1.2.2.1 := by
  simp [Canvas.weight, Jet.weight, ice, plain, dweight_zero]

lemma shade_ice (b : Val) (σ : ℝ) (J : Jac) :
    shade (ice b σ J) = (0, 0, σ • radarMat b J) := by
  have h := shade_scale 0 (ice b σ J)
  rw [Canvas.weight_zero, Op.weight, shade_mat] at h
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_smul, ice, plain] using h

lemma run_plain (p : Op) (v : Val) : p.run (plain v) = mulV p.1 v := by
  simp [plain, Op.run, mulV_zero]

/-- Covector on the field space. At a null frequency it reads off minus
the variation of the lab principal symbol. -/
def port (b : Val) (ξ : Pt) : Val :=
  fun i => normalizer b * Raw.quad (Raw.raiseBoth (invTen b) (Pi.single i 1)) ξ

lemma port_reg {b : Val} (ht : Temporal (unpack b)) (ξ : Pt) :
    CAt ⊤ (fun p : Val × Pt => port p.1 p.2) (b, ξ) := by
  unfold port
  polysmooth
  all_goals est [invTen_cAt ht.lorentz.det, normalizer_reg ht]

lemma port_apply (b : Val) (ξ : Pt) (v : Val) :
    port b ξ ⬝ᵥ v = normalizer b * Raw.quad (Raw.raiseBoth (invTen b) v) ξ := by
  have e : (∑ i, v i • (Pi.single i 1 : Val)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  ein_tensor [port, dotProduct, Raw.quad, Raw.bil, Raw.raiseBoth_pair] with [e]

private def quadL (ξ : Pt) : Val →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (fun v : Val => Raw.quad v ξ) (by polylinear))

lemma port_deriv {b : Val} (ht : Temporal (unpack b)) {ξ : Pt}
    (hn : Raw.quad (invTen b) ξ = 0) (v : Val) :
    HasDerivAt (fun t : ℝ => -(normalizer (b + t • v) * nullForm (b + t • v) ξ))
      (port b ξ ⬝ᵥ v) 0 := by
  have dn := ((normalizer_reg ht).diff le_top).along_line v
  have di := ((invTen_cAt ht.lorentz.det).diff le_top).along_line v
  rw [fderiv_invTen ht.lorentz.det] at di
  have dq := (quadL ξ).hasFDerivAt.comp_hasDerivAt _ di
  have dh := (dn.mul dq).neg
  have h : quadL ξ (invTen b) = 0 := hn
  simp only [Function.comp_apply, zero_smul, add_zero, h, mul_zero, zero_add,
    map_neg, mul_neg, neg_neg] at dh
  rw [port_apply]
  exact dh

/-- Stripe-shaped jet, generalized so the slots can vary independently. -/
def stripe (q : Pt) (h v w : Val) : Jet Val :=
  (h, fun i => q i • w, fun i j => -(q i * q j) • v)

lemma run_stripe (b : Val) (σ : ℝ) (J : Jac) (q : Pt) (h v w : Val) :
    (shade (ice b σ J)).run (stripe q h v w) =
    σ • (-(normalizer b * nullForm b (chain₁ J q))) • v := by
  rw [shade_ice, ← radarMat_form]
  ein_tensor [Op.run, mulV, dotProduct, stripe]

lemma glint_plain {b : Val} (ht : Temporal (unpack b)) (σ : ℝ) {J : Jac} {q : Pt}
    (hn : Raw.quad (invTen b) (chain₁ J q) = 0) (a h v w : Val) :
    (glint (ice b σ J) (plain a)).run (stripe q h v w) =
    (σ * (port b (chain₁ J q) ⬝ᵥ a)) • v := by
  rw [mul_smul]
  refine (run_deriv (c := ice b σ J) ht _ _).unique
    ((((port_deriv ht hn a).smul_const v).const_smul σ).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
  have e : (ice b σ J).2 + t • plain a = plain (b + t • a) := by
    simp [ice, plain]
  beta_reduce
  rw [e]
  exact run_stripe (b + t • a) σ J q h v w

/-- In the potential column only the principal variation is seen. -/
lemma glint_potential {b : Val} (ht : Temporal (unpack b)) (σ : ℝ) {J : Jac} {q : Pt}
    (hn : Raw.quad (invTen b) (chain₁ J q) = 0) (θ : ℝ) (A : Ten ℂ) (v : Val) :
    mulV (glint (ice b σ J) (oscJet θ q A)).1 v =
    (σ * (port b (chain₁ J q) ⬝ᵥ v)) • osc θ A := by
  rw [← run_plain, glint_symm (c := ice b σ J) ht]
  exact glint_plain ht σ hn v _ _ (osc θ (Complex.I • A))

/-! ### Cancellation of collinear stripes

`glint_rest`: restrict to stripe slots with no field value.
Transform to lab waves and `eFirst`, only the latter contributing
to the variation. Even there, polarizing the quadratic identity shows the cross term vanishes, so we get the
derivative of a constant.

`glint_cross`: remaining interactions with plain jets (field
value) reduce by symmetry as above to the port. This vanishes by
nullity and the Lorenz polarization.
-/

open ER.Raw in
private lemma polarize {b u v w : Val} {ξ : Pt} (hb : IsInv b u)
    (hn : quad u ξ = 0) (hv : symC u ξ v = 0) (hw : symC u ξ w = 0)
    (hd : deWitt u v w = 0) :
    eFirst b u (fun i => ξ i • v) 0 (fun i => ξ i • w) =
    eFirst b u 0 0 (fun i => ξ i • w) := by
  let p i := ξ i • v
  let q i := ξ i • w
  have hq : quadratic u (p+q) = quadratic u p + quadratic u q := by
    have hpq : p + q = fun i => ξ i • (v+w) := funext fun _ => (smul_add ..).symm
    have hc : symC u ξ (v+w) = 0 := by
      rw [(symC_linear ..).map_add, hv, hw, add_zero]
    rw [hpq, quadratic_null hn hc, quadratic_null hn hv, quadratic_null hn hw,
      (deWitt_linear ..).map_add, deWitt_comm u (v+w) v, deWitt_comm u (v+w) w,
      (deWitt_linear ..).map_add, (deWitt_linear ..).map_add, deWitt_comm u w v,
      hd, add_zero, zero_add, mul_add, neg_add, add_smul]
  -- Compare expanding `low` in one step or two.
  have ha := low_dP hb 0 0 0 0 0 p
  rw [zero_add] at ha
  have h := low_dP hb 0 0 0 0 0 (p+q)
  rw [zero_add, low_dP hb p 0 0 0 0 q, ha, (eFirst_linear ..).map_add, hq,
    smul_add] at h
  rwa [← add_assoc, ← sub_sub, add_sub_right_comm _ (eFirst _ _ 0 0 q),
    sub_left_inj, add_right_inj] at h

lemma stripe_split (q : Pt) (h v w : Val) :
    stripe q h v w = plain h + stripe q 0 v w :=
  Prod.ext (add_zero _).symm (zero_add _).symm

lemma stripe_pull (q : Pt) (h v w : Val) (J : Jac) :
    pull J 0 (stripe q h v w) = stripe (chain₁ J q) h v w := by
  simp only [stripe, pull]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ein_tensor [chain₁, chain₂]

lemma ice_add (b : Val) (σ : ℝ) (J : Jac) (t : ℝ) (q : Pt) (v w : Val) :
    (ice b σ J).2 + t • stripe q 0 v w = stripe q b (t • v) (t • w) := by
  simp only [ice, plain, stripe, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ein_tensor

section
open ER.Raw
variable {b : Val} (ht : Temporal (unpack b)) (σ : ℝ) {J : Jac} {q : Pt}

local notation "ξ" => (chain₁ J q)
local notation "u" => (invTen b)

variable (hn : quad (invTen b) (chain₁ J q) = 0)

include ht hn

lemma glint_rest (v v' : Val) {w w' : Val}
    (hw : symC u ξ w = 0) (hw' : symC u ξ w' = 0)
    (hd : deWitt u w w' = 0) :
    (glint (ice b σ J) (stripe q 0 v w)).run (stripe q 0 v' w') = 0 := by
  let p i := ξ i • w'
  let e i j := -(ξ i * ξ j) • v'
  let y := σ • normalizer b • (Raw.wave u e + eFirst b u 0 0 p)
  refine (run_deriv (c := ice b σ J) ht _ _).unique
    ((hasDerivAt_const _ y).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  simp only [ice_add, shade, Op.smul_run, warp_run]
  simp only [ice, feed, stripe_pull]
  rw [stripe, stripe, labOp_rest]
  change σ • normalizer b • (Raw.wave u e + eFirst b u (fun i => ξ i • t • w) 0 p) = y
  have hc : symC u ξ (t • w) = 0 := by rw [(symC_linear ..).map_smul, hw, smul_zero]
  have hh : deWitt u (t • w) w' = 0 := by
    rw [deWitt_comm, (deWitt_linear ..).map_smul, deWitt_comm, hd, smul_zero]
  rw [polarize (invTen_isInv_temporal ht) hn hc hw' hh]

lemma glint_plain_zero {a : Val} (ha : symC u ξ a = 0) (h v w : Val) :
    (glint (ice b σ J) (plain a)).run (stripe q h v w) = 0 := by
  rw [glint_plain ht σ hn, port_apply, quad_raise_null hn ha, mul_zero, mul_zero, zero_smul]

lemma glint_cross {v w : Val} (hv : symC u ξ v = 0) (hw : symC u ξ w = 0)
    (hd : deWitt u v w = 0) :
    (glint (ice b σ J) (stripe q v v w)).run (stripe q w w (-v)) = 0 := by
  have hc : symC u ξ (-v) = 0 := by rw [(symC_linear u ξ).map_neg, hv, neg_zero]
  have hh : deWitt u w (-v) = 0 := by
    rw [(deWitt_linear u w).map_neg, deWitt_comm, hd, neg_zero]
  rw [stripe_split q v, map_add, Op.add_run, glint_plain_zero ht σ hn hv, zero_add,
    stripe_split q w, Op.run_add, glint_rest ht σ hn v w hw hc hh, add_zero,
    glint_symm (c := ice b σ J) ht, glint_plain_zero ht σ hn hw]
end

/-! ### Complex amplitudes

Take real oscillation by projection. Circularity is what gives
the orthogonality needed for the cross term above.
-/

section
open ER.Raw

private def oscL (θ : ℝ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (cis θ))

local notation "↑ₜ" u:max => (fun i => Complex.ofReal (u i))

private lemma osc_lorenz (θ : ℝ) {u : Val} {ξ : Pt} {A : Ten ℂ}
    (hc : symC (↑ₜu) (↑ₜξ) A = 0) : symC u ξ (osc θ A) = 0 := by
  change symC u ξ (ComplexTest.lift (oscL θ) A) = _
  rw [← ComplexTest.symC, hc, map_zero]

private lemma osc_circular (θ : ℝ) {u : Val} {A : Ten ℂ}
    (hd : deWitt (↑ₜu) A A = 0) :
    deWitt u (osc θ A) (osc θ (Complex.I • A)) = 0 := by
  let v := osc θ A
  let w := osc θ (Complex.I • A)
  have e : (↑ₜw) + Complex.I • (↑ₜv) = (Complex.I * 2 * cis θ) • A := by
    rw [mul_smul]
    simp only [v, w, osc, smul_comm (cis θ) Complex.I]
    generalize cis θ • A = B
    funext i
    apply Complex.ext <;> simp [realPart]
  suffices h : deWitt u v w + deWitt u w v = 0 by
    rw [deWitt_comm u w v, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h (v : Val) (A : Ten ℂ) :
      deWitt u (osc θ A) v = oscL θ (deWitt (↑ₜu) (↑ₜv) A) :=
    (deWitt_comm ..).trans (ComplexTest.deWitt (oscL θ) u v A).symm
  -- Combine under the projector: DW(A, w + i v).
  rw [h w A, h v (Complex.I • A), ← map_add,
    (deWitt_linear _ (↑ₜv)).map_smul, deWitt_comm _ (↑ₜw), deWitt_comm _ (↑ₜv),
    ← (deWitt_linear ..).map_smul, ← (deWitt_linear ..).map_add,
    e, (deWitt_linear ..).map_smul, hd, smul_zero, map_zero]

/-- Pointwise polarization. -/
structure Circular (b : Val) (ξ : Pt) (A : Ten ℂ) : Prop where
  opt : quad (invTen b) ξ = 0
  lorenz : symC (↑ₜ(invTen b)) (↑ₜξ) A = 0
  null : deWitt (↑ₜ(invTen b)) A A = 0

/-- Collinear cancellation between a stripe and the phase derivative
of that stripe. -/
lemma glint_cancel {b : Val} (ht : Temporal (unpack b)) (σ : ℝ) {J : Jac} {q : Pt}
    {A : Ten ℂ} (hc : Circular b (chain₁ J q) A) (θ : ℝ) :
    (glint (ice b σ J) (oscJet θ q A)).run (oscJet θ q (Complex.I • A)) = 0 := by
  let v := osc θ A
  let w := osc θ (Complex.I • A)
  change (glint _ (stripe q v v w)).run (stripe q w w (osc θ (Complex.I • Complex.I • A))) = 0
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, osc_neg]
  refine glint_cross ht σ hc.opt (osc_lorenz θ hc.lorenz) (osc_lorenz θ ?_)
    (osc_circular θ hc.null)
  rw [(symC_linear ..).map_smul, hc.lorenz, smul_zero]
end

/-- Beam properties transported to radar. -/
lemma shade_beam {ψ : Pt → Pt} {x z : Pt} {g g' : TenF} {φ φ' : ScalF} {A A' : CTenF}
    {s : Frozen} (hg : Depicts ψ z x g g')
    (hp : Depicts ψ z x φ φ') (ha : Depicts ψ z x A A') (hb : BeamEq s g φ A z) :
    Circular (g' x) (chain₁ (grad4 ψ z) (grad4 φ' x)) (A' x) ∧
    ∀ (σ θ : ℝ), (shade (canvas (s.data z) σ (grad4 ψ z) (hes4 ψ z) g' x)).run
      (fringe φ' (osc θ ∘ A') x) = 0 := by
  constructor
  · rw [← hg.value, ← hp.grad, ← ha.value]
    exact ⟨hb.optical, hb.lorenz, hb.circular⟩
  · intro σ θ
    have hu : Depicts ψ z x (osc θ ∘ A) (osc θ ∘ A') :=
      ⟨ha.smooth, ha.here, regular_osc (by est) ha.radar, ha.lab.fun_comp (osc θ)⟩
    have ho : osc θ (s.cfront g φ A z) = s.front g φ (osc θ ∘ A) z :=
      ComplexTest.cfront (oscL θ) s g φ (ha.at_lab.diff le_top)
    rw [shade_fringe s σ hg hp hu, ← ho, hb.transport, osc_zero,
      smul_zero, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
