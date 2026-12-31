module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# Coefficient estimates for robust stability

The wave comparison used to handle rough second derivatives
**replaces** the potential in the Einstein linearization by
the reference potential. This file has pointwise estimates and
some general utilities:
* `Pw`: a gain of some power.
* `CMod`: jet of moderate growth at the point. To prove this via the
  symbol toolbox, it's enough to estimate à la `Sym` in every
  gauge which regards even `K.val` as unit cost.
* `Twin`: pointwise contrast data for a pair of metrics (not
  to be confused with `Gauge.Twin`, a different notion).
* Here *power convergence* of a pair means that the difference
  is power small; we also track ordinary convergence to a common
  limit (`PwCv` for the two properties together).
* Key step for the first-order coefficients: **weight** them.
  The resulting coefficients depend smoothly on just metric values,
  weighted metric gradients, and weighted auxiliary values. For
  Einstein we verify this through the scaling law. This lets us
  transfer power convergence through that map, even if gradients
  themselves are huge. Then restoring reference potential makes it
  easy to compare the lower coefficients as a whole.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Dominance

open ER Wave
open scoped Accelerate

variable {K : Scale}

/-- Gain of some power of the scale. -/
abbrev Pw (K : Scale) {E : ℋ (Type*)} [∀ [Cur], Norm E] (x : ℋ E) : Prop :=
  ¬ K.Lo 0 x

namespace Pw

section
variable {E F : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]
  [∀ [Cur], SeminormedAddCommGroup F]
variable {x x' : ℋ E} {y : ℋ F} {s : ℋ ℝ}

theorem congr (h : Pw K x) (e : Ev (x = x')) : Pw K x' :=
  fun n => h (n.congr (e.mono Eq.symm))

theorem zero : Pw K (0 : ℋ E) := by dominance

theorem add (h : Pw K x) (h' : Pw K x') : Pw K (x + x') := by dominance

theorem sub (h : Pw K x) (h' : Pw K x') : Pw K (x - x') := by dominance

theorem neg (h : Pw K x) : Pw K (-x) := by dominance

theorem norm (h : Pw K x) : Pw K ‖x‖ := by dominance

theorem of_dom (hy : Pw K s) (h : K.g.Dom x s) : Pw K x := by dominance

theorem mono (h : Pw K x) (hy : Ev (‖y‖ ≤ ‖x‖)) : Pw K y :=
  fun m => h (m.mono_left hy)

theorem dom (h : Pw K x) : ordinary.Dom x 1 := by dominance

theorem bd (h : Pw K x) : K.Bd 0 x := by dominance

theorem smul [∀ [Cur], NormedSpace ℝ E] (h : Pw K x) (hs : K.Bd 0 s) :
    Pw K (s • x) := by dominance

theorem prodMk (h : Pw K x) (g : Pw K y) : Pw K (x, y) := by
  have hn : Pw K (max ‖x‖ ‖y‖) := by dominance
  exact hn.mono (Ev.all (le_abs_self _))

theorem fst {z : ℋ (E × F)} (h : Pw K z) : Pw K z.1 :=
  h.mono (Ev.all (le_max_left ..))

theorem snd {z : ℋ (E × F)} (h : Pw K z) : Pw K z.2 :=
  h.mono (Ev.all (le_max_right ..))

theorem eval {ι : Type*} [Fintype ι] {z : ℋ (ι → E)}
    (h : Pw K z) (i : ℋ ι) : Pw K (z i) :=
  h.mono (Ev.all (norm_le_pi_norm _ _))

theorem pi {ι : Type*} [Fintype ι] {z : ℋ (ι → E)}
    (h : ∀ i : ι, Pw K (z i)) : Pw K z := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact zero.congr (Ev.all (Subsingleton.elim ..))
  | inr _ =>
    have e : Ev (∃ i, ‖z i‖ = ‖z‖) := Ev.all (IsGreatest.pi_norm z).1
    obtain ⟨i, hi⟩ := Ev.exists_finite.mp e
    exact (h i).mono (hi.mono Eq.ge)

end

variable {E F : Type} [NormedAddCommGroup E] {x y : ℋ E} {x₀ : E}

theorem cv_zero (h : Pw K x) : Cv x 0 := by rw [cv_zero_iff]; dominance

theorem cv (h : Pw K (x - y)) (hy : Cv y x₀) : Cv x x₀ := by
  simpa only [zero_add, Cv, sub_add_cancel] using h.cv_zero.add hy

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem post (h : Pw K (x - y)) (hy : Cv y x₀) {f : E → F} (hf : CAt 1 f x₀) :
    Pw K (f x - f y) :=
  h.norm.of_dom (.of_ordinary (dom_post_cv hf (cv h hy) hy))

theorem map (h : Pw K x) (L : E →L[ℝ] F) : Pw K (L x) :=
  h.norm.of_dom (Gauge.Dom.self_norm.clm L)

theorem post_df {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℋ E} {g b : ℋ (E → F)} {f : F → H} {w : ℋ ℝ} {v : F} {D : E →L[ℝ] F}
    (hd : Pw K (w • fderiv ℝ g x - w • fderiv ℝ b x))
    (hc : Pw K (g x - b x))
    (hg : Ev (DifferentiableAt ℝ g x)) (hb : Ev (DifferentiableAt ℝ b x))
    (hv : Cv (b x) v) (hD : Cv (w • fderiv ℝ b x) D)
    (hf : CAt 2 f v) :
    Pw K (w • (fderiv ℝ (f ∘ g) x - fderiv ℝ (f ∘ b) x)) := by
  let t : F × (E →L[ℝ] F) → E →L[ℝ] H := fun p => (fderiv ℝ f p.1).comp p.2
  have ht : CAt 1 t (v, D) :=
    ((hf.fderiv_right (by norm_num)).comp _ contDiffAt_fst).clm_comp contDiffAt_snd
  have hh := Pw.post (x := (g x, w • fderiv ℝ g x)) (y := (b x, w • fderiv ℝ b x))
    (hc.prodMk hd) (hv.prodMk_nhds hD) ht
  refine hh.congr ?_
  evt [hg, hb, (hc.cv hv).ev hf.ev_nat, hv.ev hf.ev_nat] with hg hb hg' hb'
  dsimp only [t]
  rw [smul_sub, fderiv_comp x (hg'.diff (by decide)) hg,
    fderiv_comp x (hb'.diff (by decide)) hb,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul]

end Pw

/-- Power-close and converging to a common limit. -/
structure PwCv (K : Scale) {E : Type} [NormedAddCommGroup E]
    (x y : ℋ E) (z : E) : Prop where
  small : Pw K (x - y)
  cv : Cv y z

namespace PwCv
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : ℋ E} {z : E} (h : PwCv K x y z)
include h

theorem prod {a b : ℋ F} {c} (g : PwCv K a b c) : PwCv K (x, a) (y, b) (z, c) :=
  ⟨h.small.prodMk g.small, h.cv.prodMk_nhds g.cv⟩

theorem step {x' : ℋ E} (hx : Pw K (x'-x)) : PwCv K x' y z :=
  ⟨(hx.add h.small).congr (Ev.all (sub_add_sub_cancel ..)), h.cv⟩

theorem post [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F} (hf : CAt 1 f z) :
    PwCv K (f x) (f y) (f z) := ⟨h.small.post h.cv hf, h.cv.post hf.continuousAt⟩

omit h in
theorem refl (hx : Cv x z) : PwCv K x x z :=
  ⟨by simp only [sub_self]; exact Pw.zero, hx⟩

theorem smul [NormedSpace ℝ E] {w : ℋ ℝ} {w₀} (hw : Cv w w₀) :
    PwCv K (w • x) (w • y) (w₀ • z) :=
  ((refl hw).prod h).post (contDiffAt_fst.smul contDiffAt_snd)

end PwCv

/-! ### Moderate jets -/

theorem dom_modt {G : Gauge} {E : ℋ (Type*)} [∀ [Cur], Norm E]
    (h : G.Dom K.val 1) {x : ℋ E} (hx : K.Modt x) : G.Dom x 1 := /-impl-/ by
  cases G with
  | ordinary => exact False.elim (by dominance only [h])
  | byScale L => exact Scale.Bd.zero_iff.mp (hx.boost (Scale.Bd.zero_iff.mpr h))

theorem major (K : Scale) : ∃ G : Gauge, G.Dom K.val 1 := /-impl-/ by
  obtain ⟨L, h, -⟩ := K.exists_bigger (fun _ => True) (Sat.const _) (fun _ _ => trivial)
  exact ⟨_, Scale.Bd.zero_iff.mp h⟩

theorem modt_of_all {E : ℋ (Type*)} [∀ [Cur], Norm E]
    {x : ℋ E} (h : ∀ G : Gauge, G.Dom K.val 1 → G.Dom x 1) :
    K.Modt x := /-impl-/
  Scale.modt_iff.mpr (fun _ hg => Scale.Bd.zero_iff.mpr (h _ (Scale.Bd.zero_iff.mp hg)))

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The finite jet at this point is of moderate growth. -/
structure CMod (K : Scale) (k : ℕ) (f : ℋ (E → F)) (x : ℋ E) : Prop where
  reg : Ev (CAt k f x)
  bound (w : List ι) : w.length ≤ k → K.Modt (pds w f x)

namespace CMod

variable {k : ℕ} {f : ℋ (E → F)} {x : ℋ E}

theorem sym (h : CMod K k f x) {G : Gauge} (hg : G.Dom K.val 1) :
    G.Sym k f x 1 1 := /-impl-/
  .of_one_cost (.of_ev h.reg) fun w hw _ => dom_modt hg (h.bound w (by exact_mod_cast hw))

theorem mk_sym (h : ∀ G : Gauge, G.Dom K.val 1 → G.Sym k f x 1 1) :
    CMod K k f x := /-impl-/ by
  obtain ⟨G, hg⟩ := major K
  exact ⟨(h G hg).uc k le_rfl, fun w hw =>
    modt_of_all fun P hp => (h P hp).bound_one w (by exact_mod_cast hw)⟩

theorem fixed {g : E → F} {x₀ : E} (hx : Cv x x₀) (hg : CAt k g x₀) :
    CMod K k g x :=
  mk_sym fun _ _ => (CvJet.fixed hg hx).sym.of_ordinary

theorem lower (h : CMod K k f x) {j : ℕ} (hj : j ≤ k) : CMod K j f x :=
  mk_sym fun _ hg => (h.sym hg).lower (by exact_mod_cast hj)

theorem add (h : CMod K k f x) {g : ℋ (E → F)} (h' : CMod K k g x) :
    CMod K k (f + g) x :=
  mk_sym fun _ hg => (h.sym hg).add (h'.sym hg)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem prodMk (h : CMod K k f x) {g : ℋ (E → V)} (h' : CMod K k g x) :
    CMod K k (fun y => (f y, g y)) x :=
  mk_sym fun _ hg => (h.sym hg).prodMk (h'.sym hg)

theorem map (h : CMod K k f x) (L : F →L[ℝ] V) :
    CMod K k (fun y => L (f y)) x :=
  mk_sym fun _ hg => (h.sym hg).clm _

end CMod
end

/-! ### Replacing potential -/

section replace

variable {ι : Type}

/-- Replace the potential in the first equation by that of the second. -/
def replacePot (a b : LinearEq ι) : LinearEq ι :=
  fun x => ((a x).p, fun i => i.elim ((b x).low none) ((a x).low ∘ some))

theorem replacePot_self (a : LinearEq ι) : replacePot a a = a := by
  funext x
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

theorem replacePot_wp (a b : LinearEq ι) :
    (replacePot a b).wp = a.wp := rfl

theorem replacePot_periodic {a b : LinearEq ι} {t : X 4}
    (ha : Function.Periodic a t) (hb : Function.Periodic b t) :
    Function.Periodic (replacePot a b) t := by
  intro x
  unfold replacePot
  rw [ha x, hb x]

variable [Fintype ι]

def replaceMap : Coeff ι × Coeff ι →L[ℝ] Coeff ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z.1.1, fun i => i.elim (z.2.2 none) (z.1.2 ∘ some))
    map_add' := by
      intro x y
      refine Prod.ext rfl (funext fun i => ?_)
      cases i <;> rfl
    map_smul' := by
      intro c x
      refine Prod.ext rfl (funext fun i => ?_)
      cases i <;> rfl }

theorem replacePot_apply (a b : LinearEq ι) (x) :
    replacePot a b x = replaceMap (a x, b x) := rfl

theorem replacePot_cAt {a b : LinearEq ι} {x} {k : ℕ∞}
    (ha : CAt k a x) (hb : CAt k b x) :
    CAt k (replacePot a b) x :=
  CAt.clm (ha.prodMk hb) replaceMap

theorem replacePot_mod {a b : ℋ (LinearEq ι)} {x : ℋ (X 4)} {k : ℕ}
    (ha : CMod K k a x) (hb : CMod K k b x) :
    CMod K k (replacePot a b) x :=
  (ha.prodMk hb).map replaceMap

theorem replacePot_acc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : LinearEq ι) (u : X 4 → ι → E) (x : X 4) :
    (replacePot a b x).acc u x = (a x).acc u x -
      (fun i => ∑ j, (a x).low none i j • u x j) +
      (fun i => ∑ j, (b x).low none i j • u x j) := by
  funext i
  simp only [Coeff.acc, Coeff.vel, Coeff.lower, Fintype.sum_option,
    replacePot, Coeff.p, Coeff.low, jet, Option.elim, Function.comp_apply,
    Pi.add_apply, Pi.sub_apply]
  abel

end replace

/-! ### Metrics and waves -/

theorem temp_cv {g : ℋ (Ten ℝ)} {g₀ : Ten ℝ} (hg : Cv g g₀)
    (ht : Temporal (unpack g₀)) :
    Ev (Temporal (unpack g)) ∧ ordinary.Dom (temporalSize (unpack g)) 1 := by
  have hu : Cv (unpack g) (unpack g₀) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp hg _
  exact ⟨(hu.ev ht.eventually).mono (fun h => h (unpack_swap _)),
    (hu.post ht.temporalSize_cont).dom⟩

section metric
variable {g b : ℋ TenF} {s : ℋ Frozen} {x : ℋ (X 4)} {g₀ : Ten ℝ}

theorem eWave_mod {k : ℕ} (hg : CMod K (k+2) g x) (hs : CMod K k s.data x)
    (hc : Cv (g x) g₀) (ht : Temporal (unpack g₀)) :
    CMod K k (s.eWave g) x := /-impl-/ by
  apply CMod.mk_sym
  intro G h
  obtain ⟨he, hd⟩ := temp_cv hc ht
  have ha : G.Adm (tensor g x) := ⟨he, .of_ordinary hd⟩
  have h' := hg.sym h
  rw [Nat.cast_add, Nat.cast_ofNat] at h'
  exact (Inp.eCoeff_twin (Frozen.input_sym h' (hs.sym h)).twin ha ha).left

def gradEq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (X 4 →L[ℝ] E) ≃L[ℝ] Four E :=
  .piRing _

theorem gradEq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X 4 → E) (x) : gradEq E (fderiv ℝ f x) = grad4 f x := rfl

/-- Power convergence of a pair of values and weighted gradients,
with metric limiting to a temporal value. -/
structure Twin (K : Scale) (g b : ℋ TenF) (x : ℋ (X 4)) (w : ℋ ℝ) : Prop where
  cv : ∃ g₀ : Ten ℝ, Cv (b x) g₀ ∧ Temporal (unpack g₀)
  grad : ordinary.Dom (w • grad4 b x) 1
  close : Pw K (g x - b x)
  diff : Pw K (w • grad4 g x - w • grad4 b x)

namespace Twin
variable {w : ℋ ℝ} (h : Twin K g b x w)
include h

theorem p : Pw K (wp (g x) - wp (b x)) := /-impl-/ by
  obtain ⟨_, hc, ht⟩ := h.cv
  exact h.close.post hc ((wp_cAt ht).lower le_top)

theorem dp (hg : Ev (DifferentiableAt ℝ g x)) (hb : Ev (DifferentiableAt ℝ b x)) :
    Pw K (w • (fderiv ℝ (wp ∘ g) x - fderiv ℝ (wp ∘ b) x)) := /-impl-/ by
  obtain ⟨g₀, hc, ht⟩ := h.cv
  obtain ⟨p, hp⟩ := h.grad.exists_cv
  have hd : PwCv K (w • grad4 g x) (w • grad4 b x) p := ⟨h.diff, hp⟩
  have hd' := hd.post (gradEq (Ten ℝ)).symm.contDiff.contDiffAt
  simp only [map_smul, ← gradEq_fderiv, ContinuousLinearEquiv.symm_apply_apply] at hd'
  exact hd'.small.post_df h.close hg hb hc hd'.cv ((wp_cAt ht).lower le_top)

end Twin
end metric

/-- Principal coefficients and weighted first-order coefficients
(potential omitted). -/
def weightedFront {ι : Type} (w : ℝ) (a : Coeff ι) : Coeff ι :=
  (a.p, fun i => i.elim 0 (fun j => w • a.low (some j)))

-- begin internal

private def firstInp (z : Ten ℝ × Four (Ten ℝ) × Aux ℝ) : Inp ℝ :=
  Inp.mk z.1 z.2.1 0 (Data.mk z.2.2 0 0 0)

private theorem first_reg (z) : CAt 1 firstInp z := by
  refine CAt.pi_iff.mpr ?_
  intro i
  match i with
  | .g i => exact CAt.pi_iff.mp contDiffAt_fst i
  | .p i j => exact CAt.pi_iff.mp (CAt.pi_iff.mp contDiffAt_snd.fst i) j
  | .data (.a i) => exact CAt.pi_iff.mp contDiffAt_snd.snd i
  | .q .. | .data (.da ..) | .data .lam | .data (.f ..) => exact contDiffAt_const

private theorem scale_firstInp (g : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ) (w : ℝ) :
    Inp.scale w (firstInp (g, p, a)) = firstInp (g, w • p, w • a) := by
  funext i
  simp only [Inp.scale]
  match i with
  | .g .. => exact one_mul _
  | .p .. | .data (.a _) =>
      change w ^ (1 : ℕ) * _ = _
      rw [pow_one]
      rfl
  | .q .. | .data (.da ..) | .data .lam | .data (.f ..) => exact mul_zero _

private theorem scaled_front (g : TenF) (s : Frozen) (x : X 4) (w : ℝ) :
    weightedFront w (s.eWave g x) =
      replaceMap ((firstInp (g x, w • grad4 g x, w • s.a x)).eCoeff, 0) := by
  simp only [← scale_firstInp, Inp.eCoeff_scale]
  refine Prod.ext ?_ (funext ?_)
  · -- defeq, kernel timeout naive rfl: step through wp
    exact Eq.trans (b := wp (g x)) rfl rfl
  · rintro (_ | i) <;> rfl

-- end internal

section
variable {g b : ℋ TenF} {s t : ℋ Frozen} {x : ℋ (X 4)} {w : ℋ ℝ}

/-- Power convergence at the three inputs (metric value, weighted gradient,
weighted auxiliary value) implies power convergence of the weighted
front including the principal coefficients. -/
theorem weighted_pw {y : ℋ (X 4)} {v p u}
    (hm : PwCv K (g x) (b y) v) (hv : Temporal (unpack v))
    (hd : PwCv K (w • grad4 g x) (w • grad4 b y) p)
    (ha : PwCv K (w • s.a x) (w • t.a y) u) :
    ∃ a, PwCv K (weightedFront w (s.eWave g x)) (weightedFront w (t.eWave b y)) a := /-impl-/ by
  simp only [scaled_front]
  have e := ((hm.prod (hd.prod ha)).post (first_reg _)).post
    ((Inp.eCoeff_cAt (j := firstInp (v, p, u)) hv).lower le_top)
  have hs (p : Coeff IdS) : CAt 1 (fun a => replaceMap (a, 0)) p :=
    CAt.clm (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : Coeff IdS)))) replaceMap
  exact ⟨_, e.post (hs _)⟩

theorem low_of_front {ι : Type} [Fintype ι] {a b : ℋ (LinearEq ι)}
    (h : Pw K (weightedFront w (a x) - weightedFront w (b x))) :
    Pw K (w • ((replacePot a b x).low - (b x).low)) := by
  refine h.snd.congr (Ev.all ?_)
  intro
  funext i
  cases i with
  | none =>
    change (0 : ι → ι → ℝ) - 0 = w • ((b x).low none - (b x).low none)
    rw [sub_self, sub_self, smul_zero]
  | some i => exact (smul_sub w ((a x).low (some i)) _).symm

theorem Twin.first_low (h : Twin K g b x w)
    (ha : Pw K (w • s.a x - w • t.a x)) (ht : ordinary.Dom (w • t.a x) 1) :
    Pw K (w • ((replacePot (s.eWave g) (t.eWave b) x).low - (t.eWave b x).low)) := by
  obtain ⟨v, hc, hv⟩ := h.cv
  obtain ⟨p, hp⟩ := h.grad.exists_cv
  obtain ⟨u, hu⟩ := ht.exists_cv
  obtain ⟨_, hh⟩ := weighted_pw ⟨h.close, hc⟩ hv ⟨h.diff, hp⟩ ⟨ha, hu⟩
  exact low_of_front hh.small

/-- Convenience form, without a weight. -/
theorem eWave_close
    (hg : Ev (DifferentiableAt ℝ g x)) (hb : Ev (DifferentiableAt ℝ b x))
    {g₀ : Ten ℝ} (hc : Cv (b x) g₀) (ht : Temporal (unpack g₀))
    (hgd : ordinary.Dom (grad4 b x) 1)
    (hval : Pw K (g x - b x)) (hgrad : Pw K (grad4 g x - grad4 b x))
    (ha : Pw K (s.a x - t.a x)) (hta : ordinary.Dom (t.a x) 1) :
    Pw K (replacePot (s.eWave g) (t.eWave b) x - t.eWave b x,
      fderiv ℝ (s.eWave g).wp x - fderiv ℝ (t.eWave b).wp x) := by
  have h : Twin K g b x 1 := ⟨⟨_, hc, ht⟩, by simpa only [one_smul], hval, by simpa only [one_smul]⟩
  have hd := h.dp hg hb
  have hl := h.first_low (s := s) (t := t) (by simpa only [one_smul])
    (by simpa only [one_smul])
  simp only [one_smul] at hd hl
  exact (h.p.prodMk hl).prodMk hd

end

/-! ### Easy spines -/

section spine
variable {p : X 4} {v : X 3}

theorem fixed_spine {z : ℝ → X 3} (hr : CAt 2 z (p 0))
    (hz : z (p 0) = p.tail) (hv : HasDerivAt z v (p 0)) : Spine p v z where
  has _ h := hz ▸ h.post hr.continuousAt
  vel _ h :=
    let hd : CAt 1 (deriv z) (p 0) := hr.pd () le_rfl
    hv.deriv ▸ h.post hd.continuousAt
  reg _ h := h.ev hr.ev_nat
  acc _ h :=
    let hd : CAt 1 (deriv z) (p 0) := hr.pd () le_rfl
    let hd₂ : CAt 0 (deriv (deriv z)) (p 0) := hd.pd () le_rfl
    (h.post hd₂.continuousAt).dom

theorem exists_spine (p : X 4) (v : X 3) : ∃ z : ℋ (ℝ → X 3), Spine p v z := by
  refine ⟨fun t => (t - p 0) • v + p.tail, fixed_spine ?_ (by simp) ?_⟩
  · exact ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const).add contDiffAt_const
  · simpa using (((hasDerivAt_id' (p 0)).sub_const (p 0)).smul_const v).add_const p.tail

theorem Spine.bounded {z : ℋ (ℝ → X 3)} (hz : Spine p v z)
    {x : ℋ (X 4)} (hx : Cv x p) (K : Scale) :
    ordinary.Dom (wrad K.val z x) 1 := by
  have ht : Cv (X.tail x) p.tail :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx i.succ
  have hz := hz.has _ (tendsto_pi_nhds.mp hx 0)
  unfold wrad
  have hk : Pw K K.val⁻¹ := by dominance
  exact hk.dom.add (ht.dom.sub hz.dom).norm

end spine

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
