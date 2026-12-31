module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatGauge

/-!
# Transport bounds for the linearized Einstein equation

For bounding probe-frequency modes modulo gauge (Hj). We expand the
equation on the semiclassical jet of a mode. The first term is the null
symbol, the next contains transport of the mode along the null gradient.
Key here is also what happens to the symbol when the metric varies.

All algebra in its physical (not conformally rescaled) form. The letter
`h` indicates inverse frequency. We use real jets; where an imaginary
unit is needed, we supply a second jet as another argument.

Then we derive one-step estimates. See `Note` for the bundle of fields.

* `Note.Tuned.symbol` — top order constraint in general.
* `Note.Solo.projected` — equation defect after projecting off pure gauges:
  *gains* an inverse frequency, for a single mode when the double-null variation
  vanishes.
* `Note.Solo.transport`, `Note.propagate` — correspondingly, an estimate
  along one null segment.
* `Note.Solo.central` — initialize the propagation in the conformal case.
* `Note.kick` — trimming pure gauge at the next order. See `Note.After.trim`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Stab.Port.Beat
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology
open Ultra Distr EAlg
open Generic (K K_poly poly step step_tiny)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open scoped FastMeasure Probes

namespace Wind
open SmoothBranching.Extensions

open WJ
open scoped _root_.ContDiff

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Z" => Jet2 G

namespace Speed

-- The spaces in the jet calculations are big product trees.

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup X := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ X := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup G := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ G := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup Z := by infer_instance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ Z := by infer_instance

end Speed

open scoped Speed

/-! ## Symbols -/

def J (k : X) := mulVecB (symGauge k)
def L (g : G) (k : X) := mulVecB (lorenz g k)
def R (k : X) := mulVecB (((symGauge k)ᵀ * symGauge k)⁻¹ * (symGauge k)ᵀ)
def P (k : X) := ContinuousLinearMap.id ℝ G - J k ∘L R k
def ell (g : G) (k : X) := (mat g)⁻¹ *ᵥ k

variable {E F D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {k : X} {z : Z} {g : G}

open _root_.Matrix

lemma R_J (hk : k ≠ 0) (v) : R k (J k v) = v := by
  change (_ * _) *ᵥ (symGauge k *ᵥ v) = v
  rw [mulVec_mulVec, Matrix.mul_assoc, inv_mul_mat (gram_det (symGauge_inj hk)), one_mulVec]

lemma P_apply (k : X) (v) : P k v = v - J k (R k v) := rfl

lemma P_J (hk : k ≠ 0) (v) : P k (J k v) = 0 := by rw [P_apply, R_J hk, sub_self]

lemma R_P (hk : k ≠ 0) (v) : R k (P k v) = 0 := by rw [P_apply, map_sub, R_J hk, sub_self]

lemma L_self (hg : (mat g).det ≠ 0) (k) : L g k g = -k := by
  refine (lorenz_formula hg k g).trans ?_
  rw [mv_inv hg, tr_self hg, show (4:ℝ)/2=2 by norm_num, two_smul, sub_add_cancel_left]

section

variable {x : E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.clcomp {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → F →L[ℝ] D} {g : E → H →L[ℝ] F} (h : Sm f x) (hg : Sm g x) :
    Sm (fun t => f t ∘L g t) x :=
  (h.clm (ContinuousLinearMap.compL ℝ H F D)).clm_apply hg

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_post {u : E → F} {v : F → D}
    (hu : Sm u x) (hv : Sm v (u x)) : Sm (fun y => v (u y)) x := hv.comp hu

lemma sm_clm {f : E → F →L[ℝ] D}
    (h : Sm (fun t : E × F => f t.1 t.2) (x,0)) : Sm f x := by
  have i := sm_id.prodMk (Sm.const (0:F)) (z := x)
  refine ((i.beat_post h.fderiv).clcomp (.const (ContinuousLinearMap.inr ℝ E F))).congr ?_
  filter_upwards [i.beat_cont.eventually h.eventually] with y hy
  exact (f y).hasFDerivAt.unique (hy.diff.hasFDerivAt.comp 0
    ((hasFDerivAt_const y (0:F)).prodMk (hasFDerivAt_id _)))

lemma sm_J : Sm J k :=
  (sm_of_omega (symGauge_cd contDiffAt_id)).clm mulVecB

lemma sm_R (hk : k ≠ 0) : Sm R k := by
  have h := symGauge_cd (n := ω) (x := k) contDiffAt_id
  exact (sm_of_omega (((h.matrix_transpose.matrix_mul h).matrix_inv
    (gram_det (symGauge_inj hk))).matrix_mul h.matrix_transpose)).clm mulVecB

lemma sm_P (hk : k ≠ 0) : Sm P k :=
  (Sm.const _).sub (sm_J.clcomp (sm_R hk))

section
variable {f : E → G} {k : E → X} (hf : Sm f x) (hk : Sm k x)
  (hd : (mat (f x)).det ≠ 0)
include hf hk hd

lemma sm_L : Sm (fun t => L (f t) (k t)) x :=
  ((hf.prodMk hk).beat_post
    (sm_of_omega (lorenz_cd contDiffAt_fst contDiffAt_snd hd))).clm mulVecB

lemma sm_ell : Sm (fun t => ell (f t) (k t)) x :=
  (((hf.clm mat).beat_matrix_inv hd).clm mulVecB).clm_apply hk

lemma sm_quad : Sm (fun t => quadChar (f t) (k t)) x :=
  (hk.clm dotProductB).clm_apply (sm_ell hf hk hd)
end

/-! ## Variation algebra -/

def undo (g : G) := mulVecB (dewitt g)⁻¹

def ric (z : Z) : G := undo z.1.1 (ein 0 z)

def A (z : Z) : Z →L[ℝ] G := fderiv ℝ ric z

/-- Invertible metric for jet. -/
def Regular (z : Z) := (mat z.1.1).det ≠ 0

section
variable (hz : Regular z)
include hz

lemma Regular.det : (mat z.1.1).det ≠ 0 := hz

lemma Regular.eventually : ∀ᶠ w in 𝓝 z, Regular w :=
  (((sm_fst.beat_post sm_fst).clm mat).beat_det hz)

lemma Regular.undo : Sm undo z.1.1 :=
  ((sm_of_omega (dewitt_cd contDiffAt_id hz)).beat_matrix_inv
    (dewitt_det hz)).clm mulVecB

lemma Regular.ein : Sm (ein 0) z :=
  sm_of_omega (ein_cd contDiffAt_const contDiffAt_id hz)

lemma Regular.ric : Sm ric z :=
  ((sm_fst.beat_post sm_fst).beat_post hz.undo).clm_apply hz.ein

lemma Regular.A : Sm A z := hz.ric.fderiv

lemma A_apply (v) :
    A z v = undo z.1.1 (fderiv ℝ (ein 0) z v) +
      fderiv ℝ undo z.1.1 v.1.1 (ein 0 z) :=
  DFunLike.congr_fun (((hasFDerivAt_id z).fst.fst
    |> hz.undo.diff.hasFDerivAt.comp z).clm_apply hz.ein.diff.hasFDerivAt).fderiv _

lemma DA_symm (v w) : fderiv ℝ A z v w = fderiv ℝ A z w v :=
  hz.ric.cd.isSymmSndFDerivAt (by simp) _ _

lemma A_shape (k l : X) (u : G) :
    A z (0, fun i j => k i • l j • u) =
      J l (L z.1.1 k u) - (k ⬝ᵥ ell z.1.1 l) • u := by
  rw [A_apply hz, fderiv_ein_hess _ _ hz.det]
  simp only [Prod.fst_zero, map_zero, _root_.zero_apply, add_zero,
    ← mul_smul, mulVec_smul, ← smul_mulVec, ← sum_mulVec, sum_einA]
  change (dewitt _)⁻¹ *ᵥ -(_ *ᵥ u) = _
  rw [sub_mulVec, smul_mulVec, neg_sub, mulVec_sub, mulVec_smul,
    ← mulVec_mulVec, ← mulVec_mulVec, inv_mv (dewitt_det hz), inv_mv (dewitt_det hz)]
  rfl

end

/-! ## Scaled jets -/

def toCLM [FiniteDimensional ℝ E] (f : E → F)
    (a : ∀ u v, f (u + v) = f u + f v)
    (b : ∀ (r : ℝ) u, f (r • u) = r • f u) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap ⟨⟨f, a⟩, b⟩

def shrink (h : ℝ) : Z →L[ℝ] Z :=
  toCLM (scaleJet2 h)
    (fun u v => by simp [scaleJet2, scaleJet1, smul_add])
    (fun r u => by simp [scaleJet2, scaleJet1, smul_comm _ r])

variable {h : ℝ}

lemma sm_shrink : Sm shrink h :=
  sm_clm <| (((sm_snd.beat_post sm_fst).beat_post sm_fst).prodMk
    (sm_fst.smul ((sm_snd.beat_post sm_fst).beat_post sm_snd))).prodMk
      ((sm_fst.beat_post (sm_of_omega (contDiffAt_id.pow 2))).smul (sm_snd.beat_post sm_snd))

lemma Regular.shrink (hz : Regular z) (h) : Regular (shrink h z) := hz

lemma ric_shrink (h : ℝ) (z : Z) : ric (shrink h z) = h^2 • ric z := by
  change undo z.1.1 (ein 0 (scaleJet2 h z)) = _
  rw [ein_scale_zero, map_smul]
  rfl

lemma A_shrink (hz : Regular z) (h : ℝ) (w) :
    A (shrink h z) (shrink h w) = h^2 • A z w := by
  have d := (hz.shrink h).ric.diff.hasFDerivAt.comp z (shrink h).hasFDerivAt
  exact DFunLike.congr_fun (d.unique
    ((hz.ric.diff.hasFDerivAt.const_smul (h^2)).congr_of_eventuallyEq
      (.of_forall (ric_shrink h)))) _

/-- Mixed term for phase jet `p`. It is the commutator of the ordinary
jet with multiplication by the phase. -/
def mix (p : Jet2 ℝ) : Jet1 G →L[ℝ] Z :=
  toCLM (fun v => ((0, fun i => p.1.2 i • v.1),
      fun i j => p.2 i j • v.1 + p.1.2 i • v.2 j + p.1.2 j • v.2 i))
    (fun u v => Prod.ext (Prod.ext (add_zero _).symm (funext fun _ => smul_add ..))
      (funext fun i => funext fun j => by
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, smul_add]
        abel))
    (fun r u => Prod.ext (Prod.ext (smul_zero _).symm (funext fun _ => smul_comm _ r _))
      (funext fun i => funext fun j => by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_add, smul_comm _ r]))

def crest (k : X) : G →L[ℝ] Z :=
  toCLM (fun u => (0, fun i j => k i • k j • u))
    (fun u v => by simp [smul_add]; rfl)
    (fun r u => by simp [smul_comm _ r]; rfl)

def mid (h : ℝ) : Z →L[ℝ] Z :=
  toCLM (fun v => (v.1, h • v.2)) (fun u v => by simp [smul_add])
    (fun r u => by simp [smul_comm _ r])

def cresting (h : ℝ) (p : Jet2 ℝ) (v w : Z) :=
  shrink h v + mid h (mix p w.1) - crest p.1.2 v.1.1

variable {p : Jet2 ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_pi {ι : Type} [Fintype ι] {u : E → ι → F}
    (hu : Sm u x) (i : ι) : Sm (fun t => u t i) x := hu.clm (.proj i)

lemma sm_mix : Sm mix p := by
  apply sm_clm
  have k := (sm_fst (x := (p,(0:Jet1 G)))).beat_post sm_fst |>.beat_post sm_snd
  have d := (sm_fst (x := (p,(0:Jet1 G)))).beat_post sm_snd
  exact ((Sm.const _).prodMk (.pi fun i =>
    (k.beat_pi i).smul (sm_snd.beat_post sm_fst))).prodMk
    (.pi fun i => .pi fun j =>
      ((((d.beat_pi i).beat_pi j).smul (sm_snd.beat_post sm_fst)).add
        ((k.beat_pi i).smul ((sm_snd.beat_post sm_snd).beat_pi j))).add
        ((k.beat_pi j).smul ((sm_snd.beat_post sm_snd).beat_pi i)))

lemma sm_crest : Sm crest k := sm_clm <| (Sm.const _).prodMk
  (.pi fun i => .pi fun j => (sm_fst.beat_pi i).smul ((sm_fst.beat_pi j).smul sm_snd))

lemma sm_mid : Sm mid h :=
  sm_clm <| (sm_snd.beat_post sm_fst).prodMk (sm_fst.smul (sm_snd.beat_post sm_snd))

lemma A_mid (hz : Regular z) (hh : h ≠ 0) {w : Z} (hw : w.1.1 = 0) :
    A (shrink h z) (mid h w) = h • A z w := by
  have e : h • mid h w = shrink h w :=
    Prod.ext (Prod.ext (show h • w.1.1 = w.1.1 by rw [hw, smul_zero]) rfl)
      ((smul_smul ..).trans (by rw [← sq]; rfl))
  apply smul_right_injective _ hh
  beta_reduce
  rw [← map_smul, e, A_shrink hz, smul_smul, sq]

def sym (g : G) (k : X) (v : G) :=
  quadChar g k • v - J k (L g k v)

lemma P_sym (hk : k ≠ 0) (g v) : P k (sym g k v) = quadChar g k • P k v := by
  rw [sym, map_sub, map_smul, P_J hk, sub_zero]

/-- Fully exact, including the lower orders. -/
lemma A_cresting (hz : Regular z) (hh : h ≠ 0) (p : Jet2 ℝ) (v w : Z) :
    A (shrink h z) (cresting h p v w) =
      sym z.1.1 p.1.2 v.1.1 + h • A z (mix p w.1) + h ^ 2 • A z v := by
  have e : A (shrink h z) (crest p.1.2 v.1.1) = -sym z.1.1 p.1.2 v.1.1 := by
    rw [sym, neg_sub]; exact A_shape (hz.shrink _) ..
  rw [cresting, map_sub, e, map_add, A_shrink hz, A_mid hz hh rfl, sub_neg_eq_add]
  abel

lemma deriv_quad {g : ℝ → G} {t : ℝ} {w} (hg : HasDerivAt g w t)
    (hd : (mat (g t)).det ≠ 0) (k : X) :
    HasDerivAt (fun s => quadChar (g s) k)
      (-bil (mat w) (ell (g t) k) (ell (g t) k)) t := by
  have d := (differentiableAt_matrix_inv hd).hasFDerivAt.comp_hasDerivAt t
    (mat.hasFDerivAt.comp_hasDerivAt t hg)
  rw [fderiv_matrix_inv hd] at d
  refine ((dotProductB k ∘L mulVecB.flip k).hasFDerivAt.comp_hasDerivAt t d).congr_deriv ?_
  change k ⬝ᵥ -(_ * _ * _) *ᵥ k = _
  rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dot_mv,
    (isSymm_mat _).inv.eq]
  rfl

private lemma eval_deriv {z : ℝ → Z} {t w} (d : HasDerivAt z w t)
    (hd : Regular (z t)) (u) :
    HasDerivAt (fun s => A (z s) u) (fderiv ℝ A (z t) w u) t :=
  (ContinuousLinearMap.apply ℝ G u).hasFDerivAt.comp_hasDerivAt t
    (hd.A.diff.hasFDerivAt.comp_hasDerivAt t d)

/-- Varying the metric jet under the projected equation. We've transposed
DA by symmetry so the variation appears on the right in each term. -/
lemma DA_cresting (hz : Regular z) (hh : h ≠ 0) (hk : p.1.2 ≠ 0) (v w b : Z) :
    let k := p.1.2
    let l := ell z.1.1 k
    P k (fderiv ℝ A (shrink h z) (cresting h p v w) (shrink h b)) =
      -bil (mat b.1.1) l l • P k v.1.1 +
        P k (h • fderiv ℝ A z (mix p w.1) b + h^2 • fderiv ℝ A z v b) := by
  let f := fun t : ℝ => z + t • b
  have d : HasDerivAt f b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add z
  have e : f 0 = z := by simp [f]
  dsimp only
  rw [← e] at hz ⊢
  rw [DA_symm (hz.shrink h), DA_symm hz, DA_symm hz v]
  apply ((P _).hasFDerivAt.comp_hasDerivAt 0
    (eval_deriv ((shrink h).hasFDerivAt.comp_hasDerivAt 0 d) (hz.shrink h) _)).unique
  have q := deriv_quad (((hasFDerivAt_id (f 0)).fst.fst).comp_hasDerivAt 0 d) hz.det p.1.2
  refine ((q.smul_const _).add ((P _).hasFDerivAt.comp_hasDerivAt 0
    (((eval_deriv d hz _).const_smul _).add
      ((eval_deriv d hz _).const_smul _)))).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.eventually hz.eventually] with t ht
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, A_cresting ht hh,
    add_assoc, map_add, P_sym hk]

/-! ## Transport equation -/

private lemma project_mix_rank_one (hz : Regular z) (hk : p.1.2 ≠ 0)
    (i : Fin 4) (u : G) :
    let k := p.1.2
    P k (A z (mix p (0, Pi.single i u))) =
      P k (J (Pi.single i 1) (L z.1.1 k u)) -
        (2:ℝ) • ell z.1.1 k i • P k u := by
  intro k
  let e : X := Pi.single i 1
  have m : mix p (0, Pi.single i u) =
      (0, fun a b => k a • e b • u) + ((0, fun a b => e a • k b • u) : Z) := by
    refine Prod.ext (Prod.ext (add_zero _).symm (funext fun a => ?_))
      (funext fun a => funext fun b => ?_)
    · exact (smul_zero _).trans (add_zero _).symm
    · change p.2 a b • (0:G) + k a • (Pi.single i u : Fin 4 → G) b + k b • (Pi.single i u : Fin 4 → G) a =
        k a • e b • u + e a • k b • u
      have single (j) : (Pi.single i u : Fin 4 → G) j = e j • u := by
        by_cases h : j = i <;> simp [e, h]
      rw [smul_zero, zero_add, single, single, smul_comm (k b)]
  have c : k ⬝ᵥ ell z.1.1 e = e ⬝ᵥ ell z.1.1 k := by
    rw [ell, dot_mv, (isSymm_mat _).inv.eq, dotProduct_comm]; rfl
  rw [m, map_add, A_shape hz, A_shape hz, map_add, map_sub, map_sub, P_J hk,
      c, single_one_dotProduct, map_smul, two_smul, sub_add_eq_sub_sub, zero_sub]
  rfl

lemma project_mix (hz : Regular z) (hk : p.1.2 ≠ 0)
    (u : X → G) (x : X) :
    let k := p.1.2
    P k (A z (mix p (j1 u x))) =
      P k (A z (mix p (u x,0))) +
        (P k (∑ i : Fin 4, J (Pi.single i 1) (L z.1.1 k (pd i u x))) -
          (2:ℝ) • P k (fderiv ℝ u x (ell z.1.1 k))) := by
  dsimp only
  have e : j1 u x = (u x,0) + ∑ i : Fin 4, ((0, Pi.single i (pd i u x)) : Jet1 G) :=
    Prod.ext (by simp [j1, Prod.fst_sum]) (by
      rw [Prod.snd_add, Prod.snd_sum, zero_add]
      exact (Finset.univ_sum_single (grad u x)).symm)
  rw [e, fderiv_apply_eq_sum_pd]
  simp only [map_add, map_sum, project_mix_rank_one hz hk, Finset.sum_sub_distrib, map_smul,
    Finset.smul_sum]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_j2 {f : X → E} {x} (h : Sm f x) : Sm (j2 f) x :=
  h.beat_j1.prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)

end

/-- Regular phase gradient over physical background. -/
structure Fair (f : X → G) (φ : X → ℝ) (x : X) : Prop where
  metric : Sm f x
  phase : Sm φ x
  det : (mat (f x)).det ≠ 0
  gradient : grad φ x ≠ 0

section
variable (f : X → G) (φ : X → ℝ) (x : X)

def drift : G →L[ℝ] G :=
  let proj := fun t => P (grad φ t)
  let gauge := fun t => L (f t) (grad φ t)
  let l := ell (f x) (grad φ x)
  (-(proj x ∘L A (j2 f x) ∘L mix (j2 φ x) ∘L .inl ℝ G _) -
    (2:ℝ) • fderiv ℝ proj x l +
    proj x ∘L ∑ i, J (Pi.single i 1) ∘L pd i gauge x)

namespace Fair
variable {f φ x} (h : Fair f φ x)
include h

lemma sm_k : Sm (grad φ) x := h.phase.beat_grad

lemma eventually : ∀ᶠ t in 𝓝 x, Fair f φ t := by
  filter_upwards [h.metric.eventually, h.phase.eventually,
    (h.metric.clm mat).beat_det h.det, h.sm_k.beat_cont.eventually_ne h.gradient] using
      fun _ a b c d => ⟨a,b,c,d⟩

lemma regular : Regular (j2 f x) := h.det

lemma sm_P : Sm (fun t => P (grad φ t)) x :=
  h.sm_k.beat_post (Wind.sm_P h.gradient)
lemma sm_R : Sm (fun t => R (grad φ t)) x :=
  h.sm_k.beat_post (Wind.sm_R h.gradient)
lemma sm_J : Sm (fun t => J (grad φ t)) x :=
  h.sm_k.beat_post Wind.sm_J
lemma sm_L : Sm (fun t => L (f t) (grad φ t)) x :=
  Wind.sm_L h.metric h.sm_k h.det
lemma sm_ell : Sm (fun t => ell (f t) (grad φ t)) x :=
  Wind.sm_ell h.metric h.sm_k h.det
lemma sm_quad : Sm (fun t => quadChar (f t) (grad φ t)) x :=
  Wind.sm_quad h.metric h.sm_k h.det
lemma sm_mix : Sm (fun t => mix (j2 φ t)) x :=
  h.phase.beat_j2.beat_post Wind.sm_mix
lemma sm_A : Sm (fun t => A (j2 f t)) x :=
  h.metric.beat_j2.beat_post h.regular.A
lemma sm_DA : Sm (fun t => fderiv ℝ A (j2 f t)) x :=
  h.metric.beat_j2.beat_post h.regular.A.fderiv

lemma sm_drift : Sm (drift f φ) x :=
  ((h.sm_P.clcomp (h.sm_A.clcomp (h.sm_mix.clcomp (Sm.const _)))).neg.sub
    ((Sm.const _).smul (h.sm_P.fderiv.clm_apply h.sm_ell))).add
    (h.sm_P.clcomp (.sum fun i _ => (Sm.const _).clcomp (h.sm_L.pd i)))

lemma transport {u : X → G} (du : DifferentiableAt ℝ u x) :
    let proj := fun t => P (grad φ t)
    let l := ell (f x) (grad φ x)
    (2:ℝ) • fderiv ℝ u x l + drift f φ x (u x) =
      -proj x (A (j2 f x) (mix (j2 φ x) (j1 u x))) +
        (2:ℝ) • fderiv ℝ (fun t => u t - proj t (u t)) x l +
        proj x (∑ i : Fin 4, J (Pi.single i 1)
          (pd i (fun t => L (f t) (grad φ t) (u t)) x)) := by
  dsimp only
  refine Eq.symm ?_
  let pm := project_mix h.regular (p := j2 φ x) h.gradient u x
  change P (grad φ x) _ = _ at pm
  rw [pm, fderiv_fun_sub du (h.sm_P.diff.clm_apply du),
    fderiv_clm_apply h.sm_P.diff du]
  simp only [drift, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    pd_clm_apply h.sm_L.diff du, map_add, Finset.sum_add_distrib, two_smul,
    _root_.neg_apply, _root_.sum_apply]
  abel!

end Fair
end

/-! ## Demodulating the jet -/

section
variable [UIdx] {x : X} {a : X → Bool → ℝ} {j : Option Bool}

section
variable [FiniteDimensional ℝ E] {u : Grid (X → E)}
  (ha : Sm (carrier a j) x) (hu : ∀ b c, Sm (u b c) x) (τ : ℂ)
include ha hu

lemma semi_pd (i) :
    mode (a x) j (fun b c => K⁻¹ • pd i (u b c) x) τ =
      K⁻¹ • pd i (fun t => modeC a j u t τ) x + pd i (carrier a j) x •
        modeC a j u x (τ * Complex.I) :=
  semi_d_mode ha hu _ _

lemma semi_hess (i l) :
    let v := fun t => modeC a j u t τ
    let w := fun t => modeC a j u t (τ * Complex.I)
    let φ := carrier a j
    mode (a x) j (fun b c => K⁻¹ ^ 2 • hess (u b c) x i l) τ =
      K⁻¹ ^ 2 • hess v x i l +
        K⁻¹ • (hess φ x i l • w x + pd i φ x • pd l w x + pd l φ x • pd i w x) -
        pd i φ x • pd l φ x • v x := by
  intro v w φ
  have hv : Sm v x := (sm_mode ha hu).clm (probeCLM _)
  have hw : Sm w x := (sm_mode ha hu).clm (probeCLM _)
  let d := fun b c => K⁻¹ • pd l (u b c)
  have hd (b c) : Sm (d b c) x := (Sm.const _).smul ((hu b c).pd l)
  have e (b c) : K⁻¹ ^ 2 • hess (u b c) x i l = K⁻¹ • pd i (d b c) x := by
    unfold d; rw [pd_const_smul, smul_smul, sq]; rfl
  have eg : ∀ᶠ t in 𝓝 x, ∀ b c, Sm (u b c) t :=
    eventually_all.mpr fun b => eventually_all.mpr fun c => (hu b c).eventually
  have f : (fun t => modeC a j d t τ) =ᶠ[𝓝 x] K⁻¹ • pd l v + pd l φ • w := by
    filter_upwards [ha.eventually, eg] using fun _ h h' => semi_pd h h' ..
  have r : modeC a j d x (τ * Complex.I) = K⁻¹ • pd l w x + pd l φ x • -v x := by
    refine (semi_pd ha hu _ l).trans ?_
    rw [mul_assoc, Complex.I_mul_I, mul_neg_one, map_neg]
  simp_rw [e]
  rw [semi_pd ha hd, f.pd_eq, r, pd_add ((hv.pd l).diff.const_smul _)
    ((ha.pd l).diff.smul hw.diff), pd_smul (ha.pd l).diff hw.diff, pd_const_smul]
  unfold hess φ
  simp only [smul_add, sq, mul_smul, smul_neg, smul_comm (pd i _ x) K⁻¹]
  abel

end

/-- The jet used in the equation. -/
def short (u : X → G) (x : X) := shrink K⁻¹ (j2 u x)

lemma short_mode {u : Grid (X → G)}
    (ha : Sm (carrier a j) x) (hu : ∀ b c, Sm (u b c) x) (τ : ℂ) :
    modeC a j (fun b c => short (u b c)) x τ =
      cresting K⁻¹ (j2 (carrier a j) x)
        (j2 (fun t => modeC a j u t τ) x)
        (j2 (fun t => modeC a j u t (τ * Complex.I)) x) := by
  have q (m : Z →L[ℝ] G) (w : Grid G) (e : ∀ b c, m (short (u b c) x) = w b c) :
      m (modeC a j (fun b c => short (u b c)) x τ) = mode (a x) j w τ := by
    rw [← show (fun b c => m (short (u b c) x)) = w from funext fun b => funext (e b)]
    exact (mode_map_probe ..).symm
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun l => ?_)
  · exact (q (ContinuousLinearMap.fst .. ∘L .fst ..) (fun b c => u b c x)
      (fun _ _ => rfl)).trans ((add_zero _).symm.trans (sub_zero _).symm)
  · refine (q (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd .. ∘L .fst ..)
      (fun b c => K⁻¹ • pd i (u b c) x) (fun _ _ => rfl)).trans ?_
    exact (semi_pd ha hu τ i).trans (sub_zero _).symm
  · refine (q (ContinuousLinearMap.proj l ∘L ContinuousLinearMap.proj i ∘L .snd ..)
      (fun b c => K⁻¹ ^ 2 • hess (u b c) x i l) (fun _ _ => rfl)).trans ?_
    exact semi_hess ha hu τ i l

end

/-! ## Bounds for demodulated jets -/

variable {x : X} {b : Budget} {r : Hy ℝ}

lemma K_one [UIdx] : 1 ≤ K := le_max_of_le_left (by norm_num)
lemma K_pos [UIdx] : 0 < K := lt_of_lt_of_le zero_lt_one K_one
lemma K_ne [UIdx] : K ≠ 0 := K_pos.ne'
lemma K_inv_ne [UIdx] : K⁻¹ ≠ 0 := inv_ne_zero K_ne

lemma K_top : Near atTop K :=
  tendsto_atTop.mpr fun c => (Generic.huge_K.const_lt c).mono fun h => h.le

lemma K_inv_near : Near (𝓝 0) K⁻¹ := K_top.map tendsto_inv_atTop_zero

lemma near_shrink :
    CNear (fun _ => shrink K⁻¹) (fun _ => shrink 0) x :=
  CNear.const (K_inv_near.map sm_shrink.beat_cont)

lemma near_mid :
    CNear (fun _ => mid K⁻¹) (fun _ => mid 0) x :=
  CNear.const (K_inv_near.map sm_mid.beat_cont)

section
variable {u : Hy ((X → E))} (hu : CB b u x r)
include hu

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_pd (i) : CB b (pd i u) x r :=
  hu.fderiv.clm (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_j1 : CB b (j1 u) x r :=
  hu.prodMk (.beat_pi hu.beat_pd)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_j2 : CB b (j2 u) x r :=
  hu.beat_j1.prodMk (.beat_pi fun i => .beat_pi fun j => (hu.beat_pd j).beat_pd i)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.wind_apply {m : Hy (X → E →L[ℝ] F)}
    (hm : CB b m x 1) : CB b (fun t => m t (u t)) x r :=
  (hm.clm_apply hu).one_mul
end

section
variable {u : Hy (Sq (X → E))} (hu : DB b u x r)
include hu

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.beat_pd (i) : DB b (pd i u) x r :=
  hu.fderiv.clm (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.beat_j1 : DB b (j1 u) x r :=
  hu.prodMk (.pi hu.beat_pd)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.beat_j2 : DB b (j2 u) x r :=
  hu.beat_j1.prodMk (.pi fun i => .pi fun j => (hu.beat_pd j).beat_pd i)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.wind_apply {m : Hy (X → E →L[ℝ] F)}
    (hm : CB b m x 1) : DB b (fun t => m t (u t)) x r :=
  (hu.clm_apply hm).one_mul
end

abbrev voice [UIdx] (a : X → Bool → ℝ) (j : Option Bool) (u : Grid (X → E))
    (τ : ℂ) (x : X) := modeC a j u x τ

abbrev sound [UIdx] (a : X → Bool → ℝ) (j : Option Bool) (u : Grid (Sq (X → E)))
    (τ : ℂ) [RIdx] (x : X) := modeD a j u x τ

variable {a : X → Bool → ℝ} {j : Option Bool}

section
variable {φ : X → ℝ} (hp : Sm φ x)
include hp

lemma cb_cresting {v w : Hy ((X → G))}
    (hv : CB .base v x r) (hw : CB .base w x r) :
    CB .base (fun t => cresting K⁻¹ (j2 φ t) (j2 v t) (j2 w t)) x r :=
  ((hv.beat_j2.wind_apply near_shrink.cb).add
    ((hw.beat_j1.wind_apply (hp.beat_j2.beat_post sm_mix).cb).wind_apply near_mid.cb)).sub
    (hv.wind_apply (hp.beat_grad.beat_post sm_crest).cb)

lemma db_cresting {v w : Hy (Sq (X → G))}
    (hv : DB .base v x r) (hw : DB .base w x r) :
    DB .base (fun t => cresting K⁻¹ (j2 φ t) (j2 v t) (j2 w t)) x r :=
  ((hv.beat_j2.wind_apply near_shrink.cb).add
    ((hw.beat_j1.wind_apply (hp.beat_j2.beat_post sm_mix).cb).wind_apply near_mid.cb)).sub
    (hv.wind_apply (hp.beat_grad.beat_post sm_crest).cb)
end

lemma ev_sound_short {u : Hy (Grid (Sq (X → G)))}
    (ha : Sm (carrier a j) x) (hu : Mild u x) (τ : ℂ)
    {y : Hy X} (hy : Near (𝓝 x) y) :
    Ev (∀ [RIdx], sound a j (fun b c => short (u b c)) τ y =
      cresting K⁻¹ (j2 (carrier a j) y)
        (j2 (sound a j u τ) y) (j2 (sound a j u (τ * Complex.I)) y)) := by
  filter_upwards [hy.ev ha.eventually, hu.ev_weak hy] with _ h h' using
    short_mode (u := fun b c => u b c) h (fun b c => (h' b c).reps.sm) _

lemma ev_voice_short {u : Hy (Grid (X → G))}
    (ha : Sm (carrier a j) x) (hu : Soft u x) (τ : ℂ)
    {y : Hy X} (hy : Near (𝓝 x) y) :
    Ev (voice a j (fun b c => short (u b c)) τ y =
      cresting K⁻¹ (j2 (carrier a j) y)
        (j2 (voice a j u τ) y) (j2 (voice a j u (τ * Complex.I)) y)) := by
  filter_upwards [hy.ev ha.eventually, hu.ev_sm hy] with _ h h' using short_mode h h' _

lemma db_sound_short {u : Hy (Grid (Sq (X → G)))} (ha : Sm (carrier a j) x)
    (hu : Mild u x) (hm : ∀ τ, DB .base (sound a j u τ) x r) (τ) :
    DB .base (sound a j (fun b c => short (u b c)) τ) x r :=
  (db_cresting ha (hm _) (hm _)).congr (fun _ => ev_sound_short ha hu τ)

lemma mild_short {u : Hy (Grid (Sq (X → G)))} (hu : Mild u x) :
    Mild (fun b c => short (u b c)) x :=
  (hu.j1.prodMk (.pi fun i => .pi fun j => (hu.pd j).pd i)).clm_apply
    (Rooted.const near_shrink).soft

lemma colored_short {u : Hy (Grid (X → G))} {f : X → G}
    (hu : Colored a j u f x) (ha : Tint a j x) :
    Colored a j (fun b c => short (u b c)) (fun t => shrink 0 (j2 f t)) x := by
  have hjet : Rooted (fun b c => j2 (u b c)) (j2 f) x :=
    hu.toRooted.j1.prodMk (.pi fun i => .pi fun l => (hu.toRooted.pd l).pd i)
  refine ⟨((Rooted.const near_shrink).prodMk hjet).map
    (sm_fst.clm_apply sm_snd), ?_⟩
  intro k hk
  exact cb_cx.mpr fun τ =>
    (cb_cresting (ha k hk) (hu.probe hk _) (hu.probe hk _)).congr
      (fun _ => ev_voice_short (ha k hk) hu.soft τ)

/-! ## Reading a grid equation -/

open Grid (base)

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {m : Hy (Grid (X → E →L[ℝ] F))}
  {v : Hy (Grid (Sq (X → E)))}
  (ha : Sm (carrier a j) x) (hm : Soft m x) (hv : Mild v x)

/-- Cross terms in multiplication by a matrix field. -/
def cross [UIdx] (a : X → Bool → ℝ) (j : Option Bool)
    (m : Grid (X → E →L[ℝ] F)) (v : Grid (Sq (X → E))) (τ : ℂ)
    [RIdx] (t : X) : F :=
  let pair (i k : Bool) :=
    voice a (some i) m 1 t (sound a (some k) v τ t) +
    voice a (some i) m (-Complex.I) t (sound a (some k) v (τ * Complex.I) t)
  if j = none then pair false true + pair true false else 0

include ha hm hv in
lemma sound_clm (τ) :
    sound a j (fun b c => fun t => m b c t (v b c t)) τ ≈ᵈ[poly,x]
      (fun t => base m t (sound a j v τ t) +
        voice a j m τ t (base v t) + cross a j m v τ t) :=
  mode_convolution ha hm hv (.id ℝ _) τ

variable (zero : ∀ b c, HSame x (fun t => m b c t (v b c t)) 0)
include ha hv zero

include hm in
lemma sound_identity (τ) :
    (fun t => base m t (sound a j v τ t)) ≈ᵈ[poly,x]
      (fun t => -(voice a j m τ t (base v t) + cross a j m v τ t)) := by
  apply ((sound_clm ha hm hv τ).symm.trans (hsame_mode_zero ha zero τ).dnear).congr_sub
  intro t _
  exact .of_forall (by intros; rw [sub_neg_eq_add, Pi.zero_apply, sub_zero, add_assoc])

lemma db_equation {f} (hc : Colored a j m f x)
    (hb : DB .base (fun t => base v t) x 1)
    (hs : j = none → ∀ i τ, DB .base (sound a (some i) v τ) x 1) (τ) :
    DB .base (fun t => base m t (sound a j v τ t)) x 1 := by
  have h := (sound_identity ha hc.soft hv zero τ).mono poly.base_le
  refine h.db (((hb.wind_apply (hc.probe (.refl _) τ)).add ?_).neg)
  cases j
  · exact (((hs rfl _ _).wind_apply (hc.probe (.full _) _)).add
      ((hs rfl _ _).wind_apply (hc.probe (.full _) _))).add
      (((hs rfl _ _).wind_apply (hc.probe (.full _) _)).add
        ((hs rfl _ _).wind_apply (hc.probe (.full _) _)))
  · exact DB.zero

end

/-- Single-mode equation when the matrix is a smooth function
of the background grid. -/
lemma single_equation [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {u : Hy (Grid (X → D))} {f : X → D}
    {v : Hy (Grid (Sq (X → E)))}
    {m : D → E →L[ℝ] F} (single : ∃ i, j = some i)
    (ha : Sm (carrier a j) x) (hu : Rooted u f x)
    (hm : Sm m (f x)) (hv : Mild v x)
    (zero : ∀ b c, HSame x (fun t => m (u b c t) (v b c t)) 0) (τ) :
    (fun t => m (base u t) (sound a j v τ t)) ≈ᵈ[poly,x]
      (fun t => -fderiv ℝ m (base u t) (voice a j u τ t) (base v t)) := by
  obtain ⟨i,rfl⟩ := single
  refine (sound_identity ha (hu.map hm).soft hv zero τ).trans ?_
  have err := (hu.soft.chain_estimate hu.limit hm ha).clm (probeCLM τ)
  apply ((hv.base.clm_apply err).mul_one.neg.dnear step_tiny).congr_sub
  refine fun t _ => .of_forall ?_
  intros
  rw [Pi.zero_apply, sub_zero, Pi.neg_apply, map_sub, probeCLM_apply, probeCLM_apply,
    chain_some, _root_.sub_apply, neg_sub, neg_sub_neg]
  simp only [cross, reduceCtorEq, ↓reduceIte, add_zero]

/-! ## Equation defects -/

/-- Data for estimating one physical metric-variation mode. -/
structure Note where
  tone : X → Bool → ℝ
  key : Option Bool
  f : X → G
  w : Sq (X → G)
  tiles : Hy (Grid (X → G))
  shade : Hy (Grid (Sq (X → G)))

namespace Note
variable (n : Note)

abbrev phase := carrier n.tone n.key

abbrev cov := grad n.phase

abbrev l (t : X) := ell (n.f t) (n.cov t)

abbrev W (τ : ℂ) [UIdx] [RIdx] : X → G :=
  sound n.tone n.key n.shade τ

abbrev tileWave (τ : ℂ) [UIdx] : X → G :=
  voice n.tone n.key n.tiles τ

/-- Bound for this variation mode. -/
def Bound (x : X) (r : Hy ℝ) : Prop :=
  ∀ τ, DB .base (n.W τ) x r

/-- Equation defect on the mode. -/
def defect (τ : ℂ) [UIdx] [RIdx] (t : X) : G :=
  A (short n.f t) (sound n.tone n.key (fun b c => short (n.shade b c)) τ t)

/-- Mode hypotheses. `lower` is vacuous for either single key. -/
structure Tuned (x : X) : Prop where
  fair : Fair n.f n.phase x
  tint : Tint n.tone n.key x
  wave : Colored n.tone n.key n.tiles n.f x
  weak : Weak n.w x
  mild : Mild n.shade x
  base_f : Ev (base n.tiles = n.f)
  base_w : Ev (∀ [RIdx], n.shade none none = n.w)
  equation (b c) : HSame x
    (fun t => A (short (n.tiles b c) t) (short (n.shade b c) t)) 0
  lower : n.key = none → ∀ i τ, DB .base (sound n.tone (some i) n.shade τ) x 1

/-- Single hypotheses, with the graph gauge on the base variation. -/
structure Solo (x : X) : Prop extends n.Tuned x where
  single : ∃ i, n.key = some i
  null : ∀ᶠ t in 𝓝 x, quadChar (n.f t) (n.cov t) = 0
  kill : (fun t => bil (mat (n.w t)) (n.l t) (n.l t)) =ᵈ[x] 0

namespace Tuned
variable {n} (h : n.Tuned x)
include h

lemma cb_tile (τ) : CB .base (n.tileWave τ) x 1 :=
  h.wave.probe (.refl _) _

lemma db_w : DB .base n.w x 1 := h.weak.db

lemma db_shade : DB .base (fun t => base n.shade t) x 1 :=
  h.db_w.congr fun _ _ => h.base_w.mono (by intro _ e _; exact congrFun e _)

lemma wave_short :
    Colored n.tone n.key (fun b c => short (n.tiles b c))
      (fun t => shrink 0 (j2 n.f t)) x :=
  colored_short h.wave h.tint

lemma sm_A : Sm A (shrink 0 (j2 n.f x)) :=
  (h.fair.regular.shrink 0).A

lemma db_defect (τ) : DB .base (n.defect τ) x 1 := by
  have m := h.wave_short.map h.tint h.sm_A
  have lo (e : n.key = none) (i τ) :=
    db_sound_short (h.tint (some i) (.inr e)) h.mild (h.lower e i) τ
  apply (db_equation h.fair.phase (mild_short h.mild) h.equation m
    (h.db_shade.beat_j2.wind_apply near_shrink.cb) lo τ).congr
  intro t _
  unfold defect base
  filter_upwards [h.base_f] with _ e _
  rw [← e]
  rfl

end Tuned

lemma K_inv_small : K⁻¹ ≲[.base] 1 := by
  exact Budget.Bound.of_le (.of_forall (inv_nonneg.mpr K_pos.le))
    (.of_forall (inv_le_one_of_one_le₀ K_one))

namespace Solo
variable {n} (h : n.Solo x)
include h

lemma linearize (τ) :
    n.defect τ ≈ᵈ[poly,x]
      (fun t => -fderiv ℝ A (short n.f t)
        (cresting K⁻¹ (j2 n.phase t)
          (j2 (n.tileWave τ) t) (j2 (n.tileWave (τ * Complex.I)) t)) (short n.w t)) := by
  apply (single_equation h.single h.fair.phase h.wave_short.toRooted h.sm_A
    (mild_short h.mild) h.equation τ).congr_sub
  intro t ht
  filter_upwards [h.base_f, h.base_w, ev_voice_short h.fair.phase h.wave.soft τ ht] with _ f w e _
  unfold defect
  rw [e, ← f, ← w]
  rfl

omit h in
def rest (n : Note) (τ : ℂ) [UIdx] [RIdx] (t : X) : G :=
  P (n.cov t) (
    fderiv ℝ A (j2 n.f t)
      (mix (j2 n.phase t) (j1 (n.tileWave (τ * Complex.I)) t)) (j2 n.w t)
    + K⁻¹ • fderiv ℝ A (j2 n.f t) (j2 (n.tileWave τ) t) (j2 n.w t))

lemma db_rest (τ) : DB .base (rest n τ) x 1 := by
  have d := h.fair.sm_DA.cb
  have m := (h.cb_tile (τ * Complex.I)).beat_j1.wind_apply h.fair.sm_mix.cb
  have w := h.db_w.beat_j2
  exact ((w.wind_apply (m.wind_apply d)).add
    ((w.wind_apply ((h.cb_tile τ).beat_j2.wind_apply d)).const_smul
      K_inv_small).one_mul).wind_apply h.fair.sm_P.cb

lemma projected (τ) :
    DB .base (fun t => K • P (n.cov t) (n.defect τ t)) x 1 := by
  have d := ((h.linearize τ).clm_apply
    (h.fair.sm_P.cb.mono_budget poly.base_le)).smul (CB.grid_const K_poly)
  apply (d.mono poly.base_le).db
  have c := (h.cb_tile τ).wind_apply h.fair.sm_P.cb
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := G)).flip
  have e := h.kill.hsame.clm_apply (c.clm B).hsm
  have e' := (e.dnear.smul (CB.grid_const K_poly)).mono poly.base_le
  refine DNear.db (e'.congr_sub ?_) (h.db_rest τ).neg
  intro t ht
  filter_upwards [ht.ev h.fair.eventually] with _ hf _
  have da := DA_cresting hf.regular K_inv_ne
    (p := j2 n.phase t) hf.gradient (j2 (n.tileWave τ) t)
    (j2 (n.tileWave (τ * Complex.I)) t) (j2 n.w t)
  dsimp only at da
  change P (grad n.phase t) _ = _ at da
  unfold short
  rw [Pi.zero_apply, map_zero, smul_zero, sub_zero, map_neg, da, neg_smul, sq,
    mul_smul, ← smul_add, map_smul, neg_add, neg_neg, smul_add, smul_neg,
    smul_inv_smul₀ K_ne]
  exact add_sub_cancel_right ..

end Solo

/-! ## One-step estimates -/

def mass (τ : ℂ) [UIdx] [RIdx] (t : X) :=
  sym (n.f t) (n.cov t) (n.W τ t)

def signal (τ : ℂ) [UIdx] [RIdx] (t : X) :=
  A (j2 n.f t) (mix (j2 n.phase t) (j1 (n.W τ) t))

def tail (τ : ℂ) [UIdx] [RIdx] (t : X) :=
  K⁻¹ • A (j2 n.f t) (j2 (n.W τ) t)

/-- Control on the pure gauge part to this order. -/
def Trim (x : X) (r : Hy ℝ) : Prop :=
  ∀ τ, DB .base (fun t => n.W τ t - P (n.cov t) (n.W τ t)) x r

variable {n}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.wind_gain {u : Hy (Sq (X → E))}
    (h : DB .base u x (K * r)) : DB .base (fun t => K⁻¹ • u t) x r := by
  have e [UIdx] := inv_mul_cancel_left₀ K_ne r
  simpa only [e] using! h.const_smul (.refl K⁻¹)

namespace Tuned
variable (h : n.Tuned x)
include h

lemma expansion (τ) {t : Hy X} (ht : Near (𝓝 x) t) :
    Ev (∀ [RIdx], n.defect τ t =
      n.mass τ t + K⁻¹ • n.signal (τ * Complex.I) t + K⁻¹ • n.tail τ t) := by
  filter_upwards [ht.ev h.fair.eventually, ev_sound_short h.fair.phase h.mild τ ht] with _ hf e _
  rw [defect, e, short, A_cresting hf.regular K_inv_ne, sq, mul_smul]
  rfl

lemma db_tail (hW : n.Bound x (K * r)) (τ) : DB .base (n.tail τ) x r :=
  ((hW τ).beat_j2.wind_apply h.fair.sm_A.cb).wind_gain

variable (hr : 1 ≲[.base] r) (hW : n.Bound x (K * r))
include hr hW

lemma symbol (τ) : DB .base (n.mass τ) x r := by
  have d := (h.db_defect τ).mono hr
  have s : DB .base (n.signal (τ * Complex.I)) x (K * r) :=
    ((hW _).beat_j1.wind_apply h.fair.sm_mix.cb).wind_apply h.fair.sm_A.cb
  apply ((d.sub ((h.db_tail hW τ).const_smul K_inv_small).one_mul).sub s.wind_gain).congr
  intro t ht
  filter_upwards [h.expansion τ ht] with _ e _
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, e, add_sub_cancel_right, add_sub_cancel_right]

/-- Non-characteristic mode: control gauge and automatically the rest. -/
lemma nonchar (hq : quadChar (n.f x) (n.cov x) ≠ 0) (ht : n.Trim x r) :
    n.Bound x r := by
  intro τ
  have d := (h.symbol hr hW τ).wind_apply h.fair.sm_P.cb
  apply ((ht τ).add (d.smul (h.fair.sm_quad.beat_inv hq).cb).one_mul).congr
  intro t ht
  filter_upwards [ht.ev h.fair.eventually, ht.ev (h.fair.sm_quad.beat_cont.eventually_ne hq)]
    with _ hf e _
  rw [Pi.add_apply, mass, P_sym hf.gradient, Pi.inv_apply, inv_smul_smul₀ e, sub_add_cancel]

end Tuned

namespace Solo
variable (h : n.Solo x) (hr : 1 ≲[.base] r) (hW : n.Bound x (K * r))
include h hr hW

lemma lorenz (τ) :
    DB .base (fun t => L (n.f t) (n.cov t) (n.W τ t)) x r := by
  apply ((h.symbol hr hW τ).wind_apply h.fair.sm_R.cb).neg.congr
  intro t ht
  filter_upwards [ht.ev h.fair.eventually, ht.ev h.null] with _ hf q _
  rw [Pi.neg_apply, mass, sym, q, zero_smul, zero_sub, map_neg, R_J hf.gradient, neg_neg]

lemma subprincipal (τ) :
    DB .base (fun t => P (n.cov t) (n.signal τ t)) x r := by
  let σ := -(τ * Complex.I)
  have e : σ * Complex.I = τ := by
    unfold σ
    rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
  apply (((h.projected σ).mono hr).sub ((h.db_tail hW σ).wind_apply h.fair.sm_P.cb)).congr
  intro t ht
  filter_upwards [ht.ev h.fair.eventually, ht.ev h.null, h.expansion σ ht] with _ hf q he _
  rw [Pi.sub_apply, he, e, map_add, map_add, mass, P_sym hf.gradient, q, zero_smul,
    zero_add, map_smul, map_smul, ← smul_add, smul_inv_smul₀ K_ne, add_sub_cancel_right]

lemma transport (ht : n.Trim x r) (τ) :
    DB .base (fun t => (2:ℝ) • fderiv ℝ (n.W τ) t (n.l t) +
      drift n.f n.phase t (n.W τ t)) x r := by
  have d := h.subprincipal hr hW τ
  have w := (ht τ).fderiv.wind_apply
    ((h.fair.sm_ell.clm (ContinuousLinearMap.apply ℝ G)).cb)
  have s : DB .base (fun t => ∑ i : Fin 4, J (Pi.single i 1)
      (pd i (fun t => L (n.f t) (n.cov t) (n.W τ t)) t)) x r :=
    .sum fun i _ => ((h.lorenz hr hW τ).beat_pd i).clm _
  apply ((d.neg.add (w.smul (Sm.const (2:ℝ)).cb).one_mul).add
    (s.wind_apply h.fair.sm_P.cb)).congr
  intro y hy
  filter_upwards [hy.ev h.fair.eventually, (hW τ).hweak.ev hy] with _ f u _
  exact f.transport u.reps.sm.diff

end Solo

/-- Recover the mode on one probe by transport from a good endpoint. -/
lemma propagate [Transport] {c : ℝ → X} {s : Set ℝ} (hs : IsPreconnected s)
    (h : ∀ t ∈ s, n.Solo (c t)) (α : X → ℝ)
    (ha : ∀ t ∈ s, Sm α (c t))
    (hc : ∀ t ∈ s, HasDerivAt c (α (c t) • n.l (c t)) t)
    (hr : 1 ≲[.base] r)
    (hW : ∀ t ∈ s, n.Bound (c t) (K * r)) (ht : ∀ t ∈ s, n.Trim (c t) r)
    {b} (hb : b ∈ s) (hw : n.Bound (c b) r) :
    ∀ t ∈ s, n.Bound (c t) r := by
  let d x := (2:ℝ)⁻¹ • α x
  have d' (t) (ht : t ∈ s) : Sm d (c t) := (Sm.const _).smul (ha t ht)
  have a t ht := (d' t ht).smul (h t ht).fair.sm_drift
  intro u hu τ
  refine db_transport' ?_ hs hb hu
    (fun t ht => ((ha t ht).smul (h t ht).fair.sm_ell).cnear)
    (fun t ht => (a t ht).cb) ?_ hc
    (fun t ht => (hW t ht τ).hweak) ?_ (hw τ)
  · exact .base
  · exact fun t ht _ hy => Budget.bound_base.mp ((a t ht).cb.val hy)
  · intro t he
    apply (((h t he).transport hr (hW t he) (ht t he) τ).smul (d' t he).cb).one_mul.congr
    refine fun y _ => .of_forall ?_
    intros
    rw [map_smul, smul_add, smul_comm _ (2:ℝ), smul_smul (2:ℝ)]
    unfold d
    rw [smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]
    rfl

end Note

/-! ## Getting started -/

/-- Successive powers of K. -/
def rate [UIdx] : ℕ → ℝ
  | 0 => 1
  | i + 1 => K * rate i

lemma rate_eq [UIdx] (i) : rate i = K ^ i := by
  induction i with
  | zero => rw [rate, pow_zero]
  | succ i ih => rw [rate, ih, pow_succ']

lemma rate_ge (i) : 1 ≲[.base] rate i :=
  Budget.Bound.of_le (.of_forall zero_le_one)
    (.of_forall (by intro; rw [rate_eq]; exact one_le_pow₀ K_one))

lemma rate_of_poly (h : r ≲[poly] 1) : ∃ i, r ≲[.base] rate i := by
  obtain ⟨_,hs,e⟩ := Generic.huge_K.bound_poly_iff.mp h
  obtain ⟨d,h'⟩ := std_zero_iff.mp hs
  refine ⟨⌈d⌉₊, .of_abs_le ?_⟩
  filter_upwards [e,h'] with _ lt eq
  rw [eq, abs_one, mul_one] at lt
  rw [rate_eq, ← Real.rpow_natCast]
  exact (lt.trans (Real.rpow_le_rpow_of_exponent_le K_one (Nat.le_ceil d))).trans
    (le_abs_self _)

namespace Note
variable {n : Note}

lemma rate_compact {s : Set X} (hs : IsCompact s) (h : ∀ t ∈ s, n.Tuned t) :
    ∃ i, ∀ t ∈ s, n.Bound t (rate i) := by
  obtain ⟨_,hr,e⟩ := DB.base_compact hs fun t ht =>
    (h t ht).mild.mode (h t ht).fair.phase
  obtain ⟨i,hi⟩ := rate_of_poly hr
  exact ⟨i, fun t ht τ => ((e t ht).mono hi).clm (probeCLM τ)⟩

lemma Tuned.rate (h : n.Tuned x) : ∃ i, n.Bound x (rate i) := by
  simpa using rate_compact (n := n) (isCompact_singleton (x := x)) (by simpa)

end Note

/-- Left inverse of L on the conformal part. -/
def recover (g : G) (k : X) : X →L[ℝ] G :=
  -(k ⬝ᵥ k)⁻¹ • ((ContinuousLinearMap.lsmul ℝ ℝ).flip g ∘L dotProductB k)

def remove (g : G) (k : X) :=
  ContinuousLinearMap.id ℝ G - recover g k ∘L L g k

lemma remove_apply (g k v) :
    remove g k v = v - recover g k (L g k v) := rfl

lemma remove_self (hd : (mat g).det ≠ 0) (hk : k ≠ 0) : remove g k g = 0 := by
  rw [remove_apply, L_self hd, map_neg]
  change g - -(-(k ⬝ᵥ k)⁻¹ • (k ⬝ᵥ k) • g) = _
  rw [neg_smul, neg_neg, inv_smul_smul₀ (mt dotProduct_self_eq_zero.mp hk), sub_self]

lemma sm_recover {x : E} {f : E → G} {k : E → X} (hf : Sm f x) (hs : Sm k x) (hk : k x ≠ 0) :
    Sm (fun t => recover (f t) (k t)) x :=
  ((((hs.clm dotProductB).clm_apply hs).beat_inv
    (show k x ⬝ᵥ k x ≠ 0 from mt dotProduct_self_eq_zero.mp hk)).neg).smul
      ((hf.clm (ContinuousLinearMap.lsmul ℝ ℝ).flip).clcomp (hs.clm dotProductB))

lemma sm_remove {x : E} {f : E → G} {k : E → X} (hf : Sm f x) (hs : Sm k x)
    (hd : (mat (f x)).det ≠ 0) (hk : k x ≠ 0) :
    Sm (fun t => remove (f t) (k t)) x :=
  (Sm.const _).sub ((sm_recover hf hs hk).clcomp (sm_L hf hs hd))

/-- Initial estimate at the central end of a probe. Here we still have
the original choice of gauge. -/
lemma Note.Solo.central {n : Note} (h : n.Solo x)
    (hz : ∀ b c, HSame x
      (fun t => remove (n.tiles b c t) (n.cov t) (n.shade b c t)) 0) :
    n.Bound x 1 := by
  have err := (h.wave.prodMk (Colored.const h.fair.sm_k.cnear)).map h.tint
    (sm_remove sm_fst sm_snd h.fair.det h.fair.gradient)
  have d := db_equation h.fair.phase h.mild hz err h.db_shade h.lower
  have rc := sm_recover h.fair.metric h.fair.sm_k h.fair.gradient
  obtain ⟨i,hi⟩ := h.toTuned.rate
  induction i with
  | zero => exact hi
  | succ i ih =>
    apply ih
    intro τ
    apply (((d τ).mono (rate_ge i)).add
      ((h.lorenz (rate_ge i) hi τ).wind_apply rc.cb)).congr
    intro t _
    filter_upwards [h.base_f] with _ e _
    rw [Pi.add_apply]
    change _ = remove (base n.tiles t) _ _ + _
    rw [remove_apply, e, sub_add_cancel]

/-! ## Trimming the pure gauge mode -/

open Complex (I)

namespace Note
variable (n : Note)

def untie (t : X) := mulVecB (mat (n.f t))⁻¹ ∘L R (n.cov t)

def flick (τ : ℂ) [UIdx] [RIdx] (t : X) := n.untie t (n.W (-(τ * I)) t)

/-- Correction to the gauge: insert (1/K) times the flick field. -/
def ink [UIdx] [RIdx] (t : X) : Cx X where
  toFun τ := K⁻¹ • n.flick τ t
  map_add' u v := by
    unfold flick W sound
    rw [add_mul, neg_add, map_add, map_add, smul_add]
  map_smul' r u := by
    unfold flick W sound
    rw [smul_mul_assoc, ← smul_neg, map_smul, map_smul, smul_comm]
    rfl

def kick : Turn where
  here := 0
  disc := fun b c => fun t => paint (n.tone t) n.key (n.ink t) b c
  rule := .of_forall (by intros; exact funext fun _ => mask_paint _ .base _)

lemma kick_mask [UIdx] [RIdx] {i j} (h : Mask n.key i j) :
    n.kick.disc i j = 0 := funext fun _ => mask_paint _ h _

lemma kick_agree : n.kick.Agree 0 x (Mask n.key) := by
  refine .of_forall ?_
  intro _ i j h
  intros
  rw [kick_mask n h]
  rfl

lemma kick_sound [UIdx] [RIdx] (τ) :
    sound n.tone n.key n.kick.disc τ = K⁻¹ • n.flick τ :=
  funext fun _ => DFunLike.congr_fun (mode_paint ..) τ

lemma lie_leading [UIdx] [RIdx] (hd : (mat (n.f x)).det ≠ 0) (τ) :
    lie (j1 n.f x) (0, fun i => n.cov x i • n.flick (τ * I) x) =
      J (n.cov x) (R (n.cov x) (n.W τ x)) := by
  simp only [lie, Pi.zero_apply, zero_smul, zero_add, mulVec_smul]
  simp_rw [← smul_mulVec, ← sum_mulVec, sum_symGauge]
  unfold flick
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
  exact congrArg _ (mv_inv hd _)

/-- The change in the dual (dark) field under kicking the gauge. -/
def gust [UIdx] (b c : Option Bool) [RIdx] (t : X) :=
  lie (j1 (n.tiles b c) t) (j1 (n.kick.disc b c) t)

/-- Remaining lower-order response. -/
def wake (τ : ℂ) [UIdx] [RIdx] (t : X) :=
  K⁻¹ • lie (j1 n.f t) (j1 (n.flick τ) t)

namespace Tuned
variable {n} (h : n.Tuned x)
include h

lemma sm_untie : Sm n.untie x :=
  (((h.fair.metric.clm mat).beat_matrix_inv h.fair.det).clm mulVecB).clcomp h.fair.sm_R

lemma kick_at : n.kick.At x := by
  have d := h.mild.mode h.fair.phase
  apply paint_mild h.fair.phase
  exact db_cx.mpr (fun τ => (((d.clm (probeCLM _)).wind_apply
    (h.sm_untie.cb.mono_budget poly.base_le)).const_smul
      (K_inv_small.mono poly.base_le)).one_mul)

lemma wake_db (hw : n.Bound x (K * r)) (τ) : DB .base (n.wake τ) x r :=
  ((((hw _).wind_apply h.sm_untie.cb).beat_j1).wind_apply
    (h.fair.metric.beat_j1.clm lieBL).cb).wind_gain

omit h in
lemma kick_jet [UIdx] [RIdx] (hf : Fair n.f n.phase x) (hs : ∀ b c, Sm (n.kick.disc b c) x) (τ) :
    sound n.tone n.key (fun b c => j1 (n.kick.disc b c)) τ x =
      K⁻¹ • j1 (n.flick τ) x + ((0, fun i => n.cov x i • n.flick (τ * I) x) : Jet1 X) := by
  have q (m : Jet1 X →L[ℝ] X) (z : Grid X) (e : ∀ b c, m (j1 (n.kick.disc b c) x) = z b c) :
      m (sound n.tone n.key (fun b c => j1 (n.kick.disc b c)) τ x) =
        mode (n.tone x) n.key z τ := by
    rw [← show (fun b c => m (j1 (n.kick.disc b c) x)) = z from funext fun b => funext (e b)]
    exact (mode_map_probe ..).symm
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact (q (.fst ..) (fun b c => n.kick.disc b c x) (fun _ _ => rfl)).trans
      ((congrFun (n.kick_sound τ) x).trans (add_zero _).symm)
  · refine (q (ContinuousLinearMap.proj i ∘L .snd ..)
      (fun b c => pd i (n.kick.disc b c) x) (fun _ _ => rfl)).trans ?_
    refine (d_mode hf.phase hs _ τ).trans ?_
    change pd i (sound n.tone n.key n.kick.disc τ) x +
      K • n.cov x i • sound n.tone n.key n.kick.disc (τ * I) x = _
    rw [kick_sound, pd_const_smul, kick_sound, Pi.smul_apply, smul_comm K,
      smul_inv_smul₀ K_ne]
    rfl

omit h in
lemma sound_masked [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {m : Hy (Grid (X → E →L[ℝ] F))}
    {v : Hy (Grid (Sq (X → E)))}
    (ha : Sm (carrier a j) x) (hm : Soft m x) (hv : Mild v x)
    (he : ∀ [UIdx] [RIdx] b c, Mask j b c → v b c = 0) (τ) :
    sound a j (fun b c => fun t => m b c t (v b c t)) τ ≈ᵈ[poly,x]
      (fun t => base m t (sound a j v τ t)) := by
  refine (sound_clm ha hm hv τ).trans (.of_forall (.of_forall ?_))
  intro _ _ t
  rw [show base v t = 0 from congrFun (he _ _ .base) _, map_zero, add_zero]
  unfold cross
  cases j
  · have z (i τ) : sound a (some i) v τ t = 0 :=
      DFunLike.congr_fun (mask_mode_zero (j := none) _
        (fun b c h => congrFun (he b c h) _) i (by simp)) τ
    simp [z]
  · exact add_zero _

lemma gust_sound (τ) :
    sound n.tone n.key n.gust τ ≈ᵈ[poly,x]
      (fun t => n.wake τ t + J (n.cov t) (R (n.cov t) (n.W τ t))) := by
  have hz [UIdx] [RIdx] b c (hm : Mask n.key b c) :
      j1 (n.kick.disc b c) = 0 := by
    rw [kick_mask n hm]
    ext <;> simp [j1, grad, pd]
  refine (sound_masked h.fair.phase
    (h.wave.toRooted.j1.soft.clm lieBL) h.kick_at.mild.j1 hz τ).trans (.of_eq ?_)
  intro t ht
  filter_upwards [h.base_f, ht.ev h.fair.eventually, h.kick_at.mild.ev_weak ht] with _ e f hs _
  rw [kick_jet f (fun b c => (hs b c).reps.sm)]
  change lie (j1 (base n.tiles) t) _ = _
  rw [e, lie_add, lie_smul, lie_leading n f.det]
  rfl

end Tuned

/-- Update under the kick. -/
structure After (n' : Note) (x : X) : Prop where
  tone : n'.tone = n.tone
  key : n'.key = n.key
  shade ⦃t : Hy X⦄ : Near (𝓝 x) t →
    Ev (∀ [RIdx] b c, n'.shade b c t = n.shade b c t - n.gust b c t)

namespace After
variable {n} {n' : Note} (h : n.After n' x) (ht : n.Tuned x)
include h ht

lemma response (τ) :
    n'.W τ ≈ᵈ[poly,x] (fun t => P (n.cov t) (n.W τ t) - n.wake τ t) := by
  apply (ht.gust_sound τ).symm.congr_sub
  intro t near
  filter_upwards [h.shade near] with _ e _
  rw [show n'.W τ t = n.W τ t - sound n.tone n.key n.gust τ t from by
    simp only [W, h.tone, h.key, sound, modeD, e]
    exact DFunLike.congr_fun (mode_sub _ _ (fun i k => n.shade i k t)
      (fun i k => n.gust i k t)) τ]
  rw [P_apply]
  abel

omit h ht in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Wind.rate_le_K : r ≲[.base] K * r := by
  refine .of_abs_le (.of_forall ?_)
  intro
  rw [abs_mul, abs_of_pos K_pos]
  exact le_mul_of_one_le_left (abs_nonneg _) K_one

lemma error (hr : 1 ≲[.base] r) (hw : n.Bound x (K * r)) (τ) :
    DB .base (fun t => n'.W τ t - P (n.cov t) (n.W τ t)) x r := by
  have d := ((h.response ht τ).mono poly.base_le).db_sub.mono hr
  apply (d.sub (ht.wake_db hw τ)).congr
  exact fun _ _ => .of_forall (by intros; simp only [Pi.sub_apply]; abel)

lemma keep (hr : 1 ≲[.base] r) (hw : n.Bound x r) : n'.Bound x r := by
  intro τ
  apply ((h.error ht hr (fun τ => (hw τ).mono rate_le_K) τ).add
    ((hw τ).wind_apply ht.fair.sm_P.cb)).congr
  exact fun _ _ => .of_forall (by intros; rw [Pi.add_apply, sub_add_cancel])

lemma trim (hr : 1 ≲[.base] r) (hw : n.Bound x (K * r)) : n'.Trim x r := by
  intro τ
  have d := h.error ht hr hw τ
  apply ((d.wind_apply ht.fair.sm_R.cb).wind_apply ht.fair.sm_J.cb).congr
  intro t near
  filter_upwards [near.ev ht.fair.eventually] with _ f _
  rw [show n'.cov = n.cov from by unfold cov phase; rw [h.tone, h.key]]
  rw [map_sub, R_P f.gradient, sub_zero, P_apply, sub_sub_cancel]

end After

end Note
end Wind
end Stab.Port.Beat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
