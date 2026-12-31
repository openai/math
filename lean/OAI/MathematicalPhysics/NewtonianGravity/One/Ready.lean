module

public import OAI.MathematicalPhysics.NewtonianGravity.ChartMap
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Charts
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.Three.VForm
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Pass
import OAI.MathematicalPhysics.NewtonianGravity.SitesBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Fiber

/-!
# Physical geometry of the seat charts

## Flux density in the seat coordinates

Compatibility with the conditioning convention and scaling.
Fixed masses and setting.
-/

noncomputable section

-- Keep the potentially complex coordinate formulas folded in defeq.
attribute [local irreducible] OAI.MathematicalPhysics.NewtonianGravity.One.Enc.base
    OAI.MathematicalPhysics.NewtonianGravity.One.Enc.unseat
    OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.J
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Enc
open Three MeasureTheory Set
open scoped ENNReal FastNormed FastBox FastBoxCLM FastVolume

variable {D : Dim}

@[expose] public section

variable (r : Enc D)

/-- Regularity at the given base, before the last pairs are considered. -/
structure RegularAt (e : ℝ) (a : Biv D.d) (c : Seat D.p D.d) : Prop where
  base : BiAnalyticAt (Function.uncurry r.base) r.unbase (a, c)
  pos : 0 < r.S e (r.base a c)
  analytic : AnalyticAt ℝ (r.S e) (r.base a c)

/-- Flux multiplier converting encounter to physical units (already conditioned). -/
def rate : ℝ :=
  r.speed ^ bivDim D.d / r.speed ^ (D.d * (D.p + 2) - 1)

def rawFlux (e : ℝ) (a : Biv D.d) : Measure D.Box :=
  D.flux r.L⁻¹ (r.S e) (some (r.L • a))

end

variable {r : Enc D} {e : ℝ} {a : Biv D.d} {c : Seat D.p D.d}

public lemma RegularAt.J (h : r.RegularAt e a c) (hL : r.L ≠ 0) :
    D.J r.L⁻¹ (r.base a c) = r.L • a :=
  (smul_inv_smul₀ hL _).symm.trans (congrArg (r.L • ·) (congrArg Prod.fst h.base.val))

public lemma RegularAt.unpack_pack (h : r.RegularAt e a c) (z : D.Z) :
    r.unpack (r.pack a (c, z)) = (c, z) :=
  Prod.ext (congrArg Prod.snd h.base.val) rfl

private lemma jac_cont (h : r.RegularAt e a c) : ContinuousAt
    (fun c => jac (fderiv ℝ (Function.uncurry r.base) (a, c))) c :=
  (continuous_jac.continuousAt.comp h.base.analytic.fderiv.continuousAt).comp
    (continuousAt_const.prodMk continuousAt_id)

public lemma RegularAt.density_cont (h : r.RegularAt e a c) : ContinuousAt (r.density e a) c :=
  continuousAt_const.mul ((jac_cont h).mul ((h.analytic.continuousAt.comp
    (h.base.analytic.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))).pow _))

public lemma rate_nonneg (hv : 0 ≤ r.speed) : 0 ≤ r.rate :=
  div_nonneg (pow_nonneg hv _) (pow_nonneg hv _)

public lemma rate_le_one (hv : 1 ≤ r.speed) : r.rate ≤ 1 := by
  apply div_le_one_of_le₀ (pow_le_pow_right₀ hv ?_) (pow_nonneg (zero_le_one.trans hv) _)
  rcases D.hd with hd | hd <;> simp [hd, bivDim] <;> omega

private lemma density_algebra (L V j s : ℝ) (hj : 0 ≤ j) (hv : 0 ≤ V) (hl : 0 ≤ L)
    (q n t : ℕ) :
    ENNReal.ofReal (j / L ^ q) *
      (ENNReal.ofReal (V ^ q / V ^ t) * ENNReal.ofReal (L⁻¹⁻¹ ^ n) * ENNReal.ofReal s) =
    ENNReal.ofReal ((L ^ n / V ^ t * (V / L) ^ q) * (j * s)) := by
  rw [inv_inv, div_pow, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul]
  · congr 1
    ring
  all_goals positivity

/-- On a regular patch, transfer seat flux to the virtual chart. -/
public theorem carries_pack (hL : 0 < r.L) (hv : 0 ≤ r.speed)
    {s : Set (Seat D.p D.d)} (hs : MeasurableSet s)
    (h : ∀ c ∈ s, r.RegularAt e a c) :
    Carries (r.flux e a) (ENNReal.ofReal r.rate • r.rawFlux e a)
      (r.pack a) (s ×ˢ univ) := by
  let A := r.L • ContinuousLinearMap.id ℝ (Biv D.d)
  have hj : jac A = r.L ^ bivDim D.d := by
    rw [jac_smul, abs_of_pos hL, jac_id, mul_one]
    simp [Biv, V]
  have carry := carries_biAnalytic hs (fun c hc => (h c hc).base)
    (A := A) (hj.symm ▸ pow_pos hL (bivDim D.d) : 0 < jac A)
    (f := D.J r.L⁻¹) (fun x => (smul_inv_smul₀ hL.ne' (D.J r.L⁻¹ x)).symm)
  rw [hj] at carry
  refine carry.prod_scaled (r := fun c => ENNReal.ofReal (r.density e a c))
    (q := fun b => ENNReal.ofReal (r.S e b ^ D.d)) (d := ENNReal.ofReal (r.L⁻¹⁻¹ ^ (D.d * D.p)))
    ?_ (fun _ _ => ENNReal.ofReal_lt_top) ?_ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ?_
  · apply Continuous.measurable
    apply ContinuousOn.domRestrict
    exact fun c hc => (ENNReal.continuous_ofReal.continuousAt.comp
      ((jac_cont (h c hc)).div_const _)).continuousWithinAt
  · apply Continuous.measurable
    apply ContinuousOn.domRestrict
    exact fun c hc => (ENNReal.continuous_ofReal.continuousAt.comp
      (h c hc).density_cont).continuousWithinAt
  · intro c _
    exact density_algebra _ _ _ _ (jac_nonneg _) hv hL.le _ _ _

end OAI.MathematicalPhysics.NewtonianGravity.One.Enc

/-!
## Physical states and passages at the encounter charts

* Similarity from installation units to physical units; include an optional
  global sign for the inversion used in twist matching.
* A short passage of T becomes a physical `Stint`: the displacement bound
  is a crude consequence of T's control of sticky motion and triple radius,
  on centered states.
* `StateOK` certificate: chart in physical units has the claimed symplectic
  volume factor; and this certificate transports under Pass.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set Symp Three
open scoped Topology FastNormed FastBox FastBoxCLM FastVolume

set_option maxSynthPendingDepth 3

variable {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι} {x y : Phase ι d}
  {t v s : ℝ}

/-! ### Velocity unit and sign -/

lemma pass_centered (hp : m.Pass t x y) (hm : m.Pos) (hc : m.com x = 0) :
    m.com y = 0 := by
  rw [hp.com hm, hc, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]
  rfl

namespace toPhysical

variable (hv : 0 < v) (hs : s = 1 ∨ s = -1)

include hv hs in
lemma pass (hp : m.Pass t x y) (hm : m.Pos) :
    m.Pass (v⁻¹ ^ 3 * t) (toPhysical v s x) (toPhysical v s y) := by
  have h := hp.scale hm (inv_ne_zero hv.ne')
  rcases hs with rfl | rfl
  · rw [toPhysical, one_smul]
    exact h
  · rw [toPhysical, smul_apply, smul_apply, neg_one_smul, neg_one_smul]
    exact h.neg hm

include hv hs in
lemma cancel (x : Phase ι d) :
    toPhysical v⁻¹ s (toPhysical v s x) = x := by
  rw [toPhysical, toPhysical, smul_apply, smul_apply, map_smul, smul_smul,
    similarity_similarity, inv_inv, mul_inv_cancel₀ hv.ne', similarity_one,
    show s * s = 1 by rcases hs with rfl | rfl <;> est, one_smul]

include hv hs in
lemma cancel' (x : Phase ι d) :
    toPhysical v s (toPhysical v⁻¹ s x) = x := by
  simpa only [inv_inv] using cancel (inv_pos.mpr hv) hs x

lemma centered (hc : m.com x = 0) (v s : ℝ) :
    m.com (toPhysical v s x) = 0 := by
  rw [toPhysical, smul_apply, map_smul, Mass.com_similarity, hc, Prod.fst_zero, Prod.snd_zero,
    smul_zero, smul_zero]
  exact smul_zero _

include hs in
lemma displacement (v : ℝ) (x y : Phase ι d) :
    ‖(toPhysical v s x).1 - (toPhysical v s y).1‖ = ‖x.1 - y.1‖ / v ^ 2 := by
  simp only [toPhysical, smul_apply, Prod.smul_fst, similarity_fst]
  rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, show ‖s‖ = 1 by
    rw [Real.norm_eq_abs]; rcases hs with rfl | rfl <;> est]
  rw [Real.norm_of_nonneg (sq_nonneg _), inv_pow, one_mul, div_eq_inv_mul]

include hv hs in
lemma ordinary (hx : x ∈ ordinary) : toPhysical v s x ∈ ordinary :=
  (smul_regularConfig (a := s) (by rcases hs with rfl | rfl <;> est)).mpr
    ((similarity_mem (inv_pos.mpr hv)).mpr hx)

include hs

lemma energy (m : Mass ι) (v : ℝ) (x : Phase ι d) :
    m.H (toPhysical v s x) = m.H x * v ^ 2 := by
  have h (z : Phase ι d) : m.H (s • z) = m.H z := by
    rw [Mass.H, Mass.H, Prod.smul_fst, Prod.smul_snd, Mass.K_smul, Mass.U_smul]
    rcases hs with rfl | rfl <;> est
  rw [toPhysical, smul_apply, h, Mass.H_similarity, inv_pow, inv_inv, mul_comm]

lemma angular (m : Mass ι) (v : ℝ) (x : Phase ι d) :
    m.J (toPhysical v s x) = v⁻¹ • m.J x := by
  have h (z : Phase ι d) : m.J (s • z) = m.J z := by
    rw [Mass.J, Mass.J, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, smul_apply,
      smul_smul, show s * s = 1 by rcases hs with rfl | rfl <;> est, one_smul]
  rw [toPhysical, smul_apply, h, Mass.J_similarity]

lemma pairing (m : Mass ι) (v : ℝ) (x y : Phase ι d) :
    ofPairing m.pairing (toPhysical v s x) (toPhysical v s y) =
      v⁻¹ * ofPairing m.pairing x y := by
  simp only [toPhysical, smul_apply, ofPairing_apply,
    similarity_fst, similarity_snd, map_smul, smul_eq_mul]
  have c : v⁻¹ ^ 2 * v⁻¹⁻¹ = v⁻¹ := by rw [sq, mul_right_comm, mul_inv_mul_cancel]
  rcases hs with rfl | rfl <;> est [c]

end toPhysical

/-! ### Position estimates from a pass -/

variable {κ : Type} [Fintype κ]

lemma gap_norm (hd : d ≤ 3) (z : Y κ d) (i : Option κ) : ‖Y.gap i z‖ ≤ 2 * ‖z‖ := by
  cases i with
  | none => rw [Y.gap_none, norm_zero]; est
  | some i =>
    apply le_of_sq_le_sq _ (by est)
    rw [EuclideanSpace.norm_sq_eq]
    have h (a : Fin d) : ‖Y.gap (some i) z a‖ ≤ ‖z‖ :=
      (PiLp.norm_apply_le (z a).1 i).trans ((norm_fst_le _).trans (norm_le_pi_norm _ _))
    refine (Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    est [show (d : ℝ) ≤ 3 by exact_mod_cast hd]

omit [Fintype ι] [Fintype κ] in
lemma lump_eval (I : StickIdx ι κ) (m : Mass ι) (q : Config ι d) (j : Option κ) :
    I.lump m q (I.station j) =
    j.elim ((I.triple m).cm (I.sub q)) (fun k => q (I.ext k)) := by
  simp only [StickIdx.lump, ContinuousLinearMap.pi_apply, StickIdx.stations,
    Equiv.symm_apply_apply]
  cases j <;> rfl

omit [Fintype κ] in
lemma config_small (hm : m.Pos) (I : StickIdx ι κ) {q : Config ι d} (hc : m.cm q = 0)
    {a : V d} {r : ℝ} (hint : ‖(I.triple m).central (I.sub q)‖ ≤ r)
    (ha : ∀ i, ‖I.lump m q i - a‖ ≤ r) : ‖q‖ ≤ 4 * r := by
  let : Nonempty ι := ⟨I.body 0⟩
  have hr := (norm_nonneg _).trans hint
  have h (i : ι) : ‖q i - a‖ ≤ r + r := by
    obtain ⟨b, rfl⟩ := I.lab.surjective i
    cases b with
    | inl k =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((I.triple m).cm (I.sub q)) _).trans
        (add_le_add ?_ ?_)
      · exact (norm_le_pi_norm ((I.triple m).central (I.sub q)) k).trans hint
      · have hk := ha (I.station none)
        rw [lump_eval] at hk
        exact hk
    | inr k =>
      have hk := ha (I.station (some k))
      rw [lump_eval] at hk
      exact hk.trans (le_add_of_nonneg_right hr)
  have hn : ‖a‖ ≤ r + r := by
    have b : ‖q - fun _ => a‖ ≤ r + r := by
      rw [pi_norm_le_iff_of_nonneg (add_nonneg hr hr)]
      exact fun i => h i
    have hb := (hm.norm_cm_le _).trans b
    rwa [map_sub, hc, hm.cm_const, zero_sub, norm_neg] at hb
  refine (pi_norm_le_iff_of_nonneg (by est [hr])).mpr fun i => ?_
  est [h i, hn, norm_le_insert' (q i) a]

namespace Stint

variable {D : Dim} {I : StickIdx D.Body D.Ext} {μ : Mass D.Body}
  {b : Bool} {lam w : ℝ} {u z : D.State}

lemma lump_small (hl : 0 < lam) (h : ‖D.sticking I μ lam u‖ ≤ lam * w)
    (i : Option D.Ext) :
    ‖I.lump μ u.1 i - I.lump μ u.1 none‖ ≤ 2 * w := by
  have eq : Y.gap i (D.sticking I μ lam u) =
      lam • (I.lump μ u.1 i - I.lump μ u.1 none) := by
    rw [smul_sub]
    have t := Y.gap_ofPhase (I.site μ) (lam • I.lump μ u.1, I.lump μ u.2) i
    exact t
  have k := gap_norm (by have := D.hd; omega) (D.sticking I μ lam u) i
  rw [eq, norm_smul, Real.norm_of_nonneg hl.le] at k
  est [hl, h, k]

lemma moved (hm : μ.Pos) (hl : 0 < lam)
    (hu : μ.com u = 0) (hz : μ.com z = 0)
    (a : ‖D.internalPos I μ u‖ ≤ w) (b : ‖D.internalPos I μ z‖ ≤ w)
    (h : dist (D.sticking I μ lam z) (D.sticking I μ lam u) ≤ lam * w) :
    ‖z.1 - u.1‖ ≤ 10 * w := by
  have cm : μ.com (z-u) = 0 := by rw [map_sub, hz, hu, sub_self]
  have inb : ‖D.internalPos I μ (z-u)‖ ≤ 2 * w := by
    unfold Dim.internalPos
    rw [Prod.fst_sub, map_sub, map_sub, two_mul]
    exact (norm_sub_le ..).trans (add_le_add b a)
  have st : ‖D.sticking I μ lam (z-u)‖ ≤ lam * w := by
    unfold Dim.sticking
    rw [map_sub, Prod.snd_sub]
    exact (dist_eq_norm ..).symm.trans_le h
  have t := config_small hm I (hm.com_eq_zero.mp cm).1 inb (lump_small hl st)
  exact t.trans (by est [a])

lemma both (h : D.SinglePass I μ lam w b u z t) (hc : μ.com u = 0)
    {τ : ℝ} {y : D.State} (ht : τ ∈ uIcc 0 t) (hp : μ.Pass τ u y) :
    ‖y.1 - u.1‖ ≤ 10 * w ∧ ‖y.1 - z.1‖ ≤ 10 * w :=
  have hx := h.bounds left_mem_uIcc (.refl h.pos (h.pass.left_mem h.pos))
  have hz := h.bounds right_mem_uIcc h.pass
  have hy := h.bounds ht hp
  have hcy := pass_centered hp h.pos hc
  ⟨moved h.pos h.lam_pos hc hcy hx.1 hy.1 hy.2.1,
   moved h.pos h.lam_pos (pass_centered h.pass h.pos hc) hcy hz.1 hy.1 hy.2.2⟩

lemma rescale_time {τ : ℝ} (hv : 0 < v) (ht : τ ∈ uIcc 0 (v⁻¹ ^ 3 * t)) :
    v⁻¹⁻¹ ^ 3 * τ ∈ uIcc 0 t := by
  have hm : Monotone (fun r : ℝ => v ^ 3 * r) :=
    fun _ _ h => mul_le_mul_of_nonneg_left h (pow_pos hv _).le
  have hh := hm.mapsTo_uIcc ht
  rw [mul_zero, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hv.ne')] at hh
  rwa [inv_inv]

open toPhysical in
/-- Convert T's unit-cost bounds (including motion of the sticking
data) to rough physical control. -/
public theorem of_pass (hv : 0 < v) (hs : s = 1 ∨ s = -1)
    (hp : D.Pass I μ lam w b u z) :
    Stint μ v (10 * w) b (toPhysical v s u) (toPhysical v s z) := by
  obtain ⟨t, h⟩ := hp
  refine ⟨v⁻¹ ^ 3 * t, ?_, ?_, toPhysical.pass hv hs h.pass h.pos, ?_⟩
  · have := h.sign
    split at this <;> rename_i hb
    · rw [ite_eq_left hb]; exact mul_nonneg (by est [hv]) this.le
    · rw [ite_eq_right hb]; exact mul_nonpos_of_nonneg_of_nonpos (by est [hv]) this.le
  · rw [abs_mul, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hv _)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by est [h.duration]) (by est [hv])
  · intro τ y ht hy hc
    have hcy := centered hc v⁻¹ s
    have hpy := toPhysical.pass (inv_pos.mpr hv) hs hy h.pos
    rw [cancel hv hs] at hcy hpy
    have bb := both h hcy (rescale_time hv ht) hpy
    rw [← cancel' hv hs y, displacement hs, displacement hs]
    exact max_le (div_le_div_of_nonneg_right bb.1 (sq_nonneg _))
      (div_le_div_of_nonneg_right bb.2 (sq_nonneg _))

end Stint

/-! ### State certificates -/

variable {D : Dim} {r : Enc D} {μ : Mass D.Body} {e : ℝ}

public theorem StateOK.transfer (geo : Geometry) (hm : μ.Pos)
    {f g : Spread D D.Z → D.State} {x : Spread D D.Z}
    (h : StateOK r μ e f x) (hg : AnalyticAt ℝ g x)
    (hp : ∀ᶠ y in 𝓝 x, ∃ t, μ.Pass t (f y) (g y)) :
    StateOK r μ e g x where
  analyticAt := hg
  near := (hp.and h.near).mono <| by
    rintro y ⟨⟨t, hp⟩, _, hc, he, hj⟩
    exact ⟨hp.right_mem hm, pass_centered hp hm hc,
      (hp.energy hm).trans he, (hp.angular hm).trans hj⟩
  density :=
    (congrArg Symp.density (geo.pull (D := D) hm h.analyticAt.contDiffAt hg.contDiffAt
      (h.near.mono fun _ hz => hz.2.2.1) hp)).trans h.density

open Module

section
variable {E F Z W : Type} [FastBox E] [FastVolume E] [FastBox F] [FastVolume F]
  [FastBox Z] [FastVolume Z] [FastBox W]

/-- Base change B, then chart G, then similarity K. -/
lemma density_transform {B : E → F} {i : F → E} {x : E × Z} (hb : BiAnalyticAt B i x.1)
    {n : ℕ} (hd : finrank ℝ (F × Z) = n * 2)
    {G : F × Z → W} (hg : AnalyticAt ℝ G (Prod.map B id x))
    {Ω : Bil (F × Z)} {σ : Bil W}
    (hp : Preserves Ω σ (fderiv ℝ G (Prod.map B id x)))
    {K : W →L[ℝ] W} {c : ℝ} (hk : ∀ a b, σ (K a) (K b) = c * σ a b) :
    density (pull σ (fderiv ℝ (K ∘ (G ∘ Prod.map B id)) x)) =
      |c| ^ n * density Ω * jac (fderiv ℝ B x.1) := by
  let A := (fderiv ℝ B x.1).prodMap (ContinuousLinearMap.id ℝ Z)
  have hA : HasFDerivAt (Prod.map B id) A x :=
    hb.analytic.differentiableAt.hasFDerivAt.prodMap x (hasFDerivAt_id _)
  rw [(K.hasFDerivAt.comp x (hg.differentiableAt.hasFDerivAt.comp x hA)).fderiv]
  have e : pull σ (K.comp ((fderiv ℝ G (Prod.map B id x)).comp A)) = pull (c • Ω) A := by
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    rw [pull_apply, pull_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hk, hp]
    rfl
  have hEF : finrank ℝ (E × Z) = finrank ℝ (F × Z) := by
    rw [finrank_prod, finrank_prod, jac_finrank (jac_pos.mpr hb.bijective_fderiv)]
  rw [e, density_pull hEF, density_smul _ hd]
  unfold A
  rw [jac_prodMap, jac_id, mul_one]

end

lemma dim_box (geo : Geometry) (D : Dim) :
    finrank ℝ D.Box = (D.d * (D.p + 2) - 1) * 2 := by
  rw [geo.dim D, D.size, show D.p + 3 - 1 = D.p + 2 by omega, Nat.mul_assoc]
  omega

lemma density_arith {v : ℝ} (hv : 0 < v) (L j S : ℝ) (n d p : ℕ) :
    |v⁻¹| ^ n * (L⁻¹⁻¹ ^ (d * p) * S ^ d) * j =
      (L ^ (d * p) / v ^ n) * (j * S ^ d) := by
  rw [inv_inv, abs_of_pos (inv_pos.mpr hv), inv_pow, div_eq_mul_inv]
  ac_rfl

lemma scale_angular {E : Type} [AddCommGroup E] [Module ℝ E]
    {L : ℝ} (hl : 0 < L) (v : ℝ) {a b : E} (h : L⁻¹ • b = a) :
    v⁻¹ • b = (L / v) • a := by
  rw [← h, div_eq_inv_mul, mul_smul, smul_inv_smul₀ hl.ne']

/-- The processor section state certificate in physical coordinates.
`G` is the section embedding in installation coordinates. -/
public theorem StateOK.of_chart (geo : Geometry) (hv : 0 < r.speed) (hl : 0 < r.L)
    (hs : r.sign = 1 ∨ r.sign = -1) {x : Spread D D.Z} {G : D.Box → D.State}
    (hb : BiAnalyticAt (Function.uncurry r.base) r.unbase x.1)
    (hg : Dim.ChartAt r.L⁻¹ μ e (r.S e) G (r.base x.1.1 x.1.2, x.2)) :
    StateOK r μ e (fun y =>
      toPhysical r.speed r.sign (G (r.base y.1.1 y.1.2, y.2))) x := by
  let f := Prod.map (Function.uncurry r.base) (id : D.Z → D.Z)
  let K := toPhysical (ι := D.Body) (d := D.d) r.speed r.sign
  change StateOK _ _ _ (K ∘ (G ∘ f)) _
  change Dim.ChartAt _ _ _ _ _ (f x) at hg
  have hf : AnalyticAt ℝ f x :=
    (hb.analytic.fun_comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hc := hg.analytic.comp hf
  refine ⟨(K.analyticAt _).comp hc, ?_, ?_⟩
  · have hG := hf.continuousAt.eventually
      (hg.centered.and (hg.energy.and hg.angular))
    have ho : ∀ᶠ y in 𝓝 x, G (f y) ∈ ordinary :=
      hc.continuousAt (isOpen_ordinary.mem_nhds hg.ordinary)
    refine ((ho.and hG).and (continuousAt_fst.eventually hb.left)).mono ?_
    rintro y ⟨⟨ho, hc, he, ha⟩, h⟩
    refine ⟨toPhysical.ordinary hv hs ho, toPhysical.centered hc .., ?_, ?_⟩
    · exact (toPhysical.energy hs μ _ (G (f y))).trans (congrArg (· * _) he)
    · refine (toPhysical.angular hs μ _ (G (f y))).trans (scale_angular hl _ ?_)
      rw [ha]
      exact congrArg Prod.fst h
  · have k := toPhysical.pairing hs μ r.speed (d := D.d)
    have t := density_transform (x := x) hb (dim_box geo D) hg.analytic hg.preserves k
    refine t.trans ?_
    rw [D.density_vform (inv_pos.mpr hl) hg.pos hg.analytic_S.differentiableAt]
    exact density_arith hv ..

end OAI.MathematicalPhysics.NewtonianGravity.One

end

/-!
## Bridge to digital passages

In addition to `Loaded` (which gives `Near` in a fixed environment at
the stricter terminal width), we have regularity and a tiny-shift
assertion for moving the actual base — as needed when passing e.g.
from ordinary to cell coordinates. Here the tiny shifts compared with L
stay tiny even in the more demanding L scale, not just the seat scale a.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Filter Seating

structure ReadyDigital (P : Problem) : Prop where
  regular ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g e a c⦄ :
    Visit l q p g e a c → ∀ᶠ i in l, ((q i).enc (p i)).RegularAt (e i) (a i) (c i)
  shift ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g e a c⦄ ⦃b : α → P.D.Base⦄ :
    Visit l q p g e a c →
      Tiny l (fun i => (q i).L) (fun i => b i - ((q i).enc (p i)).base (a i) (c i)) →
      Tiny l (fun i => (q i).L) (fun i => ((q i).enc (p i)).unbase (b i) - (a i, c i)) ∧
      ∀ᶠ i in l, let r := (q i).enc (p i); Function.uncurry r.base (r.unbase (b i)) = b i

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
