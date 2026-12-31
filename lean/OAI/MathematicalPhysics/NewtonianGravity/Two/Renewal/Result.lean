module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Certificate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Traverse

import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Iterate
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Response
import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import OAI.MathematicalPhysics.NewtonianGravity.Poincare
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
open Set Filter Metric Cplx Symp
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

set_option maxSynthPendingDepth 3

namespace Sampling

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Analytic continuation of the pullback identity -/

section

variable {G : Cplx (P × E) → Cplx E} {U : Set (Cplx (P × E))}
  {Ω : Bil E}

def slice (G : Cplx (P × E) → Cplx E) (p : Cplx P) (y : E) :=
  G (prodEquiv.symm (p, ofReal y))

def D (G : Cplx (P × E) → Cplx E) (v : E) (z : Cplx (P × E)) :=
  fderiv ℂ G z (ofReal (0, v))

theorem D_slice {p : Cplx P} {x : E}
    (h : AnalyticAt ℂ G (prodEquiv.symm (p, ofReal x))) (v : E) :
    D G v (prodEquiv.symm (p, ofReal x)) = fderiv ℝ (slice G p) x v := by
  let J := (prodEquiv (E := P) (F := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := ofRealL.comp (ContinuousLinearMap.inr ℝ P E)
  have hi : HasFDerivAt (fun y => prodEquiv.symm (p, ofReal y)) L x :=
    (J.restrictScalars ℝ).hasFDerivAt.comp x
      ((hasFDerivAt_const p x).prodMk ofRealL.hasFDerivAt)
  have hs : HasFDerivAt (slice G p) _ x :=
    (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hi
  rw [hs.fderiv]
  rfl

theorem D_slice_real {p : P} {x : E} {f : E → E}
    (h : AnalyticAt ℂ G (ofReal (p, x)))
    (he : slice G (ofReal p) = ofReal ∘ f)
    (hf : DifferentiableAt ℝ f x) (v : E) :
    D G v (ofReal (p, x)) = ofReal (fderiv ℝ f x v) := by
  have h' := D_slice (p := ofReal p) (x := x) h v
  have hd : HasFDerivAt (ofReal ∘ f) _ x := ofRealL.hasFDerivAt.comp x hf.hasFDerivAt
  rw [he, hd.fderiv] at h'
  exact h'

/-- Continue from the real pullback identity near a real point. -/
theorem pull_identity [CompleteSpace E]
    (hg : AnalyticOnNhd ℂ G U) (hc : IsPreconnected U)
    {w : P × E} (hw : ofReal w ∈ U)
    (hreal : ∀ᶠ z in 𝓝 w, ofReal z ∈ U ∧
      ∃ f : E → E, slice G (ofReal z.1) = ofReal ∘ f ∧
        DifferentiableAt ℝ f z.2 ∧ Preserves Ω Ω (fderiv ℝ f z.2))
    {p : Cplx P} {x : E} (hx : prodEquiv.symm (p, ofReal x) ∈ U) (u v : E) :
    mapBilin Ω (fderiv ℝ (slice G p) x u) (fderiv ℝ (slice G p) x v) =
      ofReal (Ω u v) := by
  let H z := mapBilin Ω (D G u z) (D G v z)
  have hh : AnalyticOnNhd ℂ H U := by
    intro z hz
    have hD (a : E) : ContDiffAt ℂ ⊤ (D G a) z :=
      (hg z hz).fderiv.contDiffAt.clm_apply contDiffAt_const
    exact (((mapBilin Ω).contDiff.contDiffAt.comp z (hD u)).clm_apply (hD v)).analyticAt
  have hr : ∀ᶠ z in 𝓝 w, H (ofReal z) = ofReal (Ω u v) := by
    filter_upwards [hreal]
    rintro ⟨_, _⟩ ⟨hz, f, he, hf, hp⟩
    dsimp only [H]
    rw [D_slice_real (hg _ hz) he hf, D_slice_real (hg _ hz) he hf,
      mapBilin_ofReal, hp u v]
  rw [← D_slice (hg _ hx), ← D_slice (hg _ hx)]
  exact eqOn_ofReal hh (fun _ _ => analyticAt_const) hc hw hr hx

end

/-- One component of the complexified form, as a form on `Cplx E`
(viewed as real space). -/
def omega (Ω : Bil E) (c : Bool) : Bil (Cplx E) :=
  if c then Ω.bilinearComp reL imL + Ω.bilinearComp imL reL
  else pull Ω reL - pull Ω imL

variable {Ω : Bil E}

theorem omega_apply (Ω : Bil E) (c : Bool) (v w : Cplx E) :
    omega Ω c v w = proj c (mapBilin Ω v w) := by
  cases c
  · exact (re_mapBilin ..).symm
  · exact (im_mapBilin ..).symm

theorem omega_skew (h : IsSkew Ω) (c : Bool) : IsSkew (omega Ω c) := by
  refine isSkew_of_self fun z => ?_
  cases c
  · change Ω z.re z.re - Ω z.im z.im = 0
    rw [h.self, h.self, sub_self]
  · change Ω z.re z.im + Ω z.im z.re = 0
    rw [h _ _, neg_add_cancel]

theorem omega_real (Ω : Bil E) (c : Bool) (v : Cplx E) (w : E) :
    omega Ω c v (ofReal w) = Ω (proj c v) w := by
  cases c
  · change Ω v.re w - Ω v.im 0 = Ω v.re w
    rw [map_zero, sub_zero]
  · change Ω v.re 0 + Ω v.im w = Ω v.im w
    rw [map_zero, zero_add]

/-! ### Midpoint algebra -/

open ContinuousLinearMap
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def mid (f g : E → F) : E → F :=
  (1 / 2 : ℝ) • (f + g)

def alpha (w : Bil F) (δ : ℝ) (f g : E → F) (x : E) :=
  (w (sec δ (f x) (g x))).comp (fderiv ℝ (mid f g) x)

theorem omega_cancel {w : Bil F} (hs : IsSkew w) (a b : ℝ) (x y s t : F)
    (h : w x y = w s t) :
    w (a • (x - s)) (b • (y + t)) - w (a • (y - t)) (b • (x + s)) = 0 := by
  simp only [map_smul, smul_apply]
  rw [hs (y - t), ← smul_sub, ← smul_sub, sub_neg_eq_add]
  rw [map_add (w _), map_sub (w _)]
  simp only [map_sub, map_add, sub_apply, add_apply, h]
  have aux (A B C : ℝ) : A - B + (C - A) + (A + B - (C + A)) = 0 := by abel
  rw [aux, smul_zero, smul_zero]

/-- Closedness of midpoint covector when the two maps have the same
pullback form. Uses the exterior derivative computation `d1_along`. -/
theorem closed {w : Bil F} (hs : IsSkew w) (δ : ℝ)
    {f g : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h : ∀ u v, w (fderiv ℝ f x u) (fderiv ℝ f x v) =
                w (fderiv ℝ g x u) (fderiv ℝ g x v)) :
    d1 (alpha w δ f g) x = 0 := by
  have hm : ContDiffAt ℝ 2 (mid f g) x := (hf.add hg).const_smul _
  have df := (hf.differentiableAt two_ne_zero).hasFDerivAt
  have dg := (hg.differentiableAt two_ne_zero).hasFDerivAt
  have dm : HasFDerivAt (mid f g) _ x := (df.add dg).const_smul _
  have da := w.hasFDerivAt.comp x ((df.sub dg).const_smul δ⁻¹)
  refine bil_ext fun u v => (d1_along hm da.differentiableAt u v).trans ?_
  rw [dm.fderiv, da.fderiv]
  exact omega_cancel hs _ _ _ _ _ _ (h u v)

def field (Ω : Bil E) (w : Bil F) (δ : ℝ) (f g : E → F) :=
  Ω.inverse ∘ alpha w δ f g

theorem infinitesimal [FiniteDimensional ℝ E]
    (hΩ : IsSymp Ω) {w : Bil F} (hs : IsSkew w) (δ : ℝ)
    {f g : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h : ∀ u v, w (fderiv ℝ f x u) (fderiv ℝ f x v) =
                w (fderiv ℝ g x u) (fderiv ℝ g x v)) :
    fderiv ℝ (field Ω w δ f g) x ∈ spAlg Ω := by
  have hm : ContDiffAt ℝ 2 (mid f g) x := (hf.add hg).const_smul _
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (mid f g)) x := hm.fderiv_right (by norm_num)
  have ds := ((hf.sub hg).const_smul δ⁻¹).differentiableAt two_ne_zero
  have df : DifferentiableAt ℝ (field Ω w δ f g) x :=
    Ω.inverse.differentiableAt.comp x
      ((w.differentiableAt.comp x ds).clm_comp (hd.differentiableAt one_ne_zero))
  have eq : Ω ∘ field Ω w δ f g = alpha w δ f g :=
    funext fun _ => hΩ.apply_inverse _
  rw [fderiv_mem_spAlg_iff hΩ.skew df, eq]
  exact closed hs δ hf hg h

def op (Ω : Bil E) (w : Bil F) : F →L[ℝ] (E →L[ℝ] F) →L[ℝ] E :=
  (compL ℝ (E →L[ℝ] F) _ _ Ω.inverse).comp ((compL ℝ E F ℝ).comp w)

variable {δ ε : ℝ} {x : E} {j : ℕ}

theorem mid_bound {f g : E → F} {L : E →L[ℝ] F}
    (hf : Err (j + 1) x f L ε) (hg : Err (j + 1) x g L ε) :
    CBound j (fun y => fderiv ℝ (mid f g) y - L) x ε := by
  have h : Err (j + 1) x (mid f g) L ε := by
    have h := (hf.add hg).smul (half_pos one_pos)
    rw [← two_smul ℝ (⇑L), smul_smul, one_div_mul_cancel (two_ne_zero (α := ℝ)), one_smul,
      ← two_mul ε, ← mul_assoc, one_div_mul_cancel (two_ne_zero (α := ℝ)), one_mul] at h
    exact h
  refine h.bound.fderiv.congr ?_
  have hm : ContDiffAt ℝ ↑(j + 1) (mid f g) x := by
    rw [← sub_add_cancel (mid f g) (⇑L)]
    exact h.bound.contDiffAt.add L.contDiff.contDiffAt
  exact (hm.eventually (by simp)).mono fun y hy =>
    ((fderiv_sub (hy.differentiableAt (by simp)) L.differentiableAt).trans
      (congrArg (_ - ·) L.hasFDerivAt.fderiv)).symm

theorem op_real [FiniteDimensional ℝ E]
    (hΩ : IsSymp Ω) (c : Bool) (v : Cplx E) :
    op Ω (omega Ω c) v ofRealL = proj c v := by
  have hw : (omega Ω c v).comp ofRealL = Ω (proj c v) :=
    ContinuousLinearMap.ext (omega_real Ω c v)
  exact (congrArg Ω.inverse hw).trans (hΩ.inverse_apply _)

def cost (Ω : Bil E) (c : Bool) (j : ℕ) : ℝ := 2 ^ j * ‖op Ω (omega Ω c)‖ * (1 / 2)

/-- Comparing with taking the actual midpoint derivative to be inclusion.
If both maps are `ε`-close to inclusion, and the normalized difference is
bounded, the Hamiltonian representative fits the normalized difference to
error constant times `ε`. -/
theorem estimate [FiniteDimensional ℝ E] (hΩ : IsSymp Ω)
    (c : Bool) {f g : E → Cplx E}
    (hf : Err (j + 1) x f ofReal ε) (hg : Err (j + 1) x g ofReal ε)
    (hd : CBound j (fun y => sec δ (f y) (g y)) x (1 / 2)) :
    Err j x (field Ω (omega Ω c) δ f g) (fun y => proj c (sec δ (f y) (g y)))
      (cost Ω c j * ε) := by
  have hb := CBound.bilin (op Ω (omega Ω c)) hd (mid_bound (L := ofRealL) hf hg)
  refine hb.congr (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.sub_apply]
  rw [map_sub, op_real hΩ]
  rfl

end Sampling

/-! ### Application to shots -/

variable {d : ℕ} {m : Machine d} {k l : ℕ}
local notation "E" => PC d
local notation "Ec" => Cplx E

section

open Sampling

def Trial.forward (p : Trial m) (e : m.Edge) : E → Ec :=
  p.eval (lookup e false) ∘ ofReal

theorem Trial.forward_smooth (p : Trial m) {t : ℝ} (hp : p.family.Regular t)
    {e : m.Edge} {x : E} (hx : ofReal x ∈ tube t e.K) :
    ContDiffAt ℝ 2 (p.forward e) x :=
  ((hp.hol e false).at_arg p.arg.property hx).restrictScalars.contDiffAt.comp x
    ofRealL.contDiff.contDiffAt

structure Domains (m : Machine d) : Prop where
  preconnected (e : m.Edge) : IsPreconnected e.K
  nonempty (e : m.Edge) : (interior e.K).Nonempty

theorem tube_preconnected {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsPreconnected K) (t : ℝ) :
    IsPreconnected (tube t K) := by
  have eq : tube t K = (fun p => p.2 + ofReal p.1) '' (K ×ˢ ball 0 t) := by
    ext z
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, hx, hz⟩ := tube_mem.mp h
      rw [dist_eq_norm] at hz
      exact ⟨(x, z - ofReal x), ⟨hx, (mem_ball_zero_iff ..).mpr hz⟩, sub_add_cancel ..⟩
    · rintro ⟨p, ⟨hx, hz⟩, rfl⟩
      exact tube_add ((mem_ball_zero_iff ..).mp hz) hx
  rw [eq]
  exact (hK.prod (convex_ball ..).isPreconnected).image _
    (continuous_snd.add (ofRealL.continuous.comp continuous_fst)).continuousOn

theorem domain_preconnected (A : Fam m) {K : Set E} (hK : IsPreconnected K) (t : ℝ) :
    IsPreconnected (prodEquiv ⁻¹' A.domain t K) :=
  prodEquiv.toHomeomorph.isPreconnected_preimage.mpr
    ((convex_ball ..).isPreconnected.prod (tube_preconnected hK t))

theorem Trial.forward_pull (p : Trial m) (hm : Domains m) {t : ℝ} (ht : 0 < t)
    (hp : p.family.Regular t)
    {e : m.Edge} {x : E} (hx : ofReal x ∈ tube t e.K) (u v : E) :
    mapBilin (std d) (fderiv ℝ (p.forward e) x u) (fderiv ℝ (p.forward e) x v) =
      ofReal (std d u v) := by
  let A := p.family
  let G := Function.uncurry (A.eval (lookup e false)) ∘ prodEquiv
  let U := prodEquiv ⁻¹' A.domain t e.K
  have hg : AnalyticOnNhd ℂ G U := fun _ hz => analytic_prod (hp.hol e false _ hz)
  obtain ⟨y, hy⟩ := hm.nonempty e
  have hw : ofReal (A.center, y) ∈ U :=
    ⟨A.centerPoint.property, tube_real ht (interior_subset hy)⟩
  refine pull_identity hg (domain_preconnected A (hm.preconnected e) t) hw ?_
    (p := p.arg) (x := x) ⟨p.arg.property, hx⟩ u v
  have hy : ball A.center A.width ×ˢ e.K ∈ 𝓝 (A.center, y) :=
    prod_mem_nhds (ball_mem_nhds _ A.width_pos) (mem_interior_iff_mem_nhds.mp hy)
  refine eventually_of_mem hy fun z hz => ?_
  have hc := hp.regular _ hz.1 e false
  have hr := (hc.preserves _ hz.2).self_of_nhds
  rw [one_smul] at hr
  exact ⟨⟨Fam.real_zone.mpr hz.1, tube_real ht hz.2⟩, _,
    funext (A.eval_real _ z.1), (hc.analytic _ hz.2).differentiableAt, hr⟩

namespace Shot

variable {i : Shot m k l} {e : m.Edge} {x : PC d} {η : ℝ}

/-- Hamiltonian representative of the chosen component. -/
def rep (i : Shot m k l) (e : m.Edge) : E → E :=
  field (std d) (omega (std d) i.c) i.δ (i.pair.left.forward e) (i.pair.right.forward e)

theorem rep_alg (i : Shot m k l) (hm : Domains m) (hx : x ∈ e.K) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ (i.rep e) y ∈ spAlg (std d) := by
  have l := i.use.left.toRegular
  have r := i.use.right.toRegular
  have ht := i.size.tpos
  have h : ∀ᶠ y in 𝓝 x, ofReal y ∈ tube i.size.t e.K :=
    ofRealL.continuous.continuousAt (tube_nhds (tube_real ht hx))
  refine h.mono fun y hy =>
    infinitesimal (isSymp_std _) (omega_skew (isSymp_std _).skew i.c) _
      (Trial.forward_smooth _ l hy) (Trial.forward_smooth _ r hy) ?_
  intro u v
  rw [omega_apply, omega_apply, Trial.forward_pull _ hm ht l hy, Trial.forward_pull _ hm ht r hy]

/-- Ordinary secant norm has slack, as in `Strong`. -/
def Slack (i : Shot m k l) := i.pair.Close l i.size.t (i.δ / 2)

theorem Slack.bound (h : i.Slack) (hx : x ∈ e.K) :
    CBound l (i.delta (lookup e false) ∘ ofReal) x (1 / 2) := by
  have hh := h e false _ (tube_real i.size.tpos hx)
  rw [← one_div_mul_eq_div] at hh
  exact bound_restrict (sec_bound i.pos hh)

theorem Slack.gap (h : i.Slack) (hx : x ∈ e.K) :
    CBound l (i.gap e) x (1 / 2) :=
  bound_proj i.c (h.bound hx)

theorem forward_err (p : Trial m) (u : Size) (hp : p.family.Good k u.t u.ε)
    (hx : x ∈ e.K) :
    Err k x (p.forward e) ofReal u.ε :=
  bound_restrict (hp.small p.arg e false _ (tube_real u.tpos hx))

theorem low (i : Shot m k l) : k - 2 ≤ l :=
  (Nat.sub_le_sub_left (by decide : 1 ≤ 2) _).trans i.use.ge

theorem Slack.rep_err (h : i.Slack) (hk : 2 ≤ k) (hx : x ∈ e.K) :
    Err (k - 2) x (i.rep e) (i.gap e) (cost (std d) i.c (k - 2) * i.size.ε) :=
  have hj : k - 2 + 1 ≤ k := by omega
  estimate (isSymp_std _) i.c
    ((forward_err i.pair.left _ i.use.left hx).of_le hj)
    ((forward_err i.pair.right _ i.use.right hx).of_le hj)
    ((h.bound hx).of_le i.low)

/-! ### Sampling -/

def best (i : Shot m k l) : Samples m :=
  fun e x => model (k - 2) (i.rep e) x

theorem best_ok (hm : Domains m) (hk : 2 ≤ k) (l : ℕ) (hη : 0 < η) :
    ∀ᶠ i in sweep m k l, i.Slack → i.best.Valid k ∧ i.Models i.best η := by
  have hc : ∀ᶠ u in tiny, ∀ c : Bool, cost (std d) c (k - 2) * u.ε ≤ min η (1 / 2) := by
    refine eventually_all.mpr fun c => ?_
    let a := cost (std d) c (k - 2)
    exact (tiny_mul (lt_max_of_lt_left one_pos : 0 < max 1 a)
      (lt_min hη (half_pos one_pos))).mono fun u h =>
        (mul_le_mul_of_nonneg_right (le_max_right ..) u.εpos.le).trans h
  filter_upwards [sweep_of m k l hc] with i hc h
  have he (e : m.Edge) (x : E) (hx : x ∈ e.K) := h.rep_err hk hx
  have hb (e : m.Edge) (x : E) (hx : x ∈ e.K) : CBound (k - 2) (i.rep e) x 1 :=
    (((he e x hx).mono ((hc _).trans (min_le_right ..))).left
      ((h.gap hx).of_le i.low)).mono (add_halves _).le
  refine ⟨fun e x hx => ⟨model_poly.mono (Nat.sub_le ..), ?_,
    model_poly.cBound_any (model_bound (hb e x hx)) k⟩,
    ⟨fun _ _ _ => model_poly, fun e x hx => ?_⟩⟩
  · have hf := isHam_taylor (hb e x hx).contDiffAt (i.rep_alg hm hx)
    refine ⟨hf.smooth.comp (contDiff_const.add contDiff_id), fun z => ?_⟩
    unfold best model
    rw [fderiv_comp_add_left]
    exact hf.mem _
  · exact ((he e x hx).symm.trans (model_err (hb e x hx).contDiffAt)).mono
      ((add_zero _).le.trans ((hc _).trans (min_le_left ..)))

/-! ### Copying samples -/

structure Fit (i : Shot m k l) (Y : Samples m) (r : ℝ) : Prop extends i.Models Y r where
  valid : Y.Valid k

variable {a : Sharing m} {p r : ℝ} {Y : Samples m}

theorem Fit.mono (h : i.Fit Y r) (hr : r ≤ η) : i.Fit Y η :=
  ⟨⟨h.poly, fun e x hx => (h.err e x hx).mono hr⟩, h.valid⟩

def Strong (i : Shot m k l) (a : Sharing m) (p : ℝ) :=
  i.pair.Strong a p l i.size.t i.δ

theorem Strong.slack (h : i.Strong a p) : i.Slack :=
  Pair.Strong.close h

theorem Strong.same (h : i.Strong a p) {f : m.Edge} (he : a.rel e f)
    (hx : x ∈ e.K) : Err l x (i.gap e) (i.gap f) (p ^ 2) := by
  have he' : Err l x (i.pair.gap i.c e) (i.pair.gap i.c f) (p ^ 2 * i.δ) :=
    Pair.Strong.shared h _ he x hx
  exact (sec_bound i.pos he').congr (Eventually.of_forall fun y => by
    simp only [Pi.sub_apply, gap_raw, sec, smul_sub])

/-- Copy samples from the class representative. Because we are treating
strong secants, this costs only `p^2` in accuracy. -/
theorem Strong.copy (h : i.Strong a p) (hy : i.Fit Y r) :
    ∃ Z, i.Fit Z (p ^ 2 + r) ∧ a.Shared Z ∧ (a.Fixed Y → a.Fixed Z) := by
  let s : Setoid m.Edge := ⟨a.rel, a.equivalence⟩
  let f e := (Quotient.mk s e).out
  have hf (e) : a.rel e (f e) :=
    Quotient.exact (s := s) (Quotient.out_eq _).symm
  have hfK (e) : e.K ⊆ (f e).K := by rw [a.version (hf e)]
  exact ⟨Y ∘ f,
    ⟨⟨fun e _ hx => hy.poly _ _ (hfK e hx),
      fun e _ hx => ((h.same (hf e) hx).of_le i.low).trans (hy.err _ _ (hfK e hx))⟩,
      fun e _ hx => hy.valid _ _ (hfK e hx)⟩,
    fun _ _ he => congrArg Y (congrArg Quotient.out (Quotient.sound (s := s) he)),
    fun h e he => h _ (a.saturated (hf e) he)⟩

theorem Strong.flat (h : i.Strong a p) (hm : Domains m) (hp : p ≤ 1 / 2)
    (he : a.special e) :
    ∃ v, ‖v‖ ≤ 1 ∧ ∀ x ∈ e.K, Err l x (i.gap e) (fun _ => v) p := by
  obtain ⟨w, hw⟩ := Pair.Strong.special h i.c he
  let v := i.δ⁻¹ • w
  have hv (x) (hx : x ∈ e.K) : Err l x (i.gap e) (fun _ => v) p := by
    have h' : Err l x (i.pair.gap i.c e) (fun _ => w) (p * i.δ) := hw _ hx
    exact (sec_bound i.pos h').congr (Eventually.of_forall fun y => by
      simp only [v, Pi.sub_apply, gap_raw, sec, smul_sub])
  obtain ⟨x, hx⟩ := hm.nonempty e
  have hx := interior_subset hx
  exact ⟨v, (((hv x hx).symm.mono hp).left (h.slack.gap hx)).norm_le.trans (add_halves _).le, hv⟩

theorem Strong.fix (h : i.Strong a p) (hm : Domains m) (hp : p ≤ 1 / 2)
    (hy : i.Fit Y p) :
    ∃ Z, i.Fit Z p ∧ a.Fixed Z := by
  have hex (e : m.Edge) : ∃ P : E → E → E,
      (a.special e → ∃ v, P = fun _ _ => v) ∧
      ∀ x ∈ e.K, Sample k (P x) x ∧ IsPoly (k - 2) (P x) ∧
        Err (k - 2) x (i.gap e) (P x) p := by
    by_cases he : a.special e
    · obtain ⟨v, hn, hv⟩ := h.flat hm hp he
      exact ⟨_, fun _ => ⟨v, rfl⟩, fun x hx =>
        ⟨⟨IsPoly.const _, isHam_const .., (CBound.const _).mono hn⟩,
          IsPoly.const _, (hv x hx).of_le i.low⟩⟩
    · exact ⟨Y e, fun hs => (he hs).elim,
        fun _ hx => ⟨hy.valid _ _ hx, hy.poly _ _ hx, hy.err _ _ hx⟩⟩
  choose Z hz using hex
  exact ⟨Z, ⟨⟨fun e x hx => ((hz e).2 x hx).2.1, fun e x hx => ((hz e).2 x hx).2.2⟩,
    fun e x hx => ((hz e).2 x hx).1⟩, fun e => (hz e).1⟩

/-- Samples fitting at the three stages needed. -/
structure Stages (i : Shot m k l) (a : Sharing m) (p : ℝ) : Prop where
  first : ∃ Y, i.Fit Y (p ^ 3)
  second : ∃ Y, i.Fit Y (2 * p ^ 2) ∧ a.Shared Y
  third : ∃ Y, i.Fit Y (2 * p) ∧ a.Shared Y ∧ a.Fixed Y

theorem stages (hm : Domains m) (hk : 2 ≤ k) (a : Sharing m)
    (hp : p ∈ Ioc (0 : ℝ) (1 / 2)) (l : ℕ) :
    ∀ᶠ i in sweep m k l, i.Strong a p → i.Stages a p := by
  have hp1 := hp.2.trans (half_le_self zero_le_one)
  have hp2 : p ^ 2 ≤ p := by rw [sq]; exact mul_le_of_le_one_left hp.1.le hp1
  have hp3 : p ^ 3 ≤ p ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hp1
  filter_upwards [best_ok hm hk l (pow_pos hp.1 3)] with i hi h
  obtain ⟨hv, he⟩ := hi h.slack
  have h0 : i.Fit i.best (p ^ 3) := ⟨he, hv⟩
  refine ⟨⟨_, h0⟩, ?_, ?_⟩
  · obtain ⟨Y, hy, hs, -⟩ := h.copy (h0.mono hp3)
    rw [two_mul]; exact ⟨Y, hy, hs⟩
  · obtain ⟨Y, hy, hf⟩ := h.fix hm hp.2 (h0.mono (hp3.trans hp2))
    obtain ⟨Z, hz, hs, hf'⟩ := h.copy hy
    rw [two_mul]; exact ⟨Z, hz.mono (add_le_add_left hp2 _), hs, hf' hf⟩

end Shot
end

variable {s : Scheme m} {q : Problem d} {port : Door d} {M R θ N ρ τ p μ : ℝ} {a : Sharing m}

/-- Hypotheses for contraction at fixed radix. `p` is the small weight;
`μ` is the contraction factor requested. -/
structure Tight (s : Scheme m) (q : Problem d) (port : Door d) (k : ℕ) (M R θ N ρ τ : ℝ)
    (a : Sharing m) (p μ : ℝ) : Prop extends Tuned s q port k M R θ N ρ τ where
  testsAt : s.Tests a k τ
  large : ∀ l ≤ k, Large d k l M R
  cplx : 2 ^ k ≤ M
  weight : p ∈ Ioc (0 : ℝ) (1 / 2)
  tolerance : τ ≤ p ^ 3
  accuracy : (2 * ρ) ^ ((k - 2) + 1) ≤ p ^ 3
  target : 4 * M ^ 11 * p ≤ μ

/-- Budget for the ordinary difference, projected to components and
measured in real space directions before recovery of complex directions. -/
def ordinary (M p : ℝ) := M ^ 10 * p

namespace Tight
variable (h : Tight s q port k M R θ N ρ τ a p μ)
include h

theorem domains : Domains m where
  preconnected e :=
    (h.valid.patch (h.compact e) (h.reg.edge e).convex).preconnected
  nonempty e := (h.reg.edge e).nonempty

theorem wp : 0 < p := h.weight.1
theorem wp1 : p ≤ 1 := h.weight.2.trans (half_le_self zero_le_one)

theorem budgetComplex (hl : l ≤ k) :
    2 ^ l * (ordinary M p + ordinary M p) ≤ μ / 2 := by
  have h2 : 2 ^ l ≤ M := (pow_le_pow_right₀ one_le_two hl).trans h.cplx
  rw [ordinary]
  est [h2, h.target, h.wp, h.pos]

theorem budgetOrdinary : M ^ 9 * (2 * p) + τ ≤ ordinary M p := by
  rw [ordinary]
  est [h.wp, h.wp1, h.tolerance, (h.large k le_rfl).radix]

theorem budgetShared : M ^ 9 * p ^ 3 + M ^ 9 * p ^ 3 + τ ≤ p ^ 2 * μ := by
  est [h.wp, h.target, h.tolerance, (h.large k le_rfl).radix]

theorem budgetSpecial : M ^ 9 * (2 * p ^ 2) + τ ≤ p * μ := by
  est [h.wp, h.wp1, h.target, h.tolerance, (h.large k le_rfl).radix]

theorem linearizes {r : ℝ} (hl : l ≤ k) (hr : p ^ 3 ≤ r) :
    ∀ᶠ i in sweep m k l, Linearizes s M r i :=
  Program.linearizes (Program.mk h.toTuned (h.large l hl) (h.accuracy.trans hr))

end Tight

/-! ### Shots pass -/

/-- Goals for next-table secant, normalized by the **original** secant scale δ. -/
structure Pass (s : Scheme m) (M : ℝ) (a : Sharing m) (p μ : ℝ)
    (i : Shot m k l) : Prop where
  ordinary (e : m.Edge) (b : Bool) : ∀ x ∈ e.K,
    CBound l (i.result s e b) x (ordinary M p)
  shared {e f} : a.rel e f → ∀ x ∈ e.K,
    Err l x (i.result s e false) (i.result s f false) (p ^ 2 * μ)
  special {e} : a.special e → ∃ v, ∀ x ∈ e.K,
    Err l x (i.result s e false) (fun _ => v) (p * μ)

theorem bound_signed {f : E → E} {x : E} (hf : CBound k f x τ) (b : Bool) :
    CBound k (signed b f) x τ := by
  cases b
  · exact hf
  · exact hf.neg

/-- Use all three tests, each with corresponding sample choice and
accuracy of linearization. -/
theorem pass (h : Tight s q port k M R θ N ρ τ a p μ) (hl : l ≤ k) :
    ∀ᶠ i in sweep m k l, i.Strong a p → Pass s M a p μ i := by
  filter_upwards [
    Shot.stages h.domains (h.large k le_rfl).order a h.weight l,
    h.linearizes hl le_rfl,
    h.linearizes (r := 2 * p ^ 2) hl (by est [h.wp, h.wp1]),
    h.linearizes (r := 2 * p) hl (by est [h.wp, h.wp1])]
    with i hs h1 h2 h3 hi
  have hs := hs hi
  constructor
  · obtain ⟨Y, hy, hs, hf⟩ := hs.third
    intro e b x hx
    have hb := h.testsAt.third hy.valid hs hf e x hx
    exact ((h3 e b hy.toModels x hx).left ((bound_signed hb b).of_le hl)).mono
      h.budgetOrdinary
  · obtain ⟨Y, hy⟩ := hs.first
    intro e f he x hx
    have hx' : x ∈ f.K := by rw [← a.version he]; exact hx
    have hh := (h1 e false hy.toModels x hx).sub (h1 f false hy.toModels x hx')
    exact (hh.left ((h.testsAt.first hy.valid he x hx).of_le hl)).mono h.budgetShared
  · obtain ⟨Y, hy, hs⟩ := hs.second
    intro e he
    obtain ⟨v, hv⟩ := h.testsAt.second hy.valid hs e he
    exact ⟨v, fun x hx =>
      ((h2 e false hy.toModels x hx).trans ((hv x hx).of_le hl)).mono h.budgetSpecial⟩

/-! ### Recovery of the strong norm -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem parts (z : Cplx X) :
    z = ofReal z.re + Complex.I • ofReal z.im := by
  ext <;> simp

theorem recover {f : X → Cplx X} {x : X} {B : ℝ}
    (h : ∀ c, CBound l (proj c ∘ f) x B) :
    CBound l f x (B + B) := by
  have hi := bound_csmul (bound_ofReal (h true)) Complex.norm_I.le
  rw [one_mul] at hi
  exact ((bound_ofReal (h false)).add hi).congr (Eventually.of_forall fun y => parts (f y))

end

variable {r : Pair m} {δ : ℝ} {u : Size}

/-- Recover full-tube, all-directions bounds from shifts and projections. -/
theorem close_of_proj {t B : ℝ}
    (h1 : r.left.family.Regular t) (h2 : r.right.family.Regular t)
    (hp : ∀ (e : m.Edge) (b c : Bool) (z : Ec), ‖z‖ < t → ∀ x ∈ e.K,
      CBound l (fun y => proj c (r.diff (lookup e b) (z + ofReal y))) x B) :
    r.Close l t (2 ^ l * (B + B)) := by
  intro e b w hw
  obtain ⟨x, hx, hdist⟩ := tube_mem.mp hw
  obtain ⟨z, hz, rfl⟩ : ∃ z : Ec, ‖z‖ < t ∧ w = z + ofReal x :=
    ⟨_, by rwa [← dist_eq_norm], (sub_add_cancel ..).symm⟩
  have hh : AnalyticAt ℂ (r.diff (lookup e b)) (z + ofReal x) :=
    ((h1.hol e b).at_arg r.left.arg.property hw).sub
      ((h2.hol e b).at_arg r.right.arg.property hw)
  exact bound_complex (recover (fun c => hp e b c z hz x hx)) hh

theorem Shot.result_raw (i : Shot m k l) (s : Scheme m) (e : m.Edge) (b : Bool) :
    i.δ • i.result s e b =
      fun y => proj i.c ((i.pair.next s).diff (lookup e b) (i.z + ofReal y)) := by
  funext y
  rw [Pi.smul_apply, result, variation, delta, sec, ← map_smul, smul_inv_smul₀ i.pos.ne']
  rfl

/-- Using all components and offsets. -/
theorem strong_next (h : Tight s q port k M R θ N ρ τ a p μ)
    (h1 : (r.next s).left.family.Regular u.t)
    (h2 : (r.next s).right.family.Regular u.t)
    (hp : ∀ i : Shot m k l, i.size = u → i.Strong a p → Pass s M a p μ i)
    (hu : r.Usable k l u.t u.ε)
    (hs : r.Strong a p l u.t δ) (hd : 0 < δ) :
    (r.next s).Strong a p l u.t (δ * μ) := by
  let i (c) (z) (hz) : Shot m k l := ⟨u, r, δ, hd, hu, hs.weak hd.le, c, z, hz⟩
  have hi (c z hz) := hp (i c z hz) rfl hs
  have hz0 : ‖(0 : Ec)‖ < u.t := by rw [norm_zero]; exact u.tpos
  have he (c e) : (r.next s).gap c e = δ • (i c 0 hz0).result s e false := by
    have he := (i c 0 hz0).result_raw s e false
    simp only [i, zero_add] at he
    exact he.symm
  constructor
  · have budget : 2 ^ l * (δ * ordinary M p + δ * ordinary M p) ≤ δ * μ / 2 := by
      rw [← mul_add, mul_left_comm _ δ, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h.budgetComplex hu.le) hd.le
    refine (close_of_proj h1 h2 ?_).mono budget
    intro e b c z hz x hx
    have hi := (Err.zero ((hi c z hz).ordinary e b x hx)).smul (i c z hz).pos
    rw [smul_zero, Shot.result_raw] at hi
    exact hi.of_zero
  · intro c e f hf x hx
    rw [he, he, mul_left_comm _ δ]
    exact ((hi c 0 hz0).shared hf x hx).smul hd
  · intro c e hf
    obtain ⟨v, hv⟩ := (hi c 0 hz0).special hf
    refine ⟨δ • v, fun x hx => ?_⟩
    rw [he, mul_left_comm _ δ]
    exact (hv x hx).smul hd

/-- Finish the contraction at this radix, for sufficiently small tolerance. -/
theorem Tight.shrinks (h : Tight s q port k M R θ N ρ τ a p μ) :
    ∀ᶠ u in tiny, Shrinks s k u.t u.ε a p μ := by
  filter_upwards [h.step, eventually_all.mpr fun l : Fin (k + 1) =>
    sweep_all (pass h (l := l) (Nat.le_of_lt_succ l.isLt))]
    with u hs hp
  intro l r δ hu hr hd
  exact strong_next h (hs hu.left) (hs hu.right) (hp ⟨l, Nat.lt_succ_of_le hu.le⟩) hu hr hd

theorem Tight.prepared {D : ℕ}
    (h : Tight s q port k M R θ N ρ τ a p (M⁻¹ ^ D)) :
    Nonempty (Prepared s q port M θ k D) := by
  obtain ⟨w, hw, B, hB, hv⟩ := h.works
  obtain ⟨ε, hε, hh⟩ := ((eventually_Ioc one_pos).and
    (eventually_tiny (hv.and h.shrinks))).exists
  exact ⟨⟨h.toPlanned, ε, w, B, a, p, hε.1, hw, hB, ⟨h.wp, h.wp1⟩,
    fun ht => (hh _ ht).1, fun ht => (hh _ ht).2⟩⟩

/-- At fixed derivative order and disk bound, the fixed costs
can be paid by M. -/
theorem late_large (d : ℕ) (hk : 2 ≤ k) (R : ℝ) :
    ∀ᶠ M in atTop, ∀ l ≤ k, Large d k l M R := by
  suffices hh : ∀ᶠ M in atTop, ∀ l : Fin (k + 1), Large d k l M R from
    hh.mono fun _ h l hl => h ⟨l, Nat.lt_succ_of_le hl⟩
  refine eventually_all.mpr fun l => ?_
  filter_upwards [
      eventually_ge_atTop (4 : ℝ),
      eventually_ge_atTop ((↑(k - 2 : ℕ) : ℝ) + 1),
      eventually_ge_atTop (l.val.factorial : ℝ),
      eventually_ge_atTop (lipCoeff l 1),
      eventually_ge_atTop R,
      eventually_ge_atTop (2 ^ l.val * (‖mate d‖ * (R + 1)))
    ] with _ h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2, h3, h4⟩, hk, h5, h6⟩

theorem late_target {D : ℕ} (hM : 4 ≤ M) :
    4 * M ^ 11 * M⁻¹ ^ (12 + D) ≤ M⁻¹ ^ D := by
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hM
  have h : 4 * M ^ 11 ≤ M ^ 12 :=
    (mul_le_mul_of_nonneg_right hM (pow_nonneg hp.le _)).trans_eq (pow_succ' _ _).symm
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg (inv_pos.mpr hp).le _)).trans_eq ?_
  rw [pow_add, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hp.ne')]

theorem late_weight {D : ℕ} (hM : 2 ≤ M) :
    M⁻¹ ^ (12 + D) ∈ Ioc (0 : ℝ) (1 / 2) := by
  have hp := inv_pos.mpr (zero_lt_two.trans_le hM)
  have hi := inv_le_one_of_one_le₀ (one_le_two.trans hM)
  exact ⟨pow_pos hp _, (pow_le_of_le_one hp.le hi (by omega)).trans
    ((inv_anti₀ zero_lt_two hM).trans_eq (one_div _).symm)⟩

theorem accuracy {n c H : ℕ} (hρ : 0 < ρ) (hs : 2 * ρ ≤ 1)
    (he : (2 * ρ) ^ 2 ≤ (resolution n : ℝ)⁻¹)
    (hk : 2 * ((3 * c) * H) ≤ (k - 2) + 1) :
    (2 * ρ) ^ ((k - 2) + 1) ≤ ((radix c n) ^ H)⁻¹ := by
  refine (pow_le_pow_of_le_one (mul_pos zero_lt_two hρ).le hs hk).trans ?_
  rw [pow_mul _ 2, radix, ← pow_mul _ (3 * c), ← inv_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) he _

theorem late_geo (k : ℕ) (R : ℝ) (hθ : 0 < θ) :
    ∀ᶠ N in atTop, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ρ < θ / 2 ∧ N⁻¹ ≤ ρ ∧
      (k + 1).factorial * N⁻¹ * max 1 R ^ (k + 1) ≤ ρ ∧ (2 * ρ) ^ 2 ≤ N⁻¹ := by
  let B := max 1 ((k + 1).factorial * max 1 R ^ (k + 1))
  have hB : 1 ≤ B := le_max_left ..
  have ht : Tendsto (fun N : ℝ => B * N⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul B
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    ht.eventually (gt_mem_nhds (half_pos hθ)),
    eventually_ge_atTop ((2 * B) ^ 2)] with N hN h1 h2 h3
  have hi := inv_pos.mpr hN
  refine ⟨_, mul_pos (one_pos.trans_le hB) hi, h1, h2, le_mul_of_one_le_left hi.le hB, ?_, ?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hi.le
  · est [h3, hN]

/-- Choose accuracy budgets to guarantee contraction at large radix. -/
public theorem parameters (q : Problem d) (hθ : 0 < θ)
    (h D : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ k, h < k ∧ ∃ H : ℕ, ∀ R : ℝ, 1 ≤ R →
      ∀ᶠ n in atTop,
        let M := radix c n
        ∀ {m : Machine d} (port : Door d) (s : Scheme m),
          s.Certified q port k R (resolution n) M (M ^ H)⁻¹ →
          (∃ η C, s.Ready q.q M θ k D η C q.patch q.holes (port.model M) (port.band M)) ∧
          -- also record the small read size, for use in higher-order convergence
          (∃ ρ, Tuned s q port k M R θ (resolution n) ρ (M ^ H)⁻¹ ∧ ρ^k * M^10 ≤ 1) := by
  let H := (12 + D) * 3
  let k := 2 * ((3 * c) * H) + h + 2
  refine ⟨k, by unfold k; omega, H, ?_⟩
  intro R hR
  have hk : 2 ≤ k := by unfold k; omega
  have ht : Tendsto (fun n => (resolution n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by decide : 1 < (16 : ℕ)))
  filter_upwards [ht.eventually (late_geo k R hθ),
    (tendsto_radix hc).eventually (late_large d hk R),
    (tendsto_radix hc).eventually (eventually_ge_atTop (2 ^ k : ℝ))]
    with n hρ hl hcplx M m port s hs
  obtain ⟨ρ, hρ, h1, h2, h3, h4, h5⟩ := hρ
  have ht : Tuned s q port k M R θ (resolution n) ρ (M ^ H)⁻¹ :=
    ⟨hs, Nat.le_trans (by decide) hk, hR, hθ, hρ, h1, h2, h3, h4⟩
  obtain ⟨a, ha⟩ := hs.tests
  have eq : (M⁻¹ ^ (12 + D)) ^ 3 = (M ^ H)⁻¹ := by rw [← pow_mul, inv_pow]
  have hp : Tight s q port k M R θ (resolution n) ρ (M ^ H)⁻¹ a (M⁻¹ ^ (12 + D)) (M⁻¹ ^ D) := by
    refine ⟨ht, ha, hl, hcplx, late_weight hs.radix, eq.ge, ?_, late_target (hl k le_rfl).radix⟩
    rw [eq]
    exact accuracy hρ (by est [h1]) h5 (by unfold k; omega)
  obtain ⟨ready⟩ := hp.prepared
  refine ⟨ready_of_prepared ready, ρ, ht, ?_⟩
  rw [← le_inv_mul_iff₀' (pow_pos ht.pos _)]
  have hsmall : ρ^k ≤ (M^H)⁻¹ := by
    rw [← eq]
    exact le_trans ((pow_le_pow_left₀ hρ.le
      (le_mul_of_one_le_left hρ.le one_le_two) _).trans
        (pow_le_pow_of_le_one (mul_pos zero_lt_two hρ).le (by est [h1]) (by omega)))
      hp.accuracy
  simpa only [mul_one] using hsmall.trans (inv_anti₀ (pow_pos ht.pos 10)
    (pow_le_pow_right₀ ht.one (show 10 ≤ H by unfold H; omega)))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract

/-! ## Analytic reproduction with default geometry -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Set Filter Metric

namespace Contract.Default
variable {d : ℕ} (q : Request d)

def port : Door d where
  center _ := 0
  spanQ := closedBall 0 q.radius
  spanP := closedBall 0 q.radius
  mode := .p

def problem : Problem d := ⟨q, Convex ℝ, {port q}⟩

theorem box (b : Bool) : (port q).box b = q.hole := by
  ext x
  simp only [Door.box, port, mem_ofPred, sub_zero, mem_prod, Request.hole,
    mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]

theorem axis (b : Bool) : (port q).axis b = q.axis := by
  change {x ∈ (port q).box b | x.1 = _} = _
  rw [box]
  rfl

theorem holes : (problem q).holes = q.hole := by
  ext x
  simp only [Problem.holes, problem, mem_ofPred, mem_singleton_iff, exists_eq_left, box,
    exists_const]

theorem axes : (problem q).axes = fun _ => q.axis := by
  ext b x
  simp only [Problem.axes, problem, mem_ofPred, mem_singleton_iff, exists_eq_left, axis]

theorem model (M : ℝ) : (port q).model M = fun _ => linkModel M := by
  funext b
  ext x : 1
  change linkModel M (x + -0) + 0 = _
  rw [neg_zero, add_zero, add_zero]

theorem band {M : ℝ} (h : 0 < M) : (port q).band M = fun _ => q.band M := by
  ext b x
  rw [Door.band]
  simp only [port, reduceCtorEq, ↓reduceIte, sub_zero, mem_ofPred, mem_closedBall, dist_zero_right,
    norm_smul_of_nonneg h.le, Request.band, le_div_iff₀' h]

theorem valid (hq : q.Valid) : (problem q).Valid where
  toValid := by rw [holes, axes]; exact hq
  convex _ h := h
  patch hc hv := IsPatch.convex hc hv
  finite := finite_singleton _
  nonempty := singleton_nonempty _
  door a ha := by
    have : a = port q := ha
    rw [this]
    have h : Door.Neighborhood (d := d) (closedBall 0 q.radius) :=
      ⟨isCompact_closedBall .., convex_closedBall ..,
        ball_subset_interior_closedBall (mem_ball_self hq.pos)⟩
    exact ⟨h, h, fun _ => DyadPoint.zero⟩
  disjoint _ := pairwise_singleton ..
  room := by rw [holes]; exact Subset.rfl

end Contract.Default

open Contract.Default in
/-- Analytic reproduction theorem. -/
public theorem reproduce (impl : Implementation) : Spec := by
  obtain ⟨c, hc, himpl⟩ := impl
  refine ⟨c, hc, ?_⟩
  intro d hd q hq θ hθ h D
  obtain ⟨k, hk, H, par⟩ := Contract.parameters (problem q) hθ h D hc
  obtain ⟨_, R, -, hR, hbuild⟩ :=
    himpl d hd (problem q) (valid q hq) k H (Nat.zero_lt_of_lt hk)
  filter_upwards [par R hR, hbuild] with n hn hcert
  obtain ⟨m, s, -, hs⟩ := hcert
  obtain ⟨links, hc⟩ := hs (port q) rfl
  obtain ⟨η, C, hr⟩ := (hn _ _ hc).1
  rw [holes, model, band q (zero_lt_two.trans_le hr.radix)] at hr
  exact ⟨m, s.withLinks links, k, η, C, hk, hr⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
