module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Feed

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ellipticity and propagation of cleanliness

Proof of `Propagation`.

For propagation we reuse the laser crossing construction in the
special case of ordinary passages. To apply its tests (which may have
only finite regularity internally) we use mollification, arbitrarily close
in `DNear`, and the Fourier splitting argument on rough tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra Stab.Laser
open scoped FastComplex FastFD

/-! ## Rough tests

When pairing a locally distributionally bounded smooth function with a possibly
rough test, bounds still work: apply Fourier splitting `Packet.split` with
identity map and no modulation. We use a normalization trick when e.g.
the function is negligible and the test has jets with polynomial growth
(exponent can depend on order).
-/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {u : Hy (E → F)} {a : Hy (E → F →L[ℝ] ℂ)} {K : Set E} {τ : Scale}

theorem rough_base (hc : IsCompact K) (hs : Ev (tsupport a ⊆ K))
    (hus : ∀ x ∈ K, HSm u x) (hu : ∀ x ∈ K, DB .base u x 1)
    (ha : ∀ y : Hy E, AllJetAt .base 1 a y) :
    ‖eval u a‖ ≲ 1 := by
  have pkt : Packet (fun M _ => M = .id _ _) .base a id (fun _ => 0) := by
    refine ⟨⟨K, hc, hs⟩, fun y hy => ?_⟩
    obtain ⟨x, -, n⟩ := hc.exists_near ((hy.and hs).mono fun h => h.2 h.1)
    refine ⟨ha y, (CB.ident x).jet n, .zero, .id _ _, 0, ?_, ?_, rfl⟩
    · simp only [fderiv_id]
      exact tendsto_const_nhds
    · simp only [fderiv_fun_const]
      exact tendsto_const_nhds
  let s := {x | HSm u x ∧ DB .base u x 1}
  obtain ⟨χ, hχ, eq⟩ := exists_cutoff hc (s := s) fun x hx =>
    (hus x hx).eventually.and (hu x hx).eventually
  have h := pkt.split (u := u) 0 (fun _ _ => Budget.base_le _) hχ.compact
    (fun _ h => (hχ.support h).1) (fun _ h => (hχ.support h).2) .rfl
    (.of_forall hχ.tsupp) (fun _ _ => hχ.sm.cb)
    (hs.mono fun h x hx => (eq x (h (subset_tsupport _ hx))).self_of_nhds)
    (by
      rintro σ ζ q η _ hq _ ne _ ξ rfl e
      simp only [mul_zero] at hq
      obtain rfl : q = 0 := hq.unique (tendsto_const_nhds)
      rw [zero_smul] at e
      exact (ne (Prod.ext rfl e.symm)).elim)
  have e [UIdx] : modu 0 (fun _ => 0) a = a := funext fun x => by simp [modu, wave]
  simp only [Function.comp_id, e] at h
  rcases h with ⟨-, h⟩ | ⟨σ, -, h⟩
  · ugrow [h]
  · unfold Rapid at h
    ugrow [h]

open Stab.Laser.Cross

theorem rough_tiny (hc : IsCompact K) (hs : Ev (tsupport a ⊆ K))
    (hus : ∀ x ∈ K, HSm u x) (hu : ∀ x ∈ K, DB .base u x 1)
    (ha : ∀ k (y : Hy E), TinyJet τ k a y) :
    Rapid τ (eval u a) := by
  refine Rapid.of_abs_pow fun n => ?_
  have aj (y : Hy E) : AllJetAt .base 1 (τ.K ^ n • a) y := by
    intro k
    have h := ha k y
    refine ⟨h.cd.mono fun p => p.const_smul (τ.K ^ n), ?_⟩
    ugrow [h.cd.mono fun p => jnorm_const_smul (τ.K ^ n) p, h.tiny, τ.K_poly.1.pow n,
      show Ev ((1:ℝ) ^ n = 1) from .of_forall (one_pow _)]
  have g := rough_base (a := τ.K ^ n • a) hc
    (hs.mono fun h => (tsupport_smul_subset_right (fun _ => τ.K ^ n) _).trans h) hus hu aj
  have e [UIdx] : eval u (τ.K ^ n • a) = τ.K ^ n • eval u a :=
    integral_smul (μ := volume) (τ.K ^ n) (fun x => a x (u x))
  simpa only [e, norm_smul, norm_pow, Real.norm_eq_abs, mul_comm] using g

theorem rough_dnear {v : Hy (E → F)} (hc : IsCompact K) (hs : Ev (tsupport a ⊆ K))
    (hus : ∀ x ∈ K, HSm (u-v) x) (hu : ∀ x ∈ K, u ≈ᵈ[τ.poly, x] v)
    (ha : ∀ y : Hy E, AllJetAt τ.poly 1 a y) :
    Rapid τ (eval (u-v) a) := by
  obtain ⟨d, hd, g⟩ := DNear.compact hc hu
  obtain ⟨c, hc', p⟩ := τ.poly.exists_eps
  let r : Hy ℝ := |d| + c
  have rp : Ev (0 < r) := p.mono fun h => add_pos_of_nonneg_of_pos (abs_nonneg _) h
  have hr : r ≺[τ.poly] 1 := by unfold r; ugrow [hd, hc']
  have dr : d ≲[Budget.base] r := by
    ugrow [rp, p.mono fun h => show |d| ≤ r from le_add_of_nonneg_right h.le]
  have aj (k : ℕ) (y : Hy E) : TinyJet τ k (r • a) y := by
    have h := ha y k
    refine ⟨h.cd.mono fun p => p.const_smul r, ?_⟩
    ugrow [h.cd.mono fun p => jnorm_const_smul r p, hr, h.bound]
  refine Rapid.of_eq ?_ (rough_tiny (a := r • a) hc
    (hs.mono fun h => (tsupport_smul_subset_right (fun _ => r) _).trans h) ?_
    (fun x hx => ((g x hx).mono dr).normalized) aj)
  · filter_upwards [rp] with _ p
    simp only [eval, Pi.smul_apply, smul_apply, map_smul, inv_smul_smul₀ p.ne']
  · intro x hx
    obtain ⟨s, h, g⟩ := hus x hx
    exact ⟨s, h, g.mono fun f y hy => (Sm.const r⁻¹).smul (f y hy)⟩

end

/-! ## Wave operator -/

open WJ Stab.Port Stab.Laser.Cross
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

/-! Optional elaboration shortcuts for matrices and coordinate spaces.
Use with `FastFD` and matrix elementwise norms. -/
namespace FastMatrixFD

variable (I J E : Type) [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

scoped instance (priority := 1001) : FiniteDimensional ℝ (Matrix I J E) := by infer_instance

scoped instance (priority := 1001) : FiniteDimensional ℝ (I → E) := by infer_instance

scoped instance (priority := 1001) : FiniteDimensional ℝ ℂ := by infer_instance

scoped instance (priority := 1001) : BorelSpace (I → ℝ) := by infer_instance
scoped instance (priority := 1001) :
    Measure.IsAddHaarMeasure (volume : Measure (I → ℝ)) := by infer_instance

end FastMatrixFD

open scoped FastMatrixFD

variable {I : Type} [Fintype I]

local notation "X" => V 4

variable {x : X} {l : Hy (X → LC I ℝ)} {u : Hy (Sq (X → I → ℝ))}

theorem DNear.lapp {v : Hy (Sq (X → I → ℝ))} {b : Budget} (h : u ≈ᵈ[b, x] v)
    (g : HReps v x) (hl : CB b l x 1) :
    lapp l u ≈ᵈ[b, x] lapp l v := by
  suffices j2 u ≈ᵈ[b, x] j2 v from this.clm_apply (hl.clm lappL)
  have h₁ (i) : pd i u ≈ᵈ[b, x] pd i v := (h.fderiv g).clm (ContinuousLinearMap.apply ℝ _ _)
  have g₁ (i) : HReps (pd i v) x := by
    obtain ⟨s, hs, g⟩ := g
    exact ⟨s, hs, g.mono fun f y hy => (f y hy).pd i⟩
  exact (h.prodMk (.pi h₁)).prodMk (.pi fun i => .pi fun j =>
    ((h₁ j).fderiv (g₁ j)).clm (ContinuousLinearMap.apply ℝ _ _))

theorem grad_dual (η : X →L[ℝ] ℝ) :
    grad η = fun _ => dotDual.symm η := by
  obtain ⟨p, rfl⟩ := dotDual.surjective η
  funext y i
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change pd i (dotDual p) y = _
  rw [pd_clm, dotDual_apply]
  simp

theorem near_norm {E : Type} [NormedAddCommGroup E] {x : E} {y : Hy E} :
    Near (𝓝 x) y ↔ ‖y-x‖ ≺ 1 :=
  tendsto_iff_norm_sub_tendsto_zero.trans near_zero_iff

namespace ShardStep

def castV : (I → ℝ) →L[ℝ] (I → ℂ) :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

def castLC : LC I ℝ →L[ℝ] LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := LC.toComplex
    map_add' := fun _ _ => Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => Complex.ofReal_add ..)
      (Matrix.ext fun _ _ => Complex.ofReal_add ..))
    map_smul' := fun _ _ => Prod.ext rfl (Prod.ext
      (funext fun _ => Matrix.ext fun _ _ => map_smul Complex.ofRealCLM _ _)
      (Matrix.ext fun _ _ => map_smul Complex.ofRealCLM _ _)) }

-- Cf. `wc_cplx` in Laser.Core.Wave

theorem crossOp_cast (l : X → LC I ℝ) {v : X → I → ℝ} (h : Sm v x) :
    crossOp false (castLC ∘ l) (castV ∘ v) x = -castV (lapp l v x) := by
  have pd₁ i : pd i (castV ∘ v) x = castV (pd i v x) := pd_clm_comp castV h.diff
  have pd₂ i j : pd i (pd j (castV ∘ v)) x = castV (pd i (pd j v) x) :=
    pds_clm_comp (l := [i,j]) (castV (I := I)) (h.cd.of_le (show (2:ℕ∞ω) ≤ ∞ by decide))
  have m (A : Matrix I I ℝ) (b) : castV (A *ᵥ b) = A.map Complex.ofReal *ᵥ castV b :=
    funext (Complex.ofRealHom.map_mulVec A b)
  simp only [crossOp, lapp, LC.resid, boxJet, LC.lower, j2, j1, grad, hess, pd₁, pd₂,
    map_neg, neg_neg, map_add, map_sum, map_smul, m]
  rfl

def dotC : (I → ℂ) →L[ℝ] (I → ℝ) →L[ℝ] ℂ :=
  (dotL.comp castV).flip

theorem dotC_smul (c : ℂ) (z : I → ℂ) : dotC (c • z) = c • dotC z :=
  ContinuousLinearMap.ext fun _ => dotProduct_smul ..

theorem undotC :
    ∃ L : ((I → ℝ) →L[ℝ] ℂ) →L[ℝ] (I → ℂ), ∀ a, dotC (L a) = a := by
  classical
  refine ⟨.pi fun i => ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1), fun a => ?_⟩
  refine ContinuousLinearMap.ext fun y => ?_
  change ∑ i, y i • a (Pi.single i 1) = _
  simp only [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← map_sum,
    Finset.univ_sum_single]

theorem crossOp_tsupport (e : X → LC I ℂ) (g : X → I → ℂ) :
    tsupport (crossOp true e g) ⊆ tsupport g := by
  have zero (i j) {f : X → I → ℂ} {x} (h : f =ᶠ[𝓝 x] 0) :
      pd i f x = 0 ∧ pd j (pd i f) x = 0 := by
    have e : pd i f =ᶠ[𝓝 x] 0 :=
      (h.pd i).trans (.of_forall fun _ => pd_zero)
    exact ⟨e.self_of_nhds, (e.pd j).self_of_nhds.trans pd_zero⟩
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  by_contra h
  have h := notMem_tsupport_iff_eventuallyEq.mp h
  apply hy
  rw [crossOp, show g y = 0 from h.self_of_nhds, Matrix.mulVec_zero, add_zero]
  apply sub_eq_zero.mpr
  refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => (zero i j ?_).2).trans
    (Finset.sum_eq_zero fun i _ => (zero i i ?_).1).symm
  · exact h.mono fun _ hz => by dsimp only; rw [hz]; exact smul_zero _
  · exact h.mono fun _ hz => by dsimp only; rw [hz]; exact Matrix.mulVec_zero _

/-! ## Shard identity

Use a test shard for the formal transpose (sign convention:
crossOp false is minus lapp on real fields).

The launch test response against a smooth function v equals:
end test response, minus error response, minus response of
the wave operator applied to v against the integrated test.

`Focused` holds the support and regularity hypotheses.
-/

local notation "seg" P:arg => (Icc 0 (Passage.H P))

noncomputable def act (v : X → I → ℝ) (a : X → I → ℂ) :=
  eval v (dotC ∘ a)

section

variable {v : X → I → ℝ} {a : X → I → ℂ} {K : Set X}

theorem int_dotC (hc : IsCompact K) (hv : ∀ x ∈ K, Sm v x) (ha : Continuous a)
    (hs : tsupport a ⊆ K) : Integrable fun x => dotC (a x) (v x) := by
  have s : tsupport (fun x => dotC (a x) (v x)) ⊆ K := by
    refine Set.Subset.trans (closure_mono ?_) hs
    exact fun _ h e => h (by dsimp; rw [e, map_zero]; rfl)
  refine (continuous_of_tsupport ?_).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) s)
  exact fun x hx => (dotC.continuous.comp ha).continuousAt.clm_apply
    (hv x (s hx)).cd.continuousAt

variable {l : X → LC I ℝ} {P : Passage} {b : ℝ} {w : Wavelet I}

def sliceQ (w : Wavelet I) (b t : ℝ) (y : X) : I → ℂ := w.q b (tx t y)

structure Focused (l : X → LC I ℝ) (P : Passage) (b : ℝ) (w : Wavelet I) (K : Set X)
    : Prop where
  pos : 0 < P.H
  supp (t : ℝ) : t ∈ seg P → tsupport (sliceQ w b t) ⊆ K
  cont (t : ℝ) : t ∈ seg P → ∀ y, ContinuousAt (w.q b) (tx t y)
  suppU : tsupport (w.u P b) ⊆ K
  cdU : ContDiff ℝ 2 (w.u P b)
  err : Continuous (w.err P true (castLC ∘ l) b)

theorem Focused.err_support (h : Focused l P b w K) :
    tsupport (w.err P true (castLC ∘ l) b) ⊆ K :=
  (tsupport_add _ _).trans (union_subset
    ((tsupport_sub _ _).trans (union_subset ((crossOp_tsupport _ _).trans h.suppU)
      (h.supp 0 (left_mem_Icc.mpr h.pos.le))))
    (h.supp _ (right_mem_Icc.mpr h.pos.le)))

theorem act_on (hs : tsupport a ⊆ K) :
    act v a = ∫ x in K, dotC (a x) (v x) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), map_zero]
    rfl).symm

theorem Focused.fubini (h : Focused l P b w K)
    (hc : IsCompact K) (hv : ∀ x ∈ K, Sm v x) :
    act v (w.u P b) =
      (-Complex.I * (P.σ : ℂ) * (b : ℂ)) • ∫ t in seg P, act v (sliceQ w b t) := by
  have eq x :
      dotC (w.u P b x) (v x) =
        (-Complex.I * (P.σ : ℂ) * (b : ℂ)) • ∫ t in seg P, dotC (w.q b (tx t x)) (v x) := by
    rw [Wavelet.u, dotC_smul, smul_apply]
    have c : ContinuousOn (fun t => w.q b (tx t x)) (seg P) := fun t ht =>
      ((h.cont t ht x).comp (f := fun t => tx t x)
        (continuousAt_id.tx continuousAt_const)).continuousWithinAt
    exact congrArg _ ((dotC.flip (v x)).integral_comp_comm
      (c.integrableOn_compact isCompact_Icc)).symm
  rw [act_on h.suppU]
  simp only [eq, integral_smul]
  rw [integral_integral_swap]
  · congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => (act_on (h.supp t ht)).symm
  · rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact (hc.prod isCompact_Icc) ?_
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have c : ContinuousAt (fun z : X × ℝ => w.q b (tx z.2 z.1)) (x,t) :=
      (h.cont t ht x).comp (x := (x,t)) (f := fun z : X × ℝ => tx z.2 z.1)
        (continuousAt_snd.tx continuousAt_fst)
    exact ((dotC.continuous.continuousAt.comp c).clm_apply
      ((hv x hx).cd.continuousAt.comp (x := (x,t)) (f := Prod.fst)
        continuousAt_fst)).continuousWithinAt

-- First IBP term sign: err=topTranspose − q₀ + qH.
-- ⟨v,q₀⟩=⟨v,qH⟩−⟨v,err⟩−⟨Lv,U⟩.

theorem Focused.identity {f : X → I → ℝ} (h : Focused l P b w K)
    (hc : IsCompact K) (hv : ∀ x, Sm v x)
    (hl : ∀ x ∈ K, Sm l x) (hf : ∀ x ∈ K, Sm f x) :
    act v (sliceQ w b 0) =
      act v (sliceQ w b P.H) - act v (w.err P true (castLC ∘ l) b)
      - (act (lapp l v - f) (w.u P b) + act f (w.u P b)) := by
  have add :
      act (lapp l v - f) (w.u P b) + act f (w.u P b) = act (lapp l v) (w.u P b) := by
    simp only [act, eval, Function.comp_apply, Pi.sub_apply, map_sub]
    rw [integral_sub (int_dotC hc (fun x hx => (hl x hx).lapp (hv x))
      h.cdU.continuous h.suppU) (int_dotC hc hf h.cdU.continuous h.suppU), sub_add_cancel]
  rw [add]
  have q t (ht : t ∈ seg P) : Continuous (sliceQ w b t) :=
    continuous_iff_continuousAt.mpr fun y => (h.cont t ht y).comp
      (continuousAt_const.tx continuousAt_id)
  have g t ht := int_dotC hc (fun x _ => hv x) (q t ht) (h.supp t ht)
  have ge := int_dotC hc (fun x _ => hv x) h.err h.err_support
  have cross := integral_crossOp (e := castLC ∘ l) (u := castV ∘ v)
    (hc.of_isClosed_subset (isClosed_tsupport _) h.suppU)
    (fun x hx => ((hl x (h.suppU hx)).clm castLC).cd.of_le (by decide))
    (fun x _ => ((hv x).clm castV).cd.of_le (by decide)) (fun _ _ => h.cdU.contDiffAt)
  suffices -act (lapp l v) (w.u P b) =
      act v (w.err P true (castLC ∘ l) b) - act v (sliceQ w b P.H) + act v (sliceQ w b 0) by
    rw [sub_eq_add_neg, this]
    abel
  simp only [act, eval, Function.comp_apply]
  have gt := g _ (right_mem_Icc.mpr h.pos.le)
  rw [← integral_neg, ← integral_sub ge gt, ← integral_add (ge.sub' gt)
    (g _ (left_mem_Icc.mpr h.pos.le))]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (cross.trans
    (integral_congr_ae (.of_forall fun x => ?_)))
  · dsimp only
    rw [crossOp_cast _ (hv x), neg_dotProduct]
    rfl
  · simp only [Wavelet.err, map_add, map_sub, add_apply,
      sub_apply, sliceQ, add_sub_cancel_right, sub_add_cancel]
    rfl

end

/-! ## Applying the shard

Each time-slice test gives rapid decay against a smooth function
if point-clean at the current covector. This uses `rapid_raw` on
the (not necessarily smooth) test, with subpower symbol bounds
and phase gradient matching the covector in shadow.

Thus launch-test response is rapid if the end covector is
point-clean and the wave operator matches the source up to
a negligible error, the source being point-clean throughout.
-/

variable {P : Passage}

theorem here_tx {t : Hy ℝ} (ht : Ev (t ∈ seg P)) (y : Hy X) : P.Here (tx t y) := by
  simpa only [Passage.Here, tx_zero]

theorem near_step {E : Type} [NormedAddCommGroup E] {x : E} {y z : Hy E}
    (hy : Near (𝓝 x) y) (h : ‖z-y‖ ≺ 1) : Near (𝓝 x) z := by
  apply hy.tendsto.congr_dist
  simp only [dist_eq_norm_sub']
  exact near_zero_iff.mpr h

theorem halo_image (hp : P.Good) {z : Hy (V 5)} (h : P.Halo z) :
    ∃ s ∈ seg P, Near (𝓝 s) (z 0) ∧ Near (𝓝 (P.x s)) (sp z) := by
  obtain ⟨s, hs, n⟩ := isCompact_Icc.exists_near h.1
  exact ⟨s, hs, n, near_step (n.map (hp.cont s hs)) h.2⟩

theorem tiny_map {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E → F)} {x : Hy E} {τ k}
    (L : F →L[ℝ] G) (a : TinyJet τ k f x) :
    TinyJet τ k (fun y => L (f y)) x := by
  refine ⟨a.cd.mono (fun h => L.contDiff.contDiffAt.comp x h), ?_⟩
  ugrow [a.cd.mono (fun h => jnorm_clm_comp L h), a.tiny,
    show Ev (0 ≤ jnorm k (fun y => L (f y)) x) from .of_forall (jnorm_nonneg ..)]

structure Focus (P : Passage) (τ : Scale)
    (w : Hy (Wavelet I)) (l : Hy (X → LC I ℝ)) : Prop where
  good : P.Good
  cout (t) : t ∈ seg P → ContinuousAt P.p t
  shard : ∃ ξ c,
    Shard τ P true univ univ (castLC ∘ l) τ.K⁻¹ ξ c w
  clean (z : Hy (V 5)) : P.Here z → Cross.Clean τ w z

namespace Focus

variable {τ : Scale} {w : Hy (Wavelet I)} {K : Set X}
  {v f : Hy (X → I → ℝ)}

variable (h : Focus P τ w l)
include h

theorem focused (hc : IsCompact K) (hK : ∀ s ∈ seg P, K ∈ 𝓝 (P.x s)) :
    Ev (Focused l P τ.K⁻¹ w K) := by
  obtain ⟨_, _, p⟩ := h.shard
  have mem (z : Hy (V 5)) (g : P.Halo z) : Ev (sp z ∈ K) := by
    obtain ⟨s, hs, -, n⟩ := halo_image h.good g
    exact n.mem (hK s hs)
  have su : Ev (∀ y ∈ tsupport (w.u P τ.K⁻¹), y ∈ K) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨s, g⟩ := p.supp_u y hy
    simpa only [sp_tx] using mem _ g
  have sq : Ev (∀ t ∈ seg P, ∀ y, sliceQ w τ.K⁻¹ t y ≠ 0 → y ∈ K) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have g := p.supp _ (here_tx ht y) (hy.mono fun h => subset_tsupport _ fun e =>
      h (by rw [sliceQ, Wavelet.q, e, smul_zero]))
    simpa only [sp_tx] using mem _ g
  have cq : Ev (∀ t ∈ seg P, ∀ y, ContinuousAt (w.q τ.K⁻¹) (tx t y)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ev_forall.mpr fun y =>
      (p.jet_q 0 trivial _ (here_tx ht y)).cd.mono fun g => g.continuousAt
  have cu : Ev (∀ y, ContDiffAt ℝ 2 (w.u P τ.K⁻¹) y) :=
    ev_forall.mpr fun y => (p.jet_u 0 trivial y).cd
  have ce : Ev (∀ y, ContinuousAt (w.err P true (castLC ∘ l) τ.K⁻¹) y) :=
    ev_forall.mpr fun y =>
      (p.error 0 trivial y (.of_forall trivial)).cd.mono fun g => g.continuousAt
  filter_upwards [su, sq, cq, cu, ce] with _ su sq cq cu ce
  exact ⟨h.good.pos, fun t ht => closure_minimal (sq t ht) hc.isClosed,
    cq, su, contDiff_iff_contDiffAt.mpr cu, continuous_iff_continuousAt.mpr ce⟩

theorem slice_rapid {s} (hs : s ∈ seg P) {t : Hy ℝ}
    (ht : Ev (t ∈ seg P)) (nt : Near (𝓝 s) t)
    (hsmooth : HSm v (P.x s)) (hv : PClean v (P.x s) (dotDual (P.p s))) :
    Rapid τ (act v (sliceQ w τ.K⁻¹ t)) := by
  obtain ⟨_, _, p⟩ := h.shard
  let a : Hy (X → (I → ℝ) →L[ℝ] ℂ) := fun y => dotC (w.r (tx t y))
  let ψ : Hy (X → ℝ) := fun y => w.φ (tx t y)
  have e [UIdx] : dotC ∘ sliceQ w τ.K⁻¹ t = modu τ.K ψ a := by
    funext y
    rw [Function.comp_apply, sliceQ, Wavelet.q, inv_inv, dotC_smul, modu]
    rfl
  simp only [act, e]
  refine rapid_raw τ hsmooth hv (fun y hy => ?_)
  let z : Hy (V 5) := tx t y
  have hz : P.Here z := here_tx ht y
  have dz : Ev (z ∈ tsupport w.r) := by
    filter_upwards [hy] with _ hy
    by_contra g
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
    have c : ContinuousAt (tx t) y := continuousAt_const.tx continuousAt_id
    exact (c.eventually (notMem_tsupport_iff_eventuallyEq.mp g)).mono fun _ h =>
      (congrArg dotC h).trans (map_zero _)
  have ny : Near (𝓝 (P.x s)) y := by
    refine near_step (nt.map (h.good.cont s hs)) ?_
    simpa only [Passage.dist, z, tx_zero, sp_tx] using (p.supp z hz dz).2
  have jt : AllJetAt τ.sub 1 (tx t) y :=
    ((AllJetAt.const (τ.sub.of_bound (bound_near nt.norm))).prodMk
      ((CB.ident _).jet ny)).map (txCLE 4).toContinuousLinearMap
  have j := (h.clean z hz).φ dz
  refine ⟨ny, (jt.comp_left (h.clean z hz).r).map dotC, jt.comp_left j, ?_⟩
  have n : Near (𝓝 (P.p s)) (cov w.φ z) := by
    refine near_step (nt.map (h.cout s hs)) ?_
    simpa only [z, tx_zero] using p.tracks z hz dz
  refine (n.map dotDual.continuous.continuousAt).congr ?_
  filter_upwards [(j 1).cd] with _ hj
  refine ContinuousLinearMap.ext fun v => ?_
  change cov w.φ z ⬝ᵥ v = _
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (v i • ·) (pd_tx_right (hj.differentiableAt (by simp)) i).symm

theorem source_rapid (hc : IsCompact K) (hK : ∀ s ∈ seg P, K ∈ 𝓝 (P.x s))
    (hf : ∀ x ∈ K, HSm f x)
    (g : ∀ s ∈ seg P, PClean f (P.x s) (dotDual (P.p s))) :
    Rapid τ (act f (w.u P τ.K⁻¹)) := by
  let F : Hy (ℝ → ℂ) := fun t => act f (sliceQ w τ.K⁻¹ t)
  have eq : Ev (act f (w.u P τ.K⁻¹) =
      (-Complex.I * (P.σ : ℂ) * ((τ.K⁻¹ : ℝ) : ℂ)) • ∫ t in seg P, F t) := by
    filter_upwards [h.focused hc hK, HSm.compact hc hf] with _ p hf using p.fubini hc hf
  refine .of_eq eq (Rapid.smul ?_ ?_)
  · obtain ⟨t, b⟩ := peak_integral (μ := volume.restrict (seg P)) (fun _ => zero_lt_one)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) ((seg P).indicator F)
    simp only [setIntegral_indicator measurableSet_Icc, inter_self, one_mul] at b
    have r : Rapid τ ((seg P).indicator F t) := by
      by_cases ht : Ev (t ∈ seg P)
      · obtain ⟨s, hs, nt⟩ := isCompact_Icc.exists_near ht
        exact .of_eq (ht.mono fun h => indicator_of_mem h _)
          (h.slice_rapid hs ht nt (hf _ (mem_of_mem_nhds (hK s hs))) (g s hs))
      · exact .of_eq ((ev_not.mpr ht).mono fun h => indicator_of_notMem h _) .zero
    exact Rapid.of_bound r (τ.poly.of_bound b)
  · simp only [norm_mul, Complex.norm_real]
    ugrow [τ.K_poly.2]

theorem launch (hc : IsCompact K) (hK : ∀ s ∈ seg P, K ∈ 𝓝 (P.x s))
    (hl : ∀ x ∈ K, HSm l x)
    (hs : Ev (∀ x, Sm v x))
    (hv : ∀ x ∈ K, DB .base v x 1)
    (hf : ∀ x ∈ K, HSm f x)
    (he : ∀ x ∈ K, lapp l v ≈ᵈ[τ.poly, x] f)
    (g : ∀ s ∈ seg P, PClean f (P.x s) (dotDual (P.p s)))
    (endpt : PClean v (P.x P.H) (dotDual (P.p P.H))) :
    Rapid τ (act v (sliceQ w τ.K⁻¹ 0)) := by
  have F := h.focused hc hK
  have eq : Ev (act v (sliceQ w τ.K⁻¹ 0) =
      act v (sliceQ w τ.K⁻¹ P.H) - act v (w.err P true (castLC ∘ l) τ.K⁻¹)
      - (act (lapp l v - f) (w.u P τ.K⁻¹) + act f (w.u P τ.K⁻¹))) := by
    filter_upwards [F, hs, HSm.compact hc hl, HSm.compact hc hf] with _ p hs hl hf using
      p.identity hc hs hl hf
  obtain ⟨_, _, p⟩ := h.shard
  have vs x : HSm v x := ⟨univ, univ_mem, hs.mono (fun h x _ => h x)⟩
  have hm := right_mem_Icc.mpr h.good.pos.le
  refine Rapid.of_eq eq ?_
  simp only [sub_eq_add_neg]
  refine ((h.slice_rapid hm (.of_forall hm) (.const _) (vs _) endpt).add
    (Rapid.neg ?_)).add (Rapid.neg (Rapid.add ?_ (h.source_rapid hc hK hf g)))
  · refine rough_tiny hc (F.mono fun h => (tsupport_comp_subset (map_zero dotC) _).trans
      h.err_support) (fun x _ => vs x) hv (fun k y => ?_)
    have a := p.error k trivial y (.of_forall trivial)
    exact tiny_map dotC a
  · simp only [← sub_eq_add_neg]
    refine rough_dnear hc (F.mono fun h => (tsupport_comp_subset (map_zero dotC) _).trans
      h.suppU) ?_ he (fun y => ?_)
    · intro x hx
      obtain ⟨s, s₁, s₂⟩ := hl x hx
      obtain ⟨t, t₁, t₂⟩ := hf x hx
      refine ⟨_, inter_mem s₁ t₁, ?_⟩
      filter_upwards [hs, s₂, t₂] with _ hs a b y hy using
        ((a y hy.1).lapp (hs y)).sub (b y hy.2)
    · exact AllJetAt.map dotC
        (fun k => (p.jet_u k trivial y).of_le (.of_forall (Nat.le_add_right _ _)))

end Focus

/-! ## A flat step

Apply this method to independently mollified field and source. Use a
plane phase at launch. Flat (ordinary) crossing construction.
Then chain along the trajectory.
-/

variable {A : HJ.Principal}

theorem launch_plane {η : Hy (X →L[ℝ] ℝ)} {p} (h : Near (𝓝 (dotDual p)) η) :
    HJ.Launch 0 x p η := by
  have grad : HJ.grad (dotDual p) = fun _ => p := by
    rw [show HJ.grad = grad from rfl, grad_dual, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨⟨dotDual p, (tendsCAt_const h).clm_apply tendsCAt_id, congrFun grad x,
    by rw [grad]; simp⟩, fun y hy => ?_⟩
  exact (cb_clm x (Budget.base.of_bound (bound_near h.norm))).jet (near_norm.mpr hy)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.HaloTest.kick {c : Hy (X → I → ℂ)} (hc : HaloTest c x) (b : Budget) :
    Kick b x c where
  supp _ hy := near_norm.mp (hc.near_of_mem hy)
  jets y := ((hc.btest univ_mem).sjet y).jet.mono_budget (Budget.base_le b)

theorem mid_inv (τ : Scale) : Mid τ τ.K⁻¹ where
  pos := τ.K_pos.mono fun p => inv_pos.mpr p
  small := by ugrow [τ.K_sub]
  lower := by ugrow [τ.K_poly, τ.K_pos]

theorem matched_jets (hp : P.Good) (hw : ∀ t ∈ seg P, WaveAt A l u (P.x t) (P.p t))
    (z : Hy (V 5)) (hz : P.Halo z) :
    AllJetAt .base 1 (castLC ∘ l) (sp z) ∧ Ev (∀ᶠ y in 𝓝 (sp z), (l y).a.IsSymm) := by
  obtain ⟨s, hs, -, n⟩ := halo_image hp hz
  refine ⟨((hw s hs).cb.clm castLC).jet n, ?_⟩
  obtain ⟨i, hi, S, hS, h⟩ := mem_prod_iff.mp ((hw s hs).matches_a.self_of_nhds).2
  filter_upwards [hi, n.ev (eventually_eventually_nhds.mpr hS)] with j hj hy
  exact hy.mono fun y h' => @h (j,y) ⟨hj, h'⟩

theorem cb_modu_plane {η : Hy (X →L[ℝ] ℝ)} {a : Hy (X → (I → ℝ) →L[ℝ] ℂ)}
    (ha : HaloTest a x) (hn : ‖η‖ ≲ 1) (τ : Scale) (y) :
    CB τ.poly (modu τ.K η a) y 1 := by
  have h := ((ha.cb y).mono_budget (Budget.base_le τ.poly)).modulate
    (cb_clm y (r := 1) (L := τ.K • η) (by simp only [norm_smul]; ugrow [τ.K_poly.1, hn]))
  unfold modu at *
  simpa only [smul_apply, smul_eq_mul, wave_mul, one_mul] using h

theorem step [Crossing] (hp : P.Good)
    (cout : ∀ t ∈ seg P, ContinuousAt P.p t)
    (hw : ∀ t ∈ seg P, WaveAt A l u (P.x t) (P.p t))
    (hr : HJ.Ready 0 (fun _ y => (l y).a) P (HJ.flatWindow P))
    (endpt : PClean u (P.x P.H) (dotDual (P.p P.H))) :
    PClean u (P.x 0) (dotDual (P.p 0)) := by
  have m := left_mem_Icc.mpr hp.pos.le
  refine PClean.of_modulated (hw 0 m).db (hw 0 m).source.ne (fun τ η hn a ha => ?_)
  obtain ⟨L, hL⟩ := undotC (I := I)
  have kick := (ha.clm L).kick τ.sub
  obtain ⟨w, p, cl⟩ := Crossing.simple true (mid_inv τ) kick hp
    (show Ordinary P (HJ.flatWindow P) from ⟨rfl,rfl,rfl,rfl,rfl⟩)
    (matched_jets hp hw) (hr η (launch_plane hn) _ _ kick)
  have h : Focus P τ w l := ⟨hp, cout, ⟨_, _, p⟩, cl⟩
  have eq : Ev (dotC ∘ sliceQ w τ.K⁻¹ 0 = modu τ.K η a) := by
    filter_upwards [p.launch] with _ e
    funext y
    rw [Function.comp_apply, sliceQ, e, start, inv_inv, dotC_smul, hL]
    rfl
  let S := {y | CB .base l y 1 ∧ DB .base u y 1 ∧ DB .base (lapp l u) y 1}
  obtain ⟨K, hc, hK, hs⟩ : ∃ K, IsCompact K ∧ (∀ s ∈ seg P, K ∈ 𝓝 (P.x s)) ∧ K ⊆ S := by
    obtain ⟨χ, hχ, e⟩ := exists_cutoff
      (isCompact_Icc.image_of_continuousOn fun t ht => (hp.cont t ht).continuousWithinAt)
      (s := S) (by
        rintro _ ⟨t, ht, rfl⟩
        exact (hw t ht).cb.eventually.and
          ((hw t ht).db.eventually.and (hw t ht).source.db.eventually))
    exact ⟨_, hχ.compact, fun t ht => (e _ ⟨t, ht, rfl⟩).mono fun _ g =>
      subset_tsupport _ (fun h => one_ne_zero (g.symm.trans h)), hχ.support⟩
  obtain ⟨i, hi, hwid⟩ := exists_late_moll τ.poly
  have close y hy := (hs (a := y) hy).2.1.moll_dnear hi hwid
  have r := h.launch hc hK (fun _ hy => (hs hy).1.hsm)
    (.of_forall fun _ => ?_) (fun _ hy => (hs hy).2.1.moll_sample hi)
    (fun _ _ => hsm_moll i)
    (fun y hy => ((close y hy).lapp (hs hy).2.1.hweak.reps
      ((hs hy).1.mono_budget (Budget.base_le _))).trans ((hs hy).2.2.moll_dnear hi hwid).symm)
    (fun t ht => (hw t ht).source.moll_sample hi) (endpt.moll_sample hi)
  · have t : Ev (Test (modu τ.K η a) K) :=
      (ha.support K (hK 0 m)).mono fun g =>
        g.modulate _ (fun _ _ => Eventually.of_forall fun _ => η.contDiff.contDiffAt)
    have d := DNear.pair_tiny hc close (fun _ hy => (hs hy).2.1.hweak) t (fun _ hy k =>
      ((CB.sjet_compact hc (fun y _ => cb_modu_plane ha (bound_near hn.norm) τ y) hy).jet k).bound)
    simp only [pair_const] at d
    refine .of_eq ?_ (r.add (Rapid.neg d))
    filter_upwards [eq] with _ e
    rw [act, e, neg_sub, add_sub_cancel]
  · let : RIdx := i
    exact Eventually.of_forall fun _ => (cd_moll u).contDiffAt

theorem local_global {E : Type} [TopologicalSpace E] {S : Set E} {p : E → Prop} {a b : E}
    (hs : IsPreconnected S) (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → (p x ↔ p y))
    (ha : a ∈ S) (hb : b ∈ S) (pa : p a) : p b := by
  let U := {x | ∀ᶠ y in 𝓝 x, y ∈ S → p y}
  let V := {x | ∀ᶠ y in 𝓝 x, y ∈ S → ¬ p y}
  have u x hx (px : p x) : x ∈ U := (h x hx).mono fun _ g hy => (g hy).mp px
  have v x hx (px : ¬p x) : x ∈ V := (h x hx).mono fun _ g hy => mt (g hy).mpr px
  by_contra np
  obtain ⟨x, hx, i, j⟩ := hs U V
    (isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx)
    (isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx)
    (fun x hx => (em (p x)).imp (u x hx) (v x hx))
    ⟨a, ha, u a ha pa⟩ ⟨b, hb, v b hb np⟩
  exact Filter.Eventually.self_of_nhds j hx (Filter.Eventually.self_of_nhds i hx)

theorem unit_step {a b : ℝ} :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ a + d * dist a b = b ∧
      ∀ r ∈ Icc 0 (dist a b), a + d * r ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨1, .inl rfl, by rw [one_mul, add_sub_cancel], fun r hr => ?_⟩
    rw [one_mul]
    exact ⟨le_add_of_nonneg_right hr.1, add_comm r a ▸ le_sub_iff_add_le.mp hr.2⟩
  · rw [uIcc_of_ge h, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨-1, .inr rfl, by rw [neg_one_mul, neg_sub, add_sub_cancel], fun r hr => ?_⟩
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact ⟨le_sub_comm.mp hr.2, sub_le_self _ hr.1⟩

theorem propagate_aux [Crossing] [HJ.FlatAPI]
    {x p : ℝ → X} {s : Set ℝ} {σ t t' : ℝ}
    (h : PClean u (x t) (dotDual (p t))) (hs : IsPreconnected s)
    (ht : t ∈ s) (ht' : t' ∈ s) (hσ : σ = 1 ∨ σ = -1)
    (htraj : HJ.Trajectory A σ x p s)
    (hw : ∀ r ∈ s, WaveAt A l u (x r) (p r)) :
    PClean u (x t') (dotDual (p t')) := by
  let C t := PClean u (x t) (dotDual (p t))
  refine local_global (p := C) hs ?_ ht ht' h
  intro r hr
  obtain ⟨δ, hδ, flat⟩ := HJ.FlatAPI.flat (hw r hr).matches_a (p r) 0
  have go (a b) (ha : a ∈ s) (hb : b ∈ s) (hd : dist a b ≤ δ)
      (hx : dist (x a) (x r) < δ) (hp : dist (p a) (p r) < δ)
      (cb : C b) : C a := by
    by_cases e : a = b
    · rwa [e]
    obtain ⟨d, sign, endp, maps⟩ := unit_step (a := a) (b := b)
    let g t := a + d * t
    let P : Passage := ⟨dist a b, d * σ, x ∘ g, p ∘ g⟩
    have m t (ht : t ∈ seg P) : g t ∈ s := hs.ordConnected.uIcc_subset ha hb (maps t ht)
    have tr : HJ.Trajectory A P.σ P.x P.p (seg P) := by
      intro t ht
      have dg : HasDerivAt g d t := by
        simpa only [mul_one] using (((hasDerivAt_id' t).const_mul d).const_add a)
      obtain ⟨dx, dp⟩ := htraj _ (m t ht)
      simp only [P, Function.comp_apply, mul_left_comm (2 : ℝ) d, ← mul_neg d, mul_smul]
      exact ⟨by simpa only [mul_smul] using dx.scomp t dg, dp.scomp t dg⟩
    have good : P.Good := by
      refine ⟨dist_pos.mpr e, ?_, fun t ht => (tr t ht).1.continuousAt⟩
      change d * σ = 1 ∨ d * σ = -1
      rcases sign with h|h <;> rcases hσ with s|s <;> simp [h, s]
    have e₀ : g 0 = a := by simp [g]
    have e₁ : g P.H = b := endp
    have w t (ht : t ∈ seg P) : WaveAt A l u (P.x t) (P.p t) := hw _ (m t ht)
    rw [← e₁] at cb
    rw [← e₀] at hx hp ⊢
    exact step good (fun t ht => (tr t ht).2.continuousAt) w
      (flat P good tr hx hp hd fun z hz => (matched_jets good w z hz).1.fst) cb
  filter_upwards [Metric.ball_mem_nhds r hδ,
    (htraj r hr).1.continuousAt.eventually (Metric.ball_mem_nhds _ hδ),
    (htraj r hr).2.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)] with y hd hx hp hy
  have d := (Metric.mem_ball.mp hd).le
  exact ⟨go y r hy hr d hx hp,
    go r y hr hy (by rwa [dist_comm]) (by simpa) (by simpa)⟩

end ShardStep

variable {A : HJ.Principal}

namespace Ell

/-! ## An elliptic estimate

Real oscillatory testing. Shared with the proof of `ContactSigns`.
-/

abbrev Projection := ℂ →L[ℝ] ℝ

def turn (L : Projection) : Projection :=
  L.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)

/-- A real oscillator. -/
def tone (L : Projection) (k z : ℝ) := L (wave k z)

section

variable {E F : Type}

def sound [SMul ℝ F] (L : Projection) (k : ℝ) (φ : E → ℝ) (a : E → F) (x : E) :=
  tone L k (φ x) • a x

theorem tone_turn (L : Projection) (k z : ℝ) :
    tone (turn (turn L)) k z = -tone L k z := by
  change L (Complex.I * (Complex.I * _)) = _
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg]
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {φ : E → ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.tone (h : Sm φ x) (L : Projection) (k : ℝ) :
    Sm (fun y => tone L k (φ y)) x :=
  (show Sm (fun y => wave k (φ y)) x from h.mono fun _ g => wave_cd k g).clm L

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Test.sound {s : Set E} {a : E → F} (h : Test a s) (hp : ∀ y ∈ s, Sm φ y)
    (L : Projection) (k : ℝ) : Test (sound L k φ a) s :=
  h.smul_left fun y hy => (hp y hy).tone L k

theorem tone_deriv (hp : Sm φ x) (L : Projection) (k : ℝ) (v : E) :
    fderiv ℝ (fun y => tone L k (φ y)) x v = (k * fderiv ℝ φ x v) * tone (turn L) k (φ x) := by
  change fderiv ℝ (L ∘ fun y => wave k (φ y)) x v = _
  have hw := (wave_sm k hp).diff
  rw [(L.hasFDerivAt.comp x hw.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_wave k hp.diff]
  refine (congrArg L ?_).trans (map_smul L (k * fderiv ℝ φ x v) (Complex.I * wave k (φ x)))
  rw [Complex.real_smul, Complex.ofReal_mul]
  ac_rfl

end

section

variable {J : Type} [Fintype J] [DecidableEq J] {φ : (J → ℝ) → ℝ} {x : J → ℝ}

theorem tone_pd (hp : Sm φ x) (L : Projection) (k : ℝ) (i) :
    pd i (fun y => tone L k (φ y)) x = (k * pd i φ x) * tone (turn L) k (φ x) :=
  tone_deriv hp L k _

theorem tone_pd₂ (hp : Sm φ x) (L : Projection) (k : ℝ) (i j) :
    pd i (pd j (fun y => tone L k (φ y))) x =
      k * pd i (pd j φ) x * tone (turn L) k (φ x) +
      (k * pd j φ x) * (k * pd i φ x * -tone L k (φ x)) := by
  have e : pd j (fun y => tone L k (φ y)) =ᶠ[𝓝 x]
      fun y => (k * pd j φ y) * tone (turn L) k (φ y) :=
    hp.eventually.mono fun _ g => tone_pd g ..
  rw [(e.pd i).self_of_nhds, pd_fun_mul ((hp.pd j).diff.const_mul k)
    (hp.tone _ _).diff, pd_const_mul, tone_pd hp, tone_turn]

end

section

variable {l : X → LC I ℝ} {φ : X → ℝ} {a : X → I → ℝ}

omit [Fintype I] in
def psym (l : X → LC I ℝ) (φ : X → ℝ) (x : X) :=
  grad φ x ⬝ᵥ ((l x).a *ᵥ grad φ x)

def lcomm (l : X → LC I ℝ) (φ : X → ℝ) (a : X → I → ℝ) :=
  lapp l (fun y => φ y • a y) - fun y => φ y • lapp l a y

omit [Fintype I] in
def pureHess (p : X) (v : I → ℝ) : Jet2 (I → ℝ) :=
  (0, fun i j => -(p i * p j) • v)

theorem pureHess_apply (l : LC I ℝ) (p : X) (v : I → ℝ) :
    l.resid (pureHess p v) = (p ⬝ᵥ (l.a *ᵥ p)) • v := by
  simp only [LC.resid, LC.lower, pureHess, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero, boxJet]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_smul,
    smul_smul, smul_neg, neg_smul, Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [mul_left_comm]

theorem jet_sound (hp : Sm φ x) (ha : Sm a x) (L : Projection) (k : ℝ) :
    j2 (sound L k φ a) x =
      tone L k (φ x) • j2 a x +
      k • tone (turn L) k (φ x) • (j2 (fun y => φ y • a y) x - φ x • j2 a x) +
      (k*k) • tone L k (φ x) • pureHess (grad φ x) (a x) := by
  unfold sound
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · simp [pureHess, j2, j1]
  · simp only [pureHess, j2, j1, grad, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      pd_fun_smul (hp.tone _ _).diff ha.diff, pd_fun_smul hp.diff ha.diff, tone_pd hp,
      smul_zero, add_zero, add_sub_cancel_right, smul_smul]
    rw [add_comm, mul_right_comm]
  · simp only [pureHess, j2, hess, grad, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, pd2_smul (hp.tone _ _) ha, pd2_smul hp ha,
      tone_pd₂ hp, tone_pd hp]
    rw [← add_assoc _ _ (φ x • _), add_sub_cancel_right]
    rw [add_smul]
    simp only [smul_add, smul_smul, mul_neg]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    abel

theorem lapp_sound (hp : Sm φ x) (ha : Sm a x) (L : Projection) (k : ℝ) :
    lapp l (sound L k φ a) x =
      sound L k φ (lapp l a) x +
      k • sound (turn L) k φ (lcomm l φ a) x +
      (k*k) • sound L k φ (fun y => psym l φ y • a y) x := by
  let M := lappL (l x)
  change M _ = _
  rw [jet_sound hp ha, map_add, map_add, map_smul, map_smul, map_smul, map_sub,
    map_smul, map_smul, map_smul,
    show M (pureHess (grad φ x) (a x)) = psym l φ x • a x from pureHess_apply ..]
  rfl

def back (l : X → LC I ℝ) (φ : X → ℝ) (a : X → I → ℝ) : X → I → ℝ :=
  fun y => (psym l φ y)⁻¹ • a y

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Test.back {s} (ha : Test a s)
    (hi : ∀ y ∈ s, Sm (fun y => (psym l φ y)⁻¹) y) :
    Test (back l φ a) s :=
  ha.smul_left hi

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Test.lcomm {s} (ha : Test a s) (hl : ∀ y ∈ s, Sm l y)
    (hp : ∀ y ∈ s, Sm φ y) :
    Test (lcomm l φ a) s :=
  ((ha.smul_left hp).lapp hl).sub ((ha.lapp hl).smul_left hp)

theorem test_sound {F : (X → I → ℝ) → ℝ} {s}
    (hF : ContinuousTest F s)
    (hl : ∀ y ∈ s, Sm l y)
    (hp : ∀ y ∈ s, Sm φ y)
    (hi : ∀ y ∈ s, Sm (fun y => (psym l φ y)⁻¹) y)
    (he : ∀ y ∈ s, psym l φ y ≠ 0)
    (ha : Test a s)
    (L : Projection) (k : ℝ) :
    let b := back l φ a
    F (lapp l (sound L k φ b)) =
      F (sound L k φ (lapp l b)) +
      k * F (sound (turn L) k φ (lcomm l φ b)) +
      (k*k) * F (sound L k φ a) := by
  intro b
  have hb : Test b s := ha.back hi
  have h₀ := (hb.sound hp L k).lapp hl
  have h₁ := (hb.lapp hl).sound hp L k
  have h₂ := (hb.lcomm hl hp).sound hp (turn L) k
  have h₃ := ha.sound hp L k
  change F _ = _ + k • _ + (k*k) • _
  rw [← hF.smul h₂, ← hF.smul h₃,
    ← hF.add h₁ (h₂.const_smul k)]
  rw [← hF.add (h₁.add (h₂.const_smul k)) (h₃.const_smul _)]
  refine congrArg F (funext fun x => ?_)
  by_cases hx : x ∈ s
  · rw [lapp_sound (hp x hx) hb.sm]
    have eq : psym l φ x • b x = a x := smul_inv_smul₀ (he x hx) _
    simp only [Pi.add_apply, Pi.smul_apply, sound, eq]
  · have zero {a : X → I → ℝ} (h : Test a s) : a x = 0 :=
      image_eq_zero_of_notMem_tsupport fun g => hx (h.support g)
    exact (zero h₀).trans (zero ((h₁.add (h₂.const_smul k)).add (h₃.const_smul _))).symm

end

end Ell

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {r : Hy ℝ}

theorem CB.pi {x : E} {f : Hy (E → I → F)}
    (h : ∀ i, CB b (fun y => f y i) x r) :
    CB b f x r := by
  classical
  have g : CB b (fun y => ∑ i, Pi.single i (f y i)) x r :=
    CB.sum fun i _ => (h i).clm (.single _ (fun _ => F) i)
  simpa only [Finset.univ_sum_single] using g

theorem CB.pd [DecidableEq I] {f : Hy ((I → ℝ) → F)} {x : I → ℝ}
    (h : CB b f x r) (i : I) : CB b (pd i f) x r :=
  h.fderiv.clm (ContinuousLinearMap.apply ℝ F _)

theorem CB.j2 {f : Hy (X → F)} (h : CB b f x r) : CB b (j2 f) x r :=
  (h.prodMk (.pi h.pd)).prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)

theorem CB.lapp {a : Hy (X → I → ℝ)} (h : CB b l x 1) (g : CB b a x r) :
    CB b (lapp l a) x r := by
  exact ((h.clm lappL).clm_apply g.j2).one_mul

theorem CB.ladj (h : CB b l x r) : CB b (ladj l) x r := by
  classical
  have ha : CB b (fun y => (l y).a) x r := h.clm (.fst ..)
  have he i j : CB b (fun y => (l y).a i j) x r :=
    ha.clm (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  let T : Matrix I I ℝ →L[ℝ] Matrix I I ℝ :=
    (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hbc := h.clm (.snd ..)
  have hb i : CB b (fun y => ((l y).b i)ᵀ) x r :=
    ((hbc.clm (.fst ..)).clm (.proj i)).clm T
  have hc : CB b (fun y => (l y).cᵀ) x r :=
    (hbc.clm (.snd ..)).clm T
  let tr := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix I I ℝ)
  exact ha.prodMk (.prodMk (.pi fun i =>
    ((CB.sum (s := Finset.univ) fun j _ => ((he i j).pd j).add ((he j i).pd j)).clm tr).sub (hb i))
    ((((CB.sum (s := Finset.univ) fun i _ =>
      CB.sum (s := Finset.univ) fun j _ => ((he i j).pd j).pd i).clm tr).sub
      (.sum (s := Finset.univ) fun i _ => (hb i).pd i)).add hc))

end

namespace Ell

variable {K : Set X} {S : Hy (Set X)} {a : Hy (X → I → ℝ)}
    {φ : Hy (X → ℝ)}

/-- Bounded amplitude supported in a compact set and an extra set S (perhaps shrinking). -/
structure Amp (S : Hy (Set X)) (K : Set X) (a : Hy (X → I → ℝ)) : Prop where
  test : Ev (Test a (S ∩ K))
  cb : ∀ x ∈ K, CB .base a x 1

theorem Amp.smul (ha : Amp S K a) (hc : IsCompact K)
    (hp : ∀ x ∈ K, CB .base φ x 1) :
    Amp S K (fun y => φ y • a y) := by
  refine ⟨?_, fun x hx => ((hp x hx).smul (ha.cb x hx)).one_mul⟩
  filter_upwards [ha.test, HSm.compact hc (fun x hx => (hp x hx).hsm)] with _ ha hp
  exact ha.smul_left fun y hy => hp y hy.2

theorem Amp.lapp (ha : Amp S K a) (hc : IsCompact K)
    (hl : ∀ x ∈ K, CB .base l x 1) :
    Amp S K (lapp l a) := by
  refine ⟨?_, fun x hx => (hl x hx).lapp (ha.cb x hx)⟩
  filter_upwards [ha.test, HSm.compact hc (fun x hx => (hl x hx).hsm)] with _ ha hl
  exact ha.lapp fun y hy => hl y hy.2

theorem Amp.on_k (ha : Amp S K a) : Ev (Test a K) :=
  ha.test.mono fun h => h.mono inter_subset_right

theorem Amp.sub {d : Hy (X → I → ℝ)} (ha : Amp S K a) (hd : Amp S K d) : Amp S K (a-d) :=
  ⟨(ha.test.and hd.test).mono fun p => p.1.sub p.2,
    fun x hx => (ha.cb x hx).sub (hd.cb x hx)⟩

/-- A bounded functional on tests. A phase, wave operator, and
reciprocal principal symbol, all with smooth base bounds. -/
structure EllTest (K : Set X) (l : Hy (X → LC I ℝ)) (φ : Hy (X → ℝ))
    (F : Hy ((X → I → ℝ) → ℝ)) : Prop where
  compact : IsCompact K
  coeff : ∀ x ∈ K, CB .base l x 1
  phase : ∀ x ∈ K, CB .base φ x 1
  inv : ∀ x ∈ K, CB .base (fun y => (psym l φ y)⁻¹) x 1
  ell : Ev (∀ x ∈ K, psym l φ x ≠ 0)
  smooth : Ev (ContinuousTest F K)
  bound : ∃ k, ∃ C : Hy ℝ, C ≲[Budget.base] 1 ∧ Ev (TestBound F K k C)

namespace EllTest

variable {F : Hy ((X → I → ℝ) → ℝ)} (h : EllTest K l φ F) {τ : Scale}
include h

theorem amp_comm (ha : Amp S K a) : Amp S K (lcomm l φ a) :=
  ((ha.smul h.compact h.phase).lapp h.compact h.coeff).sub
    ((ha.lapp h.compact h.coeff).smul h.compact h.phase)

theorem amp_back (ha : Amp S K a) : Amp S K (back l φ a) :=
  ha.smul h.compact h.inv

theorem identity (ha : Amp S K a) (L : Projection) (k : Hy ℝ) :
    Ev (let b := back l φ a
        F (lapp l (sound L k φ b)) =
          F (sound L k φ (lapp l b)) +
          k * F (sound (turn L) k φ (lcomm l φ b)) +
          (k*k) * F (sound L k φ a)) := by
  filter_upwards [h.smooth, HSm.compact h.compact (fun x hx => (h.coeff x hx).hsm),
    HSm.compact h.compact (fun x hx => (h.phase x hx).hsm),
    HSm.compact h.compact (fun x hx => (h.inv x hx).hsm),
    h.ell, ha.on_k] with _ hf hl hp hi he ha using test_sound hf hl hp hi he ha L k

/-- Polynomial bound, exponent independent of amplitude. -/
theorem rough {R : Hy ℝ} (hR : 1 ≲[τ.poly] R) :
    ∃ n : ℕ, ∀ {a : Hy (X → I → ℝ)}, Amp S K a → ∀ L,
      F (sound L τ.K φ a) ≲ τ.K ^ n * R := by
  obtain ⟨k, C, hC, hb⟩ := h.bound
  have cw x (hx : x ∈ K) : CB τ.poly (fun y => wave τ.K (φ y)) x 1 := by
    have c := ((CB.const (c := τ.K) (r := 1) (by ugrow [τ.K_poly])).smul
      ((h.phase x hx).mono_budget (Budget.base_le τ.poly))).one_mul.waving
    simpa only [smul_eq_mul, wave_mul, one_mul] using c
  obtain ⟨d, hd, jd⟩ := CB.base_compact h.compact cw k
  obtain ⟨n, hn⟩ := τ.poly_iff.mp (hd.trans hR)
  refine ⟨n, fun {a} ha L => ?_⟩
  have t : Ev (Test (sound L τ.K φ a) K) := by
    filter_upwards [ha.on_k, HSm.compact h.compact (fun x hx => (h.phase x hx).hsm)] with
      _ ha g using ha.sound g _ _
  have g := bound_of_testBound_on hb t fun y hy =>
    (((jd y hy).map L).smul ((CB.sjet_compact h.compact ha.cb hy).jet k) (.const k)).bound
  ugrow [hn, hC, g]

/-- Gain two derivatives on a class of oscillatory tests with given phase, elliptic.
Induction from rough bound: testing with modified amplitude and using the identity
each time gains one until we reach two derivatives beyond source control. -/
theorem gain {R : Hy ℝ} (hR : 1 ≲[τ.poly] R)
    (src : ∀ {a : Hy (X → I → ℝ)}, Amp S K a → ∀ L,
      F (lapp l (sound L τ.K φ a)) ≲ τ.K * τ.K * R) :
    ∀ {a : Hy (X → I → ℝ)}, Amp S K a → ∀ L,
      F (sound L τ.K φ a) ≲ R := by
  obtain ⟨n, g⟩ := h.rough (S := S) hR
  induction n with
  | zero =>
    intro a ha L
    simpa only [pow_zero, one_mul] using g ha L
  | succ n ih =>
    refine ih (fun ha L => ?_)
    have b := h.amp_back ha
    simp only [pow_succ] at g
    have pow : 1 ≲ τ.K ^ n := by
      refine Bound.of_le (.of_forall zero_le_one) ?_
      exact ((scale_top τ).ev (eventually_ge_atTop 1)).mono fun h => one_le_pow₀ h
    have e := h.identity ha L τ.K
    dsimp only at e
    ugrow [e, g (b.lapp h.compact h.coeff) L,
      g (h.amp_comm b) (turn L), src b L, pow, τ.K_sub, τ.K_pos]

theorem gain_one
    (src : ∀ {a : Hy (X → I → ℝ)}, Amp S K a → ∀ L,
      F (lapp l (sound L τ.K φ a)) ≲ τ.K * τ.K)
    (ha : Amp S K a) (L : Projection) :
    F (sound L τ.K φ a) ≲ 1 :=
  h.gain .rfl (fun ha L => by simpa only [mul_one] using src ha L) ha L

/-- Leading term of the response. -/
theorem leading
    (src : ∀ {a : Hy (X → I → ℝ)}, Amp S K a → ∀ L,
      F (lapp l (sound L τ.K φ a)) ≲ τ.K * τ.K)
    (ha : Amp S K a) (L : Projection) :
    F (sound L τ.K φ a) -
      (τ.K * τ.K)⁻¹ * F (lapp l (sound L τ.K φ (back l φ a))) ≺ 1 := by
  have g {d : Hy (X → I → ℝ)} := h.gain_one src (a := d)
  let b := h.amp_back ha
  have eq : Ev (F (sound L τ.K φ a) -
      (τ.K * τ.K)⁻¹ * F (lapp l (sound L τ.K φ (back l φ a))) =
      - ((τ.K * τ.K)⁻¹ *
        (F (sound L τ.K φ (lapp l (back l φ a))) +
          τ.K * F (sound (turn L) τ.K φ (lcomm l φ (back l φ a)))))) := by
    filter_upwards [h.identity ha L τ.K, τ.K_pos] with _ he hp
    rw [he, mul_add, inv_mul_cancel_left₀ (mul_ne_zero hp.ne' hp.ne')]
    abel
  ugrow [eq, g (b.lapp h.compact h.coeff) L, g (h.amp_comm b) (turn L), τ.K_sub]

theorem rapid
    (src : ∀ {a : Hy (X → I → ℝ)}, Amp S K a → ∀ L,
      Rapid τ (F (lapp l (sound L τ.K φ a))))
    (ha : Amp S K a) (L : Projection) :
    Rapid τ (F (sound L τ.K φ a)) := by
  refine .of_inv fun n => ?_
  have r : 1 ≲[τ.poly] (τ.K ^ n)⁻¹ := by ugrow [τ.Kpow_poly n]
  have g := h.gain r (fun ha L => by ugrow [(src ha L).bound_inv n, τ.K_sub]) ha L
  ugrow [g]

end EllTest

/-! ## Elliptic points

Point-clean iff rapid response to real oscillatory tests with halo amplitude
and plane phase in the covector halo, given DB and nonzero covector.
Apply the gain lemma with arbitrarily high power on the source.
-/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.PClean.sound {ξ} {η : Hy (X →L[ℝ] ℝ)}
    (h : PClean u x ξ) (τ : Scale) (hn : Near (𝓝 ξ) η) (ha : HaloTest a x) (L : Projection) :
    Rapid τ (dotPair u (sound L τ.K η a)) := by
  have hd := ha.dual.post Complex.ofRealCLM
  refine Rapid.of_eq ?_ ((h.modulated τ hn hd).clm L)
  obtain ⟨s, hs, w⟩ := h.db.hweak
  filter_upwards [hd.support s hs, w] with _ hd w
  rw [dotPair_eq, ← pair_post w (hd.plane τ.K η)]
  refine congrArg (pair u) (funext fun y => ContinuousLinearMap.ext fun v => ?_)
  rw [Ell.sound, map_smul, smul_apply, ContinuousLinearMap.comp_apply,
    modu, smul_apply, ContinuousLinearMap.comp_apply, tone]
  change L _ * dotDual _ _ = L (_ * ((dotDual (a y) v : ℝ) : ℂ))
  rw [mul_comm _ ((dotDual (a y) v : ℝ) : ℂ), ← Complex.real_smul, map_smul,
    smul_eq_mul, mul_comm]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.PClean.of_sound {ξ} (hu : DB .base u x 1) (ne : ξ ≠ 0)
    (r : ∀ (τ : Scale) (η : Hy (X →L[ℝ] ℝ)), Near (𝓝 ξ) η →
      ∀ (a : Hy (X → I → ℝ)), HaloTest a x → ∀ L,
        Rapid τ (dotPair u (Ell.sound L τ.K η a))) :
    PClean u x ξ := by
  refine .of_modulated hu ne fun τ η hn a ha => ?_
  suffices ∀ L : Projection, Rapid τ (L (pair u (modu τ.K η a))) from
    .of_re_im (this Complex.reCLM) (this Complex.imCLM)
  intro L
  have h₁ := (ha.post Complex.reCLM).undual
  have h₂ := (ha.post Complex.imCLM).undual
  refine Rapid.of_eq ?_ ((r τ η hn _ h₁ L).add (r τ η hn _ h₂ (turn L)))
  obtain ⟨s, hs, w⟩ := hu.hweak
  filter_upwards [w, ha.support s hs, h₁.support s hs, h₂.support s hs] with _ w ha h₁ h₂
  have hp : ∀ y ∈ s, Sm η y := fun _ _ => Eventually.of_forall fun _ => η.contDiff.contDiffAt
  rw [dotPair_eq, dotPair_eq,
    ← pair_add w (h₁.sound hp L τ.K).dual (h₂.sound hp (turn L) τ.K).dual,
    ← pair_post w (ha.plane τ.K η)]
  refine congrArg (pair u) (funext fun y => ContinuousLinearMap.ext fun v => ?_)
  simp only [Ell.sound, map_smul, smul_apply, ContinuousLinearMap.comp_apply, modu,
    Pi.add_apply, add_apply, ContinuousLinearEquiv.apply_symm_apply, tone]
  set z := wave τ.K (η y)
  set t := a y v
  change L (z * t) = L z * t.re + L (Complex.I * z) * t.im
  rw [mul_comm (L z), mul_comm _ t.im, ← smul_eq_mul t.re, ← smul_eq_mul t.im,
    ← map_smul L, ← map_smul L, ← map_add, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, ← add_mul, Complex.re_add_im, mul_comm z]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.TestBound.preclm {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {L : (E → G) → ℝ} {k C}
    (h : TestBound L s k C) (M : F →L[ℝ] G) :
    TestBound (fun a => L (fun y => M (a y))) s k (C * ‖M‖) := by
  intro a ha r b
  rw [mul_assoc]
  exact h (ha.clm M) fun y => (jnorm_clm_comp M ha.cdAt).trans
    (mul_le_mul_of_nonneg_left (b y) (norm_nonneg _))

theorem continuousTest_dot {v : Sq (X → I → ℝ)} (h : ∀ y ∈ K, Weak v y) :
    ContinuousTest (dotPair v) K :=
  ((continuousTest_pair (fun _ => id)).preclm
    (isOpen_iff_mem_nhds.mpr fun _ hy => (show Weak v _ from hy).eventually)
    dotDual.toContinuousLinearMap).mono h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.DB.ell_test (hc : IsCompact K) (hu : ∀ x ∈ K, DB .base u x 1)
    (hl : ∀ x ∈ K, CB .base l x 1) (hp : ∀ x ∈ K, CB .base φ x 1)
    (hi : ∀ x ∈ K, CB .base (fun y => (psym l φ y)⁻¹) x 1)
    (he : Ev (∀ x ∈ K, psym l φ x ≠ 0)) :
    EllTest K l φ (dotPair u) := by
  obtain ⟨k, C, hC, g⟩ := DB.bound_compact hc hu
  exact ⟨hc, hl, hp, hi, he, (HWeak.compact hc fun x hx => (hu x hx).hweak).mono
    continuousTest_dot, k, _, by ugrow [hC], g.mono fun h => h.preclm dotDual.toContinuousLinearMap⟩

theorem quad_sm (z : X × Mat 4 4) : Sm (fun t => t.1 ⬝ᵥ (t.2 *ᵥ t.1)) z := by
  have s : Sm Prod.snd z := Eventually.of_forall fun _ => contDiffAt_snd
  have f (i) : Sm (fun t => t.1 i) z :=
    Eventually.of_forall fun _ => contDiffAt_pi.mp contDiffAt_fst _
  unfold Matrix.mulVec dotProduct
  exact Sm.sum fun i _ => (f i).smul (.sum fun j _ =>
    (s.clm (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).smul (f j))

theorem psym_sm {l : X → LC I ℝ} {φ : X → ℝ} (hl : Sm l x) (hp : Sm φ x) :
    Sm (psym l φ) x := by
  have d : Sm (grad φ) x := Sm.pi hp.pd
  have g : Sm (fun y => (l y).a) x := hl.clm (.fst ..)
  change Sm ((fun t : X × Mat 4 4 => t.1 ⬝ᵥ (t.2 *ᵥ t.1)) ∘
    fun y => (grad φ y, (l y).a)) x
  exact (quad_sm _).comp (d.prodMk g)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → ℝ}
    (h : Sm f x) (hne : f x ≠ 0) : Sm (fun y => (f y)⁻¹) x :=
  (h.and (h.cd.continuousAt.eventually_ne hne)).mono fun _ g => g.1.inv g.2

theorem symbol_cnear {η : Hy (X →L[ℝ] ℝ)} {p}
    (hw : WaveAt A l u x p) (hn : Near (𝓝 (dotDual p)) η) :
    CNear (psym (ladj l) η) (fun y => p ⬝ᵥ (A y *ᵥ p)) x := by
  have ca : CNear (fun y => (l y).a) A x := by
    refine .of_pointwise (hw.cb.clm (.fst ..)) (hw.matches_a.mono fun y h => ?_)
    exact h.1.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  have d : Near (𝓝 p) (dotDual.symm η) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      hn.map dotDual.symm.continuous.continuousAt
  unfold psym
  simp only [grad_dual, ladj_a]
  exact (quad_sm _).cnear.comp ((CNear.const d).prodMk ca)

theorem Amp.halo (ha : Amp S K a) (hx : x ∈ K)
    (hs : ∀ y : Hy X, Ev (y ∈ S) → Near (𝓝 x) y) : HaloTest a x :=
  .of_supp (ha.cb x hx) fun y hy => hs y ((ha.test.and hy).mono
    fun h => (h.1.support (subset_tsupport _ h.2)).1)

theorem elliptic_aux {p}
    (hw : WaveAt A l u x p) (he : p ⬝ᵥ (A x *ᵥ p) ≠ 0) :
    PClean u x (dotDual p) := by
  refine .of_sound hw.db hw.source.ne (fun τ η hn a ha L => ?_)
  have cs := symbol_cnear hw hn
  obtain ⟨i, hi, V, hV, ne⟩ := mem_prod_iff.mp
    (cs.tends.tendsto.eventually (eventually_ne_nhds he))
  have ci := (CNear.comp (f₀ := fun y => p ⬝ᵥ (A y *ᵥ p))
    (x := x) (g := fun z => z⁻¹) (g₀ := fun z => z⁻¹)
    (Sm.cnear (Sm.inv (f := id) (Eventually.of_forall fun _ => contDiffAt_id) he)) cs).cb
  obtain ⟨K, ⟨k, hc⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp
    (inter_mem hV (hw.db.eventually.and (hw.cb.eventually.and ci.eventually)))
  have db y (hy : y ∈ K) := (sub hy).2.1
  have cl y (hy : y ∈ K) := (sub hy).2.2.1
  have t : EllTest K (ladj l) η (dotPair u) :=
    DB.ell_test hc db (fun y hy => (cl y hy).ladj) (fun _ _ => (cnear_clm hn).cb)
      (fun _ hy => (sub hy).2.2.2) (by
        filter_upwards [hi] with j hj y hy using @ne (j,y) ⟨hj, (sub hy).1⟩)
  have amp : Amp (tsupport a) K a :=
    ⟨(ha.support K k).mono fun h => h.tsupp.mono fun _ e => ⟨e, h.support e⟩, fun y _ => ha.cb y⟩
  refine t.rapid ?_ amp L
  intro d hd M
  refine Rapid.of_eq ?_ (hw.source.sound τ hn
    (hd.halo (mem_of_mem_nhds k) (fun _ => ha.near_of_mem)) M)
  filter_upwards [HWeak.compact hc (fun y hy => (db y hy).hweak),
    HSm.compact hc (fun y hy => (cl y hy).hsm), hd.on_k] with _ w c hd
  exact (dotPair_lapp c (fun y hy => (w y hy).reps)
    (hd.sound (fun _ _ => Eventually.of_forall fun _ => η.contDiff.contDiffAt) _ _)).symm

end Ell

theorem propagation_thm [HJ.FlatAPI] [Crossing] : Propagation where
  elliptic := Ell.elliptic_aux
  propagate := ShardStep.propagate_aux

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Distr.propagation_thm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
