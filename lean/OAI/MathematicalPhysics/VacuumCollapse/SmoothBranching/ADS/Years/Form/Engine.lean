module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootProofFormPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# A product engine for the nonlinear action estimates

Several bounds with the same structure will be needed; we set up
a predicate `Good` in three regimes (conormal estimates, locality,
bandwidth). We show its stability on forming the product
`x ⋅ A(y)`, and in the adjoint direction in the y slot, with two
conormal derivatives to spend. Here `A` is a smooth extraction operator
of order −1 (we'll be applying this to the connection row).

From this we make tools for bounding multilinear forms via their
Riesz vectors in a test slot. The engine includes proofs of both
the physical formulas (identity with the original integrals) and
the estimates on retained slots. We deduce estimates on the raw
force, and the corresponding part of the motif estimates
(`RawMotifAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Form

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open RM Ultra Micro Leak MeasureTheory
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section

variable [Request] [Design] [Scene]
  {I J : Type} {k : ℕ} {f g : Bool} {a b : Hy ℝ}

abbrev SField := CField Unit

/-- Form the product with a scalar slot. -/
def prodOp [Period] (x : SField) (A : COp I Unit) : COp I Unit :=
  mulY () x ⊚ A

structure Extraction (A : Hy (COp I Unit)) : Prop where
  smooth : Smooth .base 1 (-1) A
  deep : Deep A

/-- For bandwidth we use a product estimate in that regime. -/
structure Pass (l p : Hy ℝ) : Prop where
  prod {I : Type} [Fintype I] {A : Hy (COp I Unit)} {x : Hy SField} {y : Hy (CField I)}
    (hx : Bw l p x) (hA : Smooth .base 1 (-1) A) (hy : Bw l p y) :
    Bw l p (prodOp x A y)
  adj {I : Type} [Fintype I] {A : Hy (COp I Unit)} {x y : Hy SField}
    (hx : Bw l p x) (hA : Smooth .base 1 (-1) A) (hy : Bw l p y) :
    Bw l p ((prodOp x A)† y)

/-! ## Estimate predicate -/

inductive Regime
| cost (β : Budget)
| locality (i : HPane)
| band (l p : Hy ℝ) (h : Axes l p) (pass : Pass l p)

/-- Good estimates with k derivatives, flag f and cost a.
Flag `true` marks a field negligible at our chosen galaxy
(for locality). -/
def Good (r : Regime) (k : ℕ) (f : Bool) (a : Hy ℝ) (x : Hy (CField I)) : Prop :=
  match r with
  | .cost β => MotifOver k β a x
  | .locality i => Motif k x ∧ (f = true → Agree x 0 i)
  | .band l p _ _ => Bw l p x

variable {r : Regime}

namespace Good
variable {x y : Hy (CField I)}

theorem lower (hx : Good r k f a x) {j} (h : j ≤ k) : Good r j f a x := by
  cases r <;> simp only [Good] at *
  · exact hx.lower h
  · exact ⟨hx.1.lower h, hx.2⟩
  · exact hx

theorem conorm (hx : Good r k f a x) : Conorm x := by
  cases r <;> simp only [Good] at *
  · exact hx.conorm
  · exact hx.1.conorm
  · exact hx.conorm

variable [GalaxyAPI]

theorem congr (hx : Good r k f a x) (h : Ev (x = y)) : Good r k f a y := by
  cases r <;> simp only [Good] at *
  · exact hx.congr h
  · exact ⟨hx.1.congr h, fun hf => (hx.2 hf).congr h (.of_forall rfl)⟩
  · exact hx.congr h

variable [Fintype I] [RoughAPI]

theorem zero : Good (I := I) r k f a 0 := by
  cases r <;> simp only [Good]
  · exact .zero
  · exact ⟨.zero, fun _ => .rfl⟩
  · exact .zero ‹_›

theorem add (hx : Good r k f a x) (hy : Good r k f a y) : Good r k f a (x + y) := by
  cases r <;> simp only [Good] at *
  · exact hx.add hy
  · refine ⟨hx.1.add hy.1, fun hf => ?_⟩
    simpa only [add_zero] using (hx.2 hf).add (hy.2 hf)
  · exact hx.add hy

theorem smul (hx : Good r k f a x) (c : ℂ) : Good r k f a (c • x) := by
  cases r <;> simp only [Good] at *
  · simpa only [one_mul] using hx.smul (.const ‖c‖)
  · constructor
    · simpa only [one_mul] using hx.1.smul (.const ‖c‖)
    · intro hf
      simpa only [smul_zero] using (hx.2 hf).smul (.const ‖c‖)
  · exact hx.smul_const c

variable [ConAPI] [BandAPI]

omit [RoughAPI] in
theorem bar (hx : Good r k f a x) : Good r k f a (barOp x) := by
  cases r <;> simp only [Good] at *
  · exact hx.bar
  · refine ⟨hx.1.bar, fun hf => ?_⟩
    simpa only [map_zero] using (hx.2 hf).bar
  · exact hx.bar

end Good

variable [Fintype I] [Fintype J]

theorem vanish_op [GalaxyAPI] [BrightSky] {i : HPane}
    {x : Hy (CField I)} {T : Hy (COp I J)}
    (hx : Agree x 0 i) (h : OBall coarse 1 x 1) (hd : Deep T) (ht : OMB coarse 1 1 T 1) :
    Agree (T x) 0 i := by
  simpa only [map_zero] using hx.op hd ht (by simpa only [sub_zero])

variable [RoughAPI]

theorem Good.op [GalaxyAPI] [BrightSky] [ConAPI] [BandAPI]
    {x : Hy (CField I)} {T : Hy (COp I J)}
    (hx : Good r k f a x) (ht : Rough .base 1 0 .T .T T) (hd : Deep T) :
    Good r k f a (T x) := by
  cases r <;> simp only [Good] at *
  · exact hx.rough₁ (ht.mono_budget (Budget.base_le _))
  · have ht' := ht.mono_budget (Budget.base_le coarse)
    exact ⟨hx.1.rough₁ ht', fun hf => vanish_op (hx.2 hf) hx.1.ball hd ht'.shift.l2⟩
  · exact hx.rough (ht.mono_budget (Budget.base_le _)) .rfl

/-! ## Product -/

namespace Extraction

variable {A : Hy (COp I Unit)} (hA : Extraction A)
  {x : Hy SField} {y : Hy (CField I)}
include hA

theorem smooth' (β : Budget) : Smooth β 1 (-1) A :=
  hA.smooth.mono_budget (Budget.base_le _)

theorem maps : Ev (MMaps 1 (full 1) A) := by
  simpa only [neg_neg] using! hA.smooth.rough.shift.one_omb.maps

variable [ConAPI]

theorem maps_prod (hx : Conorm x) : Ev (MMaps 1 1 (prodOp x A)) :=
  (hA.maps.and (hx.mmaps_mulY (J := Unit) ())).mono fun h => h.2.mul h.1

theorem omb_prod (hx : Motif 2 x) : OMB coarse 1 1 (prodOp x A) 1 := by
  simpa only [one_mul] using! hx.omb_mulY_mul () (hA.smooth' coarse)

variable [GalaxyAPI] [BaseAPI]

/-- Locality in the y slot: commute the left tile through the scalar
multiplier; what's left is controlled by locality of A in the
full-spatial-temporal lane, followed by the product estimate. -/
theorem deep_prod (hx : Motif 2 x) : Deep (prodOp x A) := by
  intro i j hij
  have h := hA.deep.lane (hA.smooth' coarse).rough i j hij 0 1
  simp only [Lane.wt_zero] at h
  have h' := (hx.omb_mulY (J := Unit) ()).mul_right h
  simp only [one_mul] at h'
  apply h'.congr
  filter_upwards [hA.maps, hx.conorm.mmaps_mulY (J := Unit) (), hx.conorm.l2] with _ ma mm mx
  let si := tile_shutter i
  let sj := tile_shutter j
  have comm : tile (I := Unit) i ⊚ mulY () x = mulY () x ⊚ tile i := by
    rw [si.eq_scalar]
    have hm := (CRep.to_fn mx).memLp.eval ()
    rw [mulY, scalarOp_mul_scalarOp si.memLp hm, scalarOp_mul_scalarOp hm si.memLp]

    simp only [mul_comm]
  rw [← mm.mul_assoc (si.full_maps 1) (ma.mul sj.mbd.maps), ← comm,
      si.mbd.maps.mul_assoc mm (ma.mul sj.mbd.maps), prodOp,
      mm.mul_assoc ma sj.mbd.maps]

omit [GalaxyAPI] [BaseAPI] in
theorem coord_bound (hy : Motif 2 y) (p : Hy ESU) : ‖toFn (A y) p‖ ≲[coarse] 1 := by
  have hr := (hA.smooth' coarse).rough
  have h₀ : Motif 2 (A y) := hy.rough₁ ((hr.order (by norm_num)).tt le_rfl)
  have h₁ (i) : Motif 2 (frameOp i (A y)) := by
    have hf := (Rough.frameOp (b := coarse) (I := Unit) i)
    have hp : Rough coarse 1 0 .F .F (frameOp i ⊚ A) := by
      simpa only [add_neg_cancel, one_mul] using hf.mul hr
    apply (hy.rough₁ (hp.tt le_rfl)).congr
    filter_upwards [hf.shift.omb_one.maps, hA.maps, hy.conorm.l2] with _ hf' ma my
    exact hf'.mul_ap ma my
  exact (h₀.cont_sup h₁).2 p

omit [GalaxyAPI] [BaseAPI] in
theorem rep_prod (hx : Conorm x) (hy : Ev (Fits 1 y)) :
    Ev (CRep (prodOp x A y) (fun p => toFn x p () • toFn (A y) p)) := by
  have h := (hA.maps.and hy).mono fun h => h.1.maps.ap h.2
  filter_upwards [hx.mulY_mul_ap () hA.smooth hy, hx.mulY_rep () h] with _ e rep
  rwa [prodOp, e]

/-- If the scalar input agrees with zero, so does the product.
Here we also have estimates on y itself, so we realize the product
by a bounded scalar multiplication in the x slot. -/
theorem vanish_left [BrightSky] (hx : Motif 2 x) (hy : Motif 2 y) {i : HPane}
    (hv : Agree x 0 i) : Agree (prodOp x A y) 0 i := by
  obtain ⟨C, hC, -, h⟩ := Budget.uniform coarse (fun _ => True)
    (fun p => ‖toFn (A y) p‖) (fun _ => 1) fun p _ => hA.coord_bound hy p
  let w : Hy (ESU → ℂ) := fun p => toFn (A y) p ()
  have hw : Ev (Per w ∧ MemLp w 2 cylVol) := by
    have hv' : Ev (Fits 1 (A y)) := by
      have ha := (hA.smooth.rough.order (n := 0) (by norm_num)).shift.l2
      exact (ha.maps.and hy.conorm.l2).mono fun h => h.1.maps.ap h.2
    exact hv'.mono fun hf =>
      let hr := CRep.to_fn hf
      ⟨fun p => congrFun (hr.per p) (), hr.memLp.eval ()⟩
  have hb : Ev (∀ᵐ p ∂cylVol, ‖w p‖ ≤ C) := by
    filter_upwards [h] with _ h'
    exact .of_forall fun p => (norm_le_pi_norm _ ()).trans (by simpa using h' p trivial)
  have hm : OMB coarse 1 1 (scalarOp (I := Unit) w) 1 :=
    ⟨C, (hw.and hb).mono fun h => mbd_scalarOp h.1.2.aestronglyMeasurable h.2, (Budget.bound_one _).mpr hC⟩
  have hv' := vanish_op hv hx.ball (deep_scalarOp (hw.mono And.right)) hm
  refine hv'.congr ?_ (.of_forall rfl)
  filter_upwards [hw, hb, hx.conorm.l2, hA.rep_prod hx.conorm hy.conorm.l2] with _ hr hb' hf hg
  have hg' := (CRep.to_fn hf).scalar hr.1 (.of_bound hr.2.aestronglyMeasurable _ hb')
  exact hg'.coeff_eq.symm.trans
    ((congrArg _ (funext fun _ => funext fun _ => mul_comm ..)).trans hg.coeff_eq)

end Extraction

/-! ## The product step on good fields -/

namespace Good

variable [GalaxyAPI] [BaseAPI] [BrightSky] [ConAPI]
  {A : Hy (COp I Unit)} {x : Hy SField}

theorem prod {y : Hy (CField I)}
    (hx : Good r (k + 2) f a x) (hA : Extraction A) (hy : Good r (k + 2) g b y) :
    Good r k (f || g) (a * b) (prodOp x A y) := by
  cases r <;> simp only [Good] at *
  case cost β =>
    simpa only [mul_one, prodOp] using
      hx.mulY_mul () (hA.smooth' β) (hy.lower (by omega))
  case band _ _ _ hp => exact hp.prod hx hA.smooth hy
  case locality =>
    constructor
    · simpa only [mul_one, prodOp] using!
        hx.1.mulY_mul () (hA.smooth' coarse) (hy.1.lower (by omega))
    · have hx₂ := hx.1.lower (show 2 ≤ _ by omega)
      intro h
      rcases Bool.or_eq_true _ _ |>.mp h with h | h
      · exact hA.vanish_left hx₂ (hy.1.lower (by omega)) (hx.2 h)
      · exact vanish_op (hy.2 h) hy.1.ball (hA.deep_prod hx₂) (hA.omb_prod hx₂)

theorem prod_dag {y : Hy SField}
    (hx : Good r (k + 2) false a x) (hA : Extraction A) (hy : Good r k f b y) :
    Good r k f (a * b) ((prodOp x A)† y) := by
  cases r <;> simp only [Good] at *
  case cost β =>
    simpa only [mul_one, prodOp] using hx.dag_mulY_mul () (hA.smooth' β) hy
  case band _ _ _ hp => exact hp.adj hx hA.smooth hy
  case locality =>
    constructor
    · simpa only [mul_one, prodOp] using! hx.1.dag_mulY_mul () (hA.smooth' coarse) hy.1
    · have hx₂ := hx.1.lower (show 2 ≤ _ by omega)
      have hm := hA.omb_prod hx₂
      intro h
      exact vanish_op (hy.2 h) hy.1.ball ((hA.deep_prod hx₂).dag₀ hm.maps) hm.dag_one

end Good
end

section

/-! ## Model vectors and testing -/

open Action

/-- Representing vector. -/
def vec (F : RawField → ℂ) : RawField :=
  fun p => F (cbar (unit p))

theorem vec_eq {F} {x : RawField} (h : ∀ t, Fits 1 t → F t = cbra t x) :
    vec F = x := by
  funext p
  rw [vec, h _ ((ball_unit _ p).fits.cbar .one), cbra, cbar_cbar, pair_unit_left]

variable [Request] [Design] [Scene]

/-- Linear action on tests with good representing vector. -/
structure Model (r : Regime) (k : ℕ) (a : Hy ℝ) (F : Hy (RawField → ℂ)) : Prop where
  good : Good r k true a (vec F)
  eqn : Ev (∀ t, Fits 1 t → F t = cbra t (vec F))

/-- Physical integrand giving a good model on tests. -/
structure Test (r : Regime) (k : ℕ) (a : Hy ℝ) (d : Hy (RawField → ESU → ℂ)) : Prop where
  int : Ev (∀ t, Fits 1 t → Integrable (d t) cylVol)
  model : Model r k a (fun t => hintegral cylVol (d t))

variable {r : Regime} {k : ℕ} {a b : Hy ℝ} {f g : Bool}

/-- A scalar factor, with a spectral representative. -/
def Rep (r : Regime) (k : ℕ) (f : Bool) (a : Hy ℝ) (u : Hy (ESU → ℂ)) : Prop :=
  ∃ x : Hy SField, Good r k f a x ∧ Ev (CRep x (fun p _ => u p))

namespace Model

variable {F G : Hy (RawField → ℂ)}

theorem cost (h : Model r k a F) (e : ∀ [UIdx], a = b) : Model r k b F := by
  cases show @a = @b from funext (fun _ => e)
  exact h

theorem change (h : Model r k a F) (e : ∀ [UIdx] t, F t = G t) : Model r k a G := by
  cases show @F = @G from funext fun _ => funext e
  exact h

variable [GalaxyAPI]

theorem of_rep {x : Hy RawField} (hx : Good r k true a x)
    (e : Ev (∀ t, Fits 1 t → F t = cbra t x)) : Model r k a F :=
  ⟨hx.congr (e.mono fun h => (vec_eq h).symm), e.mono fun h t ht => by
    rw [vec_eq h]
    exact h t ht⟩

variable [RoughAPI]

theorem zero : Model r k a (fun _ => 0) :=
  of_rep .zero (.of_forall (by simp [cbra]))

theorem add (h : Model r k a F) (h' : Model r k a G) :
    Model r k a (fun t => F t + G t) := by
  apply of_rep (h.good.add h'.good)
  filter_upwards [h.eqn, h'.eqn] with _ h₁ h₂ t ht
  rw [h₁ t ht, h₂ t ht, linear_cbra.two.map_add]

theorem div (h : Model r k a F) (c : ℂ) : Model r k a (fun t => F t / c) := by
  apply of_rep (h.good.smul c⁻¹)
  filter_upwards [h.eqn] with _ h₁ t ht
  rw [h₁ t ht, linear_cbra.two.map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

end Model

namespace Test

variable {d e : Hy (RawField → ESU → ℂ)}

theorem change (h : Test r k a d) (eqn : ∀ [UIdx] t p, d t p = e t p) :
    Test r k a e := by
  cases show @d = @e from funext fun _ => funext fun t => funext (eqn t)
  exact h

variable [GalaxyAPI] [RoughAPI]

theorem zero : Test r k a (fun _ _ => 0) where
  int := .of_forall (by simp)
  model := Model.zero.change (fun _ => (map_zero _).symm)

theorem add (h : Test r k a d) (h' : Test r k a e) : Test r k a (fun t p => d t p + e t p) where
  int := (h.int.and h'.int).mono fun hs t ht => (hs.1 t ht).add (hs.2 t ht)
  model := (h.model.add h'.model).change (fun _ => (map_add ..).symm)

theorem sum {ι : Type} {s : Finset ι} {u : Hy (RawField → ESU → ι → ℂ)}
    (h : ∀ i, Test r k a (fun t p => u t p i)) :
    Test r k a (fun t p => ∑ i ∈ s, u t p i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert _ _ hne ih =>
    simp only [Finset.sum_insert hne]
    exact add (h _) ih

end Test

/-! ## Passing through a physical pairing -/

omit [Request] [Design] [Scene] in
private theorem cbar_state (x : RawField) : cbar x = barOp x :=
  funext fun p => cbar_apply x p

omit [Request] [Design] [Scene] in
private theorem parseval [Period] [BaseAPI] {x : SField} {t : RawField}
    {u v : ESU → ℂ} {T : COp Ix.State Unit}
    (hT : MMaps 1 1 T) (ht : Fits 1 t)
    (hu : CRep x (fun p _ => u p)) (hv : CRep (T t) (fun p _ => v p)) :
    Integrable (fun p => u p * v p) cylVol ∧
      hintegral cylVol (fun p => u p * v p) = cbra t (barOp (T† (barOp x))) := by
  have hi : Integrable (fun p => u p * v p) cylVol :=
    (hu.memLp.eval ()).integrable_mul (hv.memLp.eval ())
  refine ⟨hi, ?_⟩
  have hx : Fits 1⁻¹ (barOp x) := by rw [inv_one]; exact hu.bar.fits
  have hy : Fits 1 (T† (barOp x)) := by
    simpa only [inv_one] using hT.dag.maps.ap hx
  rw [← cbar_state, cbra, cbar, Signed.pair_bar_of_one _ ht hy, conj_pair,
    ← hT.law' ht hx, hu.bar.pair_eq hv, hintegral_eq _ hi]
  simp [dotProduct]

theorem Test.of_pair [BaseAPI] [GalaxyAPI]
    {u : Hy (ESU → ℂ)} {v : Hy (RawField → ESU → ℂ)}
    {x : Hy SField} {T : Hy (COp Ix.State Unit)}
    (hm : Ev (MMaps 1 1 T))
    (hu : Ev (CRep x (fun p _ => u p)))
    (hv : ∀ t : Hy RawField, Ev (Fits 1 t) → Ev (CRep (T t) (fun p _ => v t p)))
    (hg : Good r k true a (barOp (T† (barOp x)))) :
    Test r k a (fun t p => u p * v t p) := by
  have h : Ev (∀ t, Fits 1 t →
      Integrable (fun p => u p * v t p) cylVol ∧
      hintegral cylVol (fun p => u p * v t p) = cbra t (barOp (T† (barOp x)))) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [hm, ht, hu, hv t ht] with _ using parseval
  exact ⟨h.mono fun h t ht => (h t ht).1, .of_rep hg (h.mono fun h t ht => (h t ht).2)⟩

/-! ## Coordinates of the phase extraction -/

variable [RawKit]

section
variable {I : Type}

private def rowMat (i : I) : Matrix Unit I ℂ := .of fun _ => unit i

private def pick [Period] (i : I) : COp I Unit := matrixOp fun _ => rowMat i

private def row [Period] (i : Ix.Phase) : COp Ix.State Unit := pick i ⊚ projectPhase

variable [Fintype I]

omit [Request] [Design] [Scene] [RawKit] in
private theorem pick_get [Period] [BaseAPI] (i : I) (X : COp Ix.State I) (q p) :
    (pick i ⊚ X).get q p = X.get (q.1, i) p := by
  classical
  rcases q with ⟨q, _⟩
  rw [pick, matrixOp_const, MatOp.mmul_mul_get]
  simp [rowMat, unit_apply]

variable [RoughAPI]

omit [RawKit] in
private theorem pick_smooth (i : I) : Smooth .base 1 0 (pick i) :=
  Coeff.smooth_matrixOp (.const (.const _))

omit [RawKit] in
private theorem pick_rough (i : I) : Rough .base 1 0 .T .T (pick i) :=
  (pick_smooth i).rough.tt le_rfl

variable [ExtractionCost]

private theorem row_rough (i) : Rough .base 1 0 .T .T (row i) := by
  simpa only [one_mul, add_zero] using! (pick_rough i).mul ExtractionCost.phase

private theorem row_deep [GalaxyAPI] (i) : Deep (row i) :=
  Deep.mul (deep_matrixOp (.of_forall (memLp_const (rowMat i)))) ExtractionCost.phase_deep
    ((pick_rough i).mono_budget (Budget.base_le _))
    (ExtractionCost.phase.mono_budget (Budget.base_le _))

variable [BaseAPI]

private theorem conn_extraction [GalaxyAPI] (i) : Extraction (row (.inl i)) := by
  refine ⟨?_, row_deep _⟩
  have h : Smooth .base 1 (-1) (pick i ⊚ projectConn) := by
    simpa only [one_mul, zero_add] using (pick_smooth i).mul ExtractionCost.conn_smooth
  apply h.congr
  refine .of_forall (MatOp.ext fun q p => ?_)
  erw [row, pick_get, pick_get]
  rfl

private theorem row_rep (i) {y : Hy RawField} (hy : Ev (Fits 1 y)) :
    Ev (CRep (row i y) (fun p _ => realizePhase y p i)) := by
  classical
  filter_upwards [hy, (pick_rough i).shift.l2.maps, ExtractionCost.phase.shift.l2.maps]
    with _ hy' m₁ m₂
  rw [row, m₁.mul_ap m₂ hy']
  have h := (CRep.to_fn (m₂.maps.ap hy')).mat (by intro; rfl) (memLp_const (rowMat i))
  have eqn (x) : Matrix.mulVec (rowMat i) x = fun _ => x i := by
    funext
    simp [rowMat, Matrix.mulVec, dotProduct, unit_apply]
  simp only [eqn] at h
  exact h

private theorem joint_rep [GalaxyAPI] [ConAPI] (i)
    {x : Hy SField} {u : Hy (ESU → ℂ)}
    (hx : Conorm x) (hu : Ev (CRep x (fun p _ => u p)))
    {y : Hy RawField} (hy : Ev (Fits 1 y)) :
    Ev (CRep (prodOp x (row (.inl i)) y) (fun p _ => u p * realizePhase y p (.inl i))) := by
  filter_upwards [hu, row_rep (.inl i) hy, (conn_extraction i).rep_prod hx hy] with _ hu' hv h
  apply h.congr
  · exact fun p => funext fun _ =>
      congrArg₂ (· * ·) (congrFun (hu'.per p) ()) (congrFun (hv.per p) ())
  · apply Filter.Eventually.filter_mono (ae_mono cylVol_le)
    filter_upwards [hu'.toFn_ae, hv.toFn_ae] with p e₁ e₂
    rw [e₁, e₂]
    rfl

end

/-! ## Estimation steps

To bound a scalar factor we use `Rep`: an L² representative with
estimates (`Good`). This is built by:

* extracting any phase slot of a good field;
* multiplication by a coefficient;
* multiplication by the extracted connection of a good field
  (the product step).

Similarly we make the final integral against a test into a good model
(via `Test`), by combining such a factor with:

* an arbitrary phase slot of a test;
* a non-flagged factor times the connection slot of a test
  (the adjoint product step).
-/

variable [RoughAPI] [BaseAPI] [ExtractionCost] [GalaxyAPI] [BrightSky] [ConAPI] [BandAPI]
    {u v : Hy (ESU → ℂ)} {y : Hy RawField}

theorem Good.coord (hy : Good r k f a y) (i) :
    Rep r k f a (fun p => realizePhase y p i) :=
  ⟨_, hy.op (row_rough i) (row_deep i), row_rep i hy.conorm.l2⟩

omit [RawKit] [ExtractionCost] in
theorem Rep.coeff (hu : Rep r k f a u) (hv : TwoSided 1 v) :
    Rep r k f a (fun p => v p * u p) := by
  obtain ⟨_, hx, h⟩ := hu
  refine ⟨_, hx.op hv.rough (deep_scalarOp
    (hv.memLp.mono fun hm => hm.mono_exponent le_top)), ?_⟩
  filter_upwards [h, hv.per, hv.memLp] with _ hr hp hm
  exact hr.scalar hp hm

omit [BandAPI] in
theorem Rep.extend (hu : Rep r (k + 2) f a u) (hy : Good r (k + 2) g b y) (i) :
    Rep r k (f || g) (a * b) (fun p => u p * realizePhase y p (.inl i)) :=
  let ⟨_, hx, h⟩ := hu
  ⟨_, hx.prod (conn_extraction i) hy, joint_rep i hx.conorm h hy.conorm.l2⟩

theorem Rep.finish (hu : Rep r k true a u) (i) :
    Test r k a (fun t p => u p * realizePhase t p i) := by
  obtain ⟨_, hx, h⟩ := hu
  have hr := row_rough i
  have hm := hr.shift.l2.maps
  exact .of_pair hm h (fun _ ht => row_rep i ht)
    (hx.bar.op hr.dag ((row_deep i).dag₀ hm)).bar

theorem Rep.couple (hu : Rep r k true a u) (hv : Rep r (k + 2) false b v) (i) :
    Test r k (b * a) (fun t p => u p * (v p * realizePhase t p (.inl i))) := by
  obtain ⟨_, hx, h⟩ := hu
  obtain ⟨_, hy, h'⟩ := hv
  have he := conn_extraction i
  exact .of_pair (he.maps_prod hy.conorm) h (fun _ ht => joint_rep i hy.conorm h' ht)
    (hy.prod_dag he hx.bar).bar

/-! ## Application to the raw forms

Keep the flag on x in the (symmetrized) multilinear expression
`cubic x y t` or `quartic x y z t`. To apply the product steps, we
have two cases according to t: it occupies a general phase slot
or a connection. In the latter case, pair t in a product with a
non-flagged phase slot, so we don't need to transport a flag from
the first factor when taking the adjoint. -/

variable [Stage] [RawCost]
    {c : Hy ℝ} {x z : Hy RawField}

private theorem tri_last (hx : Good r (k + 2) f a x) (hy : Good r (k + 2) g b y)
    (hf : (g || f) = true) :
    Test r k (b * a) (fun t p => triAt p (realizePhase x p)
      (realizePhase y p) (realizePhase t p)) := by
  unfold triAt
  refine .sum fun m => .sum fun i => .sum fun j => ?_
  have h := ((hy.coord i).coeff (RawCost.tri m i j)).extend hx m
  rw [hf] at h
  exact (h.finish j).change (by intros; ac_rfl)

private theorem tri_first (hx : Good r k true a x) (hy : Good r (k + 2) false b y) :
    Test r k (b * a) (fun t p => triAt p (realizePhase t p)
      (realizePhase x p) (realizePhase y p)) := by
  unfold triAt
  refine .sum fun m => .sum fun i => .sum fun j => ?_
  have h := ((hx.coord i).coeff (RawCost.tri m i j)).couple (hy.coord j) m
  exact h.change (by intros; ac_rfl)

theorem cubic_model [RawBasic] (hx : Good r (k + 2) true a x) (hy : Good r (k + 2) false b y) :
    Model r k (a * b) (cubic x y) := by
  have h₁ := ((tri_last hx hy rfl).model).cost (by intro; exact mul_comm ..)
  have h₂ := (tri_last hy hx rfl).model
  have h₃ := ((tri_first (hx.lower (by omega)) hy).model).cost (by intro; exact mul_comm ..)
  refine (((h₁.add h₂).add h₃).div 6).change ?_
  intro _ t
  rw [cubic, triThird, triShuffle, rawTri_swap y t]
  simp only [rawTri]

private theorem quart_last (hx : Good r (k + 4) f a x) (hy : Good r (k + 4) false b y)
    (hz : Good r (k + 4) g c z) (hf : (g || f) = true) :
    Test r k (c * a * b) (fun t p => quartAt p (realizePhase x p)
      (realizePhase y p) (realizePhase z p) (realizePhase t p)) := by
  unfold quartAt
  refine .sum fun m => .sum fun n => .sum fun i => .sum fun j => ?_
  have h := ((hz.coord i).coeff (RawCost.quart m n i j)).extend hx m
  rw [hf] at h
  exact ((h.extend (hy.lower (by omega)) n).finish j).change (by intros; ac_rfl)

private theorem quart_second (hx : Good r (k + 4) f a x) (hy : Good r (k + 4) g b y)
    (hz : Good r (k + 4) false c z) (hf : (g || f) = true) :
    Test r k (c * (b * a)) (fun t p => quartAt p (realizePhase x p)
      (realizePhase t p) (realizePhase y p) (realizePhase z p)) := by
  have le : k + 2 ≤ k + 4 := by omega
  unfold quartAt
  refine .sum fun m => .sum fun n => .sum fun i => .sum fun j => ?_
  have h := (((hy.lower le).coord i).coeff (RawCost.quart m n i j)).extend (hx.lower le) m
  rw [hf] at h
  exact (h.couple ((hz.lower le).coord j) n).change (by intros; ac_rfl)

theorem quartic_model (hx : Good r (k + 4) true a x) (hy : Good r (k + 4) false b y)
    (hz : Good r (k + 4) false c z) : Model r k (a * b * c) (quartic x y z) := by
  unfold quartic quartFourth quartShuffle rawQuart
  refine .div (.add (.add (.add (.add (.add ?_ ?_) ?_) ?_) ?_) ?_) _
  · exact (quart_last hx hy hz rfl).model.cost (by intro; ac_rfl)
  · exact (quart_last hx hz hy rfl).model.cost (by intro; ac_rfl)
  · exact (quart_last hy hz hx rfl).model
  · exact (quart_second hx hy hz rfl).model.cost (by intro; ac_rfl)
  · exact (quart_second hy hx hz rfl).model.cost (by intro; ac_rfl)
  · exact (quart_second hz hx hy rfl).model.cost (by intro; ac_rfl)

theorem tri_integrable (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) :
    Ev (Integrable (fun p => triAt p (realizePhase x p)
      (realizePhase y p) (realizePhase z p)) cylVol) := by
  obtain ⟨_, hx'⟩ := hx.exists_motif 2 coarse
  obtain ⟨_, hy'⟩ := hy.exists_motif 2 coarse
  have h := (tri_last (r := .cost coarse) (f := true) (g := true) (k := 0) hx' hy' rfl).int
  exact (h.and hz.l2).mono fun h => h.1 _ h.2

theorem quart_integrable {t : Hy RawField}
    (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) (ht : Conorm t) :
    Ev (Integrable (fun p => quartAt p (realizePhase x p)
      (realizePhase y p) (realizePhase z p) (realizePhase t p)) cylVol) := by
  obtain ⟨_, hx'⟩ := hx.exists_motif 4 coarse
  obtain ⟨_, hy'⟩ := hy.exists_motif 4 coarse
  obtain ⟨_, hz'⟩ := hz.exists_motif 4 coarse
  have h := (quart_last (r := .cost coarse) (f := true) (g := true) (k := 0) hx' hy' hz' rfl).int
  exact (h.and ht.l2).mono fun h => h.1 _ h.2

/-! ## Estimates on the nonlinear response vectors -/

variable {β : Budget} {i : HPane} {l p : Hy ℝ}

section
variable [RawBasic]

theorem cubic_motif
    (hx : MotifOver (k + 4) β a x)
    (hy : MotifOver (k + 4) β b y) :
    MotifOver k β (a * b) (vec (cubic x y)) :=
  (cubic_model (r := .cost β) (k := k)
    (hx.lower (by omega)) (hy.lower (by omega))).good

theorem cubic_cbra (hx : Conorm x) (hy : Conorm y) :
    Ev (∀ t, Fits 1 t → cubic x y t = cbra t (vec (cubic x y))) := by
  obtain ⟨_, hx'⟩ := hx.exists_motif 2 coarse
  obtain ⟨_, hy'⟩ := hy.exists_motif 2 coarse
  exact (cubic_model (r := .cost coarse) (k := 0) hx' hy').eqn

theorem cubic_vanish (hx : Motif 4 x) (hy : Motif 4 y)
    (h : Agree x 0 i) : Agree (vec (cubic x y)) 0 i :=
  (cubic_model (r := .locality i) (k := 0) (a := 1) (b := 1)
    ⟨hx.lower (by decide), fun _ => h⟩ ⟨hy.lower (by decide), by simp⟩).good.2 rfl

theorem cubic_band (pass : Pass l p)
    (hx : Bw l p x) (hy : Bw l p y) :
    Bw l p (vec (cubic x y)) :=
  (cubic_model (r := .band l p hx.axes pass) (k := 0) (a := 1) (b := 1)
    hx hy).good

end

theorem quartic_motif
    (hx : MotifOver (k + 4) β a x)
    (hy : MotifOver (k + 4) β b y)
    (hz : MotifOver (k + 4) β c z) :
    MotifOver k β (a * b * c) (vec (quartic x y z)) :=
  (quartic_model (r := .cost β) (k := k)
    hx hy hz).good

theorem quartic_cbra (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) :
    Ev (∀ t, Fits 1 t → quartic x y z t = cbra t (vec (quartic x y z))) := by
  obtain ⟨_, hx'⟩ := hx.exists_motif 4 coarse
  obtain ⟨_, hy'⟩ := hy.exists_motif 4 coarse
  obtain ⟨_, hz'⟩ := hz.exists_motif 4 coarse
  exact (quartic_model (r := .cost coarse) (k := 0) hx' hy' hz').eqn

theorem quartic_vanish (hx : Motif 4 x) (hy : Motif 4 y) (hz : Motif 4 z)
    (h : Agree x 0 i) : Agree (vec (quartic x y z)) 0 i :=
  (quartic_model (r := .locality i) (k := 0) (a := 1) (b := 1) (c := 1)
    ⟨hx, fun _ => h⟩ ⟨hy, by simp⟩ ⟨hz, by simp⟩).good.2 rfl

theorem quartic_band (pass : Pass l p)
    (hx : Bw l p x) (hy : Bw l p y) (hz : Bw l p z) :
    Bw l p (vec (quartic x y z)) :=
  (quartic_model (r := .band l p hx.axes pass) (k := 0) (a := 1) (b := 1) (c := 1)
    hx hy hz).good

end

/-! ## The raw force -/

open Action

section
variable [Period] [RawKit]

/-- The L² gradient of the source-free action. -/
def source [StagePt] [KitPt] (x : RawField) :=
  opK x + (3 : ℂ) • vec (cubic x x) + (4 : ℂ) • vec (quartic x x x)

variable [raw : RawBasic]
include raw

private theorem cubic_chord [StagePt] (x y : RawField) :
    vec (cubic x x) - vec (cubic y y) =
      vec (cubic (x - y) x) + vec (cubic (x - y) y) := by
  funext p
  simp only [Pi.sub_apply, Pi.add_apply, vec, linear_cubic.one.map_sub]
  rw [cubic_swap01 y x]
  abel

private theorem quartic_chord (x y : RawField) :
    vec (quartic x x x) - vec (quartic y y y) =
      vec (quartic (x - y) x x) + vec (quartic (x - y) x y) + vec (quartic (x - y) y y) := by
  funext p
  simp only [Pi.sub_apply, Pi.add_apply, vec, linear_quartic.one.map_sub]
  rw [quartic_swap01 y x x, quartic_swap12 x y x, quartic_swap01 y x y]
  abel

end

variable [Request] [Design] [Scene] [RawKit] [Stage]
  [BaseAPI] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BandAPI]
  [RawBasic] [RawCost] [ExtractionCost] [Kit]

variable {x y F : Hy RawField}

theorem source_var (hx : Conorm x) :
    Ev (∀ t, Fits 1 t → rawVar F x t = cbra t (source x - F)) := by
  filter_upwards [cubic_cbra hx hx, quartic_cbra hx hx hx] with _ h₁ h₂ t ht
  rw [rawVar_eq, source, h₁ t ht, h₂ t ht]
  simp only [linear_cbra.two.map_sub, linear_cbra.two.map_add, linear_cbra.two.map_smul,
    smul_eq_mul]
  abel

variable [KitCost]

theorem source_band {l p : Hy ℝ} (pass : Pass l p) (hx : Bw l p x) : Bw l p (source x) :=
  ((hx.rough (KitCost.k.mono_budget (Budget.base_le _)) .rfl).add
    ((cubic_band pass hx hx).smul_const _)).add ((quartic_band pass hx hx hx).smul_const _)

theorem source_motif {k : ℕ} {β : Budget} {a : Hy ℝ}
    (hx : MotifOver (k + 4) β a x) (ha : 1 ≲[β] a) :
    MotifOver k β (a ^ 3) (source x) := by
  have hp := hx.rough₁ (KitCost.k.mono_budget (Budget.base_le _))
  have hc := cubic_motif hx hx
  have hq := quartic_motif hx hx hx
  simp only [source, pow_succ, pow_zero, one_mul]
  have h₁ : a ≲[β] a * a := by simpa only [one_mul] using ha.mul (Budget.Bound.refl (b := β) a)
  refine .add (.add (hp.adjust (h₁.trans ?_) (by omega)) ?_) ?_
  · exact h₁.mul .rfl
  · apply (hc.smul (.const _)).mono
    simp only [one_mul]; exact h₁.mul .rfl
  · simpa only [one_mul] using hq.smul (.const ‖(4 : ℂ)‖)

theorem source_low (hx : Motif 4 x) : Motif 0 (source x) := by
  simpa only [one_pow] using source_motif (k := 0) hx .rfl

theorem source_agree {i : HPane} (hx : Motif 4 x) (hy : Motif 4 y) (h : Agree x y i) :
    Agree (source x) (source y) i := by
  have hp := h.op KitCost.k_deep (KitCost.k.mono_budget (Budget.base_le _)).shift.l2
    (hx.sub hy).ball
  have hm : Motif 4 (x - y) := hx.sub hy
  have ha := h.sub_zero_right
  have hc := (cubic_vanish hm hx ha).add (cubic_vanish hm hy ha)
  have hq := ((quartic_vanish hm hx hx ha).add (quartic_vanish hm hx hy ha)).add
    (quartic_vanish hm hy hy ha)
  simp only [add_zero, ← cubic_chord, ← quartic_chord, agree_sub_iff] at hc hq
  exact (hp.add (hc.smul (.const _))).add (hq.smul (.const _))

theorem rawMotif : RawMotifAPI where
  force {v F} hv _ he := by
    have heq : Ev (source v = F) := by
      filter_upwards [source_var (F := F) hv.conorm, he] with _ h g
      apply sub_eq_zero.mp
      symm
      exact vec_eq (F := fun _ => 0) fun t ht => (g t ht).symm.trans (h t ht)
    have hd : 8 + 4 ≤ D :=
      have h {n : ℕ} (hn : 4 ≤ n) : 8 + 4 ≤ 2 ^ n :=
        le_trans (show _ ≤ 2 ^ 4 by decide) (Nat.pow_le_pow_right (by decide) hn)
      (h (show 4 ≤ 4096 by decide)).trans ((Slot.base_step _).le.trans (c_start (by decide)))
    simpa only [one_pow] using (source_motif (hv.lower hd) .rfl).congr heq

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.Form.rawMotif

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Form
