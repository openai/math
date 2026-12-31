module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction.Q1Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval

/-!
# Directed constraint correction on the torus

[V] Q1.

With encoded pair v as input, we solve
  f = L v + N(w),  w = v − R f,
first at low regularity by contraction/implicit function theorem.
Since R gains regularity we can bootstrap to all higher levels.
* `IFT`: low regularity contraction, invariance, derivative bound used in R6.
* `Corrector`: bootstrap, vacuum correction using the directed support property of R.
* `Working`: the controlled family for R5–6.
* `Window`: encoding periodic input in a patch, choosing R, applying the correction.
* `local_workshop`: single input.
See `Local` for uniform correction as the inputs vary.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions

open Torus Set Filter Topology Metric

/-! ## A contraction depending on parameters -/

namespace IFT
open Extensions

/-- Smooth fixed point when at the base value of the parameter the iteration
is constant. We record that it belongs to any closed invariant containing a
close-enough initial guess; invariance need only be local (where `ok`). -/
theorem implicit_step
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {guess : E → F} {step : E × F → F} {ok : E × F → Prop} {x : E}
    (hc : ContinuousAt guess x) (h0 : ∀ y, step (x, y) = guess x)
    (hs : CAt 1 step (x, guess x))
    (hok : ∀ᶠ p in 𝓝 (x, guess x), ok p) :
    ∃ f, ∀ᶠ u in 𝓝 x, CAt 1 f u ∧ ok (u, f u) ∧ f u = step (u, f u) ∧
      ∀ A : Set F, IsClosed A → guess u ∈ A →
        (∀ z ∈ A, ok (u, z) → step (u, z) ∈ A) → f u ∈ A := by
  let g (p : E × F) := p.2 - step p
  have hg : CAt 1 g (x, guess x) := contDiffAt_snd.sub hs
  have gi : (fderiv ℝ (fun y => g (x, y)) (guess x)).IsInvertible := by
    simp only [g, h0, fderiv_sub_const, fderiv_fun_id]
    exact ⟨.refl ℝ F, rfl⟩
  obtain ⟨f, hf, hx, sol, -⟩ := hg.implicit_solution le_rfl gi
  have ht : Tendsto f (𝓝 x) (𝓝 (guess x)) := hx ▸ hf.continuousAt

  -- Shrink to where the iteration contracts.
  obtain ⟨S, hS, ha⟩ := (hs.hasStrictFDerivAt one_ne_zero).approximates_deriv_on_nhds
    (c := 1/2) (.inr (by norm_num))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hok)
  refine ⟨f, ?_⟩
  filter_upwards [hf.eventually (by decide), sol,
    (tendsto_id.prodMk_nhds ht).eventually (ball_mem_nhds _ (half_pos hr)),
    (ht.dist hc).eventually (gt_mem_nhds (a := r / 4) (by rw [dist_self]; positivity))]
    with u hf he hu hd
  simp only [g, h0, sub_self, sub_eq_zero] at he
  have hm (z : F) (hz : dist (f u) z < r/2) : (u, z) ∈ S ∧ ok (u, z) := by
    apply hb
    rw [mem_ball, ← add_halves r]
    refine (dist_triangle _ (u, f u) _).trans_lt (add_lt_add ?_ hu)
    simpa [Prod.dist_eq, dist_comm] using hz
  have hmf := hm (f u) (by simpa using half_pos hr)
  refine ⟨hf, hmf.2, he, ?_⟩

  -- A single step from a (nearly) closest point of A suffices.
  intro A hA ha0 hinv
  have hAn : A.Nonempty := ⟨_, ha0⟩
  by_contra hn
  have hp := (hA.notMem_iff_infDist_pos hAn).mp hn
  obtain ⟨z, hz, hzd⟩ := (infDist_lt_iff hAn).mp
    (show infDist (f u) A < 2 * infDist (f u) A by linarith only [hp])
  have hi := (infDist_le_dist_of_mem ha0).trans_lt hd
  have hmz := hm z (by linarith only [hi, hzd])
  have hd (v : F) : fderiv ℝ step (x, guess x) (0, v) = 0 := by
    rw [← fderiv_right hs.diff1]
    simp [h0]
  have hb := ha _ hmf.1 _ hmz.1
  rw [Prod.mk_sub_mk, sub_self, hd, sub_zero, ← he, ← dist_eq_norm_sub] at hb
  have hr : infDist (f u) A ≤ 1/2 * dist (f u) z := by
    simpa [Prod.norm_def, ← dist_eq_norm_sub] using
      (infDist_le_dist_of_mem (hinv z hz hmz.2)).trans hb
  linarith only [hr, hzd]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (L : E →L[ℝ] F) (i : E →L[ℝ] G) (N : G → F) (safe : G → Prop)

/-- Solve f = L v + N(iv − Af). The last field lets us propagate vanishing
on a region (depending on v) from L v + N(iv) to f. -/
structure Fixed (A : F →L[ℝ] G) (v : E) (f : F) : Prop where
  start : safe (i v)
  target : safe (i v - A f)
  small : ‖fderiv ℝ N (i v - A f) ∘L A‖ ≤ 1/2
  eqn : f = L v + N (i v - A f)
  invariant (S : Set F) : IsClosed S → L v + N (i v) ∈ S →
    (∀ g ∈ S, safe (i v - A g) → L v + N (i v - A g) ∈ S) → f ∈ S

/-- Smooth solution near v, for A small (at A=0 there's no feedback). -/
theorem fixed_point [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] {v : E}
    (h : ∀ᶠ x in 𝓝 (i v), safe x) (hn : CAt 1 N (i v)) :
    ∀ᶠ A in 𝓝 0, ∃ f, ∀ᶠ u in 𝓝 v, CAt 1 f u ∧ Fixed L i N safe A u (f u) := by
  let guess (p : (F →L[ℝ] G) × E) := L p.2 + N (i p.2)
  let t (p : ((F →L[ℝ] G) × E) × F) := i p.1.2 - p.1.1 p.2
  let step (p : ((F →L[ℝ] G) × E) × F) := L p.1.2 + N (t p)
  let base := (((0 : F →L[ℝ] G), v), guess (0, v))
  have t0 : t base = i v := by simp [t, base]

  have hc : ContinuousAt guess (0, v) :=
    (L.continuous.comp continuous_snd).continuousAt.add
      ((i.continuous.comp continuous_snd).continuousAt.thenPost hn.continuousAt)
  have h0 (f) : step ((0, v), f) = guess (0, v) := by simp [step, t, guess]
  have ht : CAt 1 t base := by unfold CAt t; fun_prop
  rw [← t0] at hn
  have hs : CAt 1 step base :=
    (contDiffAt_fst.snd.thenPost L.contDiff.contDiffAt).add (ht.thenPost hn)

  have hok : ∀ᶠ p in 𝓝 base, safe (i p.1.2) ∧ safe (t p) ∧
      ‖fderiv ℝ N (t p) ∘L p.1.1‖ ≤ 1/2 := by
    have tc : Tendsto t (𝓝 base) (𝓝 (i v)) := t0 ▸ ht.continuousAt
    refine ((i.continuous.comp continuous_fst.snd).continuousAt.eventually h).and <|
      (tc.eventually h).and ?_
    have hd := ht.continuousAt.thenPost (hn.continuousAt_fderiv one_ne_zero)
    exact (hd.clm_comp continuousAt_fst.fst).norm.eventually (ge_mem_nhds (by simp [base]))

  obtain ⟨f, hf⟩ := implicit_step hc h0 hs hok
  rw [nhds_prod_eq] at hf
  filter_upwards [hf.curry] with A hA
  refine ⟨fun u => f (A, u), ?_⟩
  filter_upwards [hA] with u hf
  obtain ⟨hfA, ⟨hstart, htarget, hsmall⟩, he, hi⟩ := hf
  refine ⟨hfA.right, hstart, htarget, hsmall, he, fun S hs h0 hu => ?_⟩
  exact hi S hs h0 fun g hg hok => hu g hg hok.2.1

/-- Given a fixed-point solution with A = i ∘ R, correct v into w = v − Rf.
Differentiating, df solves the linearized constraint error pushed through
one more contraction. Thus if dv nearly solves the linearized constraints
at w, then dw ≈ dv. Here p is the parameter and q is its infinitesimal change. -/
theorem derivative_bound (R : F →L[ℝ] E) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {v w : P → E} {Dv : P →L[ℝ] E} {f : P → F}
    (hn : ∀ x, safe x → CAt 1 N x)
    (hv : HasFDerivAt v Dv p) (hf : DifferentiableAt ℝ f p)
    (h : ∀ᶠ p' in 𝓝 p, Fixed L i N safe (i ∘L R) (v p') (f p'))
    (hw : w =ᶠ[𝓝 p] fun p' => v p' - R (f p')) (q : P) :
    ‖fderiv ℝ w p q - Dv q‖ ≤ ‖R‖ * 2 * ‖L (Dv q) + fderiv ℝ N (i (w p)) (i (Dv q))‖ := by
  let A := i ∘L R
  let D := fderiv ℝ N (i (v p) - A (f p))
  let df := fderiv ℝ f p q
  have hdf : df = L (Dv q) + D (i (Dv q) - A df) :=
    let ht := (hv.thenPost i.hasFDerivAt).sub (hf.hasFDerivAt.thenPost A.hasFDerivAt)
    let hs := (hv.thenPost L.hasFDerivAt).add
      (ht.thenPost (hn _ h.self_of_nhds.target).diff1.hasFDerivAt)
    (hs.congr_of_eventuallyEq (h.mono fun _ hs => hs.eqn)).fderiv_apply q
  have hdw : fderiv ℝ w p q = Dv q - R df :=
    ((hv.sub (hf.hasFDerivAt.thenPost R.hasFDerivAt)).congr_of_eventuallyEq hw).fderiv_apply q

  rw [hdw, norm_sub_rev, sub_sub_cancel, hw.eq_of_nhds, map_sub, mul_assoc]
  refine (R.le_opNorm df).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  change ‖df‖ ≤ 2 * ‖L (Dv q) + D (i (Dv q))‖
  have ha : ‖D (A df)‖ ≤ 1/2 * ‖df‖ :=
    (D ∘L A).le_of_opNorm_le h.self_of_nhds.small _
  rw [map_sub, ← add_sub_assoc] at hdf
  have hb := norm_sub_le (L (Dv q) + D (i (Dv q))) (D (A df))
  rw [← hdf] at hb
  linarith only [ha, hb]

end IFT

/-! ## Tests on periodic fields

These Sobolev-to-classical tools and their converses are shared with
`Local` (uniform correction) and `Refine` (vanishing errors).
-/

section
variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {o : X d}

public theorem reg_period {f : X d → E} {x b : X d} {k : ℕ∞}
    (hp : Function.Periodic f b) (h : CAt k f (x+b)) : CAt k f x := by
  rw [show f = fun y => f (y+b) from (funext hp).symm]
  exact h.comp x (contDiffAt_id.add contDiffAt_const)

public theorem reg_zone {f : X d → E} {k : ℕ∞} (hp : Per f) (h : COn k f (zone o)) :
    ContDiff ℝ k f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨b, hb⟩ := zone_shift o x
  exact reg_period (fun y => hp y b) (h _ hb)

variable [FiniteDimensional ℝ E]

/-- Vanishing through jets implies vanishing Sobolev norm. -/
public theorem hnorm_zone {u : ℋ (X d → E)} (hp : Ev (Per u))
    (h : ∀ ⦃x : ℋ (X d)⦄ ⦃y⦄, y ∈ zone o → Cv x y → CvJet n u x 0 y) :
    Cv (hnorm n u) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, -, bound⟩ := torus_bd_contDiff E d n
  obtain ⟨r, hr, hε⟩ := exists_pos_mul_lt hε A
  have he (w : List (Fin d)) (hw : w ∈ hWords d n) :
      Ev (∀ x ∈ zone o, CAt n u x ∧ ‖pds w u x‖ ≤ r) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨y, hy, hx⟩ := exists_cv_mem (compact_zone o) hx
    have hj := h hy hx
    refine (hj.uc _ le_rfl).and ((hj.cv w ?_).norm.eventually (ge_mem_nhds ?_))
    · exact_mod_cast mem_hWords.mp hw
    · change ‖pds w (fun _ => (0 : E)) y‖ < r
      simpa [pds_zero]
  change Ev (dist (hnorm n u) 0 < ε)
  evt [hp, (eventually_all_finset _).mpr he] with hp hall
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hnorm_nonneg ..)]
  have ht := hall [] (mem_hWords.mpr (Nat.zero_le _))
  refine (bound hp (reg_zone hp (fun _ hx => (ht _ hx).1)) ?_).le.trans_lt hε
  intro w hw x _
  obtain ⟨k, hk⟩ := zone_shift o x
  rw [← hp.pds w x k]
  exact (hall w (mem_hWords.mpr hw) _ hk).2

end

/-- Evaluation, differentiable in space as a functional on periodic fields. -/
public theorem smooth_eval {d n : ℕ} {s : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hs : d / 2 + (n+1:ℕ) < s) :
    ContDiff ℝ n (Fld.eval (E := E) (show d / 2 < s by linarith)) := by
  have h : COn n (Fld.eval (E := E) (show d / 2 < s by linarith)) univ :=
    cOn_op_field isOpen_univ (embedCost_nonneg d (n+1) s)
      (fun u x _ => by rw [← Nat.cast_add_one]; exact (u.contDiff hs).contDiffAt)
      (fun w hw x _ u => (u.bd.embed hs).bound w hw x)
  exact contDiff_iff_contDiffAt.mpr (fun x => h x (mem_univ x))

public theorem per_tube {P : Type} [TopologicalSpace P] {d : ℕ} {p : P}
    {good : P → X d → Prop} (hp : ∀ q, Per (good q))
    (h : ∀ x, ∀ᶠ z in 𝓝 (p, x), good z.1 z.2) :
    ∀ᶠ q in 𝓝 p, ∀ x, good q x := by
  have hd := (compact_zone 0).eventually_forall_of_forall_eventually fun x _ => h x
  filter_upwards [hd] with q hq x
  obtain ⟨k, hk⟩ := zone_shift 0 x
  exact hp q x k ▸ hq _ hk

/-! ## The nonlinear term as a map between Banach spaces -/

@[expose] public section

variable {n m : ℕ}

def safeCone : Set M := interior {A | 0 < A.det ∧ (A.Symm → A.PosDef)}

/-- Open admissibility condition for encoded data; positive determinant,
positive definite if symmetric. We work off the symmetric subspace too
for ease of applying Banach calculus. -/
def Safe (v : Pair n) : Prop := ∀ x, v.1 x ∈ safeCone

/-- Encoded data that are admissible and symmetric. -/
def Good (v : Pair n) : Prop := ∀ x, (v.1 x).PosDef ∧ (v.2 x).Symm

variable {v : Pair n}

theorem Safe.det (h : Safe v) (x : X 3) : 0 < (v.1 x).det :=
  (interior_subset (h x)).1

theorem cone_of_pos {A : M} (h : A.PosDef) : A ∈ safeCone :=
  mem_interior_iff_mem_nhds.mpr <|
    ((isOpen_lt continuous_const Mat.continuous_det).eventually_mem h.det_pos).and h.eventually

theorem Good.safe (h : Good v) : Safe v :=
  fun x => cone_of_pos (h x).1

theorem Safe.good (h : Safe v) (hs : v ∈ symmetric n) : Good v :=
  fun x => ⟨(interior_subset (h x)).2 (hs x).1, (hs x).2⟩

theorem Safe.eventually (h : Safe v) : ∀ᶠ u in 𝓝 v, Safe u := by
  refine per_tube (fun u x k => by rw [u.1.has.per x k]) fun x => ?_
  have he := (smooth_eval (E := M) (n := 0) (gt_embed_add (Nat.succ_pos n))).continuous
  have hc : Continuous (fun p : Pair n × X 3 => p.1.1 p.2) :=
    (he.comp continuous_snd).clm_apply continuous_fst.fst
  exact (hc.tendsto (v, x)).eventually (isOpen_interior.eventually_mem (h x))

theorem Good.down (h : Good v) (hle : m ≤ n) : Good (Correction.down hle v) := h

section Nemy

variable {E F A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  (L : A →L[ℝ] Fk n E)
  {f : E → F} {a : A} (h : ∀ x, CAt ⊤ f (L a x))
include h

theorem post_val : (Fld.post f (L a)).val = f ∘ (L a) :=
  Fld.val_post ((L a).has.post_top (by unfold w; positivity) h)

theorem post_smooth : CAt 1 (Fld.post f ∘ L) a :=
  ((Fld.cAt_post_top (gt_embed _) h).of_le (by simp)).comp a L.contDiff.contDiffAt

theorem post_fderiv (v : A) (x : X 3) :
    fderiv ℝ (Fld.post f ∘ L) a v x = fderiv ℝ f (L a x) (L v x) := by
  rw [fderiv_comp a
    ((Fld.cAt_post_top (gt_embed _) h).differentiableAt (by simp)) L.differentiableAt, L.fderiv]
  exact Fld.fderiv_post (gt_embed _) h (L v) x

end Nemy

def left : Pair n →L[ℝ] Fk (n+1) M := .fst ℝ _ _

open Function

abbrev Fiber := M × HK.Polar

/-- The data entering N: (H, ∂H, K). -/
def valJet : Pair n →L[ℝ] Fk n Fiber :=
  let H := lower (Nat.le_succ n) ∘L left
  let DH := stack d ∘L left (n := n)
  Fld.pair ∘L H.prod (Fld.pair ∘L DH.prod (.snd ℝ _ _))

variable (Λ : ℝ)

theorem Safe.reg_N (h : Safe v) (x : X 3) :
    CAt ⊤ (uncurry (HK.N Λ)) (valJet v x) :=
  ((contDiffAt_const (c := Λ)).prodMk (contDiffAt_id (x := valJet v x))).thenPost
    (HK.smooth_N (h.det x) Λ _)

/-- Nonlinear part. -/
def N : Pair n → Src n := Fld.post (uncurry (HK.N Λ)) ∘ valJet

theorem Safe.val_N (h : Safe v) :
    (N Λ v).val = uncurry (HK.N Λ) ∘ HK.valJet (raw v) :=
  post_val valJet (h.reg_N Λ)

theorem Safe.smooth_N (h : Safe v) : CAt 1 (N Λ) v :=
  post_smooth valJet (h.reg_N Λ)

theorem N_congr {u : Pair m} (hu : Safe u) (hv : Safe v) {x : X 3}
    (he : ∀ᶠ y in 𝓝 x, atX y u = atX y v) : N Λ u x = N Λ v x := by
  rw [hu.val_N, hv.val_N, comp_apply, comp_apply]
  rw [HK.valJet_congr (w := raw v)]
  · exact he.mono fun _ => congrArg Prod.fst
  · exact he.mono fun _ => congrArg Prod.snd

abbrev drop : Pair (n+1) →L[ℝ] Pair n := down (Nat.le_succ n)

theorem Safe.drop {u : Pair (n+1)} (h : Safe u) : Safe (Correction.drop u) := h

/-- Linearized constraint operator. -/
def linearize (v : Pair 1) : Pair 1 →L[ℝ] Src 0 :=
  Lin + fderiv ℝ (N Λ) (drop v) ∘L drop

theorem val_linearize {v : Pair 1} (h : Safe v) (w : Pair 1) :
    (linearize Λ v w).val = HK.dphi Λ (raw v) (raw w) := by
  funext x
  rw [linearize, add_apply, Fld.add_apply, val_Lin]
  exact congrArg (_ + ·) (post_fderiv _ (h.drop.reg_N Λ) (drop w) x)

abbrev Data := CData (X 3)

/-- Decode (H, K) into (h, k). -/
def decode (v : Pair n) : Data := HK.decode (raw v)

theorem Good.dec (h : Good v) (x) : ((decode v).1 x).PosDef ∧ ((decode v).2 x).Symm :=
  ⟨HK.posDef_decH (h x).1, HK.symm_decK (h x).1.symm (h x).2⟩

private def Vacuum (Λ : ℝ) (d : Data) (x : X 3) : Prop :=
  ConstraintsAt Λ d.1 d.2 x

end

theorem vacuum_iff (Λ : ℝ) {u : Pair 1} (hu : Good u) (x : X 3) :
    (Lin u + N Λ (drop u)) x = 0 ↔ Vacuum Λ (decode u) x := by
  rw [Fld.add_apply, val_Lin, hu.safe.drop.val_N]
  exact HK.phi_eq_zero _ (Eventually.of_forall hu)
    (reg_two u.1).contDiffAt (reg_one u.2).contDiffAt

/-! ## Corrector -/

variable {n : ℕ} {Λ : ℝ}

/-- Restrict to base regularity (level 4). -/
public abbrev base : Pair (n+1) →L[ℝ] Pair 1 :=
  down (Nat.succ_le_succ (Nat.zero_le n))

/-- Fixed-point solution operator. -/
structure Corrector (Λ : ℝ) where
  R : Repair
  dom : Set (Pair 1)
  open_dom : IsOpen dom
  src : Pair 1 → Src 0
  smooth : COn 1 src dom
  spec {v : Pair 1} : v ∈ dom → IFT.Fixed Lin drop (N Λ) Safe R.low v (src v)

namespace Corrector

/-- Apply correction to encoded data at base regularity. -/
def correct (C : Corrector Λ) (v : Pair 1) : Pair 1 :=
  v - C.R.op 0 (C.src v)

variable {C : Corrector Λ} {v : Pair 1}

theorem safe (h : v ∈ C.dom) : Safe (C.correct v) :=
  (C.spec h).target

theorem good (h : v ∈ C.dom) (hs : v ∈ symmetric 1) : Good (C.correct v) :=
  (safe h).good ((symmetric 1).sub_mem hs (C.R.symm _))

theorem eqn (h : v ∈ C.dom) : C.src v = Lin v + N Λ (drop (C.correct v)) :=
  (C.spec h).eqn

/-- Restricts smoothly to every higher regularity by the fixed-point
equation (R gains one more derivative than needed for N). -/
theorem bootstrap (C : Corrector Λ) (n : ℕ) :
    ∃ w : Pair (n+1) → Pair (n+1), ∀ v, base v ∈ C.dom →
      base (w v) = C.correct (base v) ∧ CAt 1 w v := by
  induction n with
  | zero =>
    refine ⟨C.correct, fun v h => ⟨rfl, ?_⟩⟩
    exact contDiffAt_id.sub ((C.smooth v h).thenPost (C.R.op 0).contDiff.contDiffAt)
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    let f (v : Pair (n+2)) := Lin v + N Λ (w (drop v))
    refine ⟨fun v => v - C.R.op (n+1) (f v), fun v h => ?_⟩
    obtain ⟨he, hr⟩ := hw (drop v) h
    change _ = C.correct (base v) at he
    have hbase : Safe (base (w (drop v))) := he ▸ safe h
    have hs : Safe (w (drop v)) := hbase
    constructor
    · have low : lower (Nat.zero_le _) (f v) = C.src (base v) := by
        apply Fld.val_injective
        simp only [f, eqn h, ← he, val_lower, Fld.val_add, val_Lin, hs.val_N, hbase.drop.val_N]
        rfl
      exact congrArg (base v - ·)
        ((C.R.compatible (Nat.zero_le _) (f v)).trans (congrArg _ low))
    · have hf : CAt 1 f v := Lin.contDiff.contDiffAt.add
        ((drop.contDiff.contDiffAt.thenPost hr).thenPost (hs.smooth_N Λ))
      exact contDiffAt_id.sub (hf.thenPost (C.R.op _).contDiff.contDiffAt)

/-- Vanishing of the source on U is a closed invariant.
Therefore the input stays unchanged on U and the result is vacuum on V. -/
theorem directed (h : v ∈ C.dom) (hs : v ∈ symmetric 1)
    {U V : Set (X 3)} (hU : IsOpen U) (hr : C.R.Works U V)
    (hv : ∀ x ∈ U, Vacuum Λ (decode v) x) :
    (∀ x ∈ U, atX x (C.correct v) = atX x v) ∧
    (∀ x ∈ V, Vacuum Λ (decode (C.correct v)) x) := by
  have sv : Safe v := (C.spec h).start
  have he (x) (hx : x ∈ U) := (vacuum_iff _ (sv.good hs) _).mpr (hv x hx)
  have ha : ∀ x ∈ U, C.src v x = 0 := by
    refine (C.spec h).invariant {f | ∀ x ∈ U, f x = 0} ?_ he ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (observe x).continuous continuous_const
    · intro g hg hb x hx
      rw [Fld.add_apply, N_congr Λ hb sv.drop]
      · exact he x hx
      · filter_upwards [hU.mem_nhds hx] with y hy
        rw [map_sub]
        exact sub_eq_self.mpr ((hr g hg).1 y hy)
  obtain ⟨hb, hc⟩ := hr _ ha
  refine ⟨fun x hx => ?_, fun x hx => (vacuum_iff _ (good h hs) _).mp ?_⟩
  · rw [correct, map_sub, hb x hx, sub_zero]
  have hl : Lin (C.correct v) x = Lin v x - C.src v x := by
    rw [correct, map_sub, Fld.sub_apply, hc x hx]
  rw [Fld.add_apply, hl, eqn h, Fld.add_apply]
  abel

end Corrector

@[expose] public section

/-! ## Corrected family -/

/-- Controls: symmetric pairs vanishing on the pre side. -/
def knob (n : ℕ) (U : Set (X 3)) : Submodule ℝ (Pair (n+1)) :=
  symmetric _ ⊓ ⨅ x ∈ closure U, (atX x).ker

/-- Banach parameter. Type alias to keep field calculations light. -/
def Knob (n : ℕ) (U : Set (X 3)) := ↥(knob n U)

variable {U : Set (X 3)}

theorem mem_knob {v : Pair (n+1)} :
    v ∈ knob n U ↔ v ∈ symmetric (n+1) ∧ ∀ x ∈ closure U, atX x v = 0 := by
  simp [knob]

instance : NormedAddCommGroup (Knob n U) := (inferInstance : NormedAddCommGroup (knob n U))
instance : NormedSpace ℝ (Knob n U) := (inferInstance : NormedSpace ℝ (knob n U))

instance : CompleteSpace (Knob n U) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  simp only [knob, Submodule.coe_inf, Submodule.coe_iInf]
  exact (closed_symmetric _).inter (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => (atX _).isClosed_ker)

/-- Local family of perturbed encoded data (conditions at p). `bound`: its response
to an infinitesimal change q in the control is well approximated by q
itself if q nearly solves the linearized constraints. -/
structure Working (Λ : ℝ) (out : Knob n U → Pair (n+1)) (p : Knob n U) : Prop where
  reg : CAt 1 out p
  good : Good (out p)
  bound : ∃ B : ℝ, ∀ q : Knob n U,
    ‖fderiv ℝ (base ∘ out) p q - base q.val‖ ≤
      B * ‖linearize Λ (base (out p)) (base q.val)‖

end

/-- Correct the controlled perturbations. -/
theorem Corrector.workshop {C : Corrector Λ} {u : Pair (n+1)}
    (hu : u ∈ symmetric _) (h : base u ∈ C.dom) (U : Set (X 3)) :
    ∃ out : Knob n U → Pair (n+1), ∀ᶠ p in 𝓝 0, Working Λ out p ∧
      ∃ v ∈ C.dom, v ∈ symmetric 1 ∧ (∀ x ∈ U, atX x v = atX x u) ∧
        decode (out p) = decode (C.correct v) := by
  obtain ⟨w, hw⟩ := C.bootstrap n
  let L : Knob n U →L[ℝ] Pair (n+1) := (knob n U).subtypeL
  let v (p : Knob n U) := u + L p
  let D := (base ∘ v) ⁻¹' C.dom
  have vc : ContDiff ℝ 1 v := contDiff_const.add L.contDiff
  have ho : IsOpen D := C.open_dom.preimage (base.continuous.comp vc.continuous)
  have hs (p) : v p ∈ symmetric _ :=
    (symmetric _).add_mem hu (mem_knob.mp p.property).1
  have v0 : v 0 = u := (congrArg (u + ·) (map_zero L)).trans (add_zero u)
  have hz : base (v 0) ∈ C.dom := v0 ▸ h
  let out := w ∘ v
  have he (p) (hp : p ∈ D) : base (out p) = C.correct (base (v p)) :=
    (hw _ hp).1
  have hg (p) (hp : p ∈ D) : Good (base (out p)) := he _ hp ▸ good hp (hs p)
  refine ⟨out, (ho.eventually_mem hz).mono fun p hp =>
    ⟨⟨vc.contDiffAt.thenPost (hw _ hp).2, hg _ hp, ?_⟩, ?_⟩⟩
  · refine ⟨‖C.R.op 0‖ * 2, fun q => ?_⟩
    have dv : HasFDerivAt (base ∘ v) (base ∘L L) p :=
      (L.hasFDerivAt.const_add _).thenPost base.hasFDerivAt
    have df := dv.differentiableAt.thenPost (C.smooth _ hp).diff1
    have nev := ho.eventually_mem hp
    exact (IFT.derivative_bound Lin drop (N Λ) Safe (C.R.op 0)
      (w := base ∘ out) (fun _ h => h.smooth_N Λ) dv df
      (nev.mono fun _ => C.spec) (nev.mono he) q : _)
  · have hed : decode (base (out p)) = decode (C.correct (base (v p))) :=
      congrArg decode (he p hp)
    refine ⟨base (v p), hp, hs p, ?_, hed⟩
    intro x hx
    change atX x (u + L p) = _
    rw [map_add, add_eq_left]
    exact (mem_knob.mp p.property).2 x (subset_closure hx)

/-! ## Localization

Given data on a patch, first encode; then blend with constant flat data
to get periodic input. The cutoff equals one on a neighborhood of K. -/

open scoped ContDiff

variable {K W : Set (X 3)} {o : X 3}

structure Window (K W : Set (X 3)) where
  center : X 3
  patch : Set (X 3)
  mask : X 3 → ℝ
  small : tsupport mask ⊆ ball center 3
  domain : tsupport mask ⊆ W
  range (x : X 3) : mask x ∈ Icc (0:ℝ) 1
  reg : ContDiff ℝ ∞ mask
  one (x : X 3) : x ∈ patch → mask x = 1
  open_patch : IsOpen patch
  covers : K ⊆ patch

theorem window (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hπ : K ⊆ ball o 3) : Nonempty (Window K W) := by
  obtain ⟨f, hf, hs, h1, hr⟩ := cutoff_closed hK.isClosed (hW.inter isOpen_ball)
    (subset_inter hKW hπ)
  exact ⟨⟨o, interior {x | f x = 1}, f, hs.trans inter_subset_right, hs.trans inter_subset_left,
    hr, hf, fun _ hx => (interior_subset hx : _), isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (h1 x hx)⟩⟩

namespace Window
variable (T : Window K W)

theorem closure_small : closure T.patch ⊆ tsupport T.mask :=
  closure_mono fun x hx => show T.mask x ≠ 0 by rw [T.one _ hx]; exact one_ne_zero

theorem compact : IsCompact (tsupport T.mask) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport T.mask)
    (T.small.trans ball_subset_closedBall)

theorem patch_dom : T.patch ⊆ W :=
  subset_closure.trans (T.closure_small.trans T.domain)

theorem patch_small : T.patch ⊆ ball T.center 3 :=
  subset_closure.trans (T.closure_small.trans T.small)

/-- Agreement with localized data, blended with constant background b. -/
def Blend (b : M) (f g : X 3 → M) : Prop :=
  ∀ ⦃x⦄, x ∈ ball T.center 3.2 → g x = b + T.mask x • (f x - b)

variable {b : M} {f g : X 3 → M}

theorem mask_at (x : X 3) (n : ℕ) : CAt n T.mask x :=
  T.reg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

namespace Blend
variable {T}

theorem patch (h : T.Blend b f g) {x : X 3} (hx : x ∈ T.patch) : g x = f x := by
  rw [h, T.one _ hx, one_smul, add_sub_cancel]
  exact ball_subset_ball (by norm_num) (T.patch_small hx)

theorem mem {u : Fk n M} (h : T.Blend b f u.val)
    {S : Set M} (hs : Convex ℝ S) (hb : b ∈ S) (hf : ∀ x ∈ W, f x ∈ S) (x : X 3) : u x ∈ S := by
  obtain ⟨k, hk⟩ := shift T.center x
  rw [← u.has.per x k, h hk]
  by_cases hz : T.mask (x + step k) = 0
  · simpa [hz]
  exact hs.add_smul_sub_mem hb (hf _ (T.domain (subset_closure hz))) (T.range _)

theorem near (h : T.Blend b f g) {x : X 3} (hx : x ∈ ball T.center 3.2) :
    g =ᶠ[𝓝 x] fun y => b + T.mask y • (f y - b) :=
  (isOpen_ball.eventually_mem hx).mono fun _ hy => h hy

theorem off (h : T.Blend b f g) {x : X 3} (hx : x ∈ ball T.center 3.2)
    (hd : x ∉ tsupport T.mask) : g =ᶠ[𝓝 x] fun _ => b := by
  filter_upwards [h.near hx, notMem_tsupport_iff_eventuallyEq.mp hd] with y hy hm
  simp [hy, hm]

theorem reg (h : T.Blend b f g) (hf : ∀ x ∈ W, HAt (n+2) f x) {x : X 3}
    (hx : x ∈ ball T.center 3.2) : HAt (n+2) g x := by
  have hb : HAt (n+2) (fun _ => b) x := CAt.hAt contDiffAt_const
  by_cases hd : x ∈ tsupport T.mask
  · have hm := (T.mask_at x _).hAt.smul_field ((hf x (T.domain hd)).sub hb) (by omega)
    exact (hb.add hm).congr (h.near hx).symm
  · exact hb.congr (h.off hx hd).symm

end Blend

def field (n : ℕ) (b : M) (f : X 3 → M) : Fk n M :=
  Fld.bundle _ fun x => b + roll (fun y => T.mask y • (f y - b)) x

theorem blend (b : M) (hf : ∀ x ∈ W, HAt (n+2) f x) :
    T.Blend b f (T.field n b f).val := by
  let m (y : X 3) := T.mask y • (f y - b)
  have ms : Function.support m ⊆ ball T.center 3 :=
    (Function.support_smul_subset_left ..).trans ((subset_tsupport _).trans T.small)
  let g x := b + roll m x
  have h : T.Blend b f g := fun _ hx => congrArg (b + ·) (rolled ms hx)
  have hp : Per g := fun _ _ => congrArg (b + ·) (per_roll _ _ _)
  have hg (x) : HAt (n+2) g x := by
    obtain ⟨k, hk⟩ := shift T.center x
    have := (h.reg hf hk).comp_smooth (x := x) (g := (· + step k))
      (contDiffAt_id.add contDiffAt_const) (by simp [Function.Injective])
    exact this.congr (Eventually.of_forall fun y => hp y k)
  rw [field, Fld.val_bundle]
  · exact h
  exact has_nat_iff_hAt.mpr ⟨hp, hg⟩

end Window

@[expose] public section

structure RegularOn (n : ℕ) (W : Set (X 3)) (d : Data) : Prop where
  h (x : X 3) : x ∈ W → HAt (n+4) d.1 x
  k (x : X 3) : x ∈ W → HAt (n+3) d.2 x
  pos (x : X 3) : x ∈ W → (d.1 x).PosDef

/-- Slice data good through depth zero. -/
structure Slice (Λ : ℝ) (n : ℕ) (W : Set (X 3)) (c : X 3 → ℝ)
    (d : Data) : Prop extends RegularOn n W d where
  symm (x : X 3) : x ∈ W → (d.2 x).Symm
  vacuum (x : X 3) : x ∈ W → c x ≤ 0 → ConstraintsAt Λ d.1 d.2 x

/-- Vacuum correction over V matching d on nonpositive depths. -/
def Solves (Λ : ℝ) (V : Set (X 3)) (c : X 3 → ℝ) (d e : Data) : Prop :=
  ∀ x ∈ V, ConstraintsAt Λ e.1 e.2 x ∧
    (c x ≤ 0 → e.1 x = d.1 x ∧ e.2 x = d.2 x)

end

namespace Window
variable (T : Window K W) {d : Data} {c : X 3 → ℝ}

/-- Encode and embed the data. -/
def input (n : ℕ) (d : Data) : Pair (n+1) :=
  (T.field (n+2) (Mat.one 3) (HK.encode d).1, T.field (n+1) 0 (HK.encode d).2)

section

variable (hd : RegularOn n W d)
include hd

theorem input_h : T.Blend (Mat.one 3) (HK.encode d).1 (T.input n d).1.val :=
  T.blend _ fun x hx => (hd.h x hx).postcomp (by omega)
    ((HK.smooth_encH (hd.pos x hx).det_pos.ne').lower le_top)

theorem input_k : T.Blend 0 (HK.encode d).2 (T.input n d).2.val :=
  T.blend _ fun x hx =>
    (((hd.h x hx).of_le (Nat.le_succ _)).prod (hd.k x hx)).postcomp (by omega)
      ((HK.smooth_encK (hd.pos x hx).det_pos.ne' _).lower le_top)

theorem pos (x : X 3) : ((T.input n d).1 x).PosDef :=
  (T.input_h hd).mem Mat.convex_posDef Mat.PosDef.one
    (fun x hx => HK.posDef_encH (hd.pos x hx)) x

/-- Wherever v agrees with the input (in the patch), decoding recovers d. -/
theorem readout {x} (hx : x ∈ T.patch) {v : Pair 1}
    (he : atX x v = atX x (T.input n d)) :
    (decode v).1 x = d.1 x ∧ (decode v).2 x = d.2 x := by
  rw [atX_eq, atX_eq, (T.input_h hd).patch hx, (T.input_k hd).patch hx, Prod.mk.injEq] at he
  change HK.decH (v.1 x) = _ ∧ HK.decK (v.1 x) (v.2 x) = _
  rw [he.1, he.2]
  have hp := hd.pos x (T.patch_dom hx)
  exact ⟨HK.decH_encH hp.det_pos, HK.decK_encK hp _⟩

end

theorem symm (hd : Slice Λ n W c d) : T.input n d ∈ symmetric _ := by
  have hc : Convex ℝ {m : M | m.Symm} :=
    fun _ hx _ hy _ _ _ _ _ => (Mat.Symm.smul hx _).add (Mat.Symm.smul hy _)
  intro x
  exact ⟨(T.pos hd.toRegularOn x).symm,
    (T.input_k hd.toRegularOn).mem hc Mat.Symm.zero
      (fun y hy => HK.symm_encK (hd.pos y hy).symm (hd.symm y hy)) x⟩

/-- Choose a corrector, good on V even when the input cut and data vary.
Before correcting, we allow symmetric perturbations of the encoded
data fixed on the pre side (as long as we're in the open domain). -/
theorem corrector (Λ : ℝ) {d₀ : Data} {c₀ : X 3 → ℝ} (hK : IsCompact K)
    (hd₀ : RegularOn n W d₀) (hc₀ : COn 1 c₀ W)
    (hn : ∀ x ∈ K, c₀ x = 0 ∧ fderiv ℝ c₀ x ≠ 0) :
    ∃ (C : Corrector Λ), base (T.input n d₀) ∈ C.dom ∧
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ T.patch ∧
    ∃ ε > 0, ∀ ⦃k c d⦄, Slice Λ k W c d → Close T.patch c₀ c ε →
      ∀ ⦃v⦄, v ∈ C.dom → v ∈ symmetric 1 →
        (∀ x ∈ pre c T.patch, atX x v = atX x (T.input k d)) →
        Solves Λ V c d (decode (C.correct v)) := by
  have hv : Safe (drop (base (T.input n d₀))) := fun x => cone_of_pos (T.pos hd₀ x)
  obtain ⟨R, ⟨f, hf⟩, V, oV, KV, hV, ε, he, hR⟩ :=
    exists_repair hK T.open_patch T.covers T.patch_small (fun x hx => hc₀ x (T.patch_dom hx)) hn
      (IFT.fixed_point Lin drop (N Λ) Safe hv.eventually (hv.smooth_N Λ))
  obtain ⟨D, hD, ho, hv⟩ := _root_.mem_nhds_iff.mp hf
  let C : Corrector Λ := ⟨R, D, ho, f, fun _ h => (hD h).1, fun h => (hD h).2⟩
  refine ⟨C, hv, V, oV, KV, hV, ε, he, ?_⟩

  intro k c d hd hc v h hs hv
  obtain ⟨hn', hr⟩ := hR c hc
  have ou := pre_open T.open_patch
    (fun x hx => (hc x hx).1.continuousAt.continuousWithinAt)
  have vac (x) (hx : x ∈ pre c T.patch) : Vacuum Λ (decode v) x := by
    have agree := (ou.eventually_mem hx).mono
      (fun y hy => T.readout hd.toRegularOn hy.1 (hv y hy))
    exact (hd.vacuum x (T.patch_dom hx.1) hx.2.le).congr (agree.mono fun _ => And.left)
      (agree.mono fun _ => And.right)
  obtain ⟨he, hvac⟩ := Corrector.directed h hs ou hr vac

  have agree : EqOn (fun x => atX x (C.correct v)) (fun x => atX x (T.input k d))
      (pre c T.patch) := fun x hx => (he x hx).trans (hv x hx)
  have ct {j} (u : Pair j) : Continuous (fun x => atX x u) :=
    u.1.has.cont.prodMk u.2.has.cont
  intro x hx
  exact ⟨hvac x hx, fun hc => T.readout hd.toRegularOn (hV hx)
    (agree.closure (ct _) (ct _) (pre_closure T.open_patch (hV hx) (hn' x hx) hc))⟩

end Window

/-- Local slice family used in crossing. Controls are symmetric torus pairs
vanishing on U, where U lies on the pre side within a small box. -/
public theorem local_workshop {Λ : ℝ} {d : Data} {c : X 3 → ℝ}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (hπ : K ⊆ ball o 3)
    (hd : Slice Λ n W c d) (hc : COn 1 c W)
    (hn : ∀ x ∈ K, c x = 0 ∧ fderiv ℝ c x ≠ 0) :
    ∃ (V U : Set (X 3)), IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧
      (∀ x ∈ U, c x < 0) ∧
      (∃ y, V ∪ U ⊆ ball y 3) ∧
      ∃ S : Knob n U → Pair (n+1), ∀ᶠ p in 𝓝 0,
        Working Λ S p ∧ Solves Λ V c d (decode (S p)) := by
  obtain ⟨T⟩ := window hK hW hKW hπ
  obtain ⟨C, hC, V, oV, KV, hV, ε, he, h⟩ := T.corrector Λ hK hd.toRegularOn hc hn
  have ha : Close T.patch c c ε := fun x hx =>
    ⟨(hc x (T.patch_dom hx)).diff1, by simpa using he.le, by simpa using he.le⟩
  obtain ⟨S, hS⟩ := Corrector.workshop (T.symm hd) hC (pre c T.patch)
  refine ⟨V, _, oV, KV, hV.trans T.patch_dom, fun _ hx => hx.2,
    ⟨_, (union_subset hV (fun _ hx => hx.1)).trans T.patch_small⟩, S, ?_⟩
  filter_upwards [hS] with p hp
  obtain ⟨hw, v, hv, hs, hu, eh⟩ := hp
  exact ⟨hw, eh ▸ h hd ha hv hs hu⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Correction
