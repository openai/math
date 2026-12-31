module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Project
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.Tube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Ray construction on limiting exit caps

## Ray construction for the test-side propagation

A launch phase `ψ` need **not** satisfy the eikonal equation. We
launch rays using its (signed) spatial differential. Suppose this
ray family gives diffeomorphisms from launch events `y` to events
`x` a coordinate time duration `s` in the past. On the resulting tube
define `φ(s,x)=ψ(y)`. Contact invariance implies that the ray
covector is up to sign

`d_x φ − φ_s dt`,

where `φ_s` comes from the launch frequency defect. This gives the
eikonal and transport identities of the optical tube; see `Caps`,
`Tube` for their use (with precise signs for the correction terms).

We give quantitative criteria for the tube (`Flash.tube_price`),
in terms of just **forward** ray data and jets of that map, its differential's
invertibility, terminal and source conditions. We infer the bounds
for jets in tube coordinates; here we need a uniform cost function,
not a specific rate.

## Stability of forward beam data

For limiting painted launch configurations and actual operators and
labels converging to the named limits through sufficiently high order,
we will need caps with limited prices (and all-order internal caps too).
This file gives stability at individual limiting elliptic or exit directions,
at each duration of an exit segment.

We go forward: the map from launch variables to beam data converges
smoothly (through appropriate order), by bicharacteristic stability,
and the same-duration event
projection has invertible differential in the limit. Here the limit
of the metrics used for generating the beams need not be the originally
specified limiting metric, but is conformal to it.

Thus for actual rays infinitesimally close to that segment, the
forward costs are limited, the lift is injective and we meet all
geometric requirements (assuming the limit ran with an appropriate
guard against source contacts). `Flash` converts to tester cap costs.
By compactness of directions and testing at small scales this gives
the desired global caps; we can upgrade without shrinking the sets
to internal caps of all orders. See `Aligned.caps` at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter WJ Ultra Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

variable {I : Type}

/-! ## Forward data -/

/-- At a single parameter and direction: coefficients, phase, sign. -/
structure Flash (I : Type) where
  p : Coeff I
  ψ : V 4 → ℝ
  σ : ℝ

def coneMet (p : LC I ℂ) : Mat 4 4 :=
  (symmMat p.a)⁻¹

@[expose] public def Crosses (t : Trace) (x w : V 4) (δ : ℝ) : Prop :=
  ∀ r ∈ Icc t.a t.b, t.path r = x →
    r ∈ Ioo t.a t.b ∧ DifferentiableAt ℝ t.path r ∧ δ ≤ |w ⬝ᵥ deriv t.path r|

namespace Flash

variable (f : Flash I)

def g : Met := fun x => coneMet (f.p x)

def seed (y : V 4) : Phase := (sp y, aim f.σ f.ψ y)

/-- Coordinates `(s,y)` in forward construction; `(s,x)` after mapping. -/
abbrev Z := ℝ × V 4

def endTime (z : Z) := z.2 0 - z.1

def arrive (z : Z) := ray f.g (z.2 0) (f.seed z.2) (endTime z)

def F (z : Z) := tx (endTime z) (f.arrive z).1

def lift (z : Z) := (z.1, f.F z)

def k (z : Z) := f.σ • cov f.g (endTime z) (f.arrive z)

/-- Signed time-frequency correction at launch. -/
def slip (y : V 4) :=
  grad f.ψ y 0 - f.σ * cov f.g (y 0) (f.seed y) 0

/-- Predicted phase gradient after propagation. -/
def wave (z : Z) := f.k z + f.slip z.2 • dt

/-- Tube weight. -/
def lamp (z : Z) :=
  -(transVec (f.p (f.F z)) (f.k z)) 0 + (f.p (f.F z)).a 0 0 * f.slip z.2

/-- Forward data bundle to be controlled in a jet norm. -/
def beam (z : Z) : Z × ℝ × ℝ :=
  (f.lift z, f.ψ z.2, f.lamp z)

structure Launch (z : Z) : Prop where
  phase : ContDiffAt ℝ 2 f.ψ z.2
  sign : f.σ ^ 2 = 1
  lives : Lives f.g (z.2 0) (f.seed z.2) (endTime z)

end Flash

/-- Time and launch ranges of an exit tube. -/
structure Span where
  S : Set ℝ
  O : Set (V 4)
  h : ℝ
  open_S : IsOpen S
  open_O : IsOpen O
  pos : 0 < h
  interval : Icc 0 h ⊆ S

namespace Span

def zone (w : Span) : Set Flash.Z := w.S ×ˢ w.O

lemma op (w : Span) : IsOpen w.zone := w.open_S.prod w.open_O

end Span

namespace Flash

structure Light (f : Flash I) (K T : Set (V 4)) (path : Trace) (B h : ℝ) (z : Z) :
    Prop where
  launch : f.Launch z
  inside : f.F z ∈ K
  terminal : z.1 = h → f.F z ∈ T
  weight : B⁻¹ ≤ |f.lamp z|
  nonstationary : B⁻¹ ≤ ‖f.wave z‖
  clear : Crosses path (f.F z) (f.wave z) (B⁻¹)

/-- Geometric conditions for the exit tube, with margins priced at `B`.
Independent of differentiability cost. -/
structure Lights (f : Flash I) (w : Span) (K T : Set (V 4)) (path : Trace) (B : ℝ) :
    Prop where
  duration : w.h ≤ B
  inj : InjOn f.lift w.zone
  point : ∀ z ∈ w.zone, f.Light K T path B w.h z

/-- Cost for the forward jets (including a derivative for convenience). -/
def cost (f : Flash I) (m : ℕ) (z : Z) :=
  max ‖z‖ (max (jnorm (m+1) f.beam z) ‖(fderiv ℝ f.lift z).inverse‖)

structure PaidAt (f : Flash I) (m : ℕ) (C : ℝ) (z : Z) : Prop where
  cd : ContDiffAt ℝ ∞ f.beam z
  inv : (fderiv ℝ f.lift z).IsInvertible
  bound : f.cost m z ≤ C

end Flash

/-! ## Smooth inverse and jet estimate -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma inv_regular [CompleteSpace E] {f g : E → E} {x : E} (hc : ContDiffAt ℝ ∞ f x)
    (hd : (fderiv ℝ f x).IsInvertible) (left : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    map f (𝓝 x) = 𝓝 (f x) ∧ ContDiffAt ℝ ∞ g (f x) ∧
    ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  obtain ⟨L, eq⟩ := hd
  have h : HasFDerivAt f (L : E →L[ℝ] E) x := by
    rw [eq]; exact (hc.differentiableAt (by simp)).hasFDerivAt
  have d := hc.hasStrictFDerivAt' h (by simp)
  refine ⟨d.map_nhds_eq_of_equiv,
    (hc.to_localInverse h (by simp)).congr_of_eventuallyEq (d.localInverse_unique left), ?_⟩
  rw [← d.map_nhds_eq_of_equiv, eventually_map]
  exact left.mono fun _ h => congrArg f h

lemma diff_right {f : E → E} (x y : E) (h : DifferentiableAt ℝ f y) :
    (fderiv ℝ (fun z : E × E => f z.2 - z.1) (x, y)) ∘L .inr ℝ E E =
      fderiv ℝ f y := by
  have d := (h.hasFDerivAt.comp (x, y) (f := Prod.snd) (hasFDerivAt_snd)).sub hasFDerivAt_fst
  have m := d.fderiv
  ext v
  exact (DFunLike.congr_fun m (0, v)).trans (sub_zero _)

lemma fee_inverse [CompleteSpace E] {f g : Hy (E → E)} {x : Hy E} {m : ℕ}
    (hf : Fee (m+1) f x) (hx : ‖x‖ ≲ 1)
    (hd : UnitOn .base (fderiv ℝ f x)) (left : Ev (∀ᶠ y in 𝓝 x, g (f y) = y)) :
    Fee (m+1) g (f x) := by
  have e : Ev (x = g (f x)) := left.mono (fun h => h.self_of_nhds.symm)
  have reg := ((hf.cd.and hd.isInvertible).and left).mono
    (fun ⟨⟨c, d⟩, l⟩ => (inv_regular c d l).2)
  have r : Fee (m+1) (fun z : E × E => f z.2 - z.1) (f x, g (f x)) :=
    (hf.congr_point e).right.sub (Fee.left (f := fun y => y) (Fee.id hf.val))
  have j : JetAt .base (m+1) 1 (fun y => g y - g (f x)) (f x) := by
    refine r.jet.implicit (by omega) (hd.congr ?_)
      (reg.left.mono (fun c => c.continuousAt))
      (reg.right.mono (fun h => h.mono fun _ e => sub_eq_zero.mpr e))
    exact (e.and hf.cd).mono fun ⟨eq, c⟩ => by
      rw [← eq, diff_right _ _ (c.differentiableAt (by simp))]
  have b : ‖g (f x)‖ ≲ 1 := hx.congr (e.mono fun e => congrArg _ e) (.of_forall rfl)
  apply Fee.of_jet _ reg.left
  simpa only [sub_add_cancel] using j.add (Fee.const b).jet

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F × G} {U : Set E} {m : ℕ} {C : ℝ}

lemma Paid.fst (h : Paid m C U f) : Paid m C U (fun z => (f z).1) where
  cd x hx := (h.cd x hx).fst
  bound x hx := by
    have c := (h.cd x hx).of_le (finite_le m)
    exact (le_max_left ..).trans ((jnorm_prodMk c.fst c.snd).ge.trans (h.bound x hx))

lemma Paid.snd (h : Paid m C U f) : Paid m C U (fun z => (f z).2) where
  cd x hx := (h.cd x hx).snd
  bound x hx := by
    have c := (h.cd x hx).of_le (finite_le m)
    exact (le_max_right ..).trans ((jnorm_prodMk c.fst c.snd).ge.trans (h.bound x hx))

end

namespace Flash

/-- Tube data bundle from an inverse. -/
def back (f : Flash I) (g : Z → Z) (z : Z) :=
  (g z, (f.beam (g z)).2)

lemma prices (I : Type) (m : ℕ) (C : ℝ) :
    ∃ L : ℝ, 0 < L ∧ C ≤ L ∧
      ∀ (f : Flash I) (z : Z) (g : Z → Z), f.PaidAt m C z →
        (∀ᶠ y in 𝓝 z, g (f.lift y) = y) →
        jnorm m (f.back g) (f.lift z) ≤ L := by
  let P (fz : Flash I × Z × (Z → Z)) :=
    fz.1.PaidAt m C fz.2.1 ∧ (∀ᶠ y in 𝓝 fz.2.1, fz.2.2 (fz.1.lift y) = y)
  obtain ⟨L, pos, b⟩ := uniformizeBound P
    (fun fz => jnorm m (fz.1.back fz.2.2) (fz.1.lift fz.2.1)) (fun _ => 1)
    (fun fz hp => by
      let f : Hy (Flash I) := fz.1
      let z : Hy Z := fz.2.1
      let g : Hy (Z → Z) := fz.2.2
      have h : Ev (f.PaidAt m C z) := hp.left
      have c := h.mono (·.bound)
      simp only [cost, max_le_iff] at c
      have beam : Fee (m+1) f.beam z :=
        ⟨h.mono (·.cd), .trans (.of_le (.of_forall (jnorm_nonneg ..)) c.right.left) (.const _)⟩
      have inv : Fee (m+1) g (f.lift z) :=
        fee_inverse (f := f.lift) beam.fst
          (.trans (.of_le (.of_forall (norm_nonneg _)) c.left) (.const _))
          ⟨h.mono (·.inv), Budget.bound_base.mpr (.trans
            (.of_le (.of_forall (norm_nonneg _)) c.right.right) (.const _))⟩
          hp.right
      have n : Fee (m+1) (f.back g) (f.lift z) := inv.prod
        ((beam.snd.congr_point (hp.mono fun h => h.2.self_of_nhds.symm)).comp inv)
      exact (n.mono m.le_succ).bound)
  refine ⟨max L C, pos.trans_le (le_max_left ..), le_max_right .., fun f z g h l => ?_⟩
  have w := le_of_abs_le (ev_const.mp b (f, z, g) ⟨h, l⟩)
  rw [abs_one, mul_one] at w
  exact w.trans (le_max_left ..)

/-! ## Differential identities -/

namespace Launch

variable {f : Flash I} {z : Z}

lemma in_wave (h : f.Launch z) :
    grad f.ψ z.2 =
      f.σ • cov f.g (z.2 0) (f.seed z.2) + f.slip z.2 • dt := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [slip, dt]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dt,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), smul_zero, add_zero]
    change _ = f.σ • f.σ • grad f.ψ z.2 j.succ
    rw [smul_smul, ← pow_two, h.sign, one_smul]

/-- Formula for the phase differential via ray contact invariance. -/
lemma pull (h : f.Launch z) {c : ℝ → Z} (eq : z = c 0)
    {v u : Z} (dc : HasDerivAt c v 0) (dl : HasDerivAt (f.lift ∘ c) u 0) :
    fderiv ℝ f.ψ z.2 v.2 = f.slip z.2 * u.1 + f.wave z ⬝ᵥ u.2 := by
  subst z
  have aq : DifferentiableAt ℝ (aim f.σ f.ψ) (c 0).2 :=
    (contDiff_sp.contDiffAt.fun_comp (c 0).2 ((contDiffAt_const (c := f.σ)).smul
      (h.phase.grad (by decide : (1 : ℕ∞ω) + 1 ≤ 2)))).differentiableAt one_ne_zero
  have dc1 : HasDerivAt (fun x => (c x).1) v.1 0 := dc.fst
  have dc2 : HasDerivAt (fun x => (c x).2) v.2 0 := dc.snd
  have ds := hasDerivAt_pi.mp dc.snd 0
  have de := dc2.sp.prodMk (aq.hasFDerivAt.comp_hasDerivAt _ dc2)
  have time := ds.sub dc1
  have w := h.lives.contact_curve (s := fun r => (c r).2 0)
    (e := fun r => f.seed (c r).2) (t := fun r => endTime (c r)) ds de time dl.snd
  simp only [tx_sp] at w
  have a : u.1 = v.1 := (dc1.unique dl.fst).symm
  have b : u.2 0 = v.2 0 - v.1 := (time.unique (hasDerivAt_pi.mp dl.snd 0)).symm
  rw [← grad_dot, h.in_wave]
  simp only [wave, k, arrive, add_dotProduct, smul_dotProduct, dt,
    single_one_dotProduct, smul_eq_mul, w, a, b]
  ring

lemma phase_pullback (h : f.Launch z) (dd : DifferentiableAt ℝ f.lift z)
    (inv : (fderiv ℝ f.lift z).IsInvertible)
    {φ : Z → ℝ} (dφ : DifferentiableAt ℝ φ (f.lift z))
    (eq : ∀ᶠ y in 𝓝 z, φ (f.lift y) = f.ψ y.2) (u : Z) :
    fderiv ℝ φ (f.lift z) u = f.slip z.2 * u.1 + f.wave z ⬝ᵥ u.2 := by
  obtain ⟨v, rfl⟩ := inv.surjective u
  obtain ⟨c, rfl, dc⟩ := exists_curve z v
  have dl := dd.hasFDerivAt.comp_hasDerivAt _ dc
  have de := (h.phase.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun r => (c r).2) _ dc.snd
  rw [← h.pull rfl dc dl]
  exact (dφ.hasFDerivAt.comp_hasDerivAt _ dl).unique
    (de.congr_of_eventuallyEq (dc.continuousAt.eventually eq))

lemma sym (h : f.Launch z) :
    (f.g (f.F z))⁻¹ = symmMat (f.p (f.F z)).a := by
  have n : Matrix.det (f.g (f.F z)) ≠ 0 := h.lives.finish.1.sliced.det_ne
  rw [g, coneMet, Matrix.det_nonsing_inv] at n
  rw [g, coneMet, Matrix.nonsing_inv_nonsing_inv]
  exact isUnit_iff_ne_zero.mpr fun e => n (by rw [e]; simp)

lemma null (h : f.Launch z) :
    bil (f.p (f.F z)).a (f.k z) (f.k z) = 0 := by
  have n : bil (f.g (f.F z))⁻¹ (f.k z) (f.k z) = 0 := by
    have m := (wav_spec h.lives.finish.1.sliced h.lives.finish.2).null
    rw [k, bil_smul_smul]
    exact mul_eq_zero_of_right _ m
  rw [h.sym, symmMat_apply, bil, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_add, ← bil, ← bil, bil_transpose,
    ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at n
  exact n

lemma eikonal (h : f.Launch z) :
    symbol (f.p (f.F z)) (f.wave z) = f.lamp z * f.slip z.2 := by
  let p := f.p (f.F z)
  have m (u : V 4) : bil p.a dt u + bil p.a u dt = -(transVec p u) 0 := by
    rw [← bil_transpose _ dt u, bil, bil, ← dotProduct_add, dt,
      ← Matrix.add_mulVec, single_one_dotProduct, transVec, Pi.neg_apply, neg_neg]
  have n : bil p.a dt dt = p.a 0 0 := bil_single ..
  simp only [wave, lamp, symbol, bil_add_left, bil_add_right, bil_smul_left,
    bil_smul_right, h.null]
  rw [← m, n]
  ring

def velEnd (f : Flash I) (z : Z) :=
  tang (f.g (f.F z)) (f.arrive z).2

lemma speed_factor (h : f.Launch z) :
    ∃ a : ℝ, a ≠ 0 ∧ transVec (f.p (f.F z)) (f.k z) = a • velEnd f z := by
  let G := f.g (f.F z)
  let u := (f.arrive z).2
  have m : G⁻¹ *ᵥ wav G u = aff G u • velEnd f z :=
    raise_wav h.lives.finish.1.sliced h.lives.finish.2
  refine ⟨-(2 * f.σ * aff G u), neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero two_ne_zero ?_) (aff_neg h.lives.finish.1.sliced h.lives.finish.2).ne), ?_⟩
  · exact fun e => one_ne_zero (by rw [← h.sign, e]; norm_num)
  · rw [neg_smul, mul_smul, ← m, mul_smul, ← Matrix.mulVec_smul, ← Matrix.smul_mulVec,
      show G⁻¹ = _ from h.sym, symmMat_apply, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    rfl

lemma speed_ne (h : f.Launch z) : transVec (f.p (f.F z)) (f.k z) 0 ≠ 0 := by
  obtain ⟨a, ha, m⟩ := h.speed_factor
  rw [m, velEnd, Pi.smul_apply, tang, tx_zero, smul_eq_mul, mul_one]
  exact ha

lemma tangent (h : f.Launch z) :
    HasDerivAt (fun s => f.F (s, z.2)) (-velEnd f z) z.1 := by
  have d := h.lives.base_deriv.scomp z.1 (h := fun s => z.2 0 - s)
    ((hasDerivAt_const ..).sub (hasDerivAt_id' _))
  rw [zero_sub, neg_one_smul] at d
  exact d

/-- The drift vector is proportional to the ray tangent
(the vector for increasing the duration). -/
lemma drift_eq (h : f.Launch z) :
    ∃ a : ℝ,
      (f.lamp z, transVec (f.p (f.F z)) (f.wave z))
        - f.slip z.2 • slipVec (f.p (f.F z)) =
      a • (1, -velEnd f z) := by
  obtain ⟨a, _, m⟩ := h.speed_factor
  refine ⟨-a, Prod.ext ?_ ?_⟩
  · simp only [slipVec, lamp, m, Pi.smul_apply, velEnd, tang, tx_zero, Prod.fst_sub,
      Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [slipVec, Prod.snd_sub, Prod.smul_snd]
    rw [neg_smul_neg, ← m]
    unfold transVec
    rw [wave, Matrix.mulVec_add, Matrix.mulVec_smul, smul_neg, neg_add, add_sub_cancel_right]

lemma transport (h : f.Launch z) {Y : Z → V 4}
    (dY : DifferentiableAt ℝ Y (f.lift z)) (eq : ∀ᶠ y in 𝓝 z, Y (f.lift y) = y.2) :
    fderiv ℝ Y (f.lift z)
      ((f.lamp z, transVec (f.p (f.F z)) (f.wave z)) -
        f.slip z.2 • slipVec (f.p (f.F z))) = 0 := by
  have n := dY.hasFDerivAt.comp_hasDerivAt z.1 (f := fun s => f.lift (s, z.2))
    ((hasDerivAt_id' _).prodMk h.tangent)
  have e : HasDerivAt (fun s => Y (f.lift (s, z.2))) 0 z.1 :=
    (hasDerivAt_const z.1 z.2).congr_of_eventuallyEq
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually eq)
  obtain ⟨a, m⟩ := h.drift_eq
  rw [m, map_smul, n.unique e, smul_zero]

end Launch

/-! ## Produce the tube -/

def tube (f : Flash I) (w : Span) (g : Z → Z) : Tube where
  h := w.h
  S := w.S
  O := w.O
  D := f.lift '' w.zone
  F := f.F
  Y z := (g z).2
  φ z := f.ψ (g z).2
  L z := f.lamp (g z)

variable {f : Flash I} {z : Z} {w : Span}

lemma focus_k {φ : Z → ℝ} (d : DifferentiableAt ℝ φ z)
    (k : V 4) (h : ∀ u : V 4, fderiv ℝ φ z (0, u) = k ⬝ᵥ u) :
    grad (sectionAt z.1 φ) z.2 = k := by
  rw [← sub_eq_zero, ← dotProduct_eq_zero_iff]
  intro u
  rw [sub_dotProduct, grad_dot, ← h u]
  exact sub_eq_zero.mpr (prod_right d u).symm

/-- Eikonal, transport and pointwise tests at a launch. -/
lemma Launch.tube_at {g : Z → Z} (w : Span) (h : f.Launch z)
    (dd : DifferentiableAt ℝ f.lift z) (inv : (fderiv ℝ f.lift z).IsInvertible)
    (d : ContDiffAt ℝ ∞ (f.back g) (f.lift z))
    (left : ∀ᶠ y in 𝓝 z, g (f.lift y) = y) :
    let t := f.tube w g
    let x := f.lift z
    t.L x = f.lamp z ∧
    t.k x = f.wave z ∧
    symbol (f.p x.2) (t.k x) = t.L x * durDeriv t.φ x ∧
    fderiv ℝ t.Y x (t.drift f.p x) = 0 := by
  intro t x
  have dφ : DifferentiableAt ℝ t.φ x := d.snd.fst.differentiableAt (by simp)
  have a := h.phase_pullback dd inv dφ (left.mono fun _ e => congrArg (fun y : Z => f.ψ y.2) e)
  have k : t.k x = f.wave z := focus_k dφ _ fun u => by simpa using a (0, u)
  have s : durDeriv t.φ x = f.slip z.2 := by simpa [durDeriv] using a (1, 0)
  have l : t.L x = f.lamp z := congrArg f.lamp left.self_of_nhds
  refine ⟨l, k, by rw [k, l, s]; exact h.eikonal, ?_⟩
  rw [Tube.drift, k, l, s]
  exact h.transport (Y := t.Y) (d.fst.snd.differentiableAt (by simp))
    (left.mono fun _ e => congrArg Prod.snd e)

lemma translate_clear {φ : Z → ℝ} {s r : ℝ} {y : ℝ → V 4}
    (dφ : DifferentiableAt ℝ φ (s, y r)) (dy : DifferentiableAt ℝ y r) :
    deriv (sectionAt s φ ∘ y) r = grad (sectionAt s φ) (y r) ⬝ᵥ deriv y r := by
  have d : DifferentiableAt ℝ (sectionAt s φ) (y r) :=
    dφ.comp (f := fun x => (s, x)) (y r) (differentiableAt_const s |>.prodMk differentiableAt_id)
  rw [grad_dot]
  exact (d.hasFDerivAt.comp_hasDerivAt r dy.hasDerivAt).deriv

lemma launch_zero (f : Flash I) (y : V 4) : f.lift (0, y) = (0, y) := by
  simp [lift, F, arrive, endTime, seed]

/-- Transfer the forward criteria and costs to a full tube. -/
theorem tube_price (I : Type) (m : ℕ) (C : ℝ) :
    ∃ L : ℝ, 0 < L ∧ C ≤ L ∧
      ∀ (f : Flash I) (w : Span) (U K T : Set (V 4)) (path : Trace) (B : ℝ), 0 < B →
        U ⊆ w.O → f.Lights w K T path B →
        (∀ z ∈ w.zone, f.PaidAt m C z) →
        ∀ G, B ≤ G → L ≤ G →
        ∃ t : Tube, t.Good m G U K T path f.p f.ψ := by
  obtain ⟨L, hp, le, price⟩ := prices I m C
  refine ⟨L, hp, le, fun f w U K T path B hb hu h pay G bg lg => ?_⟩
  let g := Function.invFunOn f.lift w.zone
  have left : LeftInvOn g f.lift w.zone := h.inj.leftInvOn_invFunOn
  have germ z hz : ∀ᶠ y in 𝓝 z, g (f.lift y) = y :=
    (w.op.eventually_mem hz).mono fun _ hy => left hy
  have reg z hz := inv_regular (f := f.lift) (pay z hz).cd.fst (pay z hz).inv (germ z hz)
  let t := f.tube w g
  have back : Paid m G t.D (f.back g) := by
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      have c := (reg z hz).2.1
      exact c.prodMk (((left hz).symm ▸ (pay z hz).cd.snd).fun_comp _ c)
    · rintro _ ⟨z, hz, rfl⟩
      exact (price f z g (pay z hz) (germ z hz)).trans lg
  have fore : Paid m G w.zone f.beam := by
    refine ⟨fun z hz => (pay z hz).cd, fun z hz => ?_⟩
    have b := (pay z hz).bound
    simp only [cost, max_le_iff] at b
    exact (jnorm_mono m.le_succ).trans (b.2.1.trans (le.trans lg))
  have data z hz := (h.point z hz).launch.tube_at w
    ((pay z hz).cd.fst.differentiableAt (by simp)) (pay z hz).inv
    (back.cd _ ⟨z, hz, rfl⟩) (germ z hz)
  have y z hz : t.Y (f.lift z) = z.2 := congrArg Prod.snd (left hz)
  have entry y (hy : y ∈ U) : (0, y) ∈ w.zone :=
    ⟨w.interval (left_mem_Icc.mpr w.pos.le), hu hy⟩
  have lo : G⁻¹ ≤ B⁻¹ := inv_anti₀ hb bg
  refine ⟨t, {
    open_S := w.open_S
    open_O := w.open_O
    open_D := ?_
    interval := w.interval
    pos := w.pos
    duration := h.duration.trans bg
    subset := ?_
    F := fore.fst.snd
    Y := back.fst.snd
    phase := back.snd.fst
    weight := back.snd.snd
    to_chart := ?_
    from_chart := fun z hz => ⟨⟨z, hz, rfl⟩, y z hz⟩
    entry := fun y hy => ⟨_, entry y hy, f.launch_zero y⟩
    launch := ?_
    terminal := ?_
    eikonal := ?_
    transport := ?_
    elliptic_weight := ?_
    nonstationary := ?_
    transverse := ?_
  }⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z, hz, rfl⟩
    rw [← (reg z hz).1]
    exact image_mem_map (w.op.mem_nhds hz)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1, (h.point z hz).inside⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [y z hz]
    exact ⟨hz.2, rfl⟩
  · intro x hx
    have e := left (entry x hx)
    rw [launch_zero] at e
    exact congrArg (fun z : Z => f.ψ z.2) e
  · rintro x ⟨z, hz, e⟩
    have a : f.F z = x := congrArg Prod.snd e
    rw [← a]
    exact (h.point z hz).terminal (congrArg Prod.fst e)
  · rintro _ ⟨z, hz, rfl⟩
    exact (data z hz).2.2.1
  · rintro _ ⟨z, hz, rfl⟩
    exact (data z hz).2.2.2
  · rintro _ ⟨z, hz, rfl⟩
    rw [(data z hz).1]
    exact lo.trans ((h.point z hz).weight)
  · rintro _ ⟨z, hz, rfl⟩
    rw [(data z hz).2.1]
    exact lo.trans ((h.point z hz).nonstationary)
  · rintro s _ r hr ⟨z, hz, e⟩
    obtain ⟨i, d, w⟩ := (h.point z hz).clear r hr (congrArg Prod.snd e.symm)
    refine ⟨i, ?_⟩
    have a : (s, path.path r) ∈ t.D := ⟨z, hz, e⟩
    have c : ContDiffAt ℝ ∞ t.φ _ := back.snd.fst.cd _ a
    rw [translate_clear (c.differentiableAt (by simp)) d]
    change G⁻¹ ≤ |t.k (s, path.path r) ⬝ᵥ _|
    rw [← e, (data z hz).2.1]
    exact lo.trans w

end Flash

end

open Flash

/-! ## Local smooth convergence with internal smoothness -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ}

@[expose] public section

/-- Local smooth convergence through order `m`, with additional
internal smoothness. -/
structure Focus (m : ℕ) (f : Hy (E → F)) (g : E → F) (x : E) : Prop where
  tends : TendsCAt m uf @f g x
  cd {y : Hy E} : Near (𝓝 x) y → Ev (ContDiffAt ℝ ∞ f y)

end

namespace Focus

variable {f : Hy (E → F)} {g : E → F} {x : E}

public lemma val (h : Focus m f g x) {y : Hy E} (hy : Near (𝓝 x) y) :
    Near (𝓝 (g x)) (f y) :=
  h.tends.tendsto_apply hy.tendsto

public lemma of_le {k : ℕ} (h : Focus m f g x) (l : k ≤ m) : Focus k f g x where
  tends := h.tends.of_le (by exact_mod_cast l)
  cd := h.cd

lemma prodMk {a : Hy (E → G)} {b : E → G} (h : Focus m f g x) (k : Focus m a b x) :
    Focus m (fun y => (f y, a y)) (fun y => (g y, b y)) x where
  tends := h.tends.prodMk k.tends
  cd hy := ((h.cd hy).and (k.cd hy)).mono fun ⟨d, e⟩ => d.prodMk e

lemma andThen {a : Hy (F → G)} {b : F → G} (h : Focus m f g x) (k : Focus m a b (g x)) :
    Focus m (fun y => a (f y)) (fun y => b (g y)) x where
  tends := h.tends.andThen k.tends
  cd hy := ((h.cd hy).and (k.cd (h.val hy))).mono fun ⟨d, e⟩ => e.comp _ d

lemma fixedAt (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) : Focus m g g x where
  tends := (hg.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt
  cd hy := hy.ev hg

public lemma fixed (hg : ContDiff ℝ ∞ g) : Focus m g g x :=
  fixedAt (.of_forall fun _ => hg.contDiffAt)

lemma post (h : Focus m f g x) {a : F → G} (ha : ContDiff ℝ ∞ a) :
    Focus m (fun y => a (f y)) (fun y => a (g y)) x :=
  h.andThen (fixed ha)

lemma analytic (h : Focus m f g x) {a : F → G} (ha : ContDiffAt ℝ ω a (g x)) :
    Focus m (fun y => a (f y)) (fun y => a (g y)) x :=
  h.andThen (fixedAt ((ha.eventually (by decide)).mono fun _ h => h.of_le le_top))

lemma fderiv2 {f : Hy (E × F → G)} {g : E × F → G} {p : E × F}
    (h : Focus (m+1) f g p) :
    Focus m (fun y => fderiv ℝ (sectionAt y.1 f) y.2)
      (fun y => fderiv ℝ (sectionAt y.1 g) y.2) p where
  tends := h.tends.fderiv2 (by simp)
  cd hy := (h.cd hy).mono fun c =>
    ((c.tendsCAt (l := pure ())).fderiv2 (by simp)).contDiffAt

lemma grad2 {f : Hy (E × V 4 → ℝ)} {g : E × V 4 → ℝ} {p : E × V 4}
    (h : Focus (m+1) f g p) :
    Focus m (fun y => grad (sectionAt y.1 f) y.2)
      (fun y => grad (sectionAt y.1 g) y.2) p :=
  h.fderiv2.post (a := fun L i => L (Pi.single i 1))
    (contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const)

end Focus

end

variable {Θ I : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {m n : ℕ}

lemma ray_focus [CompleteSpace Θ] {G : Hy (Θ → Met)} {g : Θ → Met}
    {a : Θ} {s t : ℝ} {e : Phase} (hm : 1 ≤ m)
    (hl : Lives (g a) s e t)
    (hp : Along (g a) s e t fun z => PlotAt (↑m + 1) uf @G g (a, z))
    (hc : Along (g a) s e t fun z =>
      ∀ y : Hy (Θ × V 4), Near (𝓝 (a, z)) y →
        Ev (ContDiffAt ℝ ∞ (fun v => G v.1 v.2) y)) :
    Focus m (fun v => inputs (ray (G v.1)) v.2)
      (fun v => inputs (ray (g v.1)) v.2) (a, s, e, t) ∧
    ∀ y : Hy (Θ × ℝ × Phase × ℝ), Near (𝓝 (a, s, e, t)) y →
      Ev (Lives (G y.1) y.2.1 y.2.2.1 y.2.2.2) := by
  have m1 : 1 ≤ (m : ℕ∞ω) := by exact_mod_cast hm
  have mw : (m : ℕ∞ω) ≠ ω := by simp
  obtain ⟨ht, liv, -⟩ := hl.tends_param m1 mw hp
  refine ⟨⟨ht, ?_⟩, fun y hy => hy.index_pair.ev liv⟩
  intro y hy
  let U : Hy (Set (V 4)) := {z | FamilyAt (∞+1) G (y.1, z)}
  have th : Ev (Through (G y.1) U y.2.1 y.2.2.1 y.2.2.2) := by
    refine eventually_through (g := g a) (e := e)
      hy.snd.fst.tendsto hy.snd.snd.snd.tendsto (hy.index_pair.ev liv) ?_ ?_
    · intro u hu
      have h := ((hl.sub hu).tends_param m1 mw (hp.sub hu)).1.tendsto.comp
        (tendsto_fst.prodMk ((hy.fst.tendsto.comp tendsto_fst).prodMk_nhds
          ((hy.snd.fst.tendsto.comp tendsto_fst).prodMk_nhds
            ((hy.snd.snd.fst.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd))))
      exact h
    · intro u hu
      refine (eventually_prod_near (fun x => x ∈ U)).mpr fun x hx => ?_
      have n := hy.fst.prodMk hx
      exact ((hc u hu _ n).and
        (n.index_pair.ev (hp u hu).eventually_regular.eventually_snd)).mono
          fun ⟨c, r⟩ => ⟨c.of_le (by simp), r.mono fun _ h => h.sliced⟩
  exact th.mono fun h => h.lives.cd_param (by decide) (by decide) h.mem

/-! ## The shadow set-up -/

@[expose] public section

/-- Smooth convergence at the reference parameter. -/
structure Aligned [Fintype I] (m : ℕ) (b : SweepBase) (a : Θ)
    (o : Hy (Optics Θ I n)) (o₀ : Optics Θ I n) : Prop where
  coef : ∀ x ∈ b.Ω, Focus (m+2) o.p o₀.p (a, x)
  principal : ∀ x ∈ b.Ω, ∃ c : ℝ, 0 < c ∧ (o₀.p (a, x)).a = c • (b.g x)⁻¹
  label : Focus (m+2) o.label o₀.label (a, b.z)

end

namespace Optics

-- The direction is taken together with the parameter.

def flash (o : Optics Θ I n) (σ : ℝ) (q : V n × Θ) : Flash I where
  p := sectionAt q.2 o.p
  ψ := sectionAt q.2 (o.phase q.1)
  σ := σ

def beam (o : Optics Θ I n) (σ : ℝ) (v : (V n × Θ) × Z) :=
  (o.flash σ v.1).beam v.2

def metric (o : Optics Θ I n) (a : Θ) : Met := fun x => coneMet (o.p (a, x))

def note (o : Optics Θ I n) (v : (V n × Θ) × V 4) :=
  o.phase v.1.1 (v.1.2, v.2)

def dnote (o : Optics Θ I n) (v : (V n × Θ) × V 4) :=
  grad (sectionAt v.1 o.note) v.2

end Optics

variable [Fintype I] {b : SweepBase} {a : Θ}
  {o : Hy (Optics Θ I n)} {o₀ : Optics Θ I n}

namespace Aligned

variable (h : Aligned m b a o o₀)

include h

lemma conformal (x) (hx : x ∈ b.Ω) :
    ∃ c : ℝ, 0 < c ∧ o₀.metric a x = c • b.g x := by
  obtain ⟨c, hp, e⟩ := h.principal x hx
  have s := (b.regular x hx).sliced
  refine ⟨c⁻¹, inv_pos.mpr hp, ?_⟩
  rw [Optics.metric, coneMet, e, symmMat_of_isSymm (s.isSymm.inv.smul c),
    mat_inv_real_smul, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr s.det_ne)]

lemma sliced (x) (hx : x ∈ b.Ω) : Sliced (o₀.metric a x) := by
  obtain ⟨_, hp, e⟩ := h.conformal x hx
  rw [e, sliced_smul_iff hp]
  exact (b.regular x hx).sliced

lemma metric (x) (hx : x ∈ b.Ω) :
    Focus (m+2) (fun v => o.metric v.1 v.2) (fun v => o₀.metric v.1 v.2) (a, x) := by
  have n := (h.sliced x hx).det_ne
  rw [Optics.metric, coneMet, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ne, inv_eq_zero] at n
  apply (h.coef x hx).analytic (a := coneMet)
  have c : ContDiff ℝ ω (fun p : LC I ℂ => symmMat p.a) :=
    (symmMat (ι := Fin 4)).contDiff.comp contDiff_fst
  exact c.contDiffAt.matrix_inv n

lemma plot (x) (hx : x ∈ b.Ω) :
    PlotAt (↑(m+1 : ℕ) + 1) uf (fun i => (@o i).metric) o₀.metric (a, x) :=
  plotAt_of_symm (h.metric x hx).tends
    (by exact_mod_cast (by omega : 2 ≤ m+1+1)) (h.sliced x hx)
    (.of_forall fun _ => (isSymm_symmMat _).inv)
    (.of_forall fun _ => (isSymm_symmMat _).inv)

lemma regular (x) (hx : x ∈ b.Ω) : Regular (o₀.metric a) x :=
  (h.plot x hx).regular.self_of_nhds

lemma note (ξ) : Focus (m+2) o.note o₀.note ((ξ, a), b.z) := by
  have f := Focus.fixed (m := m+2) (x := ((ξ, a), b.z)) (contDiff_fst.snd.prodMk contDiff_snd)
  have q := (Focus.fixed contDiff_fst.fst).prodMk (f.andThen h.label)
  exact q.post (contDiff_fst.dotProduct contDiff_snd)

lemma dnote (ξ) : Focus (m+1) o.dnote o₀.dnote ((ξ, a), b.z) :=
  (h.note ξ).grad2

/-- At an elliptic direction, gradient and symbol have margins. -/
lemma elliptic {ξ : V n}
    (hne : let k := grad (tune (sectionAt a o₀.label) ξ) b.z
           bil (b.g b.z)⁻¹ k k ≠ 0)
    {q : Hy (V n × Θ)} (hq : Near (𝓝 (ξ, a)) q)
    {x : Hy (V 4)} (hx : Near (𝓝 b.z) x)
    {δ : Hy ℝ} (hd : Near (𝓝 0) δ) :
    Ev (let k := grad (sectionAt q.2 (o.phase q.1)) x
        δ ≤ ‖k‖ ∧ δ ≤ |symbol (o.p (q.2, x)) k|) := by
  let k := o₀.dnote ((ξ, a), b.z)
  change bil _ k k ≠ 0 at hne
  have nk := (h.dnote ξ).val (hq.prodMk hx)
  have kp : 0 < ‖k‖ := norm_pos_iff.mpr fun e => hne (by simp [e, bil])
  have c : ContDiff ℝ ∞ (fun p : LC I ℂ × V 4 => symbol p.1 p.2) :=
    contDiff_fst.fst.bil contDiff_snd contDiff_snd
  have ns := (((h.coef _ b.here).val (hq.snd.prodMk hx)).prodMk nk).map_nhds
    c.continuous.continuousAt
  have sp : 0 < |symbol (o₀.p (a, b.z)) k| := by
    obtain ⟨_, pos, e⟩ := h.principal _ b.here
    rw [abs_pos, symbol, e, smul_bil]
    exact mul_ne_zero pos.ne' hne
  exact ((hd.tendsto.eventually_lt nk.norm.tendsto kp).and
    (hd.tendsto.eventually_lt ns.tendsto.abs sp)).mono fun _ h => ⟨h.1.le, h.2.le⟩

lemma seed (ξ σ) :
    Focus (m+1) (fun v => (o.flash σ v.1).seed v.2)
      (fun v => (o₀.flash σ v.1).seed v.2) ((ξ, a), b.z) := by
  have c : ContDiff ℝ ∞ (fun k : V 4 => sp (σ • k)) :=
    contDiff_sp.comp (contDiff_id.const_smul σ)
  exact (Focus.fixed (contDiff_sp.comp contDiff_snd)).prodMk ((h.dnote ξ).post c)

lemma slip (ξ σ) (hne : ((o₀.flash σ (ξ, a)).seed b.z).2 ≠ 0) :
    Focus (m+1) (fun v => (o.flash σ v.1).slip v.2)
      (fun v => (o₀.flash σ v.1).slip v.2) ((ξ, a), b.z) := by
  have met := (Focus.fixed (x := ((ξ, a), b.z)) (contDiff_fst.snd.prodMk contDiff_snd)).andThen
    ((h.metric _ b.here).of_le (Nat.le_succ _))
  have wave := (met.prodMk ((h.seed ξ σ).post contDiff_snd)).analytic
    (cd_wav (h.sliced _ b.here) hne)
  have c : ContDiff ℝ ∞ (fun v : V 4 × V 4 => v.1 0 - σ * v.2 0) := by fun_prop
  simp only [Flash.slip, cov, Flash.seed, tx_sp]
  exact ((h.dnote ξ).prodMk wave).post c

end Aligned

lemma cd_lamp :
    ContDiff ℝ ∞ (fun p : LC I ℂ × V 4 × ℝ =>
      - transVec p.1 p.2.1 0 + p.1.a 0 0 * p.2.2) := by
  have a : ContDiff ℝ ∞ (fun p : LC I ℂ × V 4 × ℝ => p.1.a) := contDiff_fst.fst
  have t := ((a.add a.matrix_transpose).matrix_mulVec contDiff_snd.fst).neg
  exact (contDiff_pi.mp t 0).neg.add
    ((contDiff_pi.mp (contDiff_pi.mp a 0) 0).mul contDiff_snd.snd)

lemma cd_endTime : ContDiff ℝ ∞ endTime := by unfold endTime; fun_prop

namespace Aligned

variable (h : Aligned m b a o o₀)

include h

variable [CompleteSpace Θ]

lemma arrival (ξ σ d)
    (th : Through (o₀.metric a) b.Ω (b.z 0) ((o₀.flash σ (ξ, a)).seed b.z)
      (b.z 0 - d)) :
    Focus (m+1) (fun v => (o.flash σ v.1).arrive v.2)
      (fun v => (o₀.flash σ v.1).arrive v.2) ((ξ, a), (d, b.z)) ∧
    ∀ v : Hy ((V n × Θ) × Z), Near (𝓝 ((ξ, a), (d, b.z))) v →
      Ev (Lives (o.metric v.1.2) (v.2.2 0) ((o.flash σ v.1).seed v.2.2) (endTime v.2)) := by
  obtain ⟨rayf, liv⟩ := ray_focus (Nat.succ_pos m) th.lives
    (fun u hu => h.plot _ (th.mem u hu))
    (fun u hu _ hy => (h.metric _ (th.mem u hu)).cd hy)
  have s := (Focus.fixed (x := ((ξ, a), (d, b.z))) (contDiff_fst.prodMk
    contDiff_snd.snd)).andThen (h.seed ξ σ)
  have f := (Focus.fixed contDiff_fst.snd).prodMk
    ((Focus.fixed (contDiff_pi.mp contDiff_snd.snd 0)).prodMk
      (s.prodMk (Focus.fixed (cd_endTime.comp contDiff_snd))))
  exact ⟨f.andThen rayf, fun v hv =>
    liv (v.1.2, v.2.2 0, (o.flash σ v.1).seed v.2.2, endTime v.2) (f.val hv)⟩

lemma beam (ξ σ d)
    (th : Through (o₀.metric a) b.Ω (b.z 0) ((o₀.flash σ (ξ, a)).seed b.z)
      (b.z 0 - d)) :
    Focus (m+1) (o.beam σ) (o₀.beam σ) ((ξ, a), (d, b.z)) ∧
    Focus (m+1) (fun v => (o.flash σ v.1).wave v.2)
      (fun v => (o₀.flash σ v.1).wave v.2) ((ξ, a), (d, b.z)) := by
  have base := Focus.fixed (m := m+1) (x := ((ξ, a), (d, b.z)))
    (contDiff_fst.prodMk contDiff_snd.snd)
  have slip := base.andThen (h.slip ξ σ th.lives.start.2)
  have note := base.andThen ((h.note ξ).of_le (Nat.le_succ _))
  have endp := (h.arrival ξ σ d th).1
  have f : Focus (m+1) (fun v => (o.flash σ v.1).F v.2)
      (fun v => (o₀.flash σ v.1).F v.2) ((ξ, a), (d, b.z)) :=
    ((Focus.fixed (cd_endTime.comp contDiff_snd)).prodMk endp).post
      (contDiff_fst.tx contDiff_snd.fst)
  have z := (Focus.fixed contDiff_fst.snd).prodMk f
  have mem := th.mem _ right_mem_uIcc
  have met := z.andThen ((h.metric _ mem).of_le (Nat.le_succ _))
  have coef := z.andThen ((h.coef _ mem).of_le (Nat.le_succ _))
  have k : Focus (m+1) (fun v => (o.flash σ v.1).k v.2)
      (fun v => (o₀.flash σ v.1).k v.2) ((ξ, a), (d, b.z)) :=
    ((met.prodMk (endp.post contDiff_snd)).analytic
      (cd_wav (h.sliced _ mem) th.lives.finish.2)).post (contDiff_id.const_smul σ)
  have c : ContDiff ℝ ∞ (fun p : V 4 × ℝ => p.1 + p.2 • dt) := by fun_prop
  exact ⟨((Focus.fixed contDiff_snd.fst).prodMk f).prodMk
    (note.prodMk ((coef.prodMk (k.prodMk slip)).post cd_lamp)),
    (k.prodMk slip).post c⟩

end Aligned

/-! ## Painted exit direction -/

/-- Stability at one duration. -/
structure Steady (m : ℕ) (b : SweepBase)
    (o : Hy (Optics Θ I n)) (o₀ : Optics Θ I n)
    (q : V n × Θ) (σ : ℝ) (z : Z) : Prop where
  beam : Focus (m+1) (o.beam σ) (o₀.beam σ) (q, z)
  cov : Focus (m+1) (fun v => (o.flash σ v.1).wave v.2)
    (fun v => (o₀.flash σ v.1).wave v.2) (q, z)
  launch : ∀ q' : Hy (V n × Θ), Near (𝓝 q) q' → ∀ v : Hy Z, Near (𝓝 z) v →
    Ev ((o.flash σ q').Launch v)
  inv : (fderiv ℝ (o₀.flash σ q).lift z).IsInvertible
  lamp : (o₀.flash σ q).lamp z ≠ 0
  wave : (o₀.flash σ q).wave z ≠ 0
  inside : (o₀.flash σ q).F z ∈ b.Ω
  guard : ((o₀.flash σ q).F z, σ • (o₀.flash σ q).wave z) ∈ b.O

namespace Flash

variable {f : Flash I} {d : ℝ}

structure Conformal (f : Flash I) (b : SweepBase) : Prop where
  regular : ∀ x ∈ b.Ω, Regular f.g x
  conf : ∀ x ∈ b.Ω, ∃ c : ℝ, 0 < c ∧ f.g x = c • b.g x

namespace Conformal

omit [Fintype I]

lemma slip_zero (h : f.Conformal b) (sign : f.σ ^ 2 = 1)
    (wav : Wav (b.g b.z) (f.σ • grad f.ψ b.z)) :
    f.slip b.z = 0 := by
  have k : Wav (f.g b.z) (f.σ • grad f.ψ b.z) := by
    obtain ⟨_, p, e⟩ := h.conf _ b.here
    rw [e]; exact wav.scale p
  rw [slip, cov, seed, tx_sp, aim, ← k.eq (h.regular _ b.here).sliced,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two, sign, one_mul, sub_self]

lemma send (h : f.Conformal b) {z : Z}
    (th : Through b.g b.Ω (z.2 0) (f.seed z.2) (endTime z)) :
    Through f.g b.Ω (z.2 0) (f.seed z.2) (endTime z) ∧
    f.F z = event b.g (z.2 0) (f.seed z.2) (endTime z) ∧
    f.k z = f.σ • carried b.g (z.2 0) (f.seed z.2) (endTime z) := by
  obtain ⟨l, e⟩ := th.conformal b.open_Ω h.regular h.conf
  obtain ⟨_, p, eq⟩ := h.conf _ (th.mem _ right_mem_uIcc)
  refine ⟨l, by rw [F, arrive, e, event], ?_⟩
  rw [k, arrive, e, cov, eq, wav_scale p, carried, cov]

lemma inv (h : f.Conformal b)
    (th : Through b.g b.Ω (b.z 0) (f.seed b.z) (b.z 0 - d))
    (cont : ContinuousAt f.seed b.z) (diff : DifferentiableAt ℝ f.F (d, b.z))
    (hi : (fderiv ℝ (castBack b.g (aim f.σ f.ψ) d) b.z).IsInvertible) :
    (fderiv ℝ f.lift (d, b.z)).IsInvertible := by
  have c : ContinuousAt (fun y : V 4 => y 0) b.z := (continuous_apply _).continuousAt
  have eq : (fun y => f.F (d, y)) =ᶠ[𝓝 b.z] castBack b.g (aim f.σ f.ψ) d :=
    ((c.prodMk (cont.prodMk (c.sub_const d))).eventually (th.eventually b.open_Ω)).mono
      fun y hy => (h.send (z := (d, y)) hy).2.1
  unfold lift
  rw [differentiableAt_fst.fderiv_prodMk diff, fderiv_fst]
  apply invertible_triangular
  rw [← fderiv_slice2 diff, eq.fderiv_eq]
  exact hi

end Conformal
end Flash

/-- A limiting painted exit direction has stable beam data up to exit. -/
theorem Aligned.steady [CompleteSpace Θ]
    (h : Aligned m b a o o₀)
    {ξ} (run : b.Runs (tune (sectionAt a o₀.label) ξ)) :
    ∃ σ D, σ^2 = 1 ∧ 0 < D ∧ (o₀.flash σ (ξ, a)).F (D, b.z) ∈ b.T ∧
      ∀ d ∈ Icc 0 D, Steady m b o o₀ (ξ, a) σ (d, b.z) := by
  obtain ⟨σ, t, sign, wav, ⟨⟨ht, through, term⟩, guard⟩, proj⟩ := run
  let f := o₀.flash σ (ξ, a)
  have c : f.Conformal b := ⟨h.regular, h.conformal⟩
  let D := b.z 0 - t
  refine ⟨σ, D, sign, sub_pos.mpr ht, ?_, fun d hd => ?_⟩
  · have e : endTime (D, b.z) = t := sub_sub_cancel ..
    rw [(c.send (z := (D, b.z)) (by rw [e]; exact through)).2.1, e]
    exact term
  have u : b.z 0 - d ∈ Icc t (b.z 0) :=
    ⟨le_sub_comm.mp hd.2, sub_le_self _ hd.1⟩
  have th := through.sub (by rwa [uIcc_of_ge ht.le] : b.z 0 - d ∈ _)
  obtain ⟨go, fwd, ke⟩ := c.send (z := (d, b.z)) th
  obtain ⟨beam, wave⟩ := h.beam ξ σ d go
  have launch : f.Launch (d, b.z) :=
    ⟨(cd_section (h.note ξ).tends.contDiffAt).of_le
      (by exact_mod_cast Nat.le_add_left 2 m), sign, go.lives⟩
  have s := c.slip_zero sign wav
  have w : f.wave (d, b.z) = f.k (d, b.z) := by simp [Flash.wave, s]
  refine ⟨beam, wave, ?_, c.inv th ?_ ?_ ?_, ?_, ?_, go.mem _ right_mem_uIcc, ?_⟩
  · intro q hq v hv
    have l := (h.arrival ξ σ d go).2 _ (hq.prodMk hv)
    exact (l.and ((h.note ξ).cd (hq.prodMk hv.snd))).mono
      fun ⟨live, phase⟩ => ⟨(cd_section phase).of_le (by decide), sign, live⟩
  · exact (cd_section (h.seed ξ σ).tends.contDiffAt).continuousAt
  · exact (cd_section beam.tends.contDiffAt).fst.snd.differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero m)
  · simpa only [sub_sub_cancel] using! proj _ u
  · change f.lamp _ ≠ _
    simpa [lamp, s] using launch.speed_ne
  · rw [w]
    intro he
    exact launch.speed_ne (by simp [he, transVec])
  · rw [fwd, w, ke, smul_smul, show f.σ = σ from rfl, ← pow_two, sign, one_smul]
    exact guard _ u

/-! ## Jets on a forward family -/

lemma one_le_cast : 1 ≤ (↑(m+1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos m

omit [Fintype I] in
lemma cost_tendsto {R : Type} {l : Filter R} {f : R → Flash I} {f₀ : Flash I} {z : Z}
    (h : TendsCAt (↑(m+1 : ℕ)) l (fun i => (f i).beam) f₀.beam z)
    (hd : (fderiv ℝ f₀.lift z).IsInvertible)
    {v : R → Z} (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun i => (f i).cost m (v i)) l (𝓝 (f₀.cost m z)) := by
  have j := (h.tendsto_jnorm le_rfl).comp (tendsto_id.prodMk hv)
  have lift : TendsCAt _ l (fun i => (f i).lift) f₀.lift z := h.fst
  have i := ((hd.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp
    ((lift.tendsto_fderiv one_le_cast).comp (tendsto_id.prodMk hv))).norm
  exact hv.norm.max (j.max i)

omit [Fintype I] in
lemma cost_continuousAt {o : Optics Θ I n} {q z σ}
    (h : ContDiffAt ℝ ∞ (o.beam σ) (q, z))
    (hd : (fderiv ℝ (o.flash σ q).lift z).IsInvertible) :
    ContinuousAt (fun v => (o.flash σ v.1).cost m v.2) (q, z) := by
  rw [ContinuousAt, nhds_prod_eq]
  apply cost_tendsto (f := fun v => o.flash σ v.1) _ hd tendsto_snd
  exact ((tendsCAt_const tendsto_fst).prodMk tendsCAt_id).andThen
    ((h.of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt)

omit [Fintype I] in
lemma upgrade {o : Optics Θ I n} {D : Set ((V n × Θ) × Z)} {σ C}
    (hc : IsCompact D)
    (h : ∀ v ∈ D, ContDiffAt ℝ ∞ (o.beam σ) v ∧ (o.flash σ v.1).PaidAt m C v.2)
    (j) :
    ∃ A, ∀ v ∈ D, (o.flash σ v.1).PaidAt j A v.2 := by
  have cont : ContinuousOn (fun v => (o.flash σ v.1).cost j v.2) D := by
    rintro ⟨q, z⟩ hd
    exact (cost_continuousAt (h _ hd).1 (h _ hd).2.inv).continuousWithinAt
  obtain ⟨A, ha⟩ := (hc.image_of_continuousOn cont).bddAbove
  exact ⟨A, fun v hv => ⟨(h v hv).2.cd, (h v hv).2.inv, ha ⟨v, hv, rfl⟩⟩⟩

section
omit [Fintype I]

namespace Steady

variable {q : V n × Θ} {p : Hy (V n × Θ)} {σ : ℝ} {z : Z} {v : Hy Z}

lemma tends (h : Steady m b o o₀ q σ z) (hp : Near (𝓝 q) p) :
    TendsCAt (↑(m+1 : ℕ)) uf (fun i => ((@o i).flash σ (@p i)).beam)
      (o₀.flash σ q).beam z :=
  ((tendsCAt_const hp.tendsto).prodMk tendsCAt_id).andThen h.beam.tends

lemma tends_lift (h : Steady m b o o₀ q σ z) (hp : Near (𝓝 q) p) :
    TendsCAt (↑(m+1 : ℕ)) uf (fun i => ((@o i).flash σ (@p i)).lift)
      (o₀.flash σ q).lift z :=
  (h.tends hp).fst

lemma paid (h : Steady m b o o₀ q σ z) (hp : Near (𝓝 q) p) (hv : Near (𝓝 z) v)
    {B : Hy ℝ} (hb : Near atTop B) :
    Ev (ContDiffAt ℝ ∞ (o.beam σ) (p, v) ∧ (o.flash σ p).PaidAt m B v) := by
  have i := hv.index_pair.ev ((h.tends_lift hp).eventually_invertible one_le_cast h.inv)
  have c := cost_tendsto (h.tends hp) h.inv hv.tendsto
  have bound : Ev ((o.flash σ p).cost m v ≤ B) :=
    ((c.eventually_le_const (lt_add_one _)).and
      (hb.tendsto.eventually (eventually_ge_atTop _))).mono fun _ e => e.1.trans e.2
  exact ((h.beam.cd (hp.prodMk hv)).and (i.and bound)).mono fun ⟨cd, i, b⟩ =>
    ⟨cd, cd_section cd, i, b⟩

lemma inj (h : Steady m b o o₀ q σ z) (hp : Near (𝓝 q) p) (hv : Near (𝓝 z) v)
    {w : Hy Z} (hw : Near (𝓝 z) w)
    (e : Ev ((o.flash σ p).lift v = (o.flash σ p).lift w)) :
    Ev (v = w) := by
  obtain ⟨_, m, i⟩ := (h.tends_lift hp).eventually_injOn one_le_cast h.inv
  filter_upwards [i, hv.mem m, hw.mem m, e] with _ i mv mw e using i mv mw e

end Steady

/-! ## Guard, for transverse encounters -/

@[expose] public section

/-- Open guard set of events/covectors with uniform transversality.
Uses trace family at parameters converging to `a`. -/
def guardSet (a : Θ) (path : Hy (Θ → Trace)) : Set (V 4 × V 4) :=
  {q | ∀ᶠ v in uf ×ˢ 𝓝 (a, q.1, q.2, (0 : ℝ)), Crosses (@path v.1 v.2.1)
      v.2.2.1 v.2.2.2.1 v.2.2.2.2}

end

omit [NormedSpace ℝ Θ] in
public lemma guardSet_open (a : Θ) (path : Hy (Θ → Trace)) :
    IsOpen (guardSet a path) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro ⟨x, k⟩ h
  simp only [guardSet, mem_ofPred_eq] at h
  obtain ⟨U, hu, T, hv, sub⟩ := mem_prod_iff.mp h
  obtain ⟨W, wv, wo, here⟩ := mem_nhds_iff.mp hv
  have c : Continuous (fun q : V 4 × V 4 => (a, q.1, q.2, (0 : ℝ))) := by fun_prop
  exact ⟨_, fun q hq => mem_prod_iff.mpr
    ⟨U, hu, T, mem_of_superset (wo.mem_nhds hq) wv, sub⟩, wo.preimage c, here⟩

omit [NormedSpace ℝ Θ] in
lemma cross {path : Hy (Θ → Trace)} {x k σ} (h : (x, σ • k) ∈ guardSet a path)
    (hs : (σ : ℝ)^2 = 1) {θ : Hy Θ} (hn : Near (𝓝 a) θ)
    {y w : Hy (V 4)} (hy : Near (𝓝 x) y) (hw : Near (𝓝 k) w)
    {δ : Hy ℝ} (hd : Near (𝓝 0) δ) :
    Ev (Crosses (path θ) y w δ) := by
  have near := hn.prodMk (hy.prodMk (((Near.const σ).smul hw).prodMk hd))
  simp only [guardSet, mem_ofPred_eq] at h
  have s : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  apply (near.index_pair.ev h).mono
  intro i h r hr e
  have g : Crosses (path θ) y (σ • w) δ := h
  simpa [smul_dotProduct, abs_mul, s] using g r hr e

/-! ## Patches

A patch at one direction gives a low-order cap at a fixed price, and
arbitrarily high order caps nearby at unspecified prices.
-/

open Metric

structure Config (Θ I : Type) (n : ℕ) where
  o : Optics Θ I n
  P : Set Θ
  U : Set (V 4)
  K : Set (V 4)
  T : Set (V 4)
  e : V n → ℝ
  t : V n → ℝ

namespace Config

def price (I : Type) (m : ℕ) (B : ℝ) := (tube_price I m B).choose

def Clause (s : Config Θ I n) (m : ℕ) (G : ℝ) (ξ : V n) : Prop :=
  (G⁻¹ ≤ s.e ξ ∧ s.o.Elliptic G s.P s.U ξ) ∨
  (G⁻¹ ≤ s.t ξ ∧ s.o.Exits m G s.P s.U s.K s.T ξ)

def Patch (s : Config Θ I n) (m : ℕ) (B : ℝ) (ξ : V n) : Prop :=
  s.Clause m (price I m B) ξ ∧ ∀ j, ∀ᶠ v in atTop ×ˢ 𝓝 ξ, s.Clause j v.1 v.2

def Caps (s : Config Θ I n) (m : ℕ) (G : ℝ) : Prop :=
  s.o.Caps m G s.P s.U s.K s.T s.e s.t

variable {s : Config Θ I n} {B : ℝ} {ξ : V n}

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
lemma collect (h : ∀ ξ : V n, ‖ξ‖ = 1 → s.Patch m B ξ) :
    s.Caps m (price I m B) ∧ ∀ j, ∃ G, 0 < G ∧ s.Caps j G := by
  refine ⟨fun ξ hξ => (h ξ hξ).1, fun j => ?_⟩
  have k : IsCompact {η : V n | ‖η‖ = 1} := by
    simpa only [sphere, dist_zero_right] using isCompact_sphere (0 : V n) 1
  exact ((eventually_gt_atTop 0).and
    (k.eventually_all (p := s.Clause j) (fun η hη => (h η hη).2 j))).exists

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
lemma elliptic {N : Set (V n)} (hn : N ∈ 𝓝 ξ) (hb : 0 < B)
    (h : ∀ η ∈ N, B⁻¹ ≤ s.e η ∧ s.o.Elliptic B s.P s.U η) : s.Patch m B ξ := by
  have cap j G (g : B ≤ G) η (hn : η ∈ N) : s.Clause j G η :=
    let l := inv_anti₀ hb g
    Or.inl ⟨l.trans (h η hn).1, fun θ hp x hx =>
      ((h η hn).2 θ hp x hx).imp l.trans l.trans⟩
  exact ⟨cap _ _ (tube_price I m B).choose_spec.2.1 _ (mem_of_mem_nhds hn), fun j =>
    ((eventually_ge_atTop B).prod_mk (eventually_mem_set.mpr hn)).mono
      fun _ g => cap j _ g.1 _ g.2⟩

lemma exit {N : Set (V n)} (hn : N ∈ 𝓝 ξ) (hb : 0 < B)
    (w : Span) (hu : s.U ⊆ w.O)
    (σ : ℝ)
    (light : ∀ η ∈ N, B⁻¹ ≤ s.t η ∧ ∀ θ ∈ s.P,
      (s.o.flash σ (η, θ)).Lights w s.K s.T (s.o.path θ) B)
    {D : Set ((V n × Θ) × Z)} (hc : IsCompact D)
    (hd : (N ×ˢ s.P) ×ˢ w.zone ⊆ D)
    (pay : ∀ v ∈ D, ContDiffAt ℝ ∞ (s.o.beam σ) v ∧
      (s.o.flash σ v.1).PaidAt m B v.2) :
    s.Patch m B ξ := by
  have cap (j : ℕ) (A : ℝ) (h : ∀ v ∈ D, (s.o.flash σ v.1).PaidAt j A v.2)
      (G) (l : B ≤ G) (p : price I j A ≤ G) (η) (hn : η ∈ N) :
      s.Clause j G η := by
    refine Or.inr ⟨(inv_anti₀ hb l).trans (light η hn).1, fun θ hp => ?_⟩
    exact (tube_price I j A).choose_spec.2.2 _ _ _ _ _ _ _ hb hu
      ((light η hn).2 θ hp) (fun z hz => h (_, z) (hd ⟨⟨hn, hp⟩, hz⟩)) G l p
  refine ⟨cap m B (fun v hv => (pay v hv).2) _ (tube_price I m B).choose_spec.2.1 le_rfl _
    (mem_of_mem_nhds hn), fun j => ?_⟩
  obtain ⟨A, h⟩ := upgrade hc pay j
  exact (((eventually_ge_atTop B).and (eventually_ge_atTop (price I j A))).prod_mk
    (eventually_mem_set.mpr hn)).mono fun _ g => cap j A h _ g.1.1 g.1.2 _ g.2

end Config

/-! ## Going to a small scale

Take balls of radius `1/(l+1)` for launch and parameter sets.
Test the desired patch criterion at infinite `l`, so every point
of a tube under consideration is near a standard segment point.
-/

@[expose] public section

def lensRad (l : ℕ) := ((l : ℝ) + 1)⁻¹

lemma lensRad_pos (l) : 0 < lensRad l := by unfold lensRad; positivity

lemma lensRad_small : Tendsto lensRad atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

end

variable {l : Hy ℕ} {D : ℝ}

def big (l : ℕ) := (l : ℝ) + 1

lemma big_pos (l) : 0 < big l := by unfold big; positivity

lemma big_large (hl : Near atTop l) : Near atTop (big l) :=
  hl.map (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

section

variable {X : Type} [PseudoMetricSpace X] {y : X} {x z : Hy X}

lemma shadow_closed {r : Hy ℝ} (hr : Near (𝓝 0) r) (hx : Near (𝓝 y) x)
    (h : Ev (z ∈ closedBall x r)) :
    Near (𝓝 y) z :=
  hx.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (h.mono fun g => (dist_comm ..).le.trans (mem_closedBall.mp g)) hr.tendsto)

lemma shadow_ball (hl : Near atTop l) (h : Ev (z ∈ ball y (lensRad l))) :
    Near (𝓝 y) z :=
  shadow_closed (hl.map lensRad_small) (.const y) (h.mono fun g => ball_subset_closedBall g)

end

def narrow (b : SweepBase) (hD : 0 < D) (l : ℕ) : Span where
  S := Ioo (-(lensRad l)) (D + lensRad l)
  O := ball b.z (lensRad l + lensRad l)
  h := D
  open_S := isOpen_Ioo
  open_O := isOpen_ball
  pos := hD
  interval := Icc_subset_Ioo (neg_lt_zero.mpr (lensRad_pos _))
    (lt_add_of_pos_right _ (lensRad_pos _))

lemma narrow_base (b : SweepBase) (hD : 0 < D) (l) :
    closedBall b.z (lensRad l) ⊆ (narrow b hD l).O :=
  closedBall_subset_ball (lt_add_of_pos_right _ (lensRad_pos _))

def pad (b : SweepBase) (D : ℝ) (l : ℕ) :=
  Icc (-(lensRad l)) (D + lensRad l) ×ˢ closedBall b.z (lensRad l + lensRad l)

lemma pad_compact (b D l) : IsCompact (pad b D l) :=
  isCompact_Icc.prod (isCompact_closedBall ..)

lemma pad_sub (b : SweepBase) (hD : 0 < D) (l) :
    (narrow b hD l).zone ⊆ pad b D l :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, ball_subset_closedBall h.2⟩

lemma shadow_pad (hl : Near atTop l) {z : Hy Z} (h : Ev (z ∈ pad b D l)) :
    ∃ d ∈ Icc 0 D, Near (𝓝 (d, b.z)) z := by
  have s := hl.map lensRad_small
  have a : Near (𝓝 0) (-(lensRad l)) := by simpa using s.neg
  have b' : Near (𝓝 D) (D + lensRad l) := by simpa using (Near.const D).add s
  have mem : Ev (z.1 ∈ Icc (-1) (D+1)) := by
    filter_upwards [h, a.ev (eventually_ge_nhds (by norm_num : (-1:ℝ) < 0)),
      b'.ev (eventually_le_nhds (lt_add_one D))] with _ h lo hi
    exact ⟨lo.trans h.1.1, h.1.2.trans hi⟩
  obtain ⟨d, -, near⟩ := isCompact_Icc.exists_near mem
  have snd := shadow_closed (r := lensRad l + lensRad l) (by simpa using s.add s)
    (.const b.z) (z := z.2) (h.mono fun g => g.2)
  exact ⟨d, ⟨a.le near (h.mono fun g => g.1.1), near.le b' (h.mono fun g => g.1.2)⟩,
    near.prodMk snd⟩

lemma shadow_zone (hl : Near atTop l) {hD : 0 < D} {z : Hy Z}
    (h : Ev (z ∈ (narrow b hD l).zone)) :
    ∃ d ∈ Icc 0 D, Near (𝓝 (d, b.z)) z :=
  shadow_pad hl (h.mono fun g => pad_sub _ _ _ g)

variable {ξ : V n} {σ : ℝ} {e t : V n → ℝ} {K : Hy (Set (V 4))}

/-- For an exit patch, the geometric margins are covered by an
infinite cost. -/
lemma lights
    (hl : Near atTop l)
    (inside : ∀ x ∈ b.Ω, ∀ y : Hy (V 4), Near (𝓝 x) y → Ev (y ∈ K))
    (guard : b.O ⊆ guardSet a o.path)
    (hD : 0 < D) (hs : σ^2 = 1)
    (term : (o₀.flash σ (ξ, a)).F (D, b.z) ∈ b.T)
    (h : ∀ d ∈ Icc 0 D, Steady m b o o₀ (ξ, a) σ (d, b.z))
    {q : Hy (V n × Θ)} (hq : Near (𝓝 (ξ, a)) q) :
    Ev ((o.flash σ q).Lights (narrow b hD l) K b.T (o.path q.2) (big l)) := by
  let f : Hy (Flash I) := o.flash σ q
  let w : Hy Span := narrow b hD l
  have inj : Ev (InjOn f.lift w.zone) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun eq => ?_
    obtain ⟨d, hd, nz⟩ := shadow_zone hl hz
    obtain ⟨d', _, nv⟩ := shadow_zone hl hv
    have same := nz.fst.eq_of_eq nv.fst
      (eq.mono fun e => (by have k := congrArg Prod.fst e; exact k))
    change d = d' at same
    subst d'
    exact (h d hd).inj hq nz nv eq
  have point : Ev (∀ z ∈ w.zone, f.Light K b.T (o.path q.2) (big l) D z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨d, hd, nz⟩ := shadow_zone hl hz
    have g := h d hd
    have beam := g.beam.val (hq.prodMk nz)
    have wave := g.cov.val (hq.prodMk nz)
    have x : Near (𝓝 ((o₀.flash σ (ξ, a)).F (d, b.z))) (f.F z) := beam.fst.snd
    have last : Ev (z.1 = D → f.F z ∈ b.T) := by
      refine ev_imp.mpr fun eq => ?_
      have same : d = D := nz.fst.eq_of_const eq
      subst d
      exact x.open b.open_T term
    have tiny := hl.map lensRad_small
    filter_upwards [g.launch q hq z nz, inside _ g.inside _ x, last,
      tiny.ev_lt beam.snd.snd.norm (norm_pos_iff.mpr g.lamp),
      tiny.ev_lt wave.norm (norm_pos_iff.mpr g.wave),
      cross (guard g.guard) hs hq.snd x wave tiny] with _ launch mem endpt lamp wave clear
    exact ⟨launch, mem, endpt, lamp.le, wave.le, clear⟩
  filter_upwards [(big_large hl).ev (eventually_ge_atTop D), inj, point] with i ge inj pt
  exact ⟨ge, inj, pt⟩

def config (o : Optics Θ I n) (b : SweepBase) (a : Θ) (K : Set (V 4))
    (e t : V n → ℝ) (l : ℕ) : Config Θ I n where
  o := o
  P := ball a (lensRad l)
  U := closedBall b.z (lensRad l)
  K := K
  T := b.T
  e := e
  t := t

lemma patch_exit [FiniteDimensional ℝ Θ]
    (hl : Near atTop l)
    (inside : ∀ x ∈ b.Ω, ∀ y : Hy (V 4), Near (𝓝 x) y → Ev (y ∈ K))
    (guard : b.O ⊆ guardSet a o.path)
    (hD : 0 < D) (hs : σ^2 = 1)
    (term : (o₀.flash σ (ξ, a)).F (D, b.z) ∈ b.T)
    (h : ∀ d ∈ Icc 0 D, Steady m b o o₀ (ξ, a) σ (d, b.z))
    (ct : Continuous t) (pos : 0 < t ξ)
    {η : Hy (V n)} (hn : Near (𝓝 ξ) η) :
    Ev ((config o b a K e t l).Patch m (big l) η) := by
  let N : Hy (Set (V n)) := closedBall η (lensRad l)
  let R : Hy (Set ((V n × Θ) × Z)) := (N ×ˢ closedBall a (lensRad l)) ×ˢ pad b D l
  have s := hl.map lensRad_small
  have light : Ev (∀ ν ∈ N, lensRad l ≤ t ν ∧ ∀ θ ∈ ball a (lensRad l),
      (o.flash σ (ν, θ)).Lights (narrow b hD l) K b.T (o.path θ) (big l)) := by
    refine ev_forall.mpr fun ν => ev_imp.mpr fun hv => ?_
    have near := shadow_closed s hn hv
    exact ((s.ev_lt (near.map_nhds ct.continuousAt) pos).mono fun h => h.le).and
      (ev_forall.mpr fun θ => ev_imp.mpr fun ht =>
        lights hl inside guard hD hs term h (near.prodMk (shadow_ball hl ht)))
  have pay : Ev (∀ v ∈ R, ContDiffAt ℝ ∞ (o.beam σ) v ∧
      (o.flash σ v.1).PaidAt m (big l) v.2) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    obtain ⟨d, hd, nz⟩ := shadow_pad hl (z := v.2) (hv.mono fun h => h.2)
    have q : Near (𝓝 (ξ, a)) v.1 :=
      (shadow_closed s hn (z := v.1.1) (hv.mono fun h => h.1.1)).prodMk
        (shadow_closed s (.const a) (z := v.1.2) (hv.mono fun h => h.1.2))
    exact (h d hd).paid q nz (big_large hl)
  filter_upwards [light, pay] with i light pay
  exact Config.exit (closedBall_mem_nhds _ (lensRad_pos _)) (big_pos _)
    (narrow b hD l) (narrow_base ..) σ light
    (D := R) (((isCompact_closedBall ..).prod (isCompact_closedBall ..)).prod (pad_compact ..))
    (fun _ h => ⟨⟨h.1.1, ball_subset_closedBall h.1.2⟩, pad_sub _ _ _ h.2⟩) pay

end

open Metric
variable {e t : V n → ℝ}

lemma Aligned.patch [FiniteDimensional ℝ Θ] {l : Hy ℕ} {K : Hy (Set (V 4))}
    (h : Aligned m b a o o₀)
    (hl : Near atTop l)
    (inside : ∀ x ∈ b.Ω, ∀ y : Hy (V 4), Near (𝓝 x) y → Ev (y ∈ K))
    (guard : b.O ⊆ guardSet a o.path)
    (ce : Continuous e) (ct : Continuous t)
    (paint : b.Painted (sectionAt a o₀.label) e t) :
    Ev (∀ η : V n, ‖η‖ = 1 → (config o b a K e t l).Patch m (big l) η) := by
  refine ev_forall.mpr fun η => ev_imp.mpr fun he => ?_
  obtain ⟨ξ, mem, near⟩ := (isCompact_sphere (0 : V n) 1).exists_near (x := η)
    (he.mono fun h => mem_sphere_zero_iff_norm.mpr h)
  rcases paint ξ (mem_sphere_zero_iff_norm.mp mem) with ⟨pos, ne⟩ | ⟨pos, run⟩
  · have ell : Ev (∀ ν ∈ closedBall η (lensRad l), lensRad l ≤ e ν ∧
        o.Elliptic (big l) (ball a (lensRad l)) (closedBall b.z (lensRad l)) ν) := by
      refine ev_forall.mpr fun ν => ev_imp.mpr fun hv => ?_
      have s := hl.map lensRad_small
      have n := shadow_closed s near hv
      refine ((s.ev_lt (n.map_nhds ce.continuousAt) pos).mono fun h => h.le).and ?_
      exact ev_forall.mpr fun θ => ev_imp.mpr fun ht =>
        ev_forall.mpr fun x => ev_imp.mpr fun hx =>
          h.elliptic ne (n.prodMk (shadow_ball hl ht)) (shadow_closed s (.const _) hx) s
    exact ell.mono fun g => Config.elliptic (closedBall_mem_nhds _ (lensRad_pos _)) (big_pos _) g
  · obtain ⟨σ, D, hs, hd, term, stable⟩ := h.steady run
    exact patch_exit hl inside guard hd hs term stable ct pos near

/-- Stability gives caps on sufficiently small launch and parameter balls,
taking the working region through an exhaustion with the same index.
At the reference order `m` there is a standard price. On the **same domains**
we also get all-order internal caps. -/
public theorem Aligned.caps [FiniteDimensional ℝ Θ] (h : Aligned m b a o o₀)
    (guard : b.O ⊆ guardSet a o.path)
    (ce : Continuous e) (ct : Continuous t)
    (paint : b.Painted (sectionAt a o₀.label) e t)
    (K : ℕ → Set (V 4)) (hk : ∀ x ∈ b.Ω, ∀ᶠ v in atTop ×ˢ 𝓝 x, v.2 ∈ K v.1) :
    ∀ᶠ l in atTop, ∃ G, 0 < G ∧
      Ev (o.Caps m G (ball a (lensRad l)) (closedBall b.z (lensRad l)) (K l) b.T e t ∧
          ∀ j, ∃ C, 0 < C ∧
            o.Caps j C (ball a (lensRad l)) (closedBall b.z (lensRad l)) (K l) b.T e t) := by
  obtain ⟨s, hs, all⟩ := exists_set_of_near (l := atTop) (fun l =>
      ∀ η : V n, ‖η‖ = 1 → (config o b a (K l) e t l).Patch m (big l) η)
    (fun l hl => h.patch hl (fun x hx _ hy => (hl.prod_filter hy).ev (hk x hx)) guard ce ct paint)
  exact mem_of_superset hs fun l hl =>
    ⟨Config.price I m (big l), (tube_price I m (big l)).choose_spec.1,
      all.mono fun g => Config.collect (g l hl)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
