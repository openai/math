module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Time-preserving chart changes

For a time-dependent spatial map, its cotangent lift conjugates two ray fields provided
the reduced Hamiltonians transform correctly (composition with the lift *minus* a moving
frame term). We prove this infinitesimally:
* For the frozen transformation, `hamil_moving`;
* For the time dependence, `hasDeriv_lift`.

We also compute the first variation of a transformed Hamiltonian in a parameter.

For pulled-back metric (and squared mass), `ChartAt.H_pull` verifies the transformation
rule, so we get the conjugacy (`ChartAt.rhs_map`) and transfer of flow segments
(`Flows.map_cot`). Compare Geo.Ray.Bridge, which has null infinitesimal covariance via
the geodesic interpretation even for charts not preserving time.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions

open _root_.Function Set _root_.Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

/-- Cotangent lift on spatial slices. -/
def lift (f : X n → X n) (z : Phase n) : Phase n :=
  (f z.1, (jac f z.1).inv.tp.mv z.2)

/-- Spatial map induced by a spacetime chart map. -/
def slice (φ : X (n+1) → X (n+1)) (t : ℝ) (x : X n) : X n :=
  X.tail (φ (X.cons t x))

/-- Transformation in spatial phase. -/
def cot (φ : X (n+1) → X (n+1)) (t : ℝ) : Phase n → Phase n :=
  lift (slice φ t)

/-- Hypotheses for a chart change of regularity C^(k+1) fixing time. -/
structure ChartAt (k : ℕ∞) (φ : X (n+1) → X (n+1)) (x : X (n+1)) : Prop where
  reg : CAt (k+1) φ x
  time : ∀ᶠ y in 𝓝 x, φ y 0 = y 0
  det : (jac φ x).det ≠ 0

-- begin internal

open Mat hiding inv_inv slice

-- end internal

/-! ### Fixed spatial maps -/

section

variable {f g : X n → X n} {k : ℕ∞}

lemma lift_id (z : Phase n) : lift id z = z := /-impl-/ by
  simp [lift]

lemma lift_comp (hf : DifferentiableAt ℝ f z.1) (hg : DifferentiableAt ℝ g (f z.1)) :
    lift (g ∘ f) z = lift g (lift f z) := /-impl-/ by
  unfold lift
  rw [jac_comp hg hf, inv_mm, tp_mm, mm_mv]
  rfl

lemma lift_reg (hf : CAt (k+1) f z.1) (hd : (jac f z.1).det ≠ 0) :
    CAt k (lift f) z := /-impl-/ by
  unfold lift
  exact ((hf.lower le_self_add).chain contDiffAt_fst).prodMk
    ((((jac_reg hf).matInv hd).tp.chain contDiffAt_fst).mv contDiffAt_snd)

lemma lift_taut (hf : CAt 2 f z.1) (hd : (jac f z.1).det ≠ 0) (w : Phase n) :
    taut (lift f z) (fderiv ℝ (lift f) z w) = taut z w := /-impl-/ by
  have a := Moves.of_diff (v := w) (lift_reg (k := 1) hf hd).diff1
  have e := a.fst.eq ((Moves.id z w).fst.trans (Moves.of_diff (hf.diff (by decide)))) .rfl
  unfold taut
  rw [e, ← jac_mv]
  unfold lift
  dsimp
  rw [dotProduct_comm, dot_tp_mv, inv_mv_mv hd]

lemma lift_omega (hf : CAt 2 f z.1) (hd : (jac f z.1).det ≠ 0) (v w : Phase n) :
    omega (fderiv ℝ (lift f) z v) (fderiv ℝ (lift f) z w) = omega v w := /-impl-/ by
  have b : CAt 2 (fun y => (lift f y).1) z := hf.chain contDiffAt_fst
  refine symplectic_of_taut_fst (lift_reg hf hd) b ?_ v w
  filter_upwards [continuousAt_fst.eventually ((hf.ev (by decide)).and
    (ev_jac_det (hf.lower (by decide)) hd))] with y h
  exact lift_taut h.1 h.2

end

/-! ### Infinitesimal moving-frame identities

First, two identities at a single instant (`T` can be an arbitrary frame velocity).
Then, differentiation in a parameter.
-/

/-- Reduced Hamiltonian in moving coordinates `f`. -/
def moving (h : Phase n → ℝ) (f T : X n → X n) (z : Phase n) : ℝ :=
  h (lift f z) - (lift f z).2 ⬝ᵥ T z.1

/-- Fiber-linear Hamiltonian for an infinitesimal change of coordinates. -/
def generator (Y : X n → X n) (z : Phase n) : ℝ := z.2 ⬝ᵥ Y z.1

lemma hamil_generator {Y : X n → X n} (h : DifferentiableAt ℝ Y z.1) :
    hamil (generator Y) z = (Y z.1, -(jac Y z.1).tp.mv z.2) := /-impl-/ by
  apply omega_ext
  intro v
  have a := (Moves.id z v).snd.dot ((Moves.id z v).fst.trans (Moves.of_diff h))
  rw [omega_hamil]
  unfold generator omega taut
  rw [a.velocity]
  dsimp
  rw [neg_dotProduct, dotProduct_comm ((jac Y z.1).tp.mv _), dot_tp_mv, jac_mv]
  ring

-- begin internal

private lemma generator_inv (f T : X n → X n) :
    generator (fun x => (jac f x).inv.mv (T x)) = fun z => (lift f z).2 ⬝ᵥ T z.1 := by
  funext z
  unfold generator lift
  dsimp
  rw [← dot_tp_mv, dotProduct_comm]

-- end internal

lemma hamil_moving {h : Phase n → ℝ} {f T : X n → X n}
    (hf : CAt 2 f z.1) (hd : (jac f z.1).det ≠ 0)
    (hh : DifferentiableAt ℝ h (lift f z)) (ht : DifferentiableAt ℝ T z.1) :
    fderiv ℝ (lift f) z
      (hamil (moving h f T) z + hamil (generator (fun x => (jac f x).inv.mv (T x))) z) =
    hamil h (lift f z) := /-impl-/ by
  apply omega_ext
  intro v
  obtain ⟨w, rfl⟩ := (bijective_of_symplectic (lift_omega hf hd)).2 v
  rw [lift_omega hf hd, omega_add_R, omega_hamil, omega_hamil, omega_hamil, generator_inv]
  unfold moving
  have a := Moves.of_diff (v := w) (lift_reg (k := 1) hf hd).diff1
  have b := a.snd.dot ((Moves.id z w).fst.trans (Moves.of_diff ht))
  rw [((a.trans (Moves.of_diff hh)).sub b).velocity, b.velocity, sub_add_cancel]

-- begin internal

private lemma jac_right_reg {f : ℝ → X n → X n} {k : ℕ∞} {x : X n}
    (hf : CAt (k+1) (uncurry f) (s, x)) :
    CAt k (fun y => jac (f y.1) y.2) (s, x) :=
  CAt.mat_iff.mpr fun i j => (contDiffAt_pi.mp (hf.pd_snd j le_rfl)) i

private lemma lift_reg₂ {f : ℝ → X n → X n} {k : ℕ∞}
    (hf : CAt (k+1) (uncurry f) (s, z.1)) (hd : (jac (f s) z.1).det ≠ 0) :
    CAt (k+1) (fun p : ℝ × Phase n => f p.1 p.2.1) (s, z) ∧
    CAt k (fun p => lift (f p.1) p.2) (s, z) := by
  let A (p : ℝ × Phase n) := (p.1, p.2.1)
  have c : CAt (k+1) A (s, z) := contDiffAt_fst.prodMk contDiffAt_snd.fst
  have b := hf.chain (f := A) (x := (s, z)) c
  have a := (jac_right_reg hf).chain (f := A) (x := (s, z)) (c.lower le_self_add)
  exact ⟨b, (b.lower le_self_add).prodMk ((a.matInv hd).tp.mv contDiffAt_snd.snd)⟩

-- end internal

/-- If `Y = (Df)⁻¹ f'`, then `F = lift f` satisfies
`F' = DF (hamil (generator Y))`: the infinitesimal change is itself Hamiltonian. -/
lemma hasDeriv_lift {f : ℝ → X n → X n}
    (hf : CAt 2 (uncurry f) (s, z.1)) (hd : (jac (f s) z.1).det ≠ 0) :
    HasDerivAt (fun a => lift (f a) z)
      (fderiv ℝ (lift (f s)) z (hamil (generator
        (fun x => (jac (f s) x).inv.mv (deriv (fun a => f a x) s))) z)) s := /-impl-/ by
  -- Pull back omega along the time-dependent lift. The tautological form
  -- pulls back to taut + generator(Y) dt; the dt-cross term gives the claim.
  let F (p : ℝ × Phase n) := lift (f p.1) p.2
  let α u p := taut (F p) (fderiv ℝ F p u)
  have r := lift_reg₂ (k := 1) hf hd
  have g : CAt 1 F (s, z) := r.2
  refine g.diff1.along_left.congr_deriv (omega_ext fun v => ?_)
  have o := lift_omega (z := z) (f := f s) hf.right hd
  obtain ⟨w, rfl⟩ := (bijective_of_symplectic o).2 v
  rw [o, omega_hamil,
    show _ = fderiv ℝ F (s, z) (0, w) from fderiv_right g.diff1 w]
  obtain ⟨da, dp⟩ := omega_pull g r.1
  rw [dp]
  have et : (fun a => α (0, w) (a, z)) =ᶠ[𝓝 s] fun _ => taut z w := by
    filter_upwards [((Continuous.prodMk_left z.1).tendsto s).eventually
      ((hf.ev (by decide)).and
        ((jac_right_reg (k := 1) hf).det.continuousAt.eventually_ne hd))] with a ha
    have j : DifferentiableAt ℝ F (a, z) := (lift_reg₂ (k := 1) ha.1 ha.2).2.diff1
    unfold α
    rw [← fderiv_right j]
    exact lift_taut ha.1.right ha.2 w
  have ez : (fun p => α (1, 0) (s, p)) =ᶠ[𝓝 z]
      fun p => (lift (f s) p).2 ⬝ᵥ deriv (fun a => f a p.1) s := by
    filter_upwards [((Continuous.prodMk_right s).tendsto z).eventually (g.ev (by decide))]
      with p hp
    unfold α taut
    exact congrArg _ hp.diff1.along_left.fst_val.deriv.symm
  rw [← fderiv_left (da _), et.fderiv_eq, fderiv_const_apply, zero_apply,
    sub_zero, ← fderiv_right (da _), ez.fderiv_eq, generator_inv]

/-- Variation of a Hamiltonian transformed by a moving frame. Think of `s` as an external
parameter: `f`, its frame velocity `T`, and `h` are all allowed to vary. If these data come
from a smooth time-dependent family with `T = ∂ₜ f`, `Y` is the pulled-back frame variation
and `Ydot` its time derivative. The formula is the explicit `s` derivative of `h` composed
with the lift, minus transport of `generator Y` by the transformed Hamiltonian
(`generator Ydot` plus Poisson bracket term). -/
lemma hasDeriv_moving {f T : ℝ → X n → X n} {h : ℝ → Phase n → ℝ}
    (hf : CAt 2 (uncurry f) (s, z.1)) (hd : (jac (f s) z.1).det ≠ 0)
    (ht : DifferentiableAt ℝ (uncurry T) (s, z.1))
    (hh : DifferentiableAt ℝ (uncurry h) (s, lift (f s) z)) :
    let Y x := (jac (f s) x).inv.mv (deriv (fun a => f a x) s)
    let Ydot x := (jac (f s) x).inv.mv
      (deriv (fun a => T a x) s - (jac (T s) x).mv (Y x))
    HasDerivAt (fun a => moving (h a) (f a) (T a) z)
      (deriv (fun a => h a (lift (f s) z)) s -
        generator Ydot z -
        fderiv ℝ (generator Y) z (hamil (moving (h s) (f s) (T s)) z)) s := /-impl-/ by
  -- Differentiate along (1, -hamil generator Y). The lifted point is fixed to
  -- first order, by hasDeriv_lift; the resulting transport law gives the claim
  -- upon flipping the bracket.
  intro Y Ydot
  let F a := lift (f a)
  let M a := moving (h a) (f a) (T a)
  let v := hamil (generator Y) z
  let u := ((1 : ℝ), -v)
  have df : DifferentiableAt ℝ (uncurry F) (s, z) := (lift_reg₂ (k := 1) hf hd).2.diff1
  have a : Moves (uncurry F) (s, z) u (F s z) 0 := by
    refine ⟨df, rfl, ?_⟩
    rw [fderiv_uncurry df, map_neg]
    exact sub_eq_zero.mpr (hasDeriv_lift hf hd).deriv
  have b := Moves.id (s, z) u
  have c := b.fst.pair b.snd.fst
  have e : v.1 = Y z.1 := by
    have y : CAt 1 Y z.1 := ((jac_reg (k := 1) hf.right).matInv hd).mv
      ((hf.fderiv_fst le_rfl).right.clm_apply contDiffAt_const)
    exact congrArg Prod.fst (hamil_generator y.diff1)
  have d := ((b.fst.pair a).trans (Moves.of_diff hh)).sub (a.snd.dot (c.trans (Moves.of_diff ht)))
  have dm : DifferentiableAt ℝ (uncurry M) (s, z) := d.diff
  have eq : fderiv ℝ (uncurry M) (s, z) u =
      deriv (fun a => h a (F s z)) s - generator Ydot z := by
    refine d.velocity.trans ?_
    dsimp only [u, F, Prod.fst_neg, Prod.snd_zero]
    rw [← fderiv_left hh, fderiv_uncurry ht]
    rw [e, map_neg, zero_dotProduct, add_zero]
    unfold Ydot
    rw [generator_inv, ← jac_mv, ← sub_eq_add_neg]
    rfl
  rw [← omega_hamil, omega_flip, omega_hamil]
  change HasDerivAt (fun a => M a z)
    (deriv (fun a => h a (F s z)) s - generator Ydot z - -fderiv ℝ (M s) z v) s
  rw [← eq, fderiv_uncurry dm, map_neg, add_sub_cancel_right]
  exact dm.along_left.differentiableAt.hasDerivAt

/-! ### Spacetime chart changes -/

variable {φ ψ : X (n+1) → X (n+1)} {x : X (n+1)} {k : ℕ∞}

lemma cot_dil (φ : X (n+1) → X (n+1)) (t a : ℝ) (z : Phase n) :
    cot φ t (dil a z) = dil a (cot φ t z) := /-impl-/ by
  simp [cot, lift, dil, mv_smul]

lemma cot_id (t : ℝ) (z : Phase n) : cot id t z = z := /-impl-/ by
  rw [cot, show slice id t = @id (X n) by ext; simp [slice], lift_id]

lemma cot_congr (h : φ =ᶠ[𝓝 (event t z)] ψ) : cot φ t z = cot ψ t z := /-impl-/ by
  have b : slice φ t =ᶠ[𝓝 z.1] slice ψ t :=
    (h.comp_tendsto (tendsto_const_nhds.xcons tendsto_id)).fun_comp X.tail
  rw [cot, cot, lift, lift, b.self_of_nhds, jac_congr b]

lemma jac_slice {y : X n} (h : DifferentiableAt ℝ φ (X.cons t y)) :
    jac (slice φ t) y = (jac φ (X.cons t y)).slice := /-impl-/ by
  apply ext_mv
  intro x
  rw [jac_mv]
  have b := (((Moves.const _ _ t).cons (Moves.id y x)).trans (Moves.of_diff h)).tail
  refine b.velocity.trans ?_
  rw [← jac_mv, mv_tail_split, X.cons_zero, X.tail_cons, zero_smul, zero_add]

namespace ChartAt

lemma of_le (h : ChartAt k φ x) {j : ℕ∞} (hj : j ≤ k) : ChartAt j φ x := /-impl-/
  ⟨h.reg.lower (by gcongr), h.time, h.det⟩

lemma eventually (h : ChartAt k φ x) (hk : k ≠ ⊤) : ∀ᶠ y in 𝓝 x, ChartAt k φ y := /-impl-/ by
  filter_upwards [h.reg.ev (by simp [hk]), h.time.eventually_nhds,
    ev_jac_det (h.reg.lower le_add_self) h.det] with y a b c
  exact ⟨a, b, c⟩

lemma comp (h : ChartAt k φ x) (h' : ChartAt k ψ (φ x)) : ChartAt k (ψ ∘ φ) x := /-impl-/ by
  refine ⟨h'.reg.chain h.reg, ?_, ?_⟩
  · filter_upwards [h.time, h.reg.continuousAt.eventually h'.time] with y a b using b.trans a
  rw [jac_comp (h'.reg.diff le_add_self) (h.reg.diff le_add_self), det_mm]
  exact mul_ne_zero h'.det h.det

lemma jac_time (h : ChartAt k φ x) : jac φ x 0 = dtCov := /-impl-/
  jac_time_row (h.reg.diff le_add_self) h.time

lemma slice_det (h : ChartAt k φ x) : (jac φ x).slice.det = (jac φ x).det := /-impl-/ by
  unfold Mat.det
  rw [Matrix.det_succ_row_zero (jac φ x).toMatrix, Fin.sum_univ_succ]
  simp [h.jac_time, dtCov,
    show (jac φ x).toMatrix.submatrix Fin.succ Fin.succ = (jac φ x).slice.toMatrix from rfl]

lemma dt_tp (h : ChartAt k φ x) : (jac φ x).tp.mv dtCov = dtCov := /-impl-/ by
  rw [tp_mv_dtCov, h.jac_time]

lemma lapse_pull (h : ChartAt k φ x) (g : Mat (n+1)) :
    (g.pull (jac φ x)).lapse = g.lapse := /-impl-/
  lapse_pull_time g h.det h.jac_time

lemma temporal (h : ChartAt k φ x) {g : Mat (n+1)} (hg : Temporal g) :
    Temporal (g.pull (jac φ x)) := /-impl-/
  hg.pull_time h.det h.jac_time

lemma temporalAt (h : ChartAt k φ x) (hg : TemporalAt k G (φ x)) :
    TemporalAt k (pullMetric φ G) x := /-impl-/ by
  refine ⟨pullMetric_reg h.reg hg.smooth, ?_⟩
  filter_upwards [(h.of_le zero_le).eventually (by decide),
    h.reg.continuousAt.eventually hg.eventually_temporal] with y a b using a.temporal b

section

variable (h : ChartAt k φ (event t z))
include h

lemma event_cot : event t (cot φ t z) = φ (event t z) := /-impl-/ by
  have a := X.cons_tail (φ (event t z))
  rw [h.time.self_of_nhds, show event t z 0 = t from X.cons_zero ..] at a
  exact a

lemma slice_reg : CAt (k+1) (uncurry (slice φ)) (t, z.1) := /-impl-/
  (h.reg.comp (f := uncurry X.cons) (t, z.1) (contDiffAt_fst.xcons contDiffAt_snd)).xtail

lemma slice_ne : (jac (slice φ t) z.1).det ≠ 0 := /-impl-/ by
  rw [jac_slice (h.reg.diff le_add_self)]
  exact h.slice_det.symm ▸ h.det

lemma cot_comp (h' : ChartAt k ψ (φ (event t z))) :
    cot (ψ ∘ φ) t z = cot ψ t (cot φ t z) := /-impl-/ by
  have e : slice (ψ ∘ φ) t =ᶠ[𝓝 z.1] slice ψ t ∘ slice φ t := by
    filter_upwards [(tendsto_const_nhds.xcons tendsto_id).eventually h.time] with y b
    rw [X.cons_zero, id_eq] at b
    have c := X.cons_tail (φ (X.cons t y))
    rw [b] at c
    simp only [slice, comp_apply, c]
  rw [← h.event_cot] at h'
  unfold cot
  rw [← lift_comp (f := slice φ t) (g := slice ψ t)
    (h.slice_reg.right.diff le_add_self) (h'.slice_reg.right.diff le_add_self)]
  rw [lift, lift, e.self_of_nhds, jac_congr e]

lemma cot_reg : CAt k (uncurry (cot φ)) (t, z) := /-impl-/
  (lift_reg₂ h.slice_reg h.slice_ne).2

lemma cot_snd_ne (hz : z.2 ≠ 0) : (cot φ t z).2 ≠ 0 := /-impl-/ by
  intro b
  apply hz
  apply mv_injective (A := (jac (slice φ t) z.1).inv.tp) (by simpa using h.slice_ne)
  rw [mv_zero]
  exact b

/-! ### Transformation of the Hamiltonian -/

-- begin internal

private lemma cons_tp (s : ℝ) :
    (jac φ (event t z)).tp.mv (X.cons s (cot φ t z).2) =
    X.cons (s + (cot φ t z).2 ⬝ᵥ X.tail (pd 0 φ (event t z))) z.2 := by
  rw [← X.cons_tail ((jac _ _).tp.mv _), mv_zero_split, mv_tail_split,
    tp_tp, tp_apply, h.jac_time, X.cons_zero, X.tail_cons]
  congr 1
  · rw [show dtCov 0 = 1 by simp [dtCov], one_mul, dotProduct_comm]
    rfl
  rw [show X.tail (dtCov (n := n)) = 0 by ext; simp [X.tail, dtCov], smul_zero, zero_add]
  change (jac φ (X.cons t z.1)).slice.tp.mv (((jac (slice φ t) z.1).inv.tp).mv z.2) = z.2
  rw [← jac_slice (h.reg.diff le_add_self), tp_inv, mv_inv_mv (by simpa using h.slice_ne)]

private lemma adm_pull (hg : Temporal (G (φ (event t z)))) :
    let g := pullMetric φ G (event t z)
    let g' := G (φ (event t z))
    let q := (cot φ t z).2
    g.lapse = g'.lapse ∧
    g.shift ⬝ᵥ z.2 = g'.shift ⬝ᵥ q + q ⬝ᵥ X.tail (pd 0 φ (event t z)) ∧
    g.slice.inv.bil z.2 z.2 = g'.slice.inv.bil q q := by
  intro g g' q
  change Temporal g' at hg
  have r : Temporal g := h.temporal hg
  have b (u w) : g.inv.bil ((jac φ (event t z)).tp.mv u) ((jac φ (event t z)).tp.mv w)
      = g'.inv.bil u w := inv_pull_bil _ h.det ..
  have e : g.lapse = g'.lapse := h.lapse_pull _
  refine ⟨e, ?_⟩
  -- Test against a covector spatial for g' (orthogonal to dt).
  let p := X.cons (g'.shift ⬝ᵥ q) q
  have d := b dtCov p
  unfold p at d
  rw [h.dt_tp, h.cons_tp, bil_eq_dot, bil_eq_dot, dtCov_dot, dtCov_dot,
    r.inv_mv_zero, hg.inv_mv_zero, e, X.cons_zero, X.cons_zero, X.tail_cons, X.tail_cons] at d
  replace d := mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hg.lapse_pos.ne'))) d
  refine ⟨(sub_eq_zero.mp (d.trans (sub_self _))).symm, ?_⟩
  -- The spatial norm also transforms.
  have c := b p p
  unfold p at c
  rw [h.cons_tp, r.inv_bil, hg.inv_bil, e, X.cons_zero, X.cons_zero,
    X.tail_cons, X.tail_cons, d] at c
  exact add_left_cancel c

-- end internal

lemma radicand_pull (hg : Temporal (G (φ (event t z)))) (m : ℝ) :
    radicand (pullMetric φ G (event t z)) m z.2 =
      radicand (G (φ (event t z))) m (cot φ t z).2 := /-impl-/ by
  rw [radicand, radicand, (h.adm_pull hg).2.2]

lemma H_pull (hg : Temporal (G (φ (event t z)))) (μ : X (n+1) → ℝ) :
    H (pullMetric φ G) (μ ∘ φ) t z =
      H G μ t (cot φ t z) - (cot φ t z).2 ⬝ᵥ X.tail (pd 0 φ (event t z)) := /-impl-/ by
  unfold H ham energy
  rw [h.event_cot, h.radicand_pull hg, (h.adm_pull hg).1, (h.adm_pull hg).2.1,
    ← sub_sub, comp_apply]

lemma momentum_pull (hg : Temporal (G (φ (event t z)))) (μ : X (n+1) → ℝ) :
    momentum (pullMetric φ G) (μ ∘ φ) t z =
      (jac φ (event t z)).tp.mv (momentum G μ t (cot φ t z)) := /-impl-/ by
  change X.cons (-H (pullMetric φ G) (μ ∘ φ) t z) z.2 =
    (jac φ _).tp.mv (X.cons (-H G μ t (cot φ t z)) (cot φ t z).2)
  rw [h.H_pull hg, h.cons_tp, neg_sub', sub_neg_eq_add]

lemma velocity_pull (hg : Temporal (G (φ (event t z)))) (μ : X (n+1) → ℝ) :
    (jac φ (event t z)).mv (velocity (pullMetric φ G) (μ ∘ φ) t z) =
      velocity G μ t (cot φ t z) := /-impl-/ by
  change (jac φ _).mv ((pullMetric φ G _).inv.mv (momentum (pullMetric φ G) _ _ _)) =
    (G _).inv.mv (momentum G _ _ _)
  rw [h.momentum_pull hg, h.event_cot, pullMetric, mv_inv_pull_mv _ h.det]

end

/-! ### Conjugacy -/

-- begin internal

private lemma slice_dt (h : ChartAt k φ (event t z)) :
    deriv (fun a => slice φ a z.1) t = X.tail (pd 0 φ (event t z)) :=
  (h.reg.diff le_add_self).along_time.xtail.deriv

-- end internal

lemma rhs_map (h : ChartAt 1 φ (event t z)) (hg : TemporalAt 1 G (φ (event t z)))
    (hm : CAt 1 μ (φ (event t z)))
    (hr : 0 < radicand (G (φ (event t z))) (μ (φ (event t z))) (cot φ t z).2) :
    fderiv ℝ (uncurry (cot φ)) (t, z) (1, rhs (pullMetric φ G) (μ ∘ φ) t z) =
      rhs G μ t (cot φ t z) := /-impl-/ by
  let T x := deriv (fun a => slice φ a x) t
  have d : CAt 1 T z.1 :=
    (h.slice_reg.fderiv_fst le_rfl).right.clm_apply contDiffAt_const
  have e : H (pullMetric φ G) (μ ∘ φ) t =ᶠ[𝓝 z] moving (H G μ t) (slice φ t) T := by
    have c : ContinuousAt (event t) z := (event_reg t z).right.continuousAt
    filter_upwards [c.eventually (h.eventually (by decide)),
      c.eventually (h.reg.continuousAt.eventually hg.eventually_temporal)] with y hy gy
    rw [hy.H_pull gy, ← hy.slice_dt]
    rfl
  have a : hamil (H (pullMetric φ G) (μ ∘ φ) t) z = hamil (moving (H G μ t) (slice φ t) T) z :=
    omega_ext fun w => by rw [omega_hamil, omega_hamil, e.fderiv_eq]
  rw [← h.event_cot] at hg hm hr
  have b : CAt 1 (H G μ t) (cot φ t z) := (H_reg hg.temporal hr hg.smooth hm).right
  have w := (hasDeriv_lift h.slice_reg h.slice_ne).deriv
  rw [fderiv_uncurry h.cot_reg.diff1]
  unfold rhs cot
  unfold deriv at w
  rw [a, w, add_comm, ← map_add]
  exact hamil_moving (f := slice φ t) h.slice_reg.right h.slice_ne b.diff1 d.diff1

lemma rhs_null (h : ChartAt 1 φ (event t z)) (hg : TemporalAt 1 G (φ (event t z))) (hz : z.2 ≠ 0) :
    fderiv ℝ (uncurry (cot φ)) (t, z) (1, rhs (pullMetric φ G) 0 t z) =
      rhs G 0 t (cot φ t z) := /-impl-/
  h.rhs_map (μ := 0) hg contDiffAt_const ((radicand_zero_pos hg.temporal).mpr (h.cot_snd_ne hz))

-- begin internal

private lemma data_of_pull (h : ChartAt 2 φ x)
    (hg : TemporalAt 2 (pullMetric φ G) x) (hm : CAt 2 (μ ∘ φ) x) :
    TemporalAt 2 G (φ x) ∧ CAt 2 μ (φ x) := by
  -- Recover G ∘ φ using the inverse Jacobian.
  have a : TemporalAt 2 (G ∘ φ) x := by
    constructor
    · refine (hg.smooth.pull ((jac_reg h.reg).matInv h.det)).congr_of_eventuallyEq ?_
      filter_upwards [h.eventually (by decide)] with y f
      exact (pull_inv_cancel _ f.det).symm
    · filter_upwards [hg.eventually_temporal, h.eventually (by decide)] with y g f
      have d := (inv_time_row f.det).mpr f.jac_time
      rw [comp_apply, ← pull_inv_cancel (G (φ y)) f.det]
      exact g.pull_time (by simpa using f.det) d
  obtain ⟨ψ, r, l, b⟩ := h.reg.exists_inverse le_add_self (jac_det_ne_iff.mp h.det)
  replace r := r.lower le_self_add
  change φ ∘ ψ =ᶠ[𝓝 (φ x)] id at b
  rw [← l.self_of_nhds] at a hm
  exact ⟨TemporalAt.congr ⟨a.smooth.chain r, r.continuousAt.eventually a.eventually_temporal⟩
    (b.symm.fun_comp G), (hm.chain r).congr_of_eventuallyEq (b.symm.fun_comp μ)⟩

-- end internal

lemma good_iff (h : ChartAt 2 φ (event t z)) :
    Good (pullMetric φ G) (μ ∘ φ) t z ↔ Good G μ t (cot φ t z) := /-impl-/ by
  constructor
  · intro a
    obtain ⟨hg, hm⟩ := h.data_of_pull a.metric a.mass
    constructor <;> rw [h.event_cot]
    · exact hg
    · exact hm
    rw [← h.radicand_pull hg.temporal]
    exact a.rad
  · rintro ⟨hg, hm, hr⟩
    rw [h.event_cot] at hg hm hr
    refine ⟨h.temporalAt hg, hm.chain (h.reg.lower le_self_add), ?_⟩
    rw [h.radicand_pull hg.temporal]
    exact hr

end ChartAt

lemma Flows.map_cot (h : Flows (pullMetric φ G) (μ ∘ φ) s t z)
    (hc : ∀ u ∈ uIcc s t, ChartAt 2 φ (event u (flow (pullMetric φ G) (μ ∘ φ) s u z))) :
    Flows G μ s t (cot φ s z) ∧
      flow G μ s t (cot φ s z) = cot φ t (flow (pullMetric φ G) (μ ∘ φ) s t z) := /-impl-/ by
  let y u := cot φ u (flow (pullMetric φ G) (μ ∘ φ) s u z)
  have g (u) (hu : u ∈ uIcc s t) : Good G μ u (y u) :=
    (hc u hu).good_iff.mp (h.mono hu).good
  have a : Sol G μ y (uIcc s t) := by
    refine ⟨g, ?_⟩
    intro u hu
    have c := (hc u hu).of_le (show 1 ≤ 2 by decide)
    obtain ⟨hg, hm, hr⟩ := g u hu
    unfold y at *
    rw [c.event_cot] at hg hm hr
    rw [← c.rhs_map (hg.of_le (by decide)) (hm.lower (by decide)) hr]
    exact (c.cot_reg.diff1.along_path ((hasDerivAt_id' u).prodMk
      (h.mono hu).hasDerivAt) rfl).hasDerivWithinAt
  simpa only [y, flow_self] using And.intro a.flows a.flow_eq

lemma Flows.map_cot_null (h : Flows (pullMetric φ G) 0 s t z)
    (hc : ∀ u ∈ uIcc s t, ChartAt 2 φ (event u (flow (pullMetric φ G) 0 s u z))) :
    Flows G 0 s t (cot φ s z) ∧
      flow G 0 s t (cot φ s z) = cot φ t (flow (pullMetric φ G) 0 s t z) := /-impl-/
  Flows.map_cot (μ := 0) h hc

lemma Segment.map_cot {D D' : Set (X (n+1))}
    (h : Segment (pullMetric φ G) s t z D)
    (hc : ∀ x ∈ D, ChartAt 2 φ x) (hm : MapsTo φ D D') :
    Segment G s t (cot φ s z) D' := /-impl-/ by
  have c (u) (hu : u ∈ uIcc s t) := hc _ (h.stays u hu)
  refine ⟨(h.flows.map_cot_null c).1, ?_⟩
  intro u hu
  rw [((h.flows.mono hu).map_cot_null
    (fun v hv => c v (uIcc_subset_uIcc_left hu hv))).2, (c u hu).event_cot]
  exact hm (h.stays u hu)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
