module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensMatch
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Discrete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- end internal

/-!
# Long chains of matched legs

Result `Wire.Matched.chain`. From a strict cut i, we
control flight to any later cut j, even though there may be a
subpower (nonstandard!) number of steps in between.

* One step: drift estimates give linearized and quadratic remainder
  estimates. The matched frame is transported by Step modulo power
  errors, by the scaled aperture-map comparison.
* `rigid`: any bounded (in scale-zero terms) sequence of variations
  following Step modulo power errors, power-small initially, remains
  power-small. Reason: the frame is almost an invariant Lagrangian and
  Ray linearizations preserve the symplectic form. Pairings with the
  frame stay small by telescoping; thus we are in the frame modulo power
  errors, and frame coordinates stay small, also by telescoping.
* Apply this also as a bootstrap to actual Ray trajectories starting
  inside a power-small aperture: while bounded, the displacement
  (normalized by a larger but still power-small aperture) satisfies
  such a recursion due to the quadratic estimate. Likewise for the differential.
* Bound parallel transport on these flights using the invariant null
  line and metric preservation in a similar bootstrap.
* Treat higher derivatives by applying a general discrete iteration
  lemma to the bundle extension. For the final step vary also the
  endpoint time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wire

set_option autoImplicit false
noncomputable section

-- begin internal

section
namespace Relay
open scoped Dominance EvRW VDom

open scoped Accelerate
open Ep (K shutter txJ)
open Lens Filter

open Set
local notation:max "tiny " t:max => (¬ K.Lo 0 t)

section
variable {E : Type} [NormedAddCommGroup E]
variable {i j : ℋ ℕ}

/-- A subpower number of power-small steps. -/
lemma telescope [NormedSpace ℝ E] (ij : Ev (i ≤ j)) (len : K.Bd 0 (show ℝ from j))
    (u : ℋ (ℕ → E)) (a : tiny (u i))
    (step : ∀ k : ℋ ℕ, Ev (k ∈ Ico i j) → tiny (u (k + 1) - u k)) :
    tiny (u j) := by
  rcases Ev.or_iff.mp (ij.mono fun h => h.eq_or_lt) with e | lt
  · evrw [← e]; exact a
  have w : Ev (∃ k ∈ Ico i j, ‖u j - u i‖ ≤ j * ‖u (k + 1) - u k‖) := by
    evt [lt] with l
    obtain ⟨k, hk, m⟩ := (Finset.Ico i j).exists_max_image (fun n => dist (u n) (u (n + 1)))
      (Finset.nonempty_Ico.mpr l)
    refine ⟨k, Finset.mem_Ico.mp hk, ?_⟩
    rw [← dist_eq_norm, dist_comm, ← dist_eq_norm, dist_comm (u (k + 1))]
    apply (dist_le_Ico_sum_dist _ l.le).trans
    apply (Finset.sum_le_card_nsmul _ _ _ m).trans
    rw [nsmul_eq_mul, Nat.card_Ico]
    gcongr
    omega
  obtain ⟨k, h⟩ := Ev.exists_iff.mp w
  have ⟨hk, v⟩ := Ev.and_iff.mp h
  have : tiny (u j - u i) := by dominance only [step k hk, v, len]
  vdom [a, this]

/-- Strong induction under an ultrafilter. -/
lemma prefix_induction (P : ℋ (ℕ → Prop))
    (ij : Ev (i ≤ j)) (start : Ev (P i))
    (step : ∀ k : ℋ ℕ, Ev (k ∈ Ico i j) →
      (∀ n : ℋ ℕ, Ev (n ∈ Icc i k) → Ev (P n)) → Ev (P (k + 1))) :
    Ev (P j) := by
  have a : Ev (∀ k ∈ Ico i j, (∀ n ∈ Icc i k, P n) → P (k + 1)) := by
    simpa only [Ev.forall_iff, Ev.imp_iff] using step
  evt [a, start, ij] with next base h
  suffices ∀ k ∈ Icc i j, P k from this j ⟨h, le_rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m
    rcases m.1.eq_or_lt with e | l
    · exact e ▸ base
    · cases k with
      | zero => exact (Nat.not_lt_zero _ l).elim
      | succ k =>
        exact next k ⟨Nat.le_of_lt_succ l, m.2⟩ fun n mn => ih n (Nat.lt_succ_of_le mn.2)
          ⟨mn.1, mn.2.trans (k.le_succ.trans m.2)⟩

variable {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
lemma via {x y z : ℋ E} (a : tiny (x - y)) (b : tiny (y - z)) : tiny (x - z) := by
  evrw [Ev.all (sub_add_sub_cancel x y z).symm]
  dominance! only [a, b]

omit [NormedSpace ℝ E] in
lemma near {x y : ℋ E} (a : tiny (x - y)) (b : tiny y) : tiny x := by
  evrw [Ev.all (sub_add_cancel x y).symm]
  dominance! only [a, b]

omit [NormedSpace ℝ E] in
lemma near_bd {x y : ℋ E} (a : tiny (x - y)) (b : K.Bd 0 y) : K.Bd 0 x := by
  evrw [Ev.all (sub_add_cancel x y).symm]
  dominance! only [a, b]

lemma recast {x y : ℋ E} {m : ℋ ℝ} (c : K.Modt m) (h : K.Negl (x - y)) (z : ℋ E) :
    tiny (m • (z - y) - m • (z - x)) := by
  simp only [← smul_sub, sub_sub_sub_cancel_left]
  dominance! only [c, h]

lemma small_tests (A : ℋ (E →L[ℝ] F))
    (test : ∀ v : ℋ E, tiny v → Ev (‖A v‖ ≤ 1))
    {v : ℋ E} (b : K.Bd 0 v) : K.Bd 0 (A v) := by
  intro c hc
  have r := test ((K.val ^ c)⁻¹ • v) (by dominance only [b, hc])
  evt [r] with w
  rw [map_smul, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (Real.rpow_nonneg K.pos.le _)),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos K.pos _), mul_one] at w
  exact w

lemma small_map {A : ℋ (E →L[ℝ] F)} {x : ℋ E}
    (a : K.Bd 0 A) (b : tiny x) : tiny (A x) := by
  dominance! only [a, b, Ev.all (A.le_opNorm x)]

lemma small_fun {A : ℋ (E →L[ℝ] F)} {x : ℋ E}
    (a : tiny A) (b : K.Bd 0 x) : tiny (A x) := by
  dominance! only [a, b, Ev.all (A.le_opNorm x)]

lemma coercive {A : ℋ (E →L[ℝ] F)}
    (h : ∀ x : ℋ E, K.Mag 0 x → K.Lo 0 (A x)) (x : ℋ E) :
    K.g.Dom x ‖A x‖ := by
  by_cases zero : Ev (x = 0)
  · evrw [zero]; exact .zero
  have nz : Ev (x ≠ 0) := Ev.not_iff.mpr zero
  have m := h (‖x‖⁻¹ • x) (by dominance only [nz])
  simp only [map_smul] at m
  dominance only [nz, m]

lemma right_inverse [FiniteDimensional ℝ E] (A : ℋ (E →L[ℝ] E))
    (h : ∀ x : ℋ E, K.g.Dom x ‖A x‖) (x : ℋ E) :
    Ev (A (Function.invFun A x) = x) := by
  have a : Ev (∀ y, A y = 0 → y = 0) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun z => ?_
    dominance only [z, h y]
  evt [a] with a
  exact Function.rightInverse_invFun (LinearMap.surjective_of_injective (f := A.toLinearMap)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr a))) x

end

lemma taut_dom (x y : ℋ Pose) : K.g.Dom (Ray.taut x y) (‖x‖ * ‖y‖) :=
  (show K.g.Dom x ‖x‖ by dominance).snd.dot (show K.g.Dom y ‖y‖ by dominance).fst

lemma omega_dom (x y : ℋ Pose) : K.g.Dom (Ray.omega x y) (‖x‖ * ‖y‖) := by
  unfold Ray.omega; dominance only [taut_dom x y, taut_dom y x]

lemma osub (x y z : Pose) : Ray.omega (x - y) z = Ray.omega x z - Ray.omega y z := by
  simp only [Ray.omega, Ray.taut, Prod.fst_sub, Prod.snd_sub, dotProduct_sub, sub_dotProduct]
  ring

lemma osubr (x y z : Pose) : Ray.omega z (x - y) = Ray.omega z x - Ray.omega z y := by
  rw [Ray.omega_flip, osub, Ray.omega_flip x, Ray.omega_flip y]; ring

lemma dot_self (x : X 3) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  simpa only [dotProduct, len_sq, ← pow_two] using
    pow_le_pow_left₀ (norm_nonneg x) (norm_le_len x) 2

variable {i j k : ℋ ℕ} in
lemma et (a : Ev (i ≤ j)) (b : Ev (j ≤ k)) : Ev (i ≤ k) := by
  evt [a, b] with a b; exact a.trans b

/-! ## Matched data -/

variable [Epoch]

class Route where
  W : ℋ Wire
  P : ℋ Plan
  g : ℋ Lens.Field
  G : ℋ Lens.Field
  L : ℋ ℝ
  matched : Matched W g G P
  ok : Ev (W.Ok G)
  span : K.Bd 0 (show ℝ from W.n)
  small : tiny shutter
  pos : Ev (0 < L)
  priceL : K.Modt (L⁻¹)
  leg : ∀ i : ℋ ℕ, Ev (i < W.n) → Leg.Mimic (W.leg i) g G L
  start : ∀ i : ℋ ℕ, Ev (i < W.n) → ∀ v : ℋ Pose, K.Bd 0 v →
    Traces g (W.cut i) (W.cut i) ((W.leg i).z + L • v)

open Route
variable [Route] {i j k : ℋ ℕ}

lemma nz : Ev (L ≠ 0) := pos.mono fun h => h.ne'

lemma begin_eq (hi : Ev (i < W.n)) : Ev ((W.leg i).start = W.cut i) :=
  hi.mono fun h => by simp [cut, h]

lemma end_eq (hi : Ev (i < W.n)) : Ev ((W.leg i).stop = W.cut (i + 1)) := by
  evt [ok, hi] with o h; exact o.stop _ h

lemma len (hi : Ev (i ≤ W.n)) : K.Bd 0 (show ℝ from i) := by
  intro c hc
  evt [hi, span c hc] with l h
  simpa using (show (i : ℝ) ≤ W.n by exact_mod_cast l).trans (by simpa using h)

local notation "cap" => (fun _ => L⁻¹)

section
variable {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℋ E} {f : ℋ (E → F)}

lemma inner [Axes F κ] (h : K.g.Drift ⊤ f x cap L) : K.g.Fits ⊤ f x cap cap :=
  h.fits (fun _ => by dominance only)

lemma did : K.g.Drift ⊤ id x cap L :=
  Gauge.Drift.of_linear (ContinuousLinearMap.id ℝ E) (fun _ => by dominance only [nz])

lemma dsym [Fintype ι] (h : K.g.Drift ⊤ f x cap L) :
    K.g.Sym ⊤ (fderiv ℝ f) x cap 1 :=
  (h.fderiv_iso (l := ⊤) le_top).mono (by dominance only)

end

def fly [Cur] (i j : ℕ) : Pose → Pose :=
  Ray.flow g 0 (W.cut i) (W.cut j)

def Step [Cur] (i : ℕ) : Pose →L[ℝ] Pose :=
  fderiv ℝ (fly i (i + 1)) (W.leg i).z

variable {z : ℋ Pose}

lemma short (hi : Ev (i < W.n)) (hz : K.g.Dom (z - (W.leg i).z) L) :
    ClearFlight g (W.cut i) (W.cut (i + 1)) z L⁻¹ ∧
      Traces g (W.cut i) (W.cut i) z := by
  let v : ℋ Pose := L⁻¹ • (z - (W.leg i).z)
  have u : K.Bd 0 v := by unfold v; dominance only [hz]
  have e : Ev ((W.leg i).z + L • v = z) := by
    evt [nz] with n
    unfold v
    rw [smul_smul, mul_inv_cancel₀ n, one_smul]
    abel
  evrw [← e]
  refine ⟨?_, start i hi v u⟩
  evrw [← begin_eq hi, ← end_eq hi]
  exact (Route.leg i hi).clear u

lemma fly_drift (hi : Ev (i < W.n)) (hz : K.g.Dom (z - (W.leg i).z) L) :
    K.g.Drift ⊤ (fly i (i + 1)) z cap L := by
  have a := (short hi hz).1.pose
  simp only [inv_inv] at a
  exact a.comp (inner ((Gauge.Drift.const _).prodMk did))

lemma linear (hi : Ev (i < W.n)) (hz : K.g.Dom (z - (W.leg i).z) L) :
    K.g.Dom (fderiv ℝ (fly i (i + 1)) z - Step i) (L⁻¹ * ‖z - (W.leg i).z‖) := by
  apply Gauge.dom_segment'
  intro w seg
  have f := dsym (fly_drift hi (hz.segment_left seg))
  refine ⟨f.uc.diff le_top, ?_⟩
  simpa only [one_mul] using (f.drift.fderiv_iso (l := ⊤) le_top).val.eval
    (show K.g.Dom (z - (W.leg i).z) ‖z - (W.leg i).z‖ by dominance only)

lemma rem (hi : Ev (i < W.n)) (hz : K.g.Dom (z - (W.leg i).z) L) :
    K.g.Dom
      (fly i (i + 1) z - fly i (i + 1) (W.leg i).z - Step i (z - (W.leg i).z))
      (L⁻¹ * ‖z - (W.leg i).z‖ * ‖z - (W.leg i).z‖) := by
  apply Gauge.remainder_segment
  intro w seg
  have hw := hz.segment_left seg
  refine ⟨(fly_drift hi hw).uc.diff le_top, ?_⟩
  have b : K.g.Dom (z - (W.leg i).z) ‖z - (W.leg i).z‖ := by dominance only
  have a := b.segment_left seg
  apply ((linear hi hw).eval b).trans
  dominance! only [a]

lemma step_bd (hi : Ev (i < W.n)) : K.Bd 0 (Step i) :=
  Scale.bd_iff_dom.mpr
    (by simpa using! (dsym (fly_drift (z := (W.leg i).z) hi (by vdom))).val)

lemma step_omega (hi : Ev (i < W.n)) :
    Ev (∀ x y, Ray.omega (Step i x) (Step i y) = Ray.omega x y) := by
  evt [(short (z := (W.leg i).z) hi (by vdom)).1.flows] with f
  exact f.symplectic

omit [Route] [Epoch] in
lemma normalized_derivative (f : Pose → Pose) (x : Pose) (a : ℝ) (ha : a ≠ 0)
    (d : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun v => a⁻¹ • (f (x + a • v) - f x)) (fderiv ℝ f x) 0 := by
  let n (v : Pose) := x + a • v
  have u : HasFDerivAt n (a • ContinuousLinearMap.id ℝ Pose) 0 :=
    ((hasFDerivAt_id ..).const_smul a).const_add x
  have h : HasFDerivAt f (fderiv ℝ f x) (n 0) := by simpa [n] using d.hasFDerivAt
  convert! ((h.comp _ u).sub_const (f x)).const_smul a⁻¹ using 1
  apply ContinuousLinearMap.ext; intro v
  simp [smul_smul, ha]

lemma step_close (hi : Ev (i < W.n)) :
    tiny (Step i - fderiv ℝ ((W.leg i).apOut G txJ) 0) := by
  have a := (Route.leg i hi).ap (v := 0) (by dominance only)
  have df := (fly_drift (z := (W.leg i).z) hi (by vdom)).uc.diff le_top
  have v : Ev (Step i - fderiv ℝ ((W.leg i).apOut G txJ) 0 =
      fderiv ℝ ((W.leg i).realAp g L - (W.leg i).apOut G txJ) 0) := by
    evt [df, nz, begin_eq hi, end_eq hi, a.uc.diff le_top] with d n b e f
    have w : HasFDerivAt ((W.leg i).realAp g L) (Step i) 0 := by
      unfold Leg.realAp Leg.realOut
      rw [b, e]; exact normalized_derivative _ _ _ n d
    have u := w.sub f.hasFDerivAt
    rw [sub_sub_cancel] at u
    rw [u.fderiv, sub_sub_cancel]
  evrw [v]
  dominance! only [(a.drift.fderiv_iso (l := ⊤) le_top).val, small]

lemma plane_bd (hi : Ev (i ≤ W.n)) {v : ℋ (X 3)} (hv : K.Bd 0 v) :
    K.Bd 0 (P.pl i v) := by simpa using (matched.pl hi).clm_apply hv

lemma step_frame (hi : Ev (i < W.n)) {v : ℋ (X 3)} (hv : K.Bd 0 v) :
    tiny (Step i (P.pl i v) - P.pl (i + 1) v) := by
  exact via (small_fun (step_close hi) (plane_bd (hi.mono Nat.le_of_lt) hv))
    (matched.end_pl hi hv)

/-! ## Linear stability

Test against the almost invariant frame using the symplectic form.
Pairings stay power-small over subpower many steps. Use isotropy
of the Lagrangian and invertibility over space to pull back into
the frame, modulo power-small errors; then coordinates themselves
stay power-small.
-/

def block [Cur] (i : ℕ) : X 3 →L[ℝ] X 3 :=
  (ContinuousLinearMap.fst ℝ _ _).comp (P.pl i)

def read [Cur] (i : ℕ) : X 3 → X 3 := Function.invFun (block i)

lemma block_dom (hi : Ev (i ≤ W.n)) (v : ℋ (X 3)) :
    K.g.Dom v ‖(P.pl i v).1‖ :=
  coercive (A := block i) (fun _ => matched.pos hi) v

lemma read_right (hi : Ev (i ≤ W.n)) (y : ℋ (X 3)) :
    Ev ((P.pl i (read i y)).1 = y) :=
  right_inverse (block i) (block_dom hi) y

lemma read_dom (hi : Ev (i ≤ W.n)) (y : ℋ (X 3)) :
    K.g.Dom (read i y) ‖y‖ := by
  have b := block_dom hi (read i y)
  evrw [read_right hi y] at b
  exact b

lemma read_bd (hi : Ev (i ≤ W.n)) {y : ℋ (X 3)} (hy : K.Bd 0 y) :
    K.Bd 0 (read i y) := by dominance only [hy, read_dom hi y]

lemma read_near (hi : Ev (i ≤ W.n)) {v : ℋ (X 3)} (a : tiny (z - P.pl i v)) :
    tiny (read i z.1 - v) := by
  have d := block_dom hi (read i z.1 - v)
  simp only [map_sub, Prod.fst_sub] at d
  evrw [read_right hi z.1] at d
  have p := (show K.g.Dom (z - P.pl i v) ‖z - P.pl i v‖ by dominance).fst
  dominance! only [a, d, p]

lemma resolve (hi : Ev (i ≤ W.n)) (hz : K.Bd 0 z)
    (ann : ∀ v : ℋ (X 3), K.Bd 0 v → tiny (Ray.omega z (P.pl i v))) :
    tiny (z - P.pl i (read i z.1)) := by
  let r : ℋ Pose := z - P.pl i (read i z.1)
  have u : K.Bd 0 (read i z.1) := read_bd hi hz.fst
  have b : K.Bd 0 r := hz.sub (plane_bd hi u)
  let v : ℋ (X 3) := read i r.2
  have vb : K.Bd 0 v := read_bd hi b.snd
  have o : tiny (Ray.omega r (P.pl i v)) := by
    simp only [r, osub]
    vdom [ann v vb, matched.iso hi u vb]
  have low : Ev (‖r‖ * ‖r‖ ≤ Ray.omega r (P.pl i v)) := by
    evt [read_right hi z.1, read_right hi r.2] with a w
    have t : r.1 = 0 := sub_eq_zero.mpr a.symm
    simp only [Ray.omega, Ray.taut, v, t, w, dotProduct_zero, sub_zero]
    change max ‖r.1‖ ‖r.2‖ * max ‖r.1‖ ‖r.2‖ ≤ _
    rw [t, norm_zero, max_eq_right (norm_nonneg _), ← pow_two]
    exact dot_self _
  change tiny r
  vdom [low, o]

lemma pairing_step (hi : Ev (i < W.n)) {w : ℋ Pose}
    (hw : K.Bd 0 w) (step : tiny (w - Step i z))
    (v : ℋ (X 3)) (hv : K.Bd 0 v) :
    tiny (Ray.omega w (P.pl (i + 1) v) - Ray.omega z (P.pl i v)) := by
  let y : ℋ Pose := P.pl i v
  have sy : K.Bd 0 (Step i y) := by
    simpa [y] using (step_bd hi).clm_apply (plane_bd (hi.mono Nat.le_of_lt) hv)
  change tiny (_ - Ray.omega z y)
  evrw [← (step_omega hi).mono (fun h => h z y)]
  have a : tiny (Ray.omega (w - Step i z) (Step i y)) := by
    dominance only [sy, step, omega_dom (w - Step i z) (Step i y)]
  have b : tiny (Ray.omega w (Step i y - P.pl (i + 1) v)) := by
    dominance! only [hw, step_frame hi hv, omega_dom w (Step i y - P.pl (i + 1) v)]
  simp only [osub] at a
  simp only [osubr] at b
  vdom [a, b]

/-- Linear rigidity on a cut interval. -/
lemma rigid (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) (u : ℋ (ℕ → Pose))
    (initial : tiny (u i))
    (bd : ∀ k : ℋ ℕ, Ev (k ∈ Icc i j) → K.Bd 0 (u k))
    (succ : ∀ k : ℋ ℕ, Ev (k ∈ Ico i j) → tiny (u (k + 1) - Step k (u k))) :
    tiny (u j) := by
  let r : ℋ (ℕ → X 3) := fun k => read k (u k).1
  have hi := et ij hj
  have approx (k : ℋ ℕ) (hk : Ev (k ∈ Icc i j)) :
      tiny (u k - P.pl k (r k)) := by
    have s := et (hk.mono fun h => h.2) hj
    refine resolve s (bd k hk) ?_
    intro v hv
    apply telescope (hk.mono fun h => h.1) (len s) (fun n => Ray.omega (u n) (P.pl n v))
    · dominance only [initial, omega_dom (u i) (P.pl i v), plane_bd hi hv]
    · intro n hn
      have f : Ev (n ∈ Ico i j) := by
        evt [hn, hk] with h g; exact ⟨h.1, h.2.trans_le g.2⟩
      exact pairing_step (by evt [f, hj] with h g; exact h.2.trans_le g)
        (bd _ (f.mono fun h => ⟨Nat.le_succ_of_le h.1, h.2⟩)) (succ n f) v hv
  have coord : tiny (r j) := by
    apply telescope ij (len hj) r
    · have a : tiny (u i - P.pl i 0) := by simpa using initial
      simpa [r] using read_near hi a
    intro k f
    have s : Ev (k < W.n) := by evt [f, hj] with h g; exact h.2.trans_le g
    have w := f.mono (fun h => (show _ ∈ Icc i j from ⟨h.1, h.2.le⟩))
    have c : K.Bd 0 (r k) := read_bd (s.mono Nat.le_of_lt) (bd k w).fst
    refine read_near s (via (succ k f) (via ?_ (step_frame s c)))
    simpa only [map_sub] using small_map (step_bd s) (approx k w)
  have end_small := small_map (matched.pl hj) coord
  vdom [approx j (ij.mono fun h => ⟨h, le_rfl⟩), end_small]

/-! ## Following the orbit -/

lemma central (hi : Ev (i < W.n)) :
    K.Negl (P.ctr (i + 1) - fly i (i + 1) (W.leg i).z) := by
  unfold fly
  evrw [← begin_eq hi, ← end_eq hi]
  exact matched.stop hi

lemma recenter (hi : Ev (i < W.n)) (t : tiny (L⁻¹ • (z - P.ctr i))) :
    tiny (L⁻¹ • (z - (W.leg i).z)) := by
  exact near (recast priceL (matched.start hi) z) t

lemma width_test (hi : Ev (i < W.n))
    (t : tiny (L⁻¹ • (z - P.ctr i))) :
    K.g.Dom (z - (W.leg i).z) L := by
  dominance! only [recenter hi t, nz]

lemma next_center (hi : Ev (i < W.n)) {e : ℝ} (he : 0 < e)
    (m : ℋ ℝ) (eq : Ev (m = K.val ^ e * L⁻¹))
    (hw : K.Bd 0 (m • (z - P.ctr i))) :
    tiny (m • (fly i (i + 1) z - P.ctr (i + 1)) - Step i (m • (z - P.ctr i))) := by
  have t : tiny (L⁻¹ • (z - P.ctr i)) := by dominance! only [hw, eq, he]
  have tn : K.Modt m := by dominance only [priceL, eq]
  have a := recast tn (matched.start hi) z
  have b : K.Bd 0 (m • (z - (W.leg i).z)) := near_bd a hw
  have p := small_map (step_bd hi) a
  simp only [map_sub] at p
  refine via ?_ p
  refine via (y := m • (fly i (i + 1) z - fly i (i + 1) (W.leg i).z))
    (by vdom [recast tn (central hi) (fly i (i + 1) z)]) ?_
  simp only [map_smul, ← smul_sub]
  dominance! only [rem hi (width_test hi t), b, recenter hi t]

/-- A bootstrapped version. The sequence need only satisfy the recursion
while it remains bounded; since this is an external condition, we also carry
an internal continuation condition q, and induct with a unit bound. -/
lemma rigid_boot (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n))
    (u : ℋ (ℕ → Pose)) (q : ℋ (ℕ → Prop))
    (initial : tiny (u i)) (beginAt : Ev (q i))
    (next : ∀ k : ℋ ℕ, Ev (k ∈ Ico i j) → K.Bd 0 (u k) → Ev (q k) →
      Ev (q (k + 1)) ∧ tiny (u (k + 1) - Step k (u k))) :
    Ev (q j ∧ ‖u j‖ ≤ 1) := by
  refine prefix_induction (fun k => q k ∧ ‖u k‖ ≤ 1) ij
    (beginAt.and (by dominance only [initial])) ?_
  intro k f prev
  have s : Ev (k < W.n) := by evt [f, hj] with a b; exact a.2.trans_le b
  have b (n : ℋ ℕ) (mn : Ev (n ∈ Icc i k)) : K.Bd 0 (u n) := by
    dominance only [(Ev.and_iff.mp (prev n mn)).2]
  have a : tiny (u k) := by
    apply rigid (f.mono fun m => m.1) (s.mono Nat.le_of_lt) u initial b
    intro n m
    have d := m.mono fun h => Ico_subset_Icc_self h
    have e : Ev (n ∈ Ico i j) := by
      evt [f, m] with x y; exact ⟨y.1, y.2.trans x.2⟩
    exact (next n e (b n d) (Ev.and_iff.mp (prev n d)).1).2
  obtain ⟨w, small⟩ := next k f (by dominance only [a])
    (Ev.and_iff.mp (prev _ (f.mono fun m => ⟨m.1, le_rfl⟩))).1
  exact w.and (by dominance only [near small (small_map (step_bd s) a)])

lemma follows (hi : Ev (i < W.n)) (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n))
    (e : ℝ) (he : 0 < e)
    (hz : tiny ((K.val ^ e * L⁻¹) • (z - P.ctr i))) :
    Ev (Ray.Flows g 0 (W.cut i) (W.cut j) z ∧
      ‖(K.val ^ e * L⁻¹) • (fly i j z - P.ctr j)‖ ≤ 1) := by
  let m : ℋ ℝ := K.val ^ e * L⁻¹
  apply rigid_boot ij hj (fun k => m • (fly i k z - P.ctr k))
    (fun k => Ray.Flows g 0 (W.cut i) (W.cut k) z)
  · simpa only [fly, Ray.flow_self]
  · exact (short hi (width_test hi (by dominance! only [hz, he]))).2.flows
  intro k h b f
  have kW : Ev (k < W.n) := by evt [h, hj] with x y; exact x.2.trans_le y
  have w := next_center kW he m (by evt []; rfl) b
  have a := (short kW (z := fly i k z) (width_test kW (by dominance! only [b, he]))).1.flows
  have eq : Ev (fly k (k + 1) (fly i k z) = fly i (k + 1) z) := by
    evt [f, a] with x y; exact x.flow_trans y
  evrw [eq] at w
  exact ⟨by evt [f, a] with x y; exact x.trans y, w⟩

lemma center_negl (thin : tiny L) (ij : Ev (i < j)) (hj : Ev (j ≤ W.n)) :
    K.Negl (fly i j (P.ctr i) - P.ctr j) := by
  have hi : Ev (i < W.n) := by evt [ij, hj] with a b; exact a.trans_le b
  intro r
  obtain ⟨e, he, hr⟩ : ∃ e : ℝ, 0 < e ∧ -r < e := by simpa using exists_gt (max 0 (-r))
  have f := follows hi (ij.mono Nat.le_of_lt) hj (z := P.ctr i) e he
    (by simp only [sub_self, smul_zero]; dominance only)
  dominance! only [(Ev.and_iff.mp f).2, hr, thin, nz]

/-- We're strictly before the last cut and in a power-small aperture. -/
structure Depart (i : ℋ ℕ) (z : ℋ Pose) : Prop where
  leg : Ev (i < W.n)
  small : tiny (L⁻¹ • (z - P.ctr i))

namespace Depart

variable (h : Depart i z)
include h

lemma reaches (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) :
    Ev (Ray.Flows g 0 (W.cut i) (W.cut j) z) ∧
    tiny (L⁻¹ • (fly i j z - P.ctr j)) := by
  obtain ⟨c, n, b⟩ := Scale.not_lo_iff.mp h.small
  obtain ⟨e, p, q⟩ := exists_between (neg_pos.mpr n)
  obtain ⟨f, m⟩ := Ev.and_iff.mp (follows h.leg ij hj (z := z) e p
    (by dominance only [b, q]))
  exact ⟨f, by dominance only [m, p]⟩

lemma again (ij : Ev (i ≤ j)) (hj : Ev (j < W.n)) : Depart j (fly i j z) :=
  ⟨hj, (h.reaches ij (hj.mono Nat.le_of_lt)).2⟩

lemma short_flight : ClearFlight g (W.cut i) (W.cut (i + 1)) z L⁻¹ :=
  (short h.leg (width_test h.leg h.small)).1

lemma bad_step : tiny (fderiv ℝ (fly i (i + 1)) z - Step i) := by
  dominance! only [linear h.leg (width_test h.leg h.small), recenter h.leg h.small]

end Depart

/-! ## The first variation -/

lemma flows_near [Cur] {s t : ℝ} {x : Pose} (h : Ray.Flows g 0 s t x) :
    ∀ᶠ y in nhds x, Ray.Flows g 0 s t y :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    h.eventually

def D [Cur] (i j : ℕ) (z : Pose) := fderiv ℝ (fly i j) z

lemma Dself [Cur] (i : ℕ) (z v : Pose) : D i i z v = v := by
  unfold D
  rw [show fly i i = id by funext; exact Ray.flow_self, fderiv_id]
  rfl

namespace Depart
variable (h : Depart i z)
include h

lemma Dstep (ik : Ev (i ≤ k)) (hk : Ev (k < W.n))
    (v : ℋ Pose) (b : K.Bd 0 (D i k z v)) :
    tiny (D i (k + 1) z v - Step k (D i k z v)) := by
  have f := (h.reaches ik (hk.mono Nat.le_of_lt)).1
  have g' := (h.reaches (j := k + 1) (ik.mono Nat.le_succ_of_le) hk).1
  have eq : Ev (D i (k + 1) z v = D k (k + 1) (fly i k z) (D i k z v)) := by
    evt [f, g'] with a b
    have e : fly i (k + 1) =ᶠ[nhds z] fly k (k + 1) ∘ fly i k := by
      filter_upwards [flows_near a, flows_near b] with y p q using (p.flow_change q).symm
    unfold D
    have d : DifferentiableAt ℝ (fly k (k + 1)) (fly i k z) := (a.change b).differentiableAt
    rw [e.fderiv_eq, fderiv_comp z d a.differentiableAt]
    rfl
  evrw [eq]
  change tiny ((D k (k + 1) (fly i k z) - Step k) (D i k z v))
  have e : tiny (D k (k + 1) (fly i k z) - Step k) := (h.again ik hk).bad_step
  exact small_fun e b

lemma push (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) {v : ℋ Pose} (b : tiny v) :
    Ev (‖D i j z v‖ ≤ 1) := by
  refine (Ev.and_iff.mp (rigid_boot ij hj (fun k => D i k z v) (fun _ => True)
    (by simpa only [Dself]) (Ev.all trivial) ?_)).2
  intro k f w _
  have s : Ev (k < W.n) := by evt [f, hj] with a r; exact a.2.trans_le r
  exact ⟨Ev.all trivial, h.Dstep (f.mono fun h => h.1) s v w⟩

lemma push_bd (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n))
    {v : ℋ Pose} (b : K.Bd 0 v) : K.Bd 0 (D i j z v) :=
  small_tests _ (fun _ => h.push ij hj) b

lemma frame (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) {v : ℋ (X 3)} (b : K.Bd 0 v) :
    tiny (D i j z (P.pl i v) - P.pl j v) := by
  have a := plane_bd (et ij hj) b
  refine rigid ij hj (fun k => D i k z (P.pl i v) - P.pl k v) ?_ ?_ ?_
  · simp only [Dself, sub_self]; dominance only
  · intro k f
    have s := et (f.mono fun h => h.2) hj
    exact (h.push_bd (f.mono fun h => h.1) s a).sub (plane_bd s b)
  · intro k f
    have s : Ev (k < W.n) := by evt [f, hj] with x y; exact x.2.trans_le y
    have m := f.mono fun h => h.1
    simp only [map_sub]
    vdom! [h.Dstep m s _ (h.push_bd m (s.mono Nat.le_of_lt) a), step_frame s b]

end Depart

/-! ## Bounding the parallel displacement

Here the reduction uses the preserved null velocity instead of an
almost invariant frame.
-/

omit [Epoch] [Route] in
lemma horizontal {m : ℋ (Mat 4)} {w : ℋ (X 4)}
    (a : K.g.Adm m) (t : Ev (w 0 = 0)) (h : tiny (m.bil w w)) :
    tiny w := by
  let r : ℋ ℝ := Real.sqrt |m.bil w w|
  have sq := Ev.all (Real.mul_self_sqrt (abs_nonneg (m.bil w w)))
  change Ev (r * r = |m.bil w w|) at sq
  have small : tiny r := by dominance only [h, sq]
  have f : Ev (Future m dtCov (w + r • m.normal)) := by
    evt [a.temporal, t, sq] with a t s
    constructor
    · simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right]
      rw [a.normal_unit, a.isMetric.symm.bil w m.normal, a.bil_normal, t]
      simp only [smul_eq_mul]
      linarith only [s, le_abs_self (m.bil w w)]
    · rw [dtCov_dot, Pi.add_apply, t, zero_add, Pi.smul_apply, a.normal_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr a.lapse_pos.le)
  have b := a.future f
  have err : tiny (r • m.normal) := by dominance only [small, a.normal]
  simp only [Pi.add_apply] at b
  vdom! [b, t, err]

def cell [Cur] (i : ℕ) (z : Pose) := g (Ray.event (W.cut i) z)
def pulse [Cur] (i : ℕ) (z : Pose) := Ray.velocity g 0 (W.cut i) z
def send [Cur] (i j : ℕ) (z : Pose) := Ray.transport g 0 (W.cut i) (W.cut j) z

namespace Depart
variable (h : Depart i z)
include h

lemma self_trace : Traces g (W.cut i) (W.cut i) z :=
  (short h.leg (width_test h.leg h.small)).2

lemma trace_more (ij : Ev (i < j)) (hj : Ev (j ≤ W.n)) :
    Traces g (W.cut i) (W.cut j) z ∧
    K.g.Sym ⊤ g (Ray.event (W.cut j) (fly i j z)) cap 1 := by
  let k : ℋ ℕ := j - 1
  have ik : Ev (i ≤ k) := by unfold k; evt [ij] with x; omega
  have e : Ev (k + 1 = j) := by unfold k; evt [ij] with x; omega
  have wk : Ev (k < W.n) := by evt [e, hj] with x y; omega
  have s := (h.again ik wk).short_flight
  evrw [e] at s
  have fj := (h.reaches (ij.mono Nat.le_of_lt) hj).1
  have t := s.temporal
  have f := s.freq
  have m := s.metric
  unfold Shot.pt Shot.pose at t m
  unfold Shot.pose at f
  have eq : Ev (Ray.flow g 0 (W.cut k) (W.cut j) (fly i k z) = fly i j z) := by
    evt [(h.reaches ik (wk.mono Nat.le_of_lt)).1, fj] with a b; exact a.flow_change b
  evrw [eq] at t
  evrw [eq] at f
  evrw [eq] at m
  exact ⟨⟨fj, t, f⟩, m⟩

lemma traced (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) :
    Traces g (W.cut i) (W.cut j) z := by
  rcases Ev.or_iff.mp (ij.mono fun h => h.eq_or_lt) with e | l
  · evrw [← e]; exact h.self_trace
  · exact (h.trace_more l hj).1

end Depart

structure Current (j : ℋ ℕ) (z : ℋ Pose) : Prop where
  adm : K.g.Adm (cell j z)
  low : K.Lo 0 (pulse j z 0)
  high : K.Bd 0 (pulse j z)
  null : Ev ((cell j z).bil (pulse j z) (pulse j z) = 0)

namespace Depart
variable (h : Depart i z)
include h

lemma current (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) : Current j (fly i j z) := by
  have r := h.traced ij hj
  let y : ℋ Pose := fly i j z
  have a : K.g.Adm (cell j y) :=
    ⟨r.flows.mono (fun f => f.good.metric.eventually_temporal.self_of_nhds),
      by simpa using! r.temporal.dom⟩
  have q : K.Mag 0 (StableAttractors.len y.2) := r.freq
  have m : K.Mag 0 y.2 := by
    dominance! only [q, Ev.all (len_le y.2), Ev.all (norm_le_len y.2)]
  refine ⟨a, ?_, ?_, ?_⟩
  · change K.Lo 0 (Ray.vel (cell j y) 0 y.2 0)
    dominance! only [a.lo_vel y.2, m]
  · change K.Bd 0 (Ray.vel (cell j y) 0 y.2)
    dominance! only [a.vel y.2, m]
  · evt [a.temporal, r.flows] with t f
    exact (Ray.lightlike_vel t f.good.snd_ne).1

lemma own : Current i z := by simpa [fly] using! h.current (Ev.all le_rfl) (h.leg.mono Nat.le_of_lt)
end Depart

def slot [Cur] (j : ℕ) (z : Pose) (v : X 4) : ℝ :=
  v 0 / pulse j z 0

lemma slot_bd (h : Current i z) {v : ℋ (X 4)} (b : K.Bd 0 v) : K.Bd 0 (slot i z v) := by
  unfold slot
  dominance! only [h.low, b, Ev.all (norm_le_pi_norm v 0)]

lemma slot_fit (h : Current i z) {v : ℋ (X 4)} (b : K.Bd 0 v)
    (vv : tiny ((cell i z).bil v v)) (vk : tiny ((cell i z).bil v (pulse i z))) :
    tiny (v - slot i z v • pulse i z) := by
  apply horizontal h.adm
  · evt [h.low.ne_zero] with n
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ n).symm
  · simp only [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right]
    evrw [h.null, h.adm.temporal.mono (fun t => t.isMetric.symm.bil (pulse i z) v)]
    dominance! only [vv, vk, slot_bd h b]

omit [Epoch] [Route] in
lemma mv_tiny {m : ℋ (Mat 4)} (a : K.g.Dom m 1) {v : ℋ (X 4)} (b : tiny v) :
    tiny (m.mv v) := by
  dominance! only [a.mv (show K.g.Dom v ‖v‖ by dominance only), b]

omit [Epoch] [Route] in
lemma bil_tiny {m : ℋ (Mat 4)} (a : K.g.Dom m 1)
    {u v : ℋ (X 4)} (b : tiny u) (c : K.Bd 0 v) :
    tiny (m.bil u v) := by
  dominance! only [a.bil (show K.g.Dom u ‖u‖ by dominance only) c.dom, b]

namespace Depart

variable (h : Depart i z)
include h

lemma tracks (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n))
    {u : ℋ (X 4)} (hu : tiny u) (b : K.Bd 0 ((send i j z).mv u)) :
    tiny ((send i j z).mv u -
      slot j (fly i j z) ((send i j z).mv u) • pulse j (fly i j z)) := by
  have f := (h.reaches ij hj).1
  have e (x : ℋ (X 4)) :
      Ev ((cell j (fly i j z)).bil ((send i j z).mv u) ((send i j z).mv x) =
        (cell i z).bil u x) := by
    evt [f] with g
    rw [← Mat.pull_bil]
    unfold cell fly send; rw [g.transport_iso]
  apply slot_fit (h.current ij hj) b
  · evrw [e u]
    exact bil_tiny h.own.adm.bd hu (by dominance only [hu])
  · have t : Ev ((send i j z).mv (pulse i z) = pulse j (fly i j z)) :=
      f.mono fun p => p.transport_velocity_null
    evrw [← t, e (pulse i z)]
    exact bil_tiny h.own.adm.bd hu h.own.high

/-- A tiny vector transported through bounded values remains in the null line,
modulo tiny errors. Thus its coordinate drifts by only tiny errors, and the
transported vector remains tiny. Again, this works by bootstrap. -/
lemma send_test (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n))
    (u : ℋ (X 4)) (hu : tiny u) : Ev (‖(send i j z).mv u‖ ≤ 1) := by
  let v : ℋ (ℕ → X 4) := fun k => (send i k z).mv u
  let ray : ℋ (ℕ → X 4) := fun k => pulse k (fly i k z)
  let r : ℋ (ℕ → ℝ) := fun k => slot k (fly i k z) (v k)
  refine prefix_induction (fun k => ‖v k‖ ≤ 1) ij ?_ ?_
  · simp only [v, send, Ray.transport_self, Mat.one_mv]
    dominance only [hu]
  intro k hk prev
  have s : Ev (k < W.n) := by evt [hk, hj] with a b; exact a.2.trans_le b
  have step (n : ℋ ℕ) (mn : Ev (n ∈ Icc i k)) :
      tiny (v (n + 1) - r n • ray (n + 1)) ∧ tiny (r (n + 1) - r n) := by
    have ik := mn.mono fun e => e.1
    have ik' : Ev (i ≤ n + 1) := ik.mono Nat.le_succ_of_le
    have sn : Ev (n < W.n) := by evt [mn, s] with e t; exact lt_of_le_of_lt e.2 t
    have wn := sn.mono Nat.le_of_lt
    have a : tiny (v n - r n • ray n) :=
      h.tracks ik wn hu (show K.Bd 0 (v n) by dominance only [prev n mn])
    have b : tiny (v (n + 1) - r n • ray (n + 1)) := by
      let M : ℋ (Mat 4) := send n (n + 1) (fly i n z)
      have mp : Ev (M.mv (v n - r n • ray n) = v (n + 1) - r n • ray (n + 1)) := by
        evt [(h.reaches ik wn).1, (h.reaches ik' sn).1] with p q
        rw [Mat.mv_sub, Mat.mv_smul]; unfold M v ray send fly pulse
        rw [← Mat.mm_mv, p.transport_change q,
          (p.change q).transport_velocity_null, p.flow_change q]
      evrw [← mp]; exact mv_tiny (h.again ik sn).short_flight.par.val a
    refine ⟨b, ?_⟩
    have lo : K.Lo 0 (ray (n + 1) 0) := (h.current ik' sn).low
    have e : Ev (r (n + 1) - r n =
        (v (n + 1) - r n • ray (n + 1)) 0 / ray (n + 1) 0) :=
      lo.ne_zero.mono fun a => by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_div, mul_div_cancel_right₀ _ a]; rfl
    evrw [e]; dominance only [Ev.all (norm_le_pi_norm (v (n + 1) - r n • ray (n + 1)) 0), b, lo]
  have ik := hk.mono fun p => p.1
  have c : tiny (r k) := by
    refine telescope ik (len (s.mono Nat.le_of_lt)) r ?_
      (fun n m => (step n (m.mono fun h => Ico_subset_Icc_self h)).2)
    simp only [r, v, fly, Ray.flow_self, send, Ray.transport_self, Mat.one_mv, slot]
    dominance! only [h.own.low, hu, Ev.all (norm_le_pi_norm u 0)]
  have a : K.Bd 0 (ray (k + 1)) := (h.current (ik.mono Nat.le_succ_of_le) s).high
  have d : tiny (v (k + 1)) := near (step k (ik.mono fun x => ⟨x, le_rfl⟩)).1
    (by dominance only [a, c])
  dominance only [d]

lemma send_bd (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) {u : ℋ (X 4)}
    (b : K.Bd 0 u) : K.Bd 0 ((send i j z).mv u) :=
  small_tests (send i j z).clm (h.send_test ij hj) b

end Depart

/-! ## All order estimates

Run the discrete higher derivative lemma on the bundle extension
`(pose, parallel vector)` along the zero section. Its Jacobian there
is block diagonal.
-/

abbrev Bundle := Pose × X 4

def lift [Cur] (i j : ℕ) (x : Bundle) : Bundle :=
  (fly i j x.1, (send i j x.1).mv x.2)

lemma dlift [Cur] (i j : ℕ) (z : Pose)
    (df : DifferentiableAt ℝ (fly i j) z) (hd : DifferentiableAt ℝ (lift i j) (z, 0)) (v : Bundle) :
    fderiv ℝ (lift i j) (z, 0) v = (D i j z v.1, (send i j z).mv v.2) := by
  have p := (df.hasFDerivAt.prodMk (hasFDerivAt_const (0 : X 4) z)).fderiv
  have q := ((hasFDerivAt_const (fly i j z) (0 : X 4)).prodMk
    (send i j z).clm.hasFDerivAt).fderiv
  rcases v with ⟨u, w⟩
  rw [fderiv_split hd]
  unfold lift
  simp only [map_zero, ← Mat.clm_apply]
  rw [p, q]
  change (D i j z u, 0) + (0, (send i j z).mv w) = _
  simp

lemma lift_self [Cur] (i : ℕ) : lift i i = id := by
  funext; simp [lift, fly, send, Mat.one_mv]

lemma path_germ [Cur] (i j : ℕ) (x : Bundle)
    (ij : i ≤ j)
    (p : ∀ k ∈ Icc i j, Ray.Flows g 0 (W.cut i) (W.cut k) x.1) :
    Ode.walk (fun k => lift k (k + 1)) i j =ᶠ[nhds x] lift i j := by
  induction j, ij using Nat.le_induction with
  | base => rw [Ode.walk_self, lift_self]
  | succ j h ih =>
    have a := ih (fun k hk => p k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)
    have fj := continuous_fst.continuousAt (x := x)
    filter_upwards [a, fj (flows_near (p j ⟨h, j.le_succ⟩)),
      fj (flows_near (p (j + 1) ⟨Nat.le_succ_of_le h, le_rfl⟩))] with y eq f g'
    rw [Ode.walk_succ h, eq]
    simp only [lift, fly, send]
    rw [← Mat.mm_mv, f.flow_change g', f.transport_change g']

def stack [Cur] := Ode.walk (fun k => lift k (k + 1))

namespace Depart

variable (h : Depart i z)
include h

lemma agrees (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) :
    Ev (stack i j =ᶠ[nhds (z, 0)] lift i j) := by
  have all : Ev (∀ k ∈ Icc i j, Ray.Flows g 0 (W.cut i) (W.cut k) z) :=
    Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun f =>
      (h.reaches (f.mono fun p => p.1) (et (f.mono fun p => p.2) hj)).1
  evt [ij, all] with p q; exact path_germ i j (z, 0) p q

lemma at_zero (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) :
    Ev (stack i j (z, 0) = (fly i j z, 0)) := by
  evt [h.agrees ij hj] with a; rw [a.eq_of_nhds, lift]; simp

lemma step_lift : K.g.Drift ⊤ (lift i (i + 1)) (z, 0) cap L := by
  have b : K.g.Drift ⊤ id (z, (0 : X 4)) cap L := did
  have pair := inner ((Gauge.Drift.const (W.cut (i + 1))).prodMk b.fst)
  have bp := h.short_flight.pose
  simp only [inv_inv] at bp
  have vec := (h.short_flight.par.comp (x := (z, (0 : X 4)))
    (f := fun y => (W.cut (i + 1), y.1)) pair).mv (b.snd.sym (by simp only [id_eq]; dominance only))
  simp only [one_mul] at vec
  exact (bp.comp (x := (z, (0 : X 4))) (f := fun y => (W.cut (i + 1), y.1)) pair).prodMk vec.drift

lemma bound (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) :
    K.g.Dom (fderiv ℝ (stack i j) (z, 0)) 1 := by
  have e : Ev (fderiv ℝ (stack i j) (z, 0) = fderiv ℝ (lift i j) (z, 0)) :=
    (h.agrees ij hj).mono fun a => a.fderiv_eq
  evrw [e]
  by_cases d : Ev (DifferentiableAt ℝ (lift i j) (z, 0))
  · suffices K.Bd 0 (fderiv ℝ (lift i j) (z, 0)) from (by dominance only [this])
    apply Scale.Bd.of_clm
    intro v b
    have a := h.push_bd ij hj b.fst
    have c := h.send_bd ij hj b.snd
    intro r hr
    evt [(h.reaches ij hj).1, d, a r hr, c r hr] with f p x y
    rw [dlift _ _ _ f.differentiableAt p]
    exact max_le x y
  have e : Ev (fderiv ℝ (lift i j) (z, 0) = 0) :=
    (Ev.not_iff.mpr d).mono fun u => fderiv_zero_of_not_differentiableAt u
  evrw [e]; exact .zero

lemma lift_drift (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) :
    K.g.Drift ⊤ (lift i j) (z, 0) cap L := by
  suffices K.g.Drift ⊤ (stack i j) (z, 0) cap (L⁻¹)⁻¹ by
    simp only [inv_inv] at this
    exact this.congr ((h.agrees ij hj).mono fun a => a.symm)
  apply Ode.drift_walk ij
  · dominance! only [len (et ij hj), len hj]
  · exact nz.mono inv_ne_zero
  · intro k f
    have s : Ev (k < W.n) := by evt [f, hj] with x y; exact x.2.trans_le y
    have m := f.mono (fun p => p.1)
    change K.g.Drift _ _ (stack i k (z, 0)) _ _
    evrw [h.at_zero m (s.mono Nat.le_of_lt)]
    simp only [inv_inv]; exact (h.again m s).step_lift
  · intro n g k f
    rcases Ev.or_iff.mp (f.mono fun h => h.2.eq_or_lt) with e | l
    · evrw [e]; simp only [Ode.walk_self, fderiv_id]; dominance only
    · have sn := et (g.mono fun p => p.2) hj
      have s : Ev (k < W.n) := by evt [l, sn] with x y; exact x.trans_le y
      have m := f.mono (fun p => p.1)
      change K.g.Dom (fderiv ℝ _ (stack i k (z, 0))) _
      evrw [h.at_zero m (s.mono Nat.le_of_lt)]
      exact (h.again m s).bound (l.mono Nat.le_of_lt) sn

lemma on_shot (ij : Ev (i ≤ j)) (hj : Ev (j ≤ W.n)) (t : ℋ ℝ) :
    K.g.Drift ⊤ (fun q : Shot => fly i j q.2) (t, z) cap L ∧
    K.g.Sym ⊤ (fun q : Shot => send i j q.2) (t, z) cap 1 := by
  let drop (q : Shot) : Bundle := (q.2, 0)
  have ld := h.lift_drift ij hj
  have d := inner ((did (x := (t, z))).snd.prodMk (.const (0 : ℋ (X 4))))
  refine ⟨(ld.comp (x := (t, z)) (f := drop) d).fst, .pi fun r => .pi fun s => ?_⟩
  have sy := ((dsym ld).comp (x := (t, z)) (f := drop) d).eval
    (.fixed ((0, axis (X 4) s) : Bundle))
  simp only [mul_one] at sy
  refine (sy.snd.apply r).congr ?_
  evt [ld.uc.ev_one le_top, (h.reaches ij hj).1] with a b
  have c : ContinuousAt drop (t, z) := continuousAt_snd.prodMk_nhds continuousAt_const
  filter_upwards [c (a.eventually (by decide)),
    continuousAt_snd (flows_near b)] with q p f
  change _ = (fderiv ℝ (lift i j) (q.2, 0) _).2 r
  change CAt 1 _ (q.2, 0) at p
  change Ray.Flows _ _ _ _ q.2 at f
  rw [dlift _ _ _ f.differentiableAt (p.diff le_rfl)]
  exact (Mat.mv_axis_apply ..).symm

lemma flight (ij : Ev (i < j)) (hj : Ev (j ≤ W.n)) :
    ClearFlight g (W.cut i) (W.cut j) z L⁻¹ := by
  let k : ℋ ℕ := j - 1
  have ik : Ev (i ≤ k) := by unfold k; evt [ij] with x; omega
  have e : Ev (k + 1 = j) := by unfold k; evt [ij] with x; omega
  have wk : Ev (k < W.n) := by evt [e, hj] with x y; omega
  have last := (h.again ik wk).short_flight
  evrw [e] at last
  let shift : ℋ (Shot → Shot) := fun x => (x.1, fly i k x.2)
  obtain ⟨base, par⟩ := h.on_shot ik (wk.mono Nat.le_of_lt) (W.cut j)
  have s := inner (did.fst.prodMk base)
  obtain ⟨tr, m⟩ := h.trace_more ij hj
  have path : Ev (∀ᶠ x : Shot in nhds (W.cut j, z),
      Ray.Flows g 0 (W.cut i) (W.cut k) x.2 ∧ Ray.Flows g 0 (W.cut i) x.1 x.2) := by
    evt [(h.reaches ik (wk.mono Nat.le_of_lt)).1, tr.flows] with a b
    exact (continuousAt_snd.eventually (flows_near a)).and
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually b.eventually)
  refine ⟨tr, (last.pose.comp (f := shift) (x := (W.cut j, z)) s).congr ?_, ?_, m⟩
  · exact path.mono fun w => w.mono fun _ p => (p.1.flow_change p.2).symm
  · have all := (last.par.comp (f := shift) (x := (W.cut j, z)) s).mm par
    simp only [mul_one] at all
    exact all.congr (path.mono fun w => w.mono fun _ p => (p.1.transport_change p.2).symm)

end Depart

lemma entry (ij : Ev (i < j)) (hj : Ev (j ≤ W.n)) {v : ℋ Pose} (b : tiny v) :
    Depart i (P.ctr i + L • v) := by
  refine ⟨by evt [ij, hj] with a b; exact a.trans_le b, ?_⟩
  simp only [add_sub_cancel_left]
  dominance only [b]

lemma chain (thin : tiny L) : Chain W g P L where
  clear ij hj b := (entry ij hj b).flight ij hj
  ctr := center_negl thin
  pl ij hj b d := (entry ij hj b).frame (ij.mono Nat.le_of_lt) hj d

end Relay
end

-- end internal

public section

open Ep (K shutter)
open Lens

variable [Epoch] {W : ℋ Wire} {P : ℋ Plan} {g G : ℋ Lens.Field} {L : ℋ ℝ}

/-- Clearance estimates and linearized matching through a matched wire,
at the cuts. The matched error in frame transport is power-small;
center tracks up to negligible error. -/
theorem Matched.chain
    (h : Matched W g G P)
    (ok : Ev (W.Ok G))
    (span : K.Bd 0 (show ℝ from W.n))
    (small : ¬ K.Lo 0 shutter)
    (pos : Ev (0 < L)) (tiny : ¬ K.Lo 0 L) (cost : K.Modt (L⁻¹))
    (leg : ∀ i : ℋ ℕ, Ev (i < W.n) → Leg.Mimic (W.leg i) g G L)
    (start : ∀ i : ℋ ℕ, Ev (i < W.n) → ∀ v : ℋ Pose, K.Bd 0 v →
      Traces g (W.cut i) (W.cut i) ((W.leg i).z + L • v)) :
    Chain W g P L := /-impl-/ by
  let : Relay.Route := ⟨W, P, g, G, L, h, ok, span, small, pos, cost, leg, start⟩
  exact Relay.chain tiny

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wire
