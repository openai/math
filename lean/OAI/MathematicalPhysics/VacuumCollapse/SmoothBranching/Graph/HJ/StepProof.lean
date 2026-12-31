module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Envelope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift.LiftJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.CharInv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Taking the HJ step

`Step.Ready.advance` runs a single block, with a hypothesis on the
resulting height still needed to ensure all inductive conditions.
We close that estimate using the barriers and then apply the abstract
iteration theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ## Contact along the characteristic flow -/

namespace Char

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : ℝ × E → E} {x : E} {t : ℝ}

private lemma flow_push (hl : (odeC v).Lives 0 x t) (s : ℝ) (w : E) :
    Push (t, x) (s, w) (fun p => (odeC v).flow 0 p.2 p.1)
      (s • v (t, (odeC v).flow 0 x t) +
        fderiv ℝ (fun y => (odeC v).flow 0 y t) x w) := by
  have d : DifferentiableAt ℝ (fun p : ℝ × E => (odeC v).flow 0 p.2 p.1) (t, x) :=
    ((odeC_contDiffAt_flowMap hl).comp (f := fun p : ℝ × E => ((0 : ℝ), p.2, p.1)) (t, x)
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))).differentiableAt_one
  have dx : DifferentiableAt ℝ (fun y => (odeC v).flow 0 y t) x :=
    d.comp (f := Prod.mk t) x ((differentiableAt_const t).prodMk differentiableAt_id)
  exact Push.slices d
    (Push.of_hasDeriv ((odeC_good v).hasDerivAt hl) s) (Push.of_diff dx w)

end

end Char

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Y" => Fiber X
local notation "Z" => X × Y
local notation "Q" => ℝ × Z

namespace Char

variable [FiniteDimensional ℝ X]

private lemma alg {τ s a b c d h : ℝ}
    (h₁ : τ * a = τ * h + c) (h₂ : τ * b = d) :
    τ * (s * a + b) = τ * (h * s) + (s * c + d) := by
  rw [mul_add, mul_left_comm τ s, h₁, h₂]
  ring

/-- Dependence of an outgoing characteristic on contact initial
variations and time. -/
private lemma flow_contact {τ : ℝ} {H : Q → ℝ}
    (hr : Reg τ H) {t : ℝ} {x : Z} (ht : 0 ≤ t)
    (hl : (odeC (char τ H)).Lives 0 x t)
    (s : ℝ) (w : Z) (h : τ * w.2.1 = x.2.2 w.1) :
    let φ := fun p : Q => (odeC (char τ H)).flow 0 p.2 p.1
    ∃ b : Z, Push (t, x) (s, w) φ b ∧
      τ * b.2.1 = τ * (H (t, φ (t, x)) * s) + (φ (t, x)).2.2 b.1 := by
  let P := odeC (char τ H)
  let z := P.flow 0 x
  let a := fun r => fderiv ℝ (fun y => P.flow 0 y r) x w
  let V := char τ H (t, z t)
  have hp := odeC_good (char τ H)
  have hi (r) (hu : r ∈ Icc 0 t) : P.Lives 0 x r :=
    hp.uIcc_life hl (Icc_subset_uIcc hu)
  have hz : z 0 = x := P.flow_self ..
  have ha : a 0 = w := by
    change fderiv ℝ (fun y => P.flow 0 y 0) x w = w
    rw [show (fun y => P.flow 0 y 0) = id from funext (P.flow_self 0), fderiv_id]
    rfl
  refine ⟨s • V + a t, flow_push hl s w, ?_⟩
  change τ * (s * V.2.1 + (a t).2.1) =
    τ * (H (t, z t) * s) + (z t).2.2 (s • V.1 + (a t).1)
  rw [map_add, map_smul]
  apply alg (char_contact τ H (t, z t))
  refine transport hr.cd ht z a
    (fun r ur => hp.hasDerivAt (hi r ur)) (fun r ur => ?_)
    (fun r ur => hp.hasDerivAt_stateDeriv_apply' (hi r ur)
      (fun _ hu => hp.finish (hp.uIcc_life (hi r ur) hu)) w) (by rwa [ha, hz])
  exact ContDiffAt.differentiableAt (n := 1) (hp.finish (hi r ur)) one_ne_zero

end Char

namespace Step

open Mixed Lift

/-! ## Conditions on a seam section -/

/-- The iteration invariant for the Cauchy data (apart from staying
above the anchor). Global estimates through order `L`, and in deep
blocks all orders in the cap. -/
structure Admissible (τ : ℝ) (L : ℕ) (B : ℝ)
    (cap : Set X) (deep : Prop) (A : ℕ → ℝ) (s : X → Y) : Prop where
  legend {x} : ‖x‖ < 10 → LegendrianAt τ s x
  unit {x} : ‖x‖ < 10 → ‖s x‖ ≤ 1
  slope {x} : ‖x‖ < 10 → ‖fderiv ℝ s x‖ ≤ 2 * B
  jet {x} : ‖x‖ < 10 → ∀ j : ℕ, (j ≤ L ∨ (deep ∧ x ∈ cap)) →
    ContDiffAt ℝ j s x ∧ jnorm j s x ≤ A j

variable {τ B T K : ℝ} {L : ℕ} {cap : Set X} {deep : Prop} {s : X → Fiber X}

theorem Admissible.weaken {d : Prop} {A : ℕ → ℝ}
    (h : Admissible τ L B cap deep A s) (hd : d → deep) :
    Admissible τ L B cap d A s :=
  ⟨h.legend, h.unit, h.slope, fun hx j hj =>
    h.jet hx j (hj.imp_right (fun h => ⟨hd h.1, h.2⟩))⟩

private lemma le_double (hB : 1 ≤ B) : B ≤ 2 * B :=
  le_mul_of_one_le_left (zero_le_one.trans hB) one_le_two

private lemma double (hB : 1 ≤ B) : 1 ≤ 2 * B :=
  hB.trans (le_double hB)

private lemma const_jet {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (x : E) (y : F) : jnorm j (fun _ => y) x ≤ ‖y‖ := by
  refine jnorm_le_iff.mpr fun i _ => ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact (iteratedFDeriv_le_jnorm (le_refl 0)).trans jnorm_zero.le
  rw [iteratedFDeriv_const_of_ne hi, Pi.zero_apply, norm_zero]
  exact norm_nonneg _

theorem admissible_one {A : ℕ → ℝ} (hB : 1 ≤ B) (hA : ∀ j, 2 * B ≤ A j) :
    Admissible τ L B cap deep A (fun _ => (1, 0)) := by
  have hu : ‖((1, 0) : Y)‖ ≤ 1 := by simp [Prod.norm_def]
  refine ⟨?_, fun _ => hu, ?_, fun _ j _ =>
    ⟨contDiffAt_const, (const_jet ..).trans (hu.trans ((double hB).trans (hA j)))⟩⟩
  · intro x _
    change HasFDerivAt (fun _ => (1 : ℝ)) (τ⁻¹ • 0) x
    rw [smul_zero]
    exact hasFDerivAt_const _ _
  · intro x _
    exact (fderiv_le_jnorm (le_refl 1)).trans ((const_jet ..).trans (hu.trans (double hB)))

/-! ## Single block -/

/-- Hypotheses for a block from seam `k + 1` to `k`. The vector field
`v` uses relative time with origin the initial seam. -/
structure Ready (τ : ℝ) (L : ℕ) (B T : ℝ) (cap : Set X) (deep : Prop)
    (C : ℕ → ℕ → ℝ) (K : ℝ) (A : ℕ → ℕ → ℝ) (k : ℕ)
    (v : Q → Z) (s : X → Y) : Prop where
  one : 1 ≤ L
  b : 1 ≤ B
  pos : 0 < T
  env : Envelope degree L (2 * B) C K A
  block : Block L B T cap v
  high : deep → ∀ x ∈ cap, ∀ y : Y, ‖y‖ ≤ 1 → High (C · (k + 1)) v (T, x, y)
  start : Admissible τ L B cap deep (A · (k + 1)) s

private lemma poly {b x y z d a : ℝ} (hb : 1 ≤ b) (n : ℕ)
    (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ a) (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hz' : 0 ≤ z) :
    (2 + b + x + y + z) ^ n ≤ (2 + b + d + d + a) ^ n :=
  have : 0 ≤ b := zero_le_one.trans hb
  pow_le_pow_left₀ (by positivity)
    (add_le_add (add_le_add (add_le_add le_rfl hx) hy) hz) n

private lemma times (ht : 0 < T) :
    Icc 0 (2 * T) ⊆ Ioo (-T) (3 * T) :=
  Icc_subset_Ioo (neg_neg_of_pos ht) (by linarith only [ht])

private lemma mid (ht : 0 < T) : T ∈ Icc 0 (2 * T) :=
  ⟨ht.le, le_mul_of_one_le_left ht.le one_le_two⟩

private lemma left (ht : 0 < T) : (0 : ℝ) ∈ Icc 0 (2 * T) :=
  left_mem_Icc.mpr ((mid ht).1.trans (mid ht).2)

private lemma dx_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E × F → F) (q) (hL : 1 ≤ L) :
    ‖dx f q‖ ≤ jnorm L f q := by
  refine le_trans ?_ (fderiv_le_jnorm hL)
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  simp [Prod.norm_def]

private lemma Seam.bunch_more {v : Q → Z} {q : Q} (h : Seam L cap v q)
    (hL : 1 ≤ L) {j : ℕ} (hj : 1 ≤ j) (h' : j ≤ L ∨ q.2.1 ∈ cap) :
    ‖dy (mixY v) q‖ * (2 * ‖dx (mixX v) q‖) ^ j ≤ 1 / 4 := by
  rcases h' with hj' | hx
  · exact h.bunch j hj hj'
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (h.contract hx) hj) (norm_nonneg _)).trans
    (h.bunch 1 le_rfl hL)

namespace Ready

variable {C A : ℕ → ℕ → ℝ} {k : ℕ}
    {v : ℝ × X × Fiber X → X × Fiber X}
    (h : Ready τ L B T cap deep C K A k v s)
    {t : ℝ} {x : X}
include h

local notation "U" => lift (mixX v) (mixY v) s

private lemma cast : (1 : ℕ∞ω) ≤ L := by exact_mod_cast h.one

private lemma good : Good (mixX v) (mixY v) s (2 * B) T where
  k := double h.b
  cd hx := (h.start.jet hx L (.inl le_rfl)).1.of_le h.cast
  norm := h.start.unit
  deriv := h.start.slope
  cdX ht _ hx _ hy := (h.block.slab ht hx hy).cdX.of_le h.cast
  cdY ht _ hx _ hy := (h.block.slab ht hx hy).cdY.of_le h.cast
  normX ht _ hx _ hy := (h.block.slab ht hx hy).ball
  small ht _ hx _ hy := (h.block.slab ht hx hy).small

local notation "footPt" => foot (mixX v) s
local notation "pathPt" => path (mixX v) s

private lemma slabData (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    Slab L B v (pathPt (t, x)) :=
  h.block.slab ht hx (h.good.unit ht hx)

private lemma seamData (hx : ‖x‖ < 10) : Seam L cap v (pathPt (T, x)) :=
  h.block.seam hx (h.good.unit (times h.pos (mid h.pos)) hx)

variable [FiniteDimensional ℝ X]

/-- Uniform slab estimate from the low-order envelope. -/
private lemma slabEst (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    ContDiffAt ℝ L U (t, x) ∧ jnorm L U (t, x) ≤ K := by
  have d := h.slabData ht hx
  have sjet := h.start.jet (h.good.norm_foot ht hx) L (.inl le_rfl)
  refine ⟨h.good.cd_lift ht hx d.cdX d.cdY sjet.1, ?_⟩
  refine (h.good.jnorm_slab ht hx d.cdX d.cdY sjet.1).trans ?_
  exact (poly (double h.b) _ (d.jetX.trans (le_double h.b))
    (d.jetY.trans (le_double h.b)) sjet.2
    (jnorm_nonneg ..) (jnorm_nonneg ..) (jnorm_nonneg ..)).trans
    (h.env.slab (k + 1))

private lemma slope (hx : ‖x‖ < 10) :
    ‖fderiv ℝ (fun y => U (T, y)) x‖ ≤ 2 * B := by
  have ht := times h.pos (mid h.pos)
  apply h.good.deriv_seam ht hx
  · rw [mul_div_cancel_left₀ B (by norm_num : (2 : ℝ) ≠ 0)]
    exact (dx_le _ _ h.one).trans (h.slabData ht hx).jetY
  · simpa only [pow_one] using (h.seamData hx).bunch 1 le_rfl h.one

omit [FiniteDimensional ℝ X] in
private lemma high_data (hx : ‖x‖ < 10) (j : ℕ) (hj : j ≤ L ∨ (deep ∧ x ∈ cap)) :
    ContDiffAt ℝ j (mixX v) (pathPt (T, x)) ∧
    ContDiffAt ℝ j (mixY v) (pathPt (T, x)) ∧
    ∃ D, (j ≤ L → D ≤ 2 * B) ∧ (L < j → D ≤ C j (k + 1)) ∧
      jnorm j (mixX v) (pathPt (T, x)) ≤ D ∧
      jnorm j (mixY v) (pathPt (T, x)) ≤ D := by
  have ht := times h.pos (mid h.pos)
  by_cases hl : j ≤ L
  · have d := h.slabData ht hx
    exact ⟨d.cdX.of_le (Nat.cast_le.mpr hl), d.cdY.of_le (Nat.cast_le.mpr hl),
      B, fun _ => le_double h.b, fun hj => (hj.not_ge hl).elim,
      (jnorm_mono hl).trans d.jetX, (jnorm_mono hl).trans d.jetY⟩
  obtain ⟨hd, hc⟩ := hj.resolve_left hl
  have d := h.high hd x hc _ (h.good.unit ht hx)
  have hj' : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact ⟨d.cdX.of_le hj', d.cdY.of_le hj',
    _, fun hj => (hl hj).elim, fun _ => le_rfl, d.jetX j, d.jetY j⟩

/-- Propagate the jet envelope. For orders ≥ 2 use the bunched
lift estimate; all terms except the one involving the highest
derivative are driven by the mixed map bounds and lower orders. -/
private lemma seamEst (hx : ‖x‖ < 10) (hu : ‖U (T, x)‖ ≤ 1)
    (j : ℕ) (hj : j ≤ L ∨ (deep ∧ x ∈ cap)) :
    ContDiffAt ℝ j (fun y => U (T, y)) x ∧
    jnorm j (fun y => U (T, y)) x ≤ A j k := by
  have ht := times h.pos (mid h.pos)
  have e := h.seamData hx
  obtain ⟨dx', dy', D, hlo, hhi, bx, by'⟩ := h.high_data hx j hj
  have fm (hc : x ∈ cap) : footPt (T, x) ∈ cap := by
    rw [h.good.foot_eq ht hx]
    exact e.maps hc
  have f := h.good.norm_foot ht hx
  have fj := hj.imp_right (fun hc => And.intro hc.1 (fm hc.2))
  have sj := h.start.jet f j fj
  have cd := h.good.cd_lift ht hx dx' dy' sj.1
  refine ⟨cd.comp (f := Prod.mk T) x (contDiffAt_const.prodMk contDiffAt_id), ?_⟩
  by_cases hl : j ≤ 1
  · refine (jnorm_mono hl).trans (le_trans ?_ (h.env.lo j k))
    rw [jnorm_succ' (k := 0), jnorm_zero]
    exact max_le (hu.trans (double h.b)) (h.slope hx)
  have hj2 : 2 ≤ j := Nat.lt_of_not_ge hl
  have slow := h.start.jet f (j - 1) (fj.imp_left fun hj => (Nat.sub_le ..).trans hj)
  have hb := e.bunch_more h.one (j := j) (one_le_two.trans hj2) (hj.imp_right And.right)
  refine (h.good.jnorm_seam ht hx dx' dy' sj.1 hb).trans ?_
  exact (add_le_add
    (div_le_div_of_nonneg_right sj.2 zero_le_two)
    (poly (double h.b) _ bx by' slow.2
      (jnorm_nonneg ..) (jnorm_nonneg ..) (jnorm_nonneg ..))).trans
    (h.env.step j k hj2 D ((jnorm_nonneg ..).trans bx) hlo hhi)

omit [FiniteDimensional ℝ X] in
/-- The lift is reached from its foot. -/
private lemma reached (ht : t ∈ Ioo (-T) (3 * T)) (hx : ‖x‖ < 10) :
    (odeC v).Lives 0 (footPt (t, x), s (footPt (t, x))) t ∧
      (odeC v).flow 0 (footPt (t, x), s (footPt (t, x))) t = (x, U (t, x)) := by
  have d := (h.slabData ht hx).valid
  have heq :
      (mixX v (pathPt (t, x)), (pathPt (t, x)).2.2) =
      (footPt (t, x), s (footPt (t, x))) :=
    Prod.ext (h.good.foot_eq ht hx).symm rfl
  rw [← heq]
  exact ⟨d.lives, d.flow⟩

private lemma solution {H : Q → ℝ} (hr : Reg τ H) (hv : v = char τ H) :
    Sol τ H U (Icc 0 (2 * T)) where
  cts _ ht _ hx := (h.slabEst (times h.pos ht) hx).1.continuousAt
  sol t ht x hx := by
    have ht' := times h.pos ht
    have hf := h.good.norm_foot ht' hx
    refine Char.solution hr.pos.ne'
      ((h.good.cd_one_foot ht' hx).differentiableAt one_ne_zero)
      ((h.good.cd hf).differentiableAt one_ne_zero)
      (h.start.legend hf) (fun q => (odeC v).flow 0 q.2 q.1) ?_ ?_
    · filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht'),
        continuousAt_snd.norm.eventually_lt continuousAt_const hx] with r ht hx
      exact (h.reached ht hx).2
    · subst v
      exact Char.flow_contact hr ht.1 (h.reached ht' hx).1

omit [FiniteDimensional ℝ X] in
private lemma initial (hx : ‖x‖ < 10) : U (0, x) = s x :=
  h.good.init (times h.pos (left h.pos)) hx (fun _ _ => ⟨mixX_zero .., mixY_zero ..⟩)

private lemma admissible
    (legend : ∀ {x}, ‖x‖ < 10 → LegendrianAt τ (fun y => U (T, y)) x)
    (height : ∀ x, ‖x‖ < 10 → |(U (T, x)).1| ≤ 1) :
    Admissible τ L B cap deep (A · k) (fun y => U (T, y)) := by
  have hu {x} (hx : ‖x‖ < 10) : ‖U (T, x)‖ ≤ 1 :=
    max_le (height x hx) (h.seamData hx).momentum
  exact ⟨legend, hu, h.slope, fun hx => h.seamEst hx (hu hx)⟩

/-- Run one block starting at absolute time `r` (the vector field in
`Ready` uses time relative to `r`). For admissibility at the output
seam it only remains to check the height bound there. -/
theorem advance {H : Q → ℝ} (hr : Reg τ H) (r : ℝ)
    (hv : v = shift r (char τ H)) :
    ∃ u, Sol τ H u (Icc r (r + 2 * T)) ∧
      (∀ x, ‖x‖ < 10 → u (r, x) = s x) ∧
      (∀ t ∈ Icc r (r + 2 * T), ∀ x, ‖x‖ < 10 →
        ContDiffAt ℝ L u (t, x) ∧ jnorm L u (t, x) ≤ K) ∧
      ((∀ x, ‖x‖ < 10 → |(u (r + T, x)).1| ≤ 1) →
        Admissible τ L B cap deep (A · k) (fun y => u (r + T, y))) := by
  rw [← char_shift] at hv
  have hs := h.solution (hr.shift r) hv
  have map : MapsTo (-r + ·) (Icc r (r + 2 * T)) (Icc 0 (2 * T)) :=
    fun _ ht =>
      ⟨(neg_add_cancel r).symm.trans_le (add_le_add le_rfl ht.1),
       (add_le_add (le_refl (-r)) ht.2).trans_eq (neg_add_cancel_left ..)⟩
  have hs' := hs.shift map
  rw [shift_shift, add_neg_cancel, shift_zero] at hs'
  refine ⟨shift (-r) U, hs', ?_, ?_, ?_⟩
  · intro x hx
    rw [shift, neg_add_cancel]
    exact h.initial hx
  · intro t ht x hx
    have he := h.slabEst (times h.pos (map ht)) hx
    refine ⟨shift_contDiffAt he.1, jnorm_le_iff.mpr fun j hj => ?_⟩
    rw [iteratedFDeriv_shift]
    exact jnorm_le_iff.mp he.2 j hj
  · simp only [shift, neg_add_cancel_left]
    exact h.admissible (fun hx => (hs.sol _ (mid h.pos) _ hx).legendrian)

end Ready

/-! ## Closing the step with the barrier invariant -/

variable [FiniteDimensional ℝ X] [Comparison]

private lemma advance_box
    {C A : ℕ → ℕ → ℝ} {k : ℕ} {H : Q → ℝ} {a : ℝ → X × ℝ} {r : ℝ}
    (h : Ready τ L B T cap deep C K A k (shift r (char τ H)) s)
    (hr : Reg τ H)
    (b : Barriers τ H (Icc r (r + 2 * T)) K a) (hi : Box (a r) s) :
    ∃ u, Strong τ H L K u (Icc r (r + 2 * T)) ∧
      (∀ x, ‖x‖ < 10 → u (r, x) = s x) ∧
      Admissible τ L B cap deep (A · k) (fun y => u (r + T, y)) ∧
      Box (a (r + T)) (fun y => u (r + T, y)) := by
  obtain ⟨u, hu, init, jet, final⟩ := h.advance hr r rfl
  have pt : r ∈ Icc r (r + 2 * T) :=
    left_mem_Icc.mpr (le_add_of_nonneg_right (left h.pos).2)
  have box0 : Box (a r) (fun y => u (r, y)) := by
    constructor
    · intro x hx
      rw [init x hx]
      exact hi.bound x hx
    · rw [init _ ((b.angle _ pt).trans (by norm_num))]
      exact hi.above
  have boxes : ∀ t ∈ Icc r (r + 2 * T), Box (a t) (fun y => u (t, y)) := by
    refine hu.inv hr b ?_ box0
    intro t ht x hx
    have j := jet t ht x hx
    exact (hu.sol t ht x hx).slope hr.pos
      ((j.1.of_le h.cast).differentiableAt one_ne_zero)
      ((fderiv_le_jnorm h.one).trans j.2)
  have bx := boxes (r + T)
    ⟨le_add_of_nonneg_right h.pos.le, add_le_add le_rfl (mid h.pos).2⟩
  refine ⟨u, ?_, init, final bx.bound, bx⟩
  exact {
    sol := fun ht _ hx => hu.sol _ ht _ hx
    cd := fun ht _ hx => (jet _ ht _ hx).1
    jet := fun ht _ hx => jnorm_le_iff.mp (jet _ ht _ hx).2
    height := fun ht _ hx => (boxes _ ht).bound _ hx
  }

end Step

/-! ## Ancient solution -/

open Step

theorem stepsProof [Iteration] [Comparison] : Steps := by
  constructor
  intro J B hB
  have h2 := Step.double hB
  obtain ⟨K, hK, e⟩ := exists_envelope Lift.degree (J + 1) h2
  refine ⟨K, h2.trans hK, ?_⟩
  intro X _ _ _ τ H cap T a hr hJ ht hc bar block C slow high
  obtain ⟨A, env⟩ := e C slow
  obtain ⟨n, hn⟩ := eventually_atTop.mp high
  let P (k : ℕ) (s : X → Fiber X) :=
    Admissible τ (J + 1) B cap (n ≤ k) (A · k) s ∧ Box (a (seam T k)) s
  refine Iteration.iterate hr hJ ht P ?_ ?_ ?_
  · intro k
    exact ⟨admissible_one hB (fun j => env.lo j k),
      bar.init _ ((seam_nonpos ht.le k).trans ht.le)⟩
  · intro k s hs
    have h : Ready τ (J + 1) B T cap (n ≤ k) C K A k
        (shift (seam T (k + 1)) (char τ H)) s :=
      ⟨Nat.succ_pos J, hB, ht, env, block _, fun hd => hn _ (Nat.le_succ_of_le hd),
        hs.1.weaken Nat.le_succ_of_le⟩
    have he : seam T (k + 1) + 2 * T ≤ T := by
      rw [two_mul, ← add_assoc, seam_succ]
      exact add_le_of_nonpos_left (seam_nonpos ht.le k)
    have b : Barriers τ H (Icc (seam T (k + 1)) _) K a :=
      bar.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr he))
    obtain ⟨u, hu, hi, hf⟩ := Step.advance_box h hr b hs.2
    rw [seam_succ] at hf
    exact ⟨u, hu, hi, hf⟩
  · refine (eventually_ge_atTop n).mono fun k hk j => ⟨A j k, ?_⟩
    intro s hs x hx
    have a := hs.1.jet (hc x hx) j (.inr ⟨hk, hx⟩)
    exact ⟨a.1, jnorm_le_iff.mp a.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.HJ.stepsProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
