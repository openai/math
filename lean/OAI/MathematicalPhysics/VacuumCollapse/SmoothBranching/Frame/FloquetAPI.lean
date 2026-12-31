module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Linearized periodic frame, Floquet decomposition: API

See V.F1 and H4. Over an aligned solution the variational equation
has explicit Floquet rates indexed by the slots themselves, with
four neutral rates. The moving basis is triangular by weight;
more precisely, after changing slot variation to spatial precomposition,
the correction to each basis element only involves strictly lower
`level` (higher weight). Neutral modes are changes of normalization.

Here we prove the rate facts directly and specify the ODE conclusions
as a contract. This includes a resonance obstruction for metric
pulses and a periodic solution with free rate perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ} {r : Rates}

/-! ## Mode weights -/

/-- Twice the negative vector-field weight, measured in common
weight units and computed using common weights. -/
def Mode.level : Mode a → ℕ
  | .ang s => 1 + 2 * (a - s.val.card)
  | .move _ => 2
  | .mat _ _ | .spin | .scale => 0

namespace Rates.Valid
open scoped RealArith

lemma α_sum_bounds (h : r.Valid a) (s : Multiset (Fin 2)) :
    r.α 0 * s.card ≤ (s.map r.α).sum ∧ (s.map r.α).sum ≤ r.α 1 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, mul_add, mul_add, mul_one, mul_one, add_comm (r.α i)]
    exact ⟨add_le_add ih.1 (h.α_min i), add_le_add ih.2 (h.α_max i)⟩

private lemma either : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private lemma sum_two (s : Multiset (Fin 2)) (f : Fin 2 → ℝ) :
    (s.map f).sum = f 0 * s.card + (f 1 - f 0) * s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Multiset.count_cons]
    rcases either i with rfl | rfl <;> simp <;> rarith

private lemma card_two (s : Multiset (Fin 2)) : s.card = s.count 0 + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons, ih, Multiset.count_cons, Multiset.count_cons]
    rcases either i with rfl | rfl <;> simp <;> omega

lemma eq_of_α_sum (h : r.Valid a) {s t : Multiset (Fin 2)} (hc : s.card = t.card)
    (he : (s.map r.α).sum = (t.map r.α).sum) : s = t := by
  rw [sum_two, sum_two, hc] at he
  have h1 : s.count 1 = t.count 1 :=
    Nat.cast_injective (mul_left_cancel₀ (sub_ne_zero.mpr h.α_lt.ne') (add_left_cancel he))
  rw [card_two s, card_two t, h1] at hc
  exact Multiset.ext' fun i => by
    rcases either i with rfl | rfl
    · exact add_right_cancel hc
    · exact h1

lemma weight_error (h : r.Valid a) (i : Mode a) :
    |i.weight r + common a * i.level / 2| ≤ 0.01 * common a := by
  have hp := common_pos a
  cases i with
  | ang s =>
    have hc := Taylor.mem_through.mp s.property
    have he : (s.val.card : ℝ) ≤ a := Nat.cast_le.mpr hc
    have hd i := abs_le.mp (h.α_dev i (Nat.cast_nonneg _) he)
    rw [Mode.level, Mode.weight, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc,
      Nat.cast_one, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by rarith [(hd 0).1, (h.α_sum_bounds s).1, common_mul a],
      by rarith [(hd 1).2, (h.α_sum_bounds s).2, common_mul a]⟩
  | move i =>
    rw [Mode.level, Mode.weight, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hp, h.α_upper' i], by linarith only [hp, h.α_lower' i]⟩
  | mat i j =>
    simp only [Mode.level, Mode.weight, Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact abs_le.mpr ⟨by linarith only [hp, h.α_upper' i, h.α_lower' j],
      by linarith only [hp, h.α_upper' j, h.α_lower' i]⟩
  | spin | scale =>
    simp only [Mode.level, Mode.weight, Nat.cast_zero, mul_zero, zero_div, add_zero, abs_zero]
    positivity

lemma weight_max (h : r.Valid a) (i : Mode a) : i.weight r ≤ 0.01 * common a :=
  (le_add_of_nonneg_right (by have := common_pos a; positivity)).trans
    (abs_le.mp (h.weight_error i)).2

variable {i j : Mode a}

lemma weight_separated (h : r.Valid a) (hl : j.level < i.level) :
    i.weight r + 0.48 * common a ≤ j.weight r := by
  have hl' : (j.level : ℝ) + 1 ≤ i.level := by exact_mod_cast hl
  have hm := mul_le_mul_of_nonneg_left hl' (common_pos a).le
  linarith only [hm, (abs_le.mp (h.weight_error i)).2, (abs_le.mp (h.weight_error j)).1]

lemma weight_lt (h : r.Valid a) (hl : j.level < i.level) :
    i.weight r < j.weight r :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) (common_pos a)))
    (h.weight_separated hl)

lemma rate_lt (h : r.Valid a) (hl : i.level < j.level) :
    i.rate r < j.rate r :=
  mul_lt_mul_of_pos_right (neg_lt_neg (h.weight_lt hl)) h.κ_pos

lemma level_eq (h : r.Valid a) (he : i.weight r = j.weight r) : i.level = j.level :=
  le_antisymm (le_of_not_gt fun h' => (h.weight_lt h').ne he)
    (le_of_not_gt fun h' => (h.weight_lt h').ne he.symm)

lemma weight_zero_iff (h : r.Valid a) : i.weight r = 0 ↔ i.neutral := by
  cases i with
  | scale | spin => exact iff_of_true rfl trivial
  | ang s =>
    exact iff_of_false (h.weight_lt (j := .scale) (by simp [Mode.level])).ne not_false
  | move i =>
    exact iff_of_false (neg_neg_of_pos (h.α_pos i)).ne not_false
  | mat i j =>
    rw [Mode.weight, Mode.neutral, sub_eq_zero, h.α_injective.eq_iff, eq_comm]

lemma rate_zero_iff (h : r.Valid a) : i.rate r = 0 ↔ i.neutral := by
  simp [Mode.rate, h.κ_pos.ne', h.weight_zero_iff]

lemma weight_inj (h : r.Valid a) (hi : ¬i.neutral) (he : i.weight r = j.weight r) :
    i = j := by
  have hj : ¬j.neutral := by rwa [← h.weight_zero_iff, ← he, h.weight_zero_iff]
  have hl := h.level_eq he
  cases i <;> cases j
  all_goals try exact (hi trivial).elim
  all_goals try exact (hj trivial).elim
  all_goals simp only [Mode.level] at hl
  case ang.ang s t =>
    have hs := Taylor.mem_through.mp s.property
    have ht := Taylor.mem_through.mp t.property
    have hst := h.eq_of_α_sum (s := s) (t := t) (by omega) (sub_left_inj.mp he)
    exact congrArg _ (Subtype.ext hst)
  case move.move =>
    rw [Mode.weight, Mode.weight] at he
    exact congrArg _ (h.α_injective (neg_inj.mp he))
  case mat.mat i j k l =>
    have alt : ∀ i j, ¬(Mode.mat (a := a) i j).neutral → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by
      simp only [Mode.neutral]
      decide
    rw [Mode.weight, Mode.weight] at he
    rcases alt i j hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases alt k l hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso; rarith [he, h.α_lt]
    · exfalso; rarith [he, h.α_lt]
    · rfl
  all_goals omega

lemma rate_inj (h : r.Valid a) (hi : ¬i.neutral) (he : i.rate r = j.rate r) : i = j :=
  h.weight_inj hi (neg_inj.mp (mul_right_cancel₀ h.κ_pos.ne' he))

end Rates.Valid

/-! ## Gauge -/

/-- Neutral components as slot coordinates. -/
def knob (a : ℕ) (d : Rates) : Slot a :=
  Slot.mk (fun _ => 0) d.κ 0 (Matrix.diagonal d.b) d.ω

/-- Infinitesimal action of changing normalization. -/
def Slot.dial (s : Slot a) (d : Rates) : Slot a :=
  fderiv ℝ s.dilate unitNorms d

lemma knob_X (a : ℕ) (d : Rates) (x : V 3) : (knob a d).X x = d.speed * x := by
  rw [knob, Slot.X, Slot.y, Slot.P_mk_of_isPoly _ _ _ _ Taylor.IsPolyOn.zero]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Matrix.mulVec_diagonal, sp]

lemma knob_norms (a : ℕ) (d : Rates) : (knob a d).norms = d := by
  simp [knob, Slot.norms, Rates.κ, Rates.b, Rates.ω]

lemma knob_eq_zero (d : Rates) {i : Mode a} (hi : ¬i.neutral) : knob a d i = 0 := by
  cases i with
  | spin | scale => exact (hi trivial).elim
  | ang k => exact Taylor.coeff_zero
  | move => rfl
  | mat => exact Matrix.diagonal_apply_ne _ hi

lemma knob_norms_of_neutral (w : Slot a) (hw : ∀ i : Mode a, ¬i.neutral → w i = 0) :
    knob a w.norms = w := by
  funext i
  by_cases hi : i.neutral
  · cases i with
    | spin | scale => rfl
    | move | ang => exact False.elim hi
    | mat k j =>
      change k = j at hi
      subst j
      exact Matrix.diagonal_apply_eq _ _
  · rw [knob_eq_zero _ hi, hw i hi]

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {p : ℝ → E × F} {v : E × F} {t : ℝ}

lemma d_fst (h : HasDerivAt p v t) : HasDerivAt (fun x => (p x).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma d_snd (h : HasDerivAt p v t) : HasDerivAt (fun x => (p x).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

end

namespace Slot
open SmoothBranching.Extensions

variable (s : Slot a) (d : Rates)

private lemma hd (d : Rates) :
    HasDerivAt (fun z : ℝ => unitNorms + z • d) d 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add unitNorms

lemma deriv_dilate :
    HasDerivAt (fun z : ℝ => s.dilate (unitNorms + z • d)) (s.dial d) 0 := by
  have h : DifferentiableAt ℝ s.dilate (unitNorms + (0 : ℝ) • d) :=
    (cd_dilate (k := 1) contDiffAt_const contDiffAt_id).differentiableAt one_ne_zero
  have hh := h.hasFDerivAt.comp_hasDerivAt 0 (hd d)
  rw [zero_smul, add_zero] at hh
  exact hh

lemma dial_X (x : V 3) :
    (s.dial d).X x = s.DX x *ᵥ (d.speed * x) := by
  have hv := lin_hasDerivAt (lin_X x) (s.deriv_dilate d)
  simp only [dilate_X] at hv
  have hs := (d_fst (hd d)).tx (d_fst (d_snd (hd d)))
  let f (z : ℝ) := (unitNorms + z • d).speed * x
  have hm : HasDerivAt f (d.speed * x) (0 : ℝ) := hs.mul_const x
  have e := hv.unique ((s.diff_X (f 0)).hasFDerivAt.comp_hasDerivAt 0 hm)
  have he : f 0 = x := by
    have eu : unitNorms.speed = 1 := funext fun i => Fin.cases rfl (fun _ => rfl) i
    simp [f, eu]
  rw [e, he, DX, jacmat_mulVec]

lemma norms_dial : (s.dial d).norms = s.norms.pure.combine d := by
  have hv := lin_hasDerivAt lin_norms (s.deriv_dilate d)
  simp only [norms_dilate] at hv
  have h := hd d
  rw [Rates.pure, Rates.combine]
  change _ = (_, _, 0 + d.ω)
  rw [zero_add]
  exact hv.unique (((d_fst h).const_mul s.c).prodMk
    (((d_fst (d_snd h)).const_mul s.A.diag).prodMk ((d_snd (d_snd h)).const_add s.spin)))

lemma dial_spin : (s.dial d).spin = d.ω :=
  (congrArg Rates.ω (s.norms_dial d)).trans (zero_add _)

variable {s}

lemma OK.pre_dial (hs : s.OK) (ha : 1 ≤ a) (d : Rates) :
    s.pre (s.dial d) = knob a d := by
  apply ext_X
  · funext x
    rw [hs.pre_X ha, dial_X, knob_X, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (hs.unit_DX x), Matrix.one_mulVec]
  · rw [pre_spin, dial_spin]; rfl

lemma OK.norms_dial_bijective (hs : s.OK) :
    Function.Bijective fun d => (s.dial d).norms := by
  simp only [norms_dial]
  have hp : s.norms.pure.normsOK := hs.normsOK
  constructor
  · intro d e he
    have h := congrArg Rates.speed he
    rw [Rates.speed_combine, Rates.speed_combine] at h
    exact Rates.ext_speed (funext fun i => mul_left_cancel₀ (hp i).ne' (congrFun h i))
      (add_left_cancel (congrArg Rates.ω he))
  · exact fun d => ⟨_, hp.combine_ratio d⟩

end Slot

/-! ## Floquet coordinates -/

structure Floquet (a : ℕ) where
  put : ℝ → Slot a →L[ℝ] Slot a
  get : ℝ → Slot a →L[ℝ] Slot a
  deriving Inhabited

/-- Periodic moving basis such that the linearized equation (with a
possible change in rates) becomes diagonal. The coordinates in the basis are
also indexed by modes. -/
structure Floquet.Valid (F : Floquet a) (P : ℝ) (g : Met) (r : Rates)
    (s : ℝ → Slot a) : Prop where
  put_get (t : ℝ) (v : Slot a) : F.put t (F.get t v) = v
  get_put (t : ℝ) (v : Slot a) : F.get t (F.put t v) = v
  periodic_put : Function.Periodic F.put P
  periodic_get : Function.Periodic F.get P
  cd_put : ContDiff ℝ 1 F.put
  cd_get : ContDiff ℝ 1 F.get
  triangular (t : ℝ) (i j : Mode a) (h : i.level ≤ j.level) :
    (s t).pre (F.put t (Pi.single i 1)) j = if i = j then 1 else 0
  put_knob (t : ℝ) (d : Rates) : F.put t (knob a d) = (s t).dial d
  diag (t : ℝ) (w : ℝ → Slot a) (d : Rates) (v : Slot a) :
    HasDerivAt w (lin g r t (s t) 0 d (w t) + v) t ↔
      ∀ i, HasDerivAt (fun u => F.get u (w u) i)
        (i.rate r * F.get t (w t) i - knob a d i + F.get t v i) t

def floquet (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) : Floquet a :=
  Classical.epsilon fun F => F.Valid P g r s

def Mode.mult (i : Mode a) (r : Rates) (t : ℝ) := Real.exp (t * i.rate r)

/-! ## Pulse criterion

Metric variation coefficient test for obstruction at the simple
Floquet multiplier of a nonneutral mode. Suppose that in the
*fixed* aligned chart the metric variation `K` on the angular profile
vanishes below degree d (degree of the mode). Let C denote
its Taylor coefficients on tt, multiplied by minus one half
the base inverse metric component tv at the ray; in degree d
these are precisely Taylor coefficients of the perturbation of H.
We prescribe certain of them in `test`.

As throughout, monomial coefficients use divided powers: the coefficient
for a multi-index equals the corresponding derivative at zero.
-/

def Mode.test (i : Mode a) (r : Rates) (t : ℝ) (C : Multiset (Fin 2) → ℝ) : Prop :=
  let f := i.mult r t
  let c := i.rate r
  match i with
  | .ang m => C m = f
  | .move j =>
      C {j} = f * (c - r.κ + r.b j) ∧
      ∀ l, l ≠ j → C {l} = 0
  | .mat j l =>
      C (j ::ₘ {l}) = f * (c - r.κ + r.b j + r.b l) ∧
      C (l ::ₘ {l}) = 0
  | .scale | .spin => False

structure Pulse (g : Met) (r : Rates) (s : ℝ → Slot a) (i : Mode a) (k : Met) : Prop where
  cd (t : ℝ) : ContDiffAt ℝ (a + 2 : ℕ) k ((s t).pt t)
  symm (t : ℝ) : ∀ᶠ z in 𝓝 ((s t).pt t), (k z).IsSymm
  coefficients (t : ℝ) :
    let u := field g r t (s t)
    let K := fun θ => (s t).metric u k t (tx 0 θ)
    let c := -(1 / 2) * ((s t).metric u g t 0)⁻¹ 0 1
    (∀ m : Multiset (Fin 2), m.card < i.degree → Taylor.coeff K m = 0) ∧
      i.test r t (fun m => c * Taylor.coeff K m 0 0)

/-- Pulse with matching twist. -/
structure Control (P : ℝ) (g : Met) (r : Rates) (s : ℝ → Slot a) (i : Mode a) (k : Met) :
    Prop extends Pulse g r s i k where
  twist (t : ℝ) : ∀ᶠ z in 𝓝 ((s t).pt t), k (z + tx P 0) = i.mult r P • k z

/-! ## Contract -/

class FloquetAPI : Prop where
  floquet_valid {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) :
      (floquet P g r s).Valid P g r s
  /-- Classify periodic homogeneous responses: even if the rates
  are allowed to vary by constants, only gauge changes. -/
  periodic_ker {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) {w : ℝ → Slot a} {d : Rates}
      (hw : ∀ t, HasDerivAt w (lin g r t (s t) 0 d (w t)) t) (he : w P = w 0) :
      d = 0 ∧ ∃ d₀, w = fun t => (s t).dial d₀
  /-- Solve periodically with normalization and rate knobs. -/
  solve_periodic {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) {f : ℝ → Slot a} (hc : Continuous f)
      (hp : Function.Periodic f P) (n : Rates) :
      ∃ (d : Rates) (w : ℝ → Slot a), Function.Periodic w P ∧ (w 0).norms = n ∧
        ∀ t, HasDerivAt w (lin g r t (s t) 0 d (w t) + f t) t
  pulse_obstruction {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) {i : Mode a} (hi : ¬i.neutral) {k : Met}
      (hk : Pulse g r s i k)
      {w : ℝ → Slot a} (hw : ∀ t, HasDerivAt w (lin g r t (s t) k 0 (w t)) t) :
      w P ≠ i.mult r P • w 0

  /-- Detect a spatially nonzero slot variation by pairing momentum
  with variation, on dilating open sets of phase space. -/
  slot_detect {a : ℕ} {r : Rates} (hr : r.Valid a)
      {s : Slot a} (hs : s.OK) {w : Slot a} (hw : w.X ≠ 0)
      {D : Set Phase} (ho : IsOpen D) (hd : D.Nonempty) :
      ∃ l ∈ D, ∀ᶠ y in (atBot : Filter ℝ) ×ˢ 𝓝 l,
        let e := r.dilPhase y.1 y.2
        Real.exp (y.1 * (0.02 * common a * r.κ)) ≤ |(s.push e).2 ⬝ᵥ w.X e.1|

export FloquetAPI (floquet_valid periodic_ker solve_periodic pulse_obstruction slot_detect)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
