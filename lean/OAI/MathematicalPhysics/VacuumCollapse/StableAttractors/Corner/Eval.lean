module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.TransmitLens -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray

-- internal

/-!
# API for coil evaluation ([V] K8 local)

From a ready coil to actual fields in a diamond with negligible residual,
precise leading profile, and (in the round case with cancelled second
amplitude) lens estimates for the summation step.
See `Corner.Screen` (fields and properties), the results below
(namespace `Coil`). Longer proofs are in
`Transmit`; here we prove lemmas on readiness, inactivity and the exterior readout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false
noncomputable section

public section
attribute [mk_iff Coil.slim_iff] Coil.Slim
end

open scoped Dominance Price Sat.Tactic

open ER Veil Focus Focus.Rows

/-- Restrict threshold quantifiers to rationals (used e.g. for support widths). -/
public theorem sat_threshold {X : Type} (b : ℝ) (P : ℝ → (ℋ X) → Prop)
    (h : ∀ e, Sat (P e))
    (mono : ∀ e f, e ≤ f → ∀ x : ℋ X, P e x → P f x) :
    Sat fun x : ℋ X => ∀ e : ℝ, b < e → P e @x := /-impl-/ by
  have q : Sat fun x : ℋ X => ∀ r : ℚ, b < r → P r x := by sati
  refine q.iff fun x => ⟨?_, fun g r => g _⟩
  intro g e he
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn he
  exact mono _ _ hi.le x (g _ lo)

-- begin internal

open Set Filter Topology
namespace Transmit
open Coil Gauge
variable {h : Hub} {K : Scale} {c : ℋ Coil}
local notation "k" => (K.val)

/-! ## Slim -/

-- Wrappers making Sat rules usable by apply (no eta-expansion of x).

theorem sat_all {X ι : Type} [Countable ι] (P : ι → (ℋ X) → Prop) (hp : ∀ i, Sat (P i)) :
    Sat fun x : ℋ X => ∀ i, P i @x := Sat.all hp

theorem sat_and {X : Type} (P Q : (ℋ X) → Prop) (hp : Sat P) (hq : Sat Q) :
    Sat fun x : ℋ X => P @x ∧ Q @x := hp.and hq

section
variable {x : ℋ Pt} {n : ℕ} {u : ℋ W}
local notation "a" => (step k)

-- Estimate needed for slimming. Coarse spatial and temporal price k.

theorem lit_limit (hh : h.Good) (f : Face) (l : Front)
    (hx : Ev (x ∈ (Strand.front f l).lit h k)) (hu : PH K.g h f n u) :
    Rate K x (fun _ => k) ((a ^ (-3/4 : ℝ)) ^ n) u := by
  by_cases hr : Ev (x ∈ f.rim h)
  · have window : Ev (a^3/2 ≤ rad x ∧ rad x ≤ 3/a) := by
      have lo : Ev (a^3/2 ≤ 1) := by dominance
      have hi : Ev (1 ≤ 3/a) := by dominance
      cases f with
      | outer => evt [hx, hi]; exact ⟨hx.2.le, (hh.rad_le hx.1).trans hi⟩
      | inner => evt [hx, hr, lo]; exact ⟨lo.trans hr.2, hx.2.le⟩
    obtain ⟨lo, hi⟩ := Ev.and_iff.mp window
    have pos := lo.mono fun e => (half_pos (pow_pos (apos K) 3)).trans_le e
    have low : Ev (k⁻¹ ≤ rad x) := by dominance only [lo, pos]
    have high : Ev (rad x ≤ k) := by dominance only [hi, pos]
    have tail := hu.expansion.sharp_tail hh 0 hr (log_dom low high)
    simp only [Corner.below_zero, sub_zero] at tail
    refine (tail.cost ?_).mono ?_
    · intro j
      unfold cost
      by_cases e : j = 0
      · simp only [ite_eq_left e]; dominance only []
      · simp only [ite_eq_right e]; dominance only [low, pos]
    · cases f <;> simp only [Face.power, Face.slope] <;> dominance only [lo, hi, pos]
  cases f with
  | outer => exact (hr (hx.mono fun h => h.1)).elim
  | inner =>
    have core : Ev (x ∈ h.cyl ∧ rad x ≤ 1) := by
      evt [hx, Ev.not_iff.mpr hr] with hx he
      exact ⟨hx.1, le_of_not_ge fun g => he ⟨hx.1, g⟩⟩
    exact ((hu.expansion.core rfl x core).cost (fun _ => by dominance)).mono (by dominance)

end

theorem support {i : ℋ Tone} {d : ℋ Coil} {z : ℋ ℂ} {s : Strand}
    (hz : Ev (coef i (d s) = z • coef i (c s))) {U : Set Pt} {P : Pt → Prop}
    (hc : Ev (∀ x ∈ U, coef i (c s) x ≠ 0 → P x)) :
    Ev (∀ x ∈ U, coef i (d s) x ≠ 0 → P x) := by
  evt [hz, hc]
  rw [hz]
  exact fun x hx e => hc x hx (right_ne_zero_of_smul (a := z) e)

/-! ## Outer formula and inactive collar -/

theorem ray_time (hh : h.Good) {x : Pt} (hx : x ∈ h.punct)
    {e : ℝ} (hr : h.ray e x) : |x 0 - h.t| ≤ e + 2*rad x := by
  obtain ⟨B, _, ht, _⟩ := hr
  -- As in the interval estimate in Ray.
  have sy := hh.sync_punct B hx
  have d := (hh.heart.radius_fire sy.label sy.launch sy.exit).1
  change |x 0 - h.label B x 0| / 2 ≤ rad (h.walk B x (x 0)) at d
  rw [hh.walk_here B hx] at d
  linarith only [abs_sub_le (x 0) (h.label B x 0) h.t, ht, d]

/-- Inactive mode support on either face. -/
def Black (h : Hub) (c : Coil) (e : ℝ) : Prop :=
  ∀ (f : Face), ∀ i l x, x ∈ f.zone h →
    e + (if f = .outer then 2 * rad x else 0) < |x 0 - h.t| →
    coef i (c.sing f l) x = 0 ∧ coef i (c.amp f l) x = 0

theorem black (hc : Ready h K c) (hh : h.Good) {e : ℝ} (he : h.b < e) :
    Ev (Black h c e) := by
  unfold Black
  refine Ev.forall_finite.mpr (fun f => Ev.forall_iff.mpr fun i => Ev.forall_finite.mpr (fun l => ?_))
  evt [(hc.slim i).sing l e he f, (hc.slim i).rays l e he,
    (hc.slim i).active l e he] with hs ho hi
  intro x hx ha
  constructor
  · by_contra hn
    have := hs x hx hn
    split at ha <;> linarith only [this, ha, rad_nonneg x]
  · by_contra hn
    cases f with
    | outer => exact not_lt.mpr (ray_time hh hx (ho x hx hn)) ha
    | inner => exact not_lt.mpr (hi x hx hn) (by simpa using ha)

namespace Fine
variable {c : Coil}

theorem eval_pair (hc : Fine h c) {e : ℝ} (hb : Black h c e)
    {f : Face} {x : Pt} (hx : x ∈ f.zone h)
    (he : e + (if f = .outer then 2*rad x else 0) < |x 0 - h.t|)
    (l : IdS) (z : ℝ × ℝ) (θ : ℝ) :
    Sheet.eval z 0 (c.sing f l) x = 0 ∧ Sheet.eval z θ (c.amp f l) x = 0 := by
  have go (s : Strand) (t : ℝ) (hz : ∀ i, coef i (c s) x = 0) :
      Sheet.eval z t (c s) x = 0 := by
    obtain ⟨n, hn⟩ := (hc.finite s).degreeLE
    simp [Sheet.eval, evalC_through _ _ hn, hz]
  exact ⟨go _ _ (fun i => (hb _ _ _ _ hx he).1), go _ _ (fun i => (hb _ _ _ _ hx he).2)⟩

theorem dark (hc : Fine h c) {e : ℝ} (hb : Black h c e)
    [Cur] (K : Scale) (x : Pt) (hx : x ∈ h.dom)
    (he : e + 2*rad x < |x 0 - h.t|) (y : ℝ) (l : IdS) :
    c.metric h K.val y x l = c.regular K.val y (.bulk l) x := by
  let z := (stepSize K.val, y)
  let θ := K.val * c.phase h K.val y x
  have hi := hc.eval_pair hb (f := .inner) (Hub.dilate_cyl (s := K.val) |>.mpr (h.dom_cyl hx))
    (by simp; linarith only [he, rad_nonneg x]) l z θ
  unfold Coil.metric Coil.blend
  unfold Coil.sing Coil.amp at hi
  rw [hi.1, hi.2]
  by_cases hp : 0 < rad x
  · have ho := hc.eval_pair hb (f := .outer) (x := x) ⟨hx, hp⟩ he l z θ
    unfold Coil.sing Coil.amp at ho
    rw [ho.1, ho.2]
    simp
  · rw [veil_one (by price [apos K])]
    simp

theorem slow_eval (hc : Fine h c) (z : ℝ × ℝ) (l : IdS) (x : Pt) :
    Sheet.eval z 0 (c.slow .outer l) x =
      Sheet.eval z 0 (c.bulk l) x + Sheet.eval z 0 (c.sing .outer l) x := by
  have h₁ : Rows.Finite (c.bulk l) := hc.finite _
  have h₂ : Rows.Finite (c.sing .outer l) := hc.finite _
  simp [Sheet.eval, Coil.slow, Face.ofSmooth, evalC_add _ _ h₁ h₂]

private theorem eval_C {U : Sheet} (hu : Rows.Finite U) (r : Pt → ℝ)
    (z : ℝ × ℝ) (x : Pt) :
    Sheet.eval z 0 (Face.const r * U) x = r x * Sheet.eval z 0 U x := by
  obtain ⟨n, hn⟩ := hu.degreeLE
  have hd : DegreeLE (Face.const r * U) n := by
    intro i hi
    rw [Face.const, coef_C_mul, hn i hi, mul_zero]
  unfold Sheet.eval
  rw [evalC_through _ _ hn, evalC_through _ _ hd,
    Finset.sum_apply, Finset.sum_apply, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Face.const, coef_C_mul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_left_comm,
    Complex.re_ofReal_mul]
  rfl

theorem mix_eval (hc : Fine h c) (z : ℝ × ℝ) (f : Face) (x : Pt) :
    Sheet.eval z 0 (c.mix h f) x =
      f.cut h x * Sheet.eval z 0 (c.chi f .incoming) x +
      (1 - f.cut h x) * Sheet.eval z 0 (c.chi f .outgoing) x := by
  let v := fun y => 1 - f.cut h y
  have h₁ : 1 - Face.const (f.cut h) = Face.const v := by
    unfold Face.const
    rw [← Rows.C.map_one, ← map_sub]
    congr 1
    ext y; simp [v]
  have hf (u : Pt → ℝ) (B : Branch) :
      Rows.Finite (Face.const u * c.chi f B) := (Rows.Finite.C _).mul (hc.finite _)
  have add : ∀ U V : Sheet, Rows.Finite U → Rows.Finite V →
      Sheet.eval z 0 (U+V) x = Sheet.eval z 0 U x + Sheet.eval z 0 V x := by
    intro U V hu hv
    simp [Sheet.eval, evalC_add _ _ hu hv]
  rw [Coil.mix, h₁, add _ _ (hf _ _) (hf _ _), eval_C, eval_C]
  all_goals first | rfl | exact hc.finite _

end Fine

end Transmit

-- end internal

public section

namespace Coil

variable {h : Hub} {K : Scale} {c : ℋ Coil}
local notation "k" => (K.val)
local notation "a" => (stepSize K.val)
open Transmit Gauge -- internal

/-! ## Getting ready

The `slim` condition used in Ready can be imposed through a slow truncation
by saturation. All the bounds and their satisfaction at each ordinary order
are uniform, e.g., on echoes.
-/

theorem sat_slim (h : Hub) (K : Scale) :
    Sat (fun p : ℋ (Coil × Tone) => Slim h K p.1 p.2) := /-impl-/ by
  simp only [slim_iff]
  -- First three clauses have no real thresholds.
  iterate 3
    apply sat_and
    · sati
  repeat' apply sat_and
  all_goals
    apply sat_all
    intro l
    apply sat_threshold
    · intros; sati
    intro e f he x
  · exact fun g face => (g face).mono fun h y hy nz => (h y hy nz).trans he
  · exact fun g => g.mono fun h y hy nz => (h y hy nz).trans he
  · refine fun g => g.mono fun h y hy nz => ?_
    obtain ⟨B, hu, ht, hd⟩ := h y hy nz
    exact ⟨B, hu, ht.trans he, hd.trans he⟩
  · exact fun g => g.mono fun h y hy nz => (h y hy nz).trans he

theorem Spec.slim {r : Set Tick} (hc : Spec h K c r r) (hh : h.Good)
    (i : Tone) (hi : i.tick ∈ r) : Slim h K c i := /-impl-/ by
  have hb := hc.bg i hi
  have ho := hc.outer i hi
  have ht := hc.inner i hi
  refine ⟨?_, ?_, ?_, ?_, ho.localized, ho.rays, ht.active⟩
  · rintro (l | ⟨_ | _, l⟩)
    exact hb.slot l
    exact ho.slot l
    exact ht.slot l
  · rintro (l | ⟨_ | _, l⟩)
    exact (hb.regular l).cOn
    exact (ho.ph l).expansion.smooth
    exact (ht.ph l).expansion.smooth
  · intro s x hx
    rcases s with (l | ⟨_ | _, l⟩)
    · change Transmit.Rate K x (fun _ => k) ((step k ^ (-3/4 : ℝ)) ^ i.n) _
      exact (((hb.regular l).estimates x hx).cost (fun _ => by dominance)).mono (by dominance)
    · exact lit_limit hh _ l hx (ho.ph l)
    · exact lit_limit hh _ l hx (ht.ph l)
  · rintro l e he (_ | _)
    exact ho.sing l e he
    exact ht.sing l e he

theorem slim_zero (h : Hub) (K : Scale) (i : ℋ Tone) : Slim h K (fun _ => 0) i := /-impl-/ by
  constructor
  · intro s; evt []; simp [SlotLaw, RealTone, Vanishes]
  · intro s; evt []; simp only [coef_zero]; exact fun _ _ => contDiffAt_const
  · intro s x hx; simp only [coef_zero]; exact Sym.zero
  all_goals intros; evt []; simp [Coil.sing, Coil.amp]

theorem Slim.mul_const {i : ℋ Tone} (hc : Slim h K c i) {d : ℋ Coil}
    {z : ℋ ℂ} (hz : K.g.Dom z 1)
    (h₁ : ∀ s, Ev (coef i (d s) = z • coef i (c s)))
    (h₂ : ∀ s, Ev (coef i.opp (d s) = star z • coef i.opp (c s))) :
    Slim h K d i := /-impl-/ by
  constructor
  · intro s
    evt [hc.slot s, h₁ s, h₂ s] with h₀ hp hq
    constructor
    · intro x hx; rw [hq, hp]; simp [h₀.1 x hx]
    · intro hn x hx; rw [hp]; simp [h₀.2 hn x hx]
  · intro s
    evt [hc.smooth s, h₁ s] with h₀ hp
    rw [hp]
    exact fun x hx => (h₀ x hx).const_smul z
  · intro s x hx
    apply (((Sym.const hz).smul (hc.size s x hx)).mono (by simp [Dom.refl])).congr
    exact (h₁ s).mono fun hp => Filter.EventuallyEq.of_eq hp
  · exact fun l e he f => support (h₁ _) (hc.sing l e he f)
  · exact fun l e he => support (h₁ _) (hc.localized l e he)
  · exact fun l e he => support (h₁ _) (hc.rays l e he)
  · exact fun l e he => support (h₁ _) (hc.active l e he)

namespace Ready

set_option linter.unusedVariables false in -- uniform signature
/-- Smoothness (axis coordinates). -/
theorem smooth (hc : Ready h K c) (hh : h.Good) :
    Ev (COn ⊤ (Function.uncurry (c.metric h k)) (Set.univ ×ˢ h.dom)) := /-impl-/ by
  evt [fine hc] with hf
  exact fun _ hz => hf.metric K hz.2

/-- Residual estimates. -/
theorem error (hc : Ready h K c) (hh : h.Good)
    (x : ℋ Pt) (hx : Ev (x ∈ h.dom)) (m : ℝ) :
    K.g.Sym ⊤ (c.residual h k 0) x 1 (k ^ m) ∧
    K.g.Sym ⊤ (fun x => deriv (fun y => c.residual h k y x) 0) x 1 (k ^ m) := /-impl-/
  Transmit.error hc ⟨hh, hx⟩ m

/-- Coarse estimates on primal field and variation. Composed jets at `y=0`
use k per derivative (including y). -/
theorem crude (hc : Ready h K c) (hh : h.Good)
    (x : ℋ Pt) (hx : Ev (x ∈ h.dom)) :
    K.g.Sym ⊤ (Function.uncurry (c.metric h k)) (0, x) (fun _ => k) 1 := /-impl-/
  Transmit.crude hc ⟨hh, hx⟩

/-- Sufficiently near axis but off the duty interval, evaluation is just bulk. -/
theorem dark (hc : Ready h K c) (hh : h.Good) (e : ℝ) (he : h.b < e) :
    Ev (∀ x ∈ h.dom, e + 2 * rad x < |x 0 - h.t| →
      ∀ y l, c.metric h k y x l = c.regular k y (.bulk l) x) := /-impl-/ by
  evt [fine hc, black hc hh he] with hf hb
  exact hf.dark hb K

/-- Outer formula wherever inner blend not needed (including collar for
gluing near temporal boundaries). -/
theorem outside (hc : Ready h K c) (hh : h.Good) (e : ℝ) (he : h.b < e) :
    Ev (∀ x ∈ h.punct, (2*a^3 ≤ rad x ∨ e + 2 * rad x < |x 0 - h.t|) → ∀ y l,
      c.metric h k y x l =
        Sheet.eval (a, y) 0 (c.slow .outer l) x +
        (k⁻¹ / rad x) *
        Sheet.eval (a, y) (k * (x 0 + rad x * Sheet.eval (a, y) 0 (c.mix h .outer) x))
          (c.amp .outer l) x) := /-impl-/ by
  have hp : Ev (k⁻¹ < 2*a^3) := by unfold stepSize; dominance
  evt [fine hc, black hc hh he, hp] with hf hb hp
  intro x hx h₁ y l
  rw [hf.slow_eval]
  rcases h₁ with r | d
  · have hr : 1 ≤ k * rad x := by price [K.pos]
    have hw : Coil.weight h k x = Face.outer.cut h x := by
      have hr' : 1 ≤ rad (dilate k x) := by rwa [rad_dilate K.pos.le]
      rw [Coil.weight, (cut_germ hr').eq_of_nhds, selector_dilate K.pos]
      rfl
    rw [hf.mix_eval]
    simp only [Coil.metric, Coil.phase, Coil.blend, veil_zero r, zero_mul, sub_zero,
      one_mul, zero_add, hw, (germ_s hr).eq_of_nhds]
    rfl
  · rw [hf.dark hb K _ hx.1 d]
    have hz := hf.eval_pair hb (f := .outer) hx d l (a, y)
    rw [(hz _).2, (hz 0).1, mul_zero, add_zero, add_zero]
    rfl

/-! ## Leading profiles -/

/-- Primal change from base or first variation. -/
@[expose] def increment (h : Hub) (c : Coil) (freq : ℝ) (δ : Bool) : TenF :=
  if δ then fun x => deriv (fun y => c.metric h freq y x) 0
  else c.metric h freq 0 - h.g ∘ h.ax.lab

/-- When starting at tick z: fast-scale gain; inner leading term
explicit; outer smaller. -/
theorem leading (hc : Ready h K c) (hh : h.Good)
    {z : Tick} (hz : 0 < z.n) {T : ℋ Tip} (ht : Tip.OK h K z T)
    (start : Starts h c z T)
    (x : ℋ Pt) (hx : Ev (x ∈ h.dom)) :
    K.g.Sym ⊤ (increment h c k z.δ) x (fun _ => k) (a ^ z.n) ∧
    (Ev (rad x ≤ 2*a^3) →
      K.g.Sym ⊤ (increment h c k z.δ - (a ^ z.n) • profile k z T) x
        (fun _ => k) (a ^ z.n * a ^ (1/4 : ℝ))) ∧
    (Ev (a^3 ≤ rad x) →
      K.g.Sym ⊤ (increment h c k z.δ) x (fun _ => k) (a ^ z.n * a ^ (1/4 : ℝ))) := /-impl-/
  Transmit.leading hc ⟨hh, hx⟩ start hz ht

set_option linter.unusedVariables false in -- openness not needed
/-- Lens certificate (primal only), allowing negligible correction. -/
theorem lens (hc : Ready h K c) (hh : h.Good) {T : ℋ Tip}
    (round : Round h K c T) (two : NoTwo h c)
    {ℓ : ScalF} (scale : ∀ x ∈ h.dom,
      let p := h.ax.lab x
      CAt 1 ℓ p ∧ Raw.z (h.s.a p) = grad4 ℓ p)
    {U : Set Pt} (ho : IsOpen U) (hu : U ⊆ h.dom)
    (g : ℋ TenF) (hs : Ev (∀ x ∈ U, CAt ⊤ g (h.ax.lab x)))
    (small : ∀ (x : ℋ Pt), Ev (x ∈ U) → ∀ m : ℝ,
      K.g.Sym ⊤ (g ∘ h.ax.lab - c.metric h k 0) x 1 (k ^ m)) :
    ∃ F, Lens.Spec K U h.ax h.g g F (Lens.BeamEq h.s h.g) := /-impl-/
  Transmit.lens hc hh round two scale hu hs small

end Ready
end Coil
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
