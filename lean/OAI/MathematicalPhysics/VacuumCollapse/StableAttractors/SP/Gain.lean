module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroVolume
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Impl -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Quantitative nonstationary phase

Positive phase convention. Work at finite regularity (gauge estimates) or
with all fixed orders (negligibility at a scale). Core estimates here:

* `dom_osc_weight`: as many integrations by parts as symbol regularity
  allows. Local hypotheses on the amplitude support. The gain factor
  `S` can vary pointwise and the phase can have stationary points.
* `dom_osc`: simpler nonstationary phase gain `(B/G)^n`.
* `negl_osc` and `negl_osc_iso`: all-orders version.

Throughout it's the *gradient*, not phase, subject to size bounds.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP

set_option autoImplicit false

open MeasureTheory
open scoped Accelerate FastAdditive

open scoped Price
open Gauge

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

-- begin internal

open Impl

section Iteration

variable {g : Gauge}

namespace Gain

section Coeff

variable (φ : E → ℝ) (D : ℝ) (d : ι → ℝ)

/-- Sum-of-squares denominator. -/
def Z (y : E) := D^2 + ∑ i, (d i * pd i φ y)^2
def q (y : E) := (D * D) * (Z φ D d y)⁻¹
def w (i : ι) (y : E) := d i * (d i * pd i φ y) * (Z φ D d y)⁻¹

theorem identity (y : E) (hy : Z φ D d y ≠ 0) :
    q φ D d y + ∑ i, w φ D d i y * pd i φ y = 1 := by
  have eqn (i : ι) :
      w φ D d i y * pd i φ y = (d i * pd i φ y)^2 * (Z φ D d y)⁻¹ := by
    rw [w]; ring
  simp_rw [eqn]
  rw [q, ← sq, ← Finset.sum_mul, ← add_mul]
  exact mul_inv_cancel₀ hy

end Coeff

theorem z_aux (D : ℝ) (v : ι → ℝ) :
    ‖(|D| + ‖v‖)^2‖ ≤ 2 * |D^2 + ∑ i, (v i)^2| := by
  let t := ∑ i, (v i)^2
  have ht : 0 ≤ t := by unfold t; positivity
  have hv : ‖v‖ ≤ Real.sqrt t := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have : (v i)^2 ≤ t :=
      Finset.single_le_sum (f := fun i => (v i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    price
  change _ ≤ 2 * |D^2 + t|
  price

variable {φ : ℋ (E → ℝ)} {x : ℋ E} {D : ℋ ℝ} {d c : ℋ (ι → ℝ)}
    {S R : ℋ ℝ} {n : ℕ} (h : Gain g n φ x D d c S R)
include h

theorem z_lower : g.Dom (R^2) (Z φ D d x) :=
  (h.sep.pow 2).trans (Dom.of_const (C := 2) <| Ev.all (z_aux D (d * grd φ x)))

theorem z_ne : Ev (Z φ D d x ≠ 0) :=
  h.z_lower.ne_of_ne (by evt [h.pos] with hR; exact pow_ne_zero _ hR)

theorem z_sym : g.Sym n (fun y => (Z φ D d y)⁻¹) x c (R^2)⁻¹ := by
  have hz : g.Sym n (Z φ D d) x c (R^2) :=
    (Sym.const (h.floor.pow 2)).add
      (Sym.sum _ (f := fun i y => (d i * pd i φ y)^2) fun i _ => (h.ctrl i).pow 2)
  exact hz.inv h.z_lower.abs_right h.z_ne

theorem q_sym : g.Sym n (q φ D d) x c S := by
  refine ((Sym.const (h.base.mul h.floor)).mul h.z_sym).mono ?_
  refine Dom.refl.congr_right ?_
  evt [h.pos] with hR; price +ideal only [hR]

theorem w_sym (i : ι) : g.Sym n (w φ D d i) x c (d i / R) := by
  refine (((Sym.const (show g.Dom (d i) (d i) from Dom.refl)).mul (h.ctrl i)).mul h.z_sym).mono ?_
  refine Dom.refl.congr_right ?_
  evt [h.pos] with hR; price +ideal only [hR]

end Gain

variable {φ : ℋ (E → ℝ)} {a : ℋ (E → F)} {n : ℕ}

variable {D : ℋ ℝ} {d : ℋ (ι → ℝ)}

theorem Gain.lower {x : ℋ E} {c : ℋ (ι → ℝ)} {S R : ℋ ℝ}
    (h : Gain g (n+1) φ x D d c S R) : Gain g n φ x D d c S R :=
  { h with
    uc := h.uc.lower (by simp)
    ctrl := fun i => (h.ctrl i).lower (by simp) }

theorem Gain.step_sym {x : ℋ E} {c : ℋ (ι → ℝ)} {S R A : ℋ ℝ}
    (h : Gain g (n+1) φ x D d c S R) (ha : g.Sym (↑(n+1 : ℕ)) a x c A) :
    g.Sym n (step (q φ D d) (w φ D d) a) x c (S*A) := by
  unfold step
  refine ((h.q_sym.smul ha).lower (by simp)).add ?_
  refine Sym.sum _ (f := fun i y => Complex.I • pd i (fun z => w φ D d i z • a z) y) fun i _ => ?_
  refine ((Sym.fixed Complex.I).smul (((h.w_sym i).smul ha).pd i (by simp))).mono ?_
  refine (((h.cost i).mul_right (A/R)).congr ?_).congr_right ?_
  · evt []; ring
  · evt [h.pos] with hR; price +ideal only [hR]

variable [MeasureSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι] in
theorem dom_of_weight {W : ℋ (E → ℝ)} {V T : ℋ ℝ}
    (mass : g.MassDom volume W V)
    (loc : ∀ x : ℋ E, g.Dom (a x) (W x * T)) :
    g.Dom (osc φ a) (V * T) := by
  unfold osc
  by_cases h : Ev (Integrable (fun x => cis (φ x) • a x))
  · refine (mass.scale T (h.mono fun t => t.aestronglyMeasurable) fun x => ?_).dom
    refine ((loc x).mono_left ?_).mono ?_
    · evt []; simp [norm_smul]
    · evt []; simp [abs_mul]
  · exact Dom.zero.congr (by evt [Ev.not_iff.mpr h] with h; exact (integral_undef h).symm)

end Iteration

-- end internal

variable [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
  {g : Gauge} {φ : ℋ (E → ℝ)} {a : ℋ (E → F)}

open Gain in -- internal
/-- Variable gains pointwise; integrate against an envelope `W`. -/
public theorem dom_osc_weight (n : ℕ) {D : ℋ ℝ} {d : ℋ (ι → ℝ)}
    {W : ℋ (E → ℝ)} {V T : ℋ ℝ}
    (cp : Ev (HasCompactSupport a)) (int : Ev (Integrable W))
    (mass : g.Dom (∫ x, |W x|) V)
    (loc : ∀ x : ℋ E, Ev (x ∈ tsupport a) →
      ∃ (c : ℋ (ι → ℝ)) (A S R : ℋ ℝ),
        g.Sym n a x c A ∧ Gain g n φ x D d c S R ∧
        g.Dom (A * S^n) (W x * T)) :
    g.Dom (osc φ a) (V * T) := /-impl-/ by
  induction n generalizing a with
  | zero =>
    refine dom_of_weight (W := W) ⟨int, mass⟩ fun x => ?_
    by_cases hx : Ev (x ∈ tsupport a)
    · obtain ⟨_, _, _, _, ha, _, hd⟩ := loc x hx
      exact ha.val.trans (hd.congr (by evt []; simp))
    · exact Dom.zero.congr ((Ev.not_iff.mpr hx).mono fun h =>
        (image_eq_zero_of_notMem_tsupport h).symm)
  | succ n ih =>
    let b : ℋ (E → F) := step (q φ D d) (w φ D d) a
    refine (ih (a := b) ?_ ?_).congr ?_
    · exact cp.mono fun h => h.of_isClosed_subset (isClosed_tsupport _) tsupport_step
    · intro x hx
      obtain ⟨c, A, S, R, ha, hg, hd⟩ := loc x (hx.mono fun h => tsupport_step h)
      exact ⟨c, S*A, S, R, hg.step_sym ha, hg.lower, hd.congr (by evt []; ring)⟩
    · have hal : Ev (∀ x ∈ tsupport a,
          CAt 1 a x ∧ CAt 1 φ x ∧ (∀ i, CAt 1 (w φ D d i) x) ∧ Z φ D d x ≠ 0) := by
        refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
        obtain ⟨_, _, _, _, ha, hg, _⟩ := loc x hx
        refine (ha.uc.ev_one (by simp)).and ((hg.uc.ev_one (by simp)).and (Ev.and ?_ hg.z_ne))
        exact Filter.eventually_all.mpr fun i => (hg.w_sym i).uc.ev_one (by simp)
      have : FiniteDimensional ℝ E := Axes.finiteDimensional
      have := IsAxesVolume.haar E
      evt [cp, hal] with cp h
      exact osc_step cp (fun x hx => (h x hx).1)
        (fun x hx => (h x hx).2.1) (fun i x hx => (h x hx).2.2.1 i)
        (fun x hx => identity φ D d x (h x hx).2.2.2)

/-- Variable gains pointwise; use volume of support. -/
public theorem dom_osc_vary (n : ℕ) {D : ℋ ℝ} {d : ℋ (ι → ℝ)} {V T : ℋ ℝ}
    (cp : Ev (HasCompactSupport a))
    (vol : g.Dom (volume.real (tsupport a)) V)
    (loc : ∀ x : ℋ E, Ev (x ∈ tsupport a) →
      ∃ (c : ℋ (ι → ℝ)) (A S R : ℋ ℝ),
        g.Sym n a x c A ∧ Gain g n φ x D d c S R ∧
        g.Dom (A * S^n) T) :
    g.Dom (osc φ a) (V * T) := /-impl-/ by
  have := IsAxesVolume.haar E
  let W : ℋ (E → ℝ) := (tsupport a).indicator (fun _ => (1:ℝ))
  refine dom_osc_weight (W := W) (D := D) (d := d) n cp ?_ ?_ ?_
  · evt [cp]
    exact (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
      (integrableOn_const (hs := cp.measure_lt_top.ne))
  · refine vol.congr ?_
    evt []
    dsimp only [W]
    have h (x : E) : 0 ≤ (tsupport a).indicator (fun _ => (1:ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    simp [abs_of_nonneg (h _), integral_indicator (isClosed_tsupport _).measurableSet]
  · intro x hx
    obtain ⟨c, A, S, R, ha, hg, hd⟩ := loc x hx
    exact ⟨c, A, S, R, ha, hg, hd.congr_right (by evt [hx]; simp [W, hx])⟩

/-- Gain `(B/G)^n` by integrating by parts. -/
public theorem dom_osc (n : ℕ) {B A G V : ℋ ℝ}
    (pos : Ev (0 < G))
    (cp : Ev (HasCompactSupport a))
    (amp : ∀ x : ℋ E, Ev (x ∈ tsupport a) → g.Sym n a x (fun _ => B) A)
    (sep : ∀ x : ℋ E, Ev (x ∈ tsupport a) → Nonstationary g n φ x B G)
    (vol : g.Dom (volume.real (tsupport a)) V) :
    g.Dom (osc φ a) (V * A * (B/G)^n) := /-impl-/ by
  refine (dom_osc_vary (D := 0) (d := 1) (T := A * (B/G)^n) n cp vol ?_).congr_right
    (by evt []; ring)
  intro x hx
  refine ⟨_, _, B/G, ‖grd φ x‖, amp x hx, ?_, Dom.refl⟩
  have h := sep x hx
  refine ⟨h.uc, h.sep.ne_of_ne (pos.mono fun p => p.ne'), ?_, Dom.zero, ?_, Dom.zero, ?_⟩
  · simpa only [abs_zero, zero_add, one_mul] using
      (Dom.refl (G := g) (a := ‖grd φ x‖))
  · intro i
    simp only [Pi.one_apply, one_mul]
    exact h.ctrl.apply i
  · intro i
    exact (h.sep.mul_left (B/G)).congr (by evt [pos]; simp [pos.ne'])

open Scale

variable {K : Scale}

/-- Gains of all orders imply negligibility. -/
public theorem negl_decay {X : Type} [Norm X] {x : ℋ X} {V A r : ℋ ℝ} {e : ℝ} (n₀ : ℕ)
    (hv : K.Modt V) (ha : K.Modt A) (he : e < 0) (hr : K.Bd e r)
    (h : ∀ n : ℕ, n₀ ≤ n → K.g.Dom x (V * (A * r^n))) :
    K.Negl x := /-impl-/ by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨b, ha⟩ := ha
  intro c
  obtain ⟨n, hn⟩ := exists_nat_gt (max (n₀:ℝ) ((v+b-c)/(-e)))
  obtain ⟨hn₀, hn⟩ := max_lt_iff.mp hn
  exact of_dom_bd (h n (by exact_mod_cast hn₀.le)) ((hv.mul (ha.mul (hr.pow n))).mono (by price))

-- begin internal

/-- Large at all points implies uniformly large. -/
theorem lower_uniform {X : Type} {s : ℋ (Set X)} {f : ℋ (X → ℝ)}
    (h : ∀ x : ℋ X, Ev (x ∈ s) → ¬ g.Dom (f x) 1) :
    ∃ G : ℋ ℝ, ¬ g.Dom G 1 ∧ Ev (1 ≤ G) ∧ Ev (∀ x ∈ s, G ≤ |f x|) := by
  by_contra! hn
  obtain ⟨G, hG, hbad⟩ := Dom.underspill (G := g) (p := fun G => ¬ ∀ x ∈ s, G ≤ |f x|)
    (fun G hG hp => Ev.not_iff.mpr (hn G hG hp))
  push Not at hbad
  obtain ⟨hp, hbad⟩ := Ev.and_iff.mp hbad
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hbad
  exact h x (hx.mono fun h => h.1) (hG.mono_left (by evt [hx]; price only [hx.2]))

-- end internal

/-- Negligible if no point of amplitude support has gradient at
resolution. Higher phase derivatives must cost at most `c` relative to
the largest scaled gradient component (i.e., `grd φ / c` is a symbol
at its pointwise size). -/
public theorem negl_osc {c : ℋ (ι → ℝ)} {A : ℋ ℝ}
    (pos : Ev (∀ i, 0 < c i))
    (cp : Ev (HasCompactSupport a))
    (vol : K.Modt (volume.real (tsupport a)))
    (size : K.Modt A)
    (amp : ∀ x : ℋ E, Ev (x ∈ tsupport a) → K.g.Sym ⊤ a x c A)
    (phase : ∀ x : ℋ E, Ev (x ∈ tsupport a) →
      UCAt ⊤ φ x ∧ ∀ i : ι, K.g.Sym ⊤ (pd i φ) x c (c i * ‖grd φ x / c‖))
    (sep : ∀ x : ℋ E, Ev (x ∈ tsupport a) →
      ¬ (∀ i : ι, K.g.Dom (pd i φ x) (c i))) :
    K.Negl (osc φ a) := /-impl-/ by
  let R : ℋ (E → ℝ) := fun x => ‖grd φ x / c‖
  have hR (x : ℋ E) (hx : Ev (x ∈ tsupport a)) : ¬ K.g.Dom (R x) 1 := by
    intro h
    refine sep x hx fun i => ?_
    have hi : K.g.Dom ((grd φ x / c) i) 1 :=
      h.mono_left (by evt []; simpa [R] using norm_le_pi_norm (grd φ x / c) i)
    refine ((hi.mul_right (c i)).congr ?_).congr_right (Ev.all (one_mul _))
    evt [pos]
    exact div_mul_cancel₀ _ (pos i).ne'
  obtain ⟨G, hG, hp, hl⟩ := lower_uniform (f := R) hR
  obtain ⟨e, he, hlo⟩ := not_bd_iff.mp (mt Bd.zero_iff.mp hG)
  refine negl_decay 0 vol size (neg_neg_of_pos he) hlo.inv fun n _ => ?_
  refine dom_osc_vary (D := 0) (d := c⁻¹) n cp Dom.refl fun x hx => ?_
  refine ⟨c, A, G⁻¹, R x, (amp x hx).lower le_top, ?_, Dom.refl⟩
  obtain ⟨uc, ctrl⟩ := phase x hx
  refine ⟨uc.lower le_top, ?_, ?_, Dom.zero, ?_, Dom.zero, ?_⟩
  · evt [hp, hl, hx]
    price only [hp, hl x hx]
  · exact Dom.refl.congr_right (by evt []; simp [R, div_eq_inv_mul])
  · intro i
    refine ((Sym.const (Dom.refl (a := (c i)⁻¹))).mul ((ctrl i).lower le_top)).mono ?_
    exact Dom.refl.congr_right (by evt [pos]; rw [inv_mul_cancel_left₀ (pos i).ne'])
  · intro i
    refine Dom.of_le ?_
    evt [pos, hp, hl, hx]
    rw [Pi.inv_apply, mul_inv_cancel₀ (pos i).ne']
    price +logs only [hp, hl x hx]

/-- Negligibility with isotropic costs. -/
public theorem negl_osc_iso {B A : ℋ ℝ}
    (pos : Ev (0 < B))
    (cp : Ev (HasCompactSupport a))
    (vol : K.Modt (volume.real (tsupport a)))
    (size : K.Modt A)
    (amp : ∀ x : ℋ E, Ev (x ∈ tsupport a) → K.g.Sym ⊤ a x (fun _ => B) A)
    (phase : ∀ x : ℋ E, Ev (x ∈ tsupport a) →
      UCAt ⊤ φ x ∧ K.g.Sym ⊤ (grd φ) x (fun _ => B) ‖grd φ x‖)
    (sep : ∀ x : ℋ E, Ev (x ∈ tsupport a) → ¬ K.g.Dom (grd φ x) B) :
    K.Negl (osc φ a) := /-impl-/ by
  refine negl_osc (c := fun _ => B) (pos.mono fun h _ => h) cp vol size amp ?_
    (fun x hx h => sep x hx (Dom.pi h))
  intro x hx
  obtain ⟨uc, ctrl⟩ := phase x hx
  refine ⟨uc, fun i => (ctrl.apply i).mono (Dom.refl.congr_right ?_)⟩
  evt [pos]
  rw [div_eq_inv_mul]
  change _ = B * ‖B⁻¹ • grd φ x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), mul_inv_cancel_left₀ pos.ne']

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP
