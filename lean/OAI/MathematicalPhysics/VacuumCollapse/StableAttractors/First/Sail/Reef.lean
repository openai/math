module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Spindrift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Ricci flux (D13.1)

Our Ricci-contraction estimate is in divergence form, to match a
later commutator argument. Freeze the coefficients of Christoffel at
the macro and take only the term differentiated on the increment;
this gives the "current" (we use twice Christoffel). Its Ricci divergence

`T(i,j) = ∑ k, (∂j current(k,k,i) - ∂k current(k,j,i))`

is locally bounded, and its short-line mean is stable to tiny
translations. Indeed:

* Ricci of the raw metric (pre final smoothing) is prescribed up to
  tiny by a macro quantity.
* The difference between twice raw Christoffel and the current is
  slow in values and has first derivatives with stable means. In
  particular, terms of type (jet times jet)/N have this property.
* Thus T reduces to lower terms, at most quadratic in jets.

Here and below "stable" refers to short-line mean stability under
tiny translations (heavily using the given line tests).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance EO Price
open Stage Ride Cylinder
open scoped Accelerate

attribute [local instance] Run.curr

theorem le_high [Cut] {n : ℕ∞} (h : n ≤ 10 := by decide) : n ≤ high := by
  apply le_trans h; have := high_large; enat_omega

variable [Run] [Ride]

/-! ## Local algebra -/

section algebra

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Locally bounded with tiny differences. -/
structure Plain (f : ℋ (X 4 → E)) : Prop where
  bound ⦃x : ℋ (X 4)⦄ : Halo x → Bound (f x)
  diff ⦃x y : ℋ (X 4)⦄ : Halo x → Halo y → Tiny (f y - f x)

namespace Plain

variable {f g : ℋ (X 4 → E)}

theorem of_tiny (h : ∀ ⦃x : ℋ (X 4)⦄, Halo x → Tiny (f x)) : Plain f :=
  ⟨fun _ hx => (h hx).bound, fun _ _ hx hy => (h hy).sub (h hx)⟩

theorem zero : Plain (fun _ => (0 : E)) := of_tiny (fun _ _ => tiny_zero)

theorem add (a : Plain f) (b : Plain g) : Plain (fun x => f x + g x) :=
  ⟨fun _ hx => Bound.add (a.bound hx) (b.bound hx), fun _ _ hx hy =>
    ((a.diff hx hy).add (b.diff hx hy)).congr (Ev.all (by intro; abel))⟩

theorem congr (a : Plain f) (e : ∀ ⦃x : ℋ (X 4)⦄, Halo x → Ev (f x = g x)) :
    Plain g := by
  refine ⟨fun _ hx => (a.bound hx).congr (e hx), fun _ _ hx hy => (a.diff hx hy).congr ?_⟩
  evt [e hx, e hy] with ex ey; rw [ex, ey]

theorem near (a : Plain f) (e : ∀ ⦃x : ℋ (X 4)⦄, Halo x → Tiny (g x - f x)) :
    Plain g :=
  ((Plain.of_tiny (f := fun x => g x - f x) e).add a).congr
    fun _ _ => Ev.all (sub_add_cancel ..)

theorem flat (a : Plain f) : Flat (fun t => f (path t)) :=
  ⟨fun _ => a.bound (halo _), fun _ _ => a.diff (halo _) (halo _)⟩

theorem mul {f g : ℋ Scalar} (a : Plain f) (b : Plain g) :
    Plain (fun x => f x * g x) :=
  ⟨fun _ hx => by dominance only [a.bound hx, b.bound hx],
    fun _ _ hx hy => (a.diff hx hy).mul_diff (b.diff hx hy) (a.bound hy) (b.bound hy)⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem map (a : Plain f) (L : E →L[ℝ] F) : Plain (fun x => L (f x)) :=
  ⟨fun _ hx => Bound.eval (bounded L) (a.bound hx), fun _ _ hx hy =>
    ((a.diff hx hy).image (bounded L)).congr (Ev.all (map_sub ..))⟩

theorem neg (a : Plain f) : Plain (fun x => -f x) :=
  a.map (-ContinuousLinearMap.id ℝ _)

theorem sub (a : Plain f) (b : Plain g) : Plain (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]; exact a.add b.neg

theorem smooth [LocallyCompactSpace E] {u : E → F} {S : Set E} (a : Plain f)
    (d : COn 1 u S) (s : ∀ ⦃x : ℋ (X 4)⦄, Halo x → Safe S (f x)) :
    Plain (fun x => u (f x)) :=
  ⟨fun _ hx => Scale.Bd.zero_iff.mpr ((s hx).dom_of_continuousOn fun _ hx =>
      (d _ hx).continuousAt.continuousWithinAt),
    fun _ _ hx hy => tiny_sub_smooth (s hx) d (a.diff hx hy)⟩

end Plain

theorem Still.plain [NormedSpace ℝ E] {f : ℋ (X 4 → E)} (h : Still f) : Plain f :=
  ⟨fun _ hx => h.bound hx, fun _ _ hx hy => h.diff hx hy⟩

end

variable [GaugeLine]

/-- Bounded, with short-line mean stable to tiny translations. -/
structure Stoic (f : ℋ Scalar) : Prop where
  bound ⦃x : ℋ (X 4)⦄ : Halo x → Bound (f x)
  move ⦃w : ℋ (X 4)⦄ : Tiny w → Osc (fun t => f (path t+w) - f (path t))

variable {f g : ℋ Scalar}

theorem Plain.stoic (a : Plain f) : Stoic f :=
  ⟨a.bound, fun _ h => Fine.osc fun t => a.diff (halo t) ((halo t).add h)⟩

namespace Stoic

theorem zero : Stoic (fun _ => 0) := Plain.zero.stoic

theorem add (a : Stoic f) (b : Stoic g) : Stoic (fun x => f x + g x) :=
  ⟨fun _ hx => Bound.add (a.bound hx) (b.bound hx),
    fun _ hw => ((a.move hw).add (b.move hw)).congr fun _ => Ev.all (by intro; abel)⟩

theorem congr (a : Stoic f) (e : ∀ ⦃x : ℋ (X 4)⦄, Halo x → Ev (f x = g x)) :
    Stoic g := by
  refine ⟨fun _ hx => (a.bound hx).congr (e hx), fun _ hw => (a.move hw).congr fun t => ?_⟩
  evt [e (halo t), e ((halo t).add hw)] with h k; rw [h, k]

theorem neg (a : Stoic f) : Stoic (fun x => -f x) :=
  ⟨fun _ hx => by dominance only [a.bound hx],
    fun _ hw => (a.move hw).neg.congr fun _ => Ev.all (by intro; abel)⟩

theorem sub (a : Stoic f) (b : Stoic g) : Stoic (fun x => f x-g x) := by
  simp only [sub_eq_add_neg]; exact a.add b.neg

theorem mul (a : Stoic f) (b : Plain g) : Stoic (fun x => f x * g x) := by
  refine ⟨fun _ hx => by dominance only [a.bound hx, b.bound hx], fun w hw => ?_⟩
  have h₁ := (a.move hw).mul b.flat
  have h₂ : Fine (fun t => f (path t+w)*(g (path t+w)-g (path t))) := by
    intro t
    have hx := (halo t).add hw
    dominance only [a.bound hx, b.diff (halo t) hx]
  exact (h₁.add h₂.osc).congr fun _ => Ev.all (by intro; ring)

end Stoic

theorem Plain.mul_stoic (a : Plain f) (b : Stoic g) : Stoic (fun x => f x * g x) :=
  (b.mul a).congr fun _ _ => Ev.all (mul_comm ..)

/-- Error that is harmless in the current: locally plain, with
derivatives stable in mean. -/
structure Brace (f : ℋ Scalar) : Prop where
  diff ⦃x : ℋ (X 4)⦄ : Halo x → Ev (DifferentiableAt ℝ f x)
  plain : Plain f
  der (i : Fin 4) : Stoic (pd i f)

theorem Still.brace (h : Still f) : Brace f :=
  ⟨fun _ hx => (h hx).uc.diff le_top, h.plain, fun i => (h.pd i).plain.stoic⟩

namespace Brace

theorem const (a : ℝ) : Brace (fun _ => a) := (Still.const (bounded a)).brace

theorem congr (a : Brace f) (e : Same f g) : Brace g := by
  refine ⟨fun _ hx => ?_, a.plain.congr e,
    fun i => (a.der i).congr fun _ hx => (e.germ hx).mono fun e => pd_congr _ e⟩
  evt [a.diff hx, e.germ hx] with a e
  exact a.congr_of_eventuallyEq e.symm

theorem add (a : Brace f) (b : Brace g) : Brace (fun x => f x + g x) := by
  refine ⟨fun _ hx => ?_, a.plain.add b.plain,
    fun i => ((a.der i).add (b.der i)).congr fun _ hx => ?_⟩
  · evt [a.diff hx, b.diff hx] with a b; exact a.add b
  evt [a.diff hx, b.diff hx] with a b; exact (pd_add i a b).symm

theorem mul (a : Brace f) (b : Brace g) : Brace (fun x => f x * g x) := by
  refine ⟨fun _ hx => ?_, a.plain.mul b.plain,
    fun i => (((a.der i).mul b.plain).add (a.plain.mul_stoic (b.der i))).congr fun _ hx => ?_⟩
  · evt [a.diff hx, b.diff hx] with a b; exact a.mul b
  evt [a.diff hx, b.diff hx] with a b; exact (pd_mul i a b).symm

theorem neg (a : Brace f) : Brace (fun x => -f x) := by
  simpa only [neg_one_mul] using (const (-1)).mul a

theorem sub (a : Brace f) (b : Brace g) : Brace (fun x => f x-g x) := by
  simp only [sub_eq_add_neg]; exact a.add b.neg

end Brace

section

variable {α : Type} [Fintype α] {a : ℋ (α → Scalar)}

omit [GaugeLine] in
theorem Plain.sum (h : ∀ i, Plain (a i)) : Plain (fun x => ∑ i, a i x) :=
  fixed_sum _ _ Plain.zero Plain.add fun i _ => h i

theorem Stoic.sum (h : ∀ i, Stoic (a i)) : Stoic (fun x => ∑ i, a i x) :=
  fixed_sum _ _ Stoic.zero Stoic.add fun i _ => h i

theorem Brace.sum (h : ∀ i, Brace (a i)) : Brace (fun x => ∑ i, a i x) :=
  fixed_sum _ _ (Brace.const _) Brace.add fun i _ => h i

end

section spray
variable [Cut] [Stage] [Cylinder] {k : ℕ}

theorem Spray.stoic (a : Spray k f) : Stoic f := by
  refine ⟨fun _ hx => a.bound hx, fun _ hw => (a.osc hw).sub ?_⟩
  simpa only [add_zero] using a.osc tiny_zero

theorem Spray.pair_stoic (a : Spray k f) (b : Spray k g) :
    Stoic (fun x => f x * g x) := by
  refine Spray.both (fun f g => Stoic (fun x => f x * g x)) ?_ ?_ ?_ ?_ ?_ a b
  · intro _ _ h
    exact h.congr fun _ _ => Ev.all (mul_comm ..)
  · intro _ _ _ a b
    simp only [add_mul]; exact a.add b
  · intro _ _ _ a b
    simp only [mul_assoc]; exact a.plain.mul_stoic b
  · intro _ _ _ a e
    refine a.congr fun _ hx => ?_
    evt [e hx] with e; rw [e]
  · intro p q hp hq
    -- Atomic case: pair test.
    have p' : p.w.length < high := by omega
    have q' : q.w.length < high := by omega
    refine ⟨fun _ hx => ?_, fun _ hw => grain_pair_shift p' q' hw⟩
    dominance only [grain_bound p' hx, grain_bound q' hx]

theorem Spray.brace (a : Spray 1 f) :
    Brace (fun x => N.val⁻¹ * f x) :=
  ⟨fun _ hx => (a.diff hx).mono fun h => (differentiableAt_const _).mul h,
    Plain.of_tiny fun _ hx => by dominance only [a.bound hx],
    fun i => (a.der i).stoic.congr fun _ _ => Ev.all (pd_scale ..).symm⟩

theorem Spray.pair_brace (a : Spray 1 f) (b : Spray 1 g) :
    Brace (fun x => N.val⁻¹ * f x * g x) := by
  refine ⟨fun _ hx => ?_, Plain.of_tiny fun _ hx => ?_, fun i => ?_⟩
  · evt [a.diff hx, b.diff hx] with a b
    exact ((differentiableAt_const _).mul a).mul b
  · dominance only [a.bound hx, b.bound hx]
  · have A := (a.der i).pair_stoic (b.mono (by omega))
    have B := (a.mono (by omega)).pair_stoic (b.der i)
    refine (A.add B).congr fun _ hx => ?_
    evt [a.diff hx, b.diff hx] with a b
    rw [pd_mul _ ((differentiableAt_const _).fun_mul a) b, pd_scale]
    ring

end spray

end algebra

/-! ## Raw Ricci over the pun chart

Recover Ricci of the raw metric from `Red.E`: undo density normalization
(including indices), do trace reversal, then coordinate change. All
coefficients, once we account for the length scale, are plain.
-/

open Filter
open Cyl (tube)

section
omit [Run] [Ride]

private theorem pd_entry (l : Fin 4) {x : X 4} {f : Met} (hf : DifferentiableAt ℝ f x)
    (i j : Fin 4) : pd l (fun x => f x i j) x = pd l f x i j := by
  rw [pd_apply _ (differentiableAt_pi.mp hf i) j, pd_apply _ hf]

private theorem undo_ein {g : Met} {y : X 4} (h : MetricAt 2 g y) (c : ℝ) :
    c • ein g y - ((1/2) * (g y).trace (c • ein g y)) • g y = c • ric g y := by
  have d : (g y).IsMetric := ⟨h.symm.self_of_nhds, h.det⟩
  rw [ein, Mat.trace_smul, Mat.trace_sub, Mat.trace_smul, d.trace_self, ← scal,
    smul_sub, smul_smul, sub_sub, ← add_smul]
  rw [show c * (scal g y / 2) + _ = 0 by push_cast; ring, zero_smul, sub_zero]

end

theorem Plain.entry {m : ℋ Met} (h : Plain m) (i j : Fin 4) :
    Plain (fun x => m x i j) :=
  (h.map (ContinuousLinearMap.proj i)).map (ContinuousLinearMap.proj j)

private theorem pull_plain {a b : ℋ Met} (h : ∀ i j, Plain (fun x => a x i j))
    (k : ∀ i j, Plain (fun x => b x i j)) (i j : Fin 4) :
    Plain (fun x => (a x).pull (b x) i j) := by
  simp only [Mat.pull, Mat.mm, Mat.tp]
  exact Plain.sum fun _ => (k _ _).mul (.sum fun _ => (h _ _).mul (k _ _))

section ric
variable [Cut] [Stage] [Cylinder]

/-- Raw physical cylinder metric. -/
def iron : ℋ Met := pullMetric (pun side) raw.g

private def orig : ℋ Met := fun x => raw.g (pun side x)
private def stressDensity : ℋ Met := fun x => Red.E raw.g (pun side x)
private def relJac (x : X 4) := (span x)⁻¹ • jac (pun side) x

omit [Ride] in
private theorem orig_safe {x : ℋ (X 4)} : Safe nonsing (orig x) :=
  raw_safe (Ev.all (pun_ne_zero _ _))

private theorem orig_plain : Plain orig := by
  have a : Still (fun x => deck.g (pun side x)) :=
    fun _ hx => via_pun hx.room .refl (by
      simp only [one_div]; exact deck_sym (Ev.all (pun_ne_zero _ _)))
  refine a.plain.near fun x _ => ?_
  change Tiny ((raw.g-deck.g) (pun side x))
  dominance only [(raw_inc_sym (Ev.all (pun_ne_zero side x))).val]

private theorem stressDensity_plain : Plain stressDensity := by
  have a : Still (fun x => deck.S (pun side x)) :=
    fun _ hx => via_pun hx.room .refl (by
      simp only [one_div]; exact deck_stress (Ev.all (pun_ne_zero _ _)))
  obtain ⟨e, he, s⟩ := ok.stress
  refine a.plain.near fun x _ => ?_
  have : N.Bd e (stressDensity x - deck.S (pun side x)) := (s (pun side x)).congr (by
    evt [ok.ein] with h
    rw [stressDensity, h]; rfl)
  dominance only [this, he]

omit [Cut] [Stage] in
private theorem relJac_plain (i j : Fin 4) : Plain (fun x => relJac x i j) := by
  have a : Plain (fun x => (span x / knot)⁻¹) :=
    still_span.plain.smooth (S := Set.Ioi 0) (fun _ h =>
      contDiffAt_id.inv (Set.mem_Ioi.mp h).ne')
      (fun _ hx => safe_near (.const (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos))
        isOpen_Ioi (span_ratio hx))
  refine (a.mul ((still_column j).apply i).plain).congr fun _ _ => ?_
  evt []
  simp only [column, relJac, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc _ knot,
    mul_inv_cancel₀ knot_pos.ne', mul_one]
  rfl

private def relEin : ℋ Met := fun x => span x^2 • ein raw.g (pun side x)

omit [Ride] in
private theorem raw_met (x : ℋ (X 4)) : Ev (MetricAt 2 raw.g (pun side x)) := by
  evt [(raw_sym (Ev.all (pun_ne_zero side x))).uc.ev_nat, symm_raw, (orig_safe (x := x)).mem]
    with h sym det
  exact ⟨h.lower le_high, Eventually.of_forall sym, det⟩

private theorem relEin_plain (i j : Fin 4) : Plain (fun x => relEin x i j) := by
  have a : Plain (fun x => (Real.sqrt |(orig x).det|)⁻¹) := by
    refine orig_plain.smooth (u := fun m : Mat 4 => (Real.sqrt |m.det|)⁻¹) (S := nonsing) ?_
      (fun _ _ => orig_safe)
    intro m hm
    have d : CAt 1 (fun k : Mat 4 => k.dens) m := CAt.dens contDiffAt_id hm
    exact d.inv (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hm))
  refine (a.mul (pull_plain stressDensity_plain.entry orig_plain.entry i j)).congr fun x _ => ?_
  evt [raw_met x] with h
  rw [stressDensity, orig, Red.E, Red.dens, Mat.smul_pull, Mat.inv_pull_cancel _ h.det,
    mul_comm (len _^2), mul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀
    (Real.sqrt_ne_zero'.mpr (abs_pos.mpr h.det))]
  rfl

private def relRic : ℋ Met := fun x => span x^2 • ric raw.g (pun side x)

private theorem relRic_plain (i j : Fin 4) : Plain (fun x => relRic x i j) := by
  have a : Plain (fun x => (orig x).inv) :=
    orig_plain.smooth (fun _ d => (Mat.smoothAt_inv d).lower le_top) (fun _ _ => orig_safe)
  have b : Plain (fun x => (orig x).trace (relEin x)) := by
    simp only [Mat.trace]
    exact Plain.sum fun _ => Plain.sum fun _ => (a.entry _ _).mul (relEin_plain ..)
  have half := (Still.const (bounded ((1 : ℝ)/2))).plain
  refine ((relEin_plain i j).sub ((half.mul b).mul (orig_plain.entry i j))).congr fun x _ => ?_
  evt [raw_met x] with h
  exact congrFun (congrFun (undo_ein h _) i) j

private theorem ric_plain (i j : Fin 4) : Plain (fun x => ric iron x i j) := by
  refine (pull_plain relRic_plain relJac_plain i j).congr fun x hx => ?_
  evt [raw_met x, hx.rad (r := 1.5) (by norm_num)] with h hx
  rw [iron, ric_pull h (pun_cAt _ _ _) (pun_det _ hx)]
  rw [relRic, relJac, Mat.smul_pull, Mat.pull, Mat.tp_smul, Mat.smul_mm, Mat.mm_smul,
    Mat.mm_smul, smul_smul, smul_smul]
  rw [show span x^2 * (span x)⁻¹ * (span x)⁻¹ = 1 by field_simp [(span_pos x).ne'], one_smul]
  rfl

private theorem iron_met {x : ℋ (X 4)} (hx : Halo x) : Ev (MetricAt 2 iron x) := by
  evt [raw_met x, hx.rad (r := 1.5) (by norm_num)] with h hx
  exact h.pull (pun_cAt _ _ _) (pun_det _ hx)

end ric

/-! ## Christoffel current -/

variable [Cut] [Stage] [Cylinder]

/-- Localized macro inverse. -/
def pier : ℋ Met := fun x => trim 1.1 x • (base x).inv

/-- The high-frequency triple in the current. -/
def churn (i j l : Fin 4) : ℋ Scalar := fun x =>
  pd i (splash j l) x + pd j (splash i l) x - pd l (splash i j) x

/-- Twice-Christoffel principal part. -/
def current (k i j : Fin 4) : ℋ Scalar :=
  fun x => ∑ l, pier x k l * churn i j l x

/-- Its Ricci divergence. -/
def torrent (i j : Fin 4) : ℋ Scalar :=
  fun x => ∑ k, (pd j (current k k i) x - pd k (current k j i) x)

/-- Global macro coefficient. -/
def Slack (a : ℋ Scalar) :=
  ∀ y : ℋ (X 4), N.g.Sym ⊤ a y (fun _ => 1) 1

omit [Ride] in
theorem pier_sym (x : ℋ (X 4)) : N.g.Sym ⊤ pier x (fun _ => 1) 1 := by
  by_cases hx : Ev (x ∈ tube 1.4)
  · have h : N.g.Sym ⊤ (fun x => (base x).inv) x (fun _ => 1) 1 :=
      (base_sym hx).smooth (fun _ h => Mat.smoothAt_inv h) (base_safe hx)
    exact ((trim_sym (r := 1.1) (by norm_num) hx).smul h).mono (by dominance only)
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hx] with h
    have : 1.4 < Cyl.rad x := lt_of_not_ge h
    exact (trim_off (show 1.1+0.05 < Cyl.rad x by price only [this])).mono fun _ h => by
      simp only [pier, h, zero_smul]

omit [Ride] in
theorem slack_pier (k l : Fin 4) : Slack (fun x => pier x k l) :=
  fun x => ((pier_sym x).apply k).apply l

theorem pier_eq {x : ℋ (X 4)} (hx : Halo x) : Ev (pier x = (base x).inv) := by
  evt [hx.rad (r := 1.1) (by norm_num)] with h
  rw [pier, (trim_on h).eq_of_nhds, one_smul]

theorem Spray.neg {k : ℕ} {f : ℋ Scalar} (a : Spray k f) :
    Spray k (fun x => -f x) := by
  simpa only [neg_one_mul] using Spray.scale (Still.const (bounded (-1 : ℝ))) a

theorem spray_churn (i j l : Fin 4) : Spray 1 (churn i j l) := by
  unfold churn
  simp only [sub_eq_add_neg]
  exact ((spray_pd i j l).add (spray_pd j i l)).add (spray_pd l i j).neg

theorem still_pier (k l : Fin 4) : Still (fun x => pier x k l) :=
  fun _ _ => slack_pier k l _

theorem spray_current (k i j : Fin 4) : Spray 1 (current k i j) := by
  unfold current
  exact Spray.sum fun _ => .scale (still_pier ..) (spray_churn ..)

/-! ## Current error

Our current froze the inverse metric, and uses gradient of the increment.
Compare with twice-Christoffel of `iron` (giving a brace error). This
also takes care of the discrepancy in metrics from final smoothing.
-/

section
variable {x : ℋ (X 4)}

theorem Halo.splash_eq (hx : Halo x) (i j) :
    Ev (splash i j x = hull x i j - base x i j) := by
  evt [hx.rad (r := 1.2) (by norm_num)] with h
  rw [splash, (swell_on h).eq_of_nhds]
  rfl

theorem Halo.base_reg (hx : Halo x) : Ev (CAt 2 base x) :=
  (still_base hx).uc 2 le_top

omit [Ride] in
theorem hull_reg : Ev (CAt 2 hull x) :=
  hull_cAt.mono fun h => h.lower le_high

theorem Halo.diff_eq (hx : Halo x) (k i j) :
    Ev (pd k hull x i j = pd k base x i j + pd k (splash i j) x) := by
  evt [hx.rad (r := 1.2) (by norm_num), hx.base_reg, hull_reg (x := x)] with h b u
  have db := b.diff (by decide)
  have du := u.diff (by decide)
  have d : DifferentiableAt ℝ swell x := (du.sub db).congr_of_eventuallyEq (swell_on h)
  have e : pd k jump x = pd k hull x - pd k base x := pd_sub k du db
  unfold splash
  rw [pd_entry k d, pd_congr k (swell_on h), e,
    Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

omit [Ride] in
private theorem proto_diff : Ev (DifferentiableAt ℝ proto x) :=
  proto_cAt.mono fun h => h.diff le_high

private theorem proto_plain : Plain proto := by
  refine still_base.plain.near fun x hx => ?_
  change Tiny ((proto-base) x)
  dominance only [(proto_jump_sym hx.room).val]

end

omit [Cut] [Stage] [Cylinder] in
private theorem brace_small [GaugeLine] {f : ℋ Scalar}
    (h : ∀ ⦃x : ℋ (X 4)⦄, Halo x → N.g.Sym 1 f x (fun _ => 1) N.val⁻¹) :
    Brace f := by
  refine ⟨fun _ hx => (h hx).uc.diff le_rfl,
    Plain.of_tiny fun _ hx => by dominance only [(h hx).val], fun i => ?_⟩
  refine Plain.stoic (.of_tiny fun _ hx => ?_)
  dominance only [((h hx).pd i (l := 0) le_rfl).val]

variable [GaugeLine]

private theorem proto_brace (i j : Fin 4) : Brace (fun x => proto x i j) := by
  -- Discrepancy between hull and proto is tiny through many derivatives.
  have a : Brace (fun x => (hull-proto) x i j) :=
    brace_small fun _ hx =>
      ((((proto_close hx.room).apply i).apply j).lower le_high).mono (by dominance only)
  have b : Brace (splash i j) :=
    (spray_splash i j).brace.congr
      (fun _ _ => Ev.all (inv_mul_cancel_left₀ freq_pos.ne' _))
  refine ((((still_base.apply i).apply j).brace.add b).sub a).congr fun _ hx => ?_
  evt [hx.splash_eq i j] with e
  rw [e, add_sub_cancel, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]

private theorem pd_proto (l i j : Fin 4) : Stoic (fun x => pd l proto x i j) :=
  ((proto_brace i j).der l).congr
    (fun _ _ => proto_diff.mono fun h => pd_entry _ h _ _)

private theorem inv_brace (i j : Fin 4) : Brace (fun x => (proto x).inv i j) := by
  have p : Plain (fun x => (proto x).inv) :=
    proto_plain.smooth (fun _ h => (Mat.smoothAt_inv h).lower le_top)
      (fun _ hx => proto_safe hx.room)
  have d {x : ℋ (X 4)} (hx : Halo x) : Ev (DifferentiableAt ℝ (fun x => (proto x).inv) x) := by
    evt [proto_diff (x := x), (proto_safe hx.room).mem] with h hm
    exact ((Mat.smoothAt_inv hm).diff le_top).comp x h
  refine ⟨fun _ hx => (d hx).mono fun h =>
    differentiableAt_pi.mp (differentiableAt_pi.mp h i) j, p.entry i j, fun l => ?_⟩
  have b : Stoic (fun x => (proto x).dInv (pd l proto x) i j) := by
    simp only [Mat.dInv, Mat.mm, Pi.neg_apply]
    exact (Stoic.sum fun _ => (p.entry _ _).mul_stoic
      (Stoic.sum fun _ => (pd_proto ..).mul (p.entry _ _))).neg
  refine b.congr fun x hx => ?_
  evt [proto_diff (x := x), (proto_safe hx.room).mem, d hx] with h hm di
  rw [pd_entry _ di, pd_mat_inv _ h hm]

-- Now even multiplying the metric difference by a jet gives a brace
-- error: the jet-pair test takes care of that.

private theorem jump_brace (i j : Fin 4) {f : ℋ Scalar} (sf : Spray 1 f) :
    Brace (fun x => (base x i j - proto x i j) * f x) := by
  have m : Brace (fun x => N.val * (hull-proto) x i j) :=
    brace_small fun _ hx =>
      ((Gauge.Sym.const .refl).mul
        ((((proto_close hx.room).apply i).apply j).lower le_high)).mono (by dominance only)
  refine ((m.mul sf.brace).sub ((spray_splash i j).pair_brace sf)).congr fun _ hx => ?_
  evt [hx.splash_eq i j] with e
  rw [e, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  field_simp [show N.val ≠ 0 from freq_pos.ne']
  ring

private theorem inv_jump_brace (i j : Fin 4) {f : ℋ Scalar} (sf : Spray 1 f) :
    Brace (fun x => ((proto x).inv i j - pier x i j) * f x) := by
  have a : Brace (fun x => ∑ l, (proto x).inv i l *
      ∑ r, ((base x l r - proto x l r) * f x) * pier x r j) :=
    Brace.sum fun _ => (inv_brace _ _).mul (Brace.sum fun _ =>
      (jump_brace _ _ sf).mul (still_pier ..).brace)
  refine a.congr fun x hx => ?_
  evt [pier_eq hx, (base_safe hx.room).mem, (proto_safe hx.room).mem] with e b p
  have t : (proto x).inv.mm ((base x - proto x).mm (pier x)) = (proto x).inv - pier x := by
    rw [e, Mat.sub_mm, Mat.mm_inv b, Mat.mm_sub, Mat.mm_one, ← Mat.mm_assoc,
      Mat.inv_mm_self p, Mat.one_mm]
  change _ = ((proto x).inv - pier x) i j * f x
  rw [← t]
  simp only [Mat.mm, Pi.sub_apply, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_comm (f x)]

private theorem diff_brace (k i j : Fin 4) :
    Brace (fun x => pd k proto x i j - pd k (splash i j) x) := by
  have m : Brace (fun x => pd k (hull-proto) x i j) :=
    brace_small fun _ hx =>
      ((((proto_close hx.room).pd k le_high).apply i).apply j).mono (by dominance only)
  refine ((((still_base.pd k).apply i).apply j).brace.sub m).congr fun x hx => ?_
  evt [hx.diff_eq k i j, hull_reg (x := x), proto_diff (x := x)] with e h p
  rw [show hull-proto = fun x => hull x - proto x from rfl, pd_sub k (h.diff (by decide)) p,
    Pi.sub_apply, Pi.sub_apply, e]
  ring

open Cyl (ell)

-- For comparing Christoffel to current, write the gradient of
-- iron in terms of proto (`iron_der`).

private def ironDiff (k i j : Fin 4) : ℋ Scalar := fun x =>
  pd k proto x i j + 2 * pd k (ell side) x * proto x i j

omit [Cut] [Stage] [GaugeLine] in
theorem still_ell (k : Fin 4) : Still (pd k (ell side)) := by
  intro _ hx
  simpa only [Pi.one_apply, one_mul] using! (ell_drift hx.room).pd k le_top

private theorem ironDiff_brace (k i j : Fin 4) :
    Brace (fun x => ironDiff k i j x - pd k (splash i j) x) := by
  unfold ironDiff
  simp only [add_sub_right_comm]
  exact (diff_brace k i j).add
    (((Brace.const _).mul (still_ell k).brace).mul (proto_brace ..))

section
omit [Ride] [GaugeLine]

private theorem iron_eq [Cur] :
    iron = (fun x => Real.exp (2*ell side x) • proto x) := by
  funext x
  rw [proto, toPair, neg_mul, Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']
  rfl

private theorem iron_der [Cur] {x : X 4} (d : DifferentiableAt ℝ (ell side) x)
    (h : DifferentiableAt ℝ proto x) (k i j : Fin 4) :
    pd k iron x i j = Real.exp (2*ell side x) * ironDiff k i j x := by
  have d' := (differentiableAt_const (2 : ℝ)).fun_mul d
  rw [iron_eq, pd_smul _ d'.exp h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ironDiff]
  have e : pd k (fun x => Real.exp (2*ell side x)) x =
      Real.exp (2*ell side x) * pd k (fun x => 2*ell side x) x := by
    rw [pd, fderiv_exp d']; rfl
  rw [e, pd_scale]; ring

end

private def err (k i j : Fin 4) : ℋ Scalar := fun x =>
  2*christ iron x k i j - current k i j x

-- Errors from using pier × churn instead:
-- 1. inverse change times churn (`inv_jump_brace`);
-- 2. change from frozen gradient (`ironDiff_brace`) times proto inverse.

private theorem err_brace (k i j : Fin 4) : Brace (err k i j) := by
  have b : Brace (fun x => ∑ l, ((proto x).inv k l *
      (ironDiff i j l x + ironDiff j i l x - ironDiff l i j x) - pier x k l * churn i j l x)) := by
    refine Brace.sum (fun l => ?_)
    have t := ((ironDiff_brace i j l).add (ironDiff_brace j i l)).sub (ironDiff_brace l i j)
    refine (((inv_brace k l).mul t).add (inv_jump_brace k l (spray_churn i j l))).congr
      fun _ _ => Ev.all ?_
    intro; unfold churn; ring
  refine b.congr fun x hx => ?_
  evt [proto_diff (x := x), (ell_drift hx.room).uc.diff le_top] with h d
  rw [Finset.sum_sub_distrib, err, current, christ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [iron_der d h]
  rw [iron_eq, Mat.inv_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-! ## Stable divergence -/

private theorem div_err (d k i j : Fin 4) : Stoic (fun x =>
    2 * pd d (christ iron) x k i j - pd d (current k i j) x) := by
  refine ((err_brace k i j).der d).congr fun x hx => ?_
  evt [iron_met hx, (spray_current k i j).diff hx] with h hc
  have a : DifferentiableAt ℝ (christ iron) x :=
    (christ_reg (k := 1) h.reg h.det).diff1
  have b := differentiableAt_pi.mp a k
  have c := differentiableAt_pi.mp b i
  unfold err
  rw [pd_sub d ((differentiableAt_const (2 : ℝ)).fun_mul (differentiableAt_pi.mp c j)) hc,
    pd_scale, pd_apply _ c, pd_apply _ b, pd_apply _ a]

private theorem gamma_pair (k i j l a b : Fin 4) :
    Stoic (fun x => christ iron x k i j * christ iron x l a b) := by
  have A := spray_current k i j
  have B := spray_current l a b
  have E := (err_brace k i j).plain
  have F := (err_brace l a b).plain
  -- Expand ((current + error) × (current + error)) / 4.
  have t := ((A.pair_stoic B).add (A.stoic.mul F)).add
    (E.mul_stoic (B.stoic.add F.stoic))
  refine (t.mul (Brace.const (1/4)).plain).congr fun _ _ => Ev.all ?_
  intro; unfold err; ring

/-- The Ricci divergence of the high-frequency current is locally
bounded and has stable means. -/
theorem torrent_stoic (i j : Fin 4) : Stoic (torrent i j) := by
  have two := (Brace.const 2).plain
  have b : Stoic (fun x => 2 * ric iron x i j + torrent i j x) := by
    unfold ric torrent
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Stoic.sum fun k => ?_
    have p : Stoic (fun x => ∑ l, (christ iron x k k l * christ iron x l j i -
                                    christ iron x k j l * christ iron x l k i)) :=
      Stoic.sum (fun _ => (gamma_pair ..).sub (gamma_pair ..))
    have t := ((div_err k k j i).sub (div_err j k k i)).add (two.mul_stoic p)
    refine t.congr fun _ _ => Ev.all ?_
    intro; unfold curvature; ring
  simpa only [add_sub_cancel_left] using b.sub (two.mul (ric_plain i j)).stoic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
