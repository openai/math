module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APITackle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileHarmonic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMCorePlateau
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Tape algebra and split gauge through peel

Here we prepare the profile expansions needed to transfer exterior data
into the Tube initial history (ADS, through peel). In a ring chart,
Chamber already offers the physical metric expansion. This algebra
lets us write the **fields** in the right expansion. The weights
distinguish hard oscillations from the soft (zero-charge) term.
A low tape costs h² on all charges; high tapes can reach order 1 on
hard charges, h²/d on soft, d := h plus normal gap. Mixed hard charges
always gain another h. Hard charges are rapidly localized.

These are entire expansions (small-o depth cutoff, error negligible in
all derivatives). Low tapes can be substituted into smooth nonlinearities;
we prove this by iterating secant factorization plus saturation.
High tapes for the first derivatives.

We then take up a split-gauge issue: which splitting from the exterior
should be used for the tube? We take potential given by
the Lorentz-slot difference between Cartan connections (`prep`).
This is used throughout, including where corrections are rapidly
decreasing or absent. As shown here, when both solutions are
in the canonical physical rig through a ring patch, the splitting
gives slot differences **entirely algebraic in the coframe in all non-potential slots**.
This follows from the F residual in split form:
the Lorentz components of U agree, so b differences get
only the Schouten contributions from the commutator square.
(In our application that term will even be negligible.) The potential
itself takes one derivative on the coframe.
Thus a low metric tape suffices to give all nonpotential slots
low tapes, and the potential gets a high tape. Cf. ADS tube formation.
The result on a chart is `Calibrated.tapes`; we will use it in
the polar ring chart, taking the metric tape there from Chamber
(`onRing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Auction

section
open Tube.Size.Extensions
open scoped Ultra.Plateau.Tac

open _root_.Set _root_.Filter Ultra Chamber
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Request] [Design] [Scene]

theorem hHuge : Huge 0 h⁻¹ := by
  intro x hx
  obtain ⟨c, hc⟩ := std_zero_iff.mp hx
  have : Ev (0 < h ∧ h < d) := .of_forall ⟨h_pos, h_lt_d⟩
  aprice [this, d_small, hc]

theorem hThin : Ev (0 < h) ∧ (h ≺[loss] 1) := by
  refine ⟨.of_forall h_pos, ?_⟩
  aprice [hHuge.one_strict]

structure Reel where
  spin : Hy (Bool → ℝ)
  w : Hy Winding
  set : Hy (Set (V 4))
  lim (b : Bool) : spin b ≲ 1
  tune : Tuning w
  cap (q : Hy (V 4)) : Ev (q ∈ set) → normalGap q ≲ 1

inductive Level | low | high
open Level

section
variable [UIdx]

def width (q : V 4) : ℝ := h + normalGap q
def slope (q : V 4) : V 4 := rate (width q)
def crash : V 4 := fun _ => (h ^ 2)⁻¹

def Level.max : Level → ℝ | low => h ^ 2 | high => 1
def Level.soft (l : Level) (q : V 4) : ℝ :=
  match l with
  | low => h ^ 2
  | high => h ^ 2 / width q

open Classical in
def fee (l : Level) (q : V 4) (k : Charge) : ℝ :=
  if k = 0 then l.soft q else if Mixed k then h * l.max else l.max

theorem width_ge (q : V 4) : h ≤ width q :=
  le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))

end

abbrev Tape (E : Type) := Charge → V 4 → Tube.CX E
abbrev Fx (E : Type) := Hy (V 4 → E)

def Wrap {E : Type} (u : V 4 → E) : Prop :=
  ∀ q, u (Ax.shiftZ (2 * Real.pi) q) = u q

abbrev Reel.At (r : Reel) (q : Hy (V 4)) : Prop := Ev (q ∈ r.set)
abbrev Reel.Small (r : Reel) (k : Hy Charge) : Prop := ‖k‖ ≺ Nat.cast r.w.depth
abbrev Range (r : Reel) {E : Type} [Zero E] (t : Hy (Charge → E)) : Prop :=
  ∀ k : Hy Charge, Ev (t k ≠ 0) → r.Small k

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Digit (l : Level) (q : Hy (V 4)) (k : Hy Charge) (u : Fx E) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ u q)
  tilt : TiltAt loss (fee l q k) (slope q) u q
  rapid : Ev (k ≠ 0) → ¬width q ≲[loss] h →
    ∀ n : ℕ, TiltAt loss (h ^ n) (slope q) u q

structure Cut (r : Reel) (l : Level) (t : Hy (Tape E)) : Prop where
  range : Range r t
  real : Ev (∀ k q, Tube.conjC (t k q) = t (-k) q)
  wrap : Ev (∀ k, Wrap (t k))
  digit {q : Hy (V 4)} (k : Hy Charge) : r.At q → Digit l q k (t k)

def wave (r : Reel) [UIdx] (q : V 4) : Charge →+ ℝ where
  toFun k := angle r.spin r.w k q
  map_zero' := by simp [angle]
  map_add' := by simp [angle, add_mul, Finset.sum_add_distrib]

def play (r : Reel) [UIdx] (t : Tape E) (q : V 4) : E :=
  Tube.sing (wave r q) (fun k => t k q)

def Cost (r : Reel) (a : Hy ℝ) (u : Fx E) : Prop :=
  ∀ ⦃q : Hy (V 4)⦄, r.At q → TiltAt loss a crash u q

def Taped (r : Reel) (l : Level) (u : Fx E) : Prop :=
  ∃ t : Hy (Tape E), Cut r l t ∧ ∀ n : ℕ, Cost r (h ^ n) (u - play r t)

/-- A smooth periodic multiplier with unscaled derivative estimates. -/
structure Muted (r : Reel) (u : Fx E) : Prop where
  wrap : Ev (Wrap u)
  cd {q : Hy (V 4)} : r.At q → Ev (ContDiffAt ℝ ∞ u q)
  jet {q : Hy (V 4)} : r.At q → AllJetAt loss 1 u q

variable {r : Reel} {l : Level} {q : Hy (V 4)} {k : Hy Charge}
variable {a b : Hy ℝ} {u u' : Fx E} {v : Fx F}
variable {t t' : Hy (Tape E)} {s : Hy (Tape F)}

/-! ## Fee arithmetic -/

theorem Reel.At.widths (hq : r.At q) :
    Ev (h ≤ width q) ∧ (width q ≲ 1) :=
  ⟨.of_forall (width_ge _), by unfold width; aprice [r.cap q hq, hThin]⟩

theorem slope_ne : Ev (∀ i, slope q i ≠ 0) :=
  .of_forall fun _ => by
    simp only [slope, rate]
    split
    · exact one_ne_zero
    · exact inv_ne_zero (h_pos.trans_le (width_ge _)).ne'

theorem crash_ne : Ev (∀ i, crash i ≠ 0) :=
  .of_forall fun _ => inv_ne_zero (pow_ne_zero _ h_pos.ne')

theorem crash_one (i : Fin 4) : 1 ≲[loss] crash i := by unfold crash; aprice [hThin]

theorem Reel.At.slope_cost (hq : r.At q) (i : Fin 4) :
    (1 ≲[loss] slope q i) ∧ (slope q i ≲[loss] (width q)⁻¹) := by
  by_cases hi : i < 2 <;> simp only [slope, rate, hi, ↓reduceIte] <;> aprice [hq.widths, hThin]

theorem Reel.At.cost_crash (hq : r.At q) (i : Fin 4) : slope q i ≲[loss] crash i := by
  unfold crash
  aprice [hq.widths, hThin, hq.slope_cost i]

theorem Level.scale (l : Level) : (h ^ 2 ≲[loss] l.max) ∧ (l.max ≲[loss] 1) := by
  cases l <;> simp only [Level.max] <;> aprice [hThin]

theorem Reel.At.soft (hq : r.At q) (l : Level) :
    (h ^ 2 ≲[loss] l.soft q) ∧ (l.soft q ≲[loss] l.max) := by
  cases l <;> simp only [Level.max, Level.soft] <;> aprice [hThin, hq.widths]

theorem Reel.At.fee_bounds (hq : r.At q) (l : Level) (k : Hy Charge) :
    (h ^ 2 * l.max ≲[loss] fee l q k) ∧ (fee l q k ≲[loss] l.max) := by
  have : Ev (fee l q k = l.soft q ∨ fee l q k = h * l.max ∨ fee l q k = l.max) :=
    .of_forall (by intro; unfold fee; split_ifs <;> simp)
  aprice [hThin, hq.soft l, l.scale, this]

theorem Reel.At.floor (hq : r.At q) (l : Level) (k : Hy Charge) : h ^ 4 ≲[loss] fee l q k := by
  aprice [hq.fee_bounds l k, l.scale]

/-! ## Short lists of charges -/

-- As for Tube profiles.

def Reel.list (r : Reel) [UIdx] : Finset Charge :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
    Finset.Icc (-(r.w.depth : ℤ)) r.w.depth

theorem Reel.mem [UIdx] (k : Charge) : k ∈ r.list ↔ ‖k‖ ≤ r.w.depth := by
  have i (x : ℤ) : ‖x‖ ≤ r.w.depth ↔ x ∈ Finset.Icc (-(r.w.depth : ℤ)) r.w.depth := by
    rw [Int.norm_eq_abs, abs_le, Finset.mem_Icc]
    norm_cast
  simp only [Reel.list, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _), i]

theorem Reel.count (r : Reel) : Nat.cast r.list.card ≲[loss] 1 := by
  have c [UIdx] : r.list.card = (r.w.depth + 1 + r.w.depth) ^ 8 := by
    have e : ((r.w.depth : ℤ) + 1 - -↑r.w.depth).toNat = r.w.depth + 1 + r.w.depth := by omega
    simp only [Reel.list, Fintype.card_piFinset, Int.card_Icc, e, Finset.prod_const, Finset.card_univ]
    simp [← pow_mul]
  simp only [c]
  aprice [r.tune.subpower]

theorem Reel.Small.mem (hk : r.Small k) : Ev (k ∈ r.list) := by
  simp only [Reel.mem]
  aprice [hk]

theorem Reel.Small.zero : r.Small 0 := by
  simp only [Reel.Small, norm_zero]
  aprice [r.tune.many]

theorem Range.subset {X : Type} [Zero X] {f : Hy (Charge → X)} (hf : Range r f) :
    Ev (Function.support f ⊆ (r.list : Set Charge)) :=
  ev_forall.mpr fun k => ev_imp.mpr fun hk => (hf k hk).mem

omit [NormedSpace ℝ E] in
theorem Range.zero : Range r (0 : Hy (Tape E)) := by
  intro k hk
  exact False.elim (hk.exists_point.choose_spec rfl)

theorem Range.of_vanish {X : Type} [Zero X] {f : Hy (Charge → X)}
    (hv : ∀ k : Hy Charge, ¬r.Small k → Ev (f k = 0)) : Range r f := by
  intro k e
  by_contra hk
  exact (ev_not.mp e) (hv k hk)

theorem Range.vanish {X : Type} [Zero X] {f : Hy (Charge → X)} (hf : Range r f)
    (hk : ¬ r.Small k) : Ev (f k = 0) :=
  not_not.mp fun h => hk (hf k (ev_not.mpr h))

theorem Reel.Small.sum {i j : Hy Charge} (hi : r.Small i) (hj : r.Small j)
    (he : Ev (i + j = k)) : r.Small k := by
  have : Ev (‖k‖ ≤ ‖i‖+‖j‖) :=
    he.mono fun e => by rw [←e]; exact norm_add_le _ _
  aprice [hi, hj, this]

/-! ## One digit -/

theorem tilt_sum {I : Type} {s : Hy (Finset I)} {R : Hy (V 4)}
    {f : Hy (I → V 4 → E)}
    (hs : Nat.cast s.card ≲[loss] 1) (hr : Ev (∀ i, R i ≠ 0))
    (hf : ∀ i : Hy I, Ev (i ∈ s) → TiltAt loss a R (f i) q) :
    TiltAt loss a R (fun x => ∑ i ∈ s, f i x) q := by
  have cd (n : ℕ) : Ev (∀ i ∈ s, ContDiffAt ℝ n (f i) q) :=
    ev_forall.mpr fun i => ev_imp.mpr fun h => (hf i h).cd n
  refine ⟨hr, fun n => (cd n).mono fun c => ContDiffAt.sum c, fun l => ?_⟩
  have b := Tube.bound_hsum (f := fun i => pds l (f i) q) hs fun i hi => (hf i hi).bound l
  simp only [one_mul] at b
  refine .trans (.of_abs_le ((cd l.length).mono fun c => ?_)) b
  rw [← pds_sum c, show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from by ext; simp]

namespace Digit

theorem zero : Digit l q k (E := E) 0 :=
  ⟨.of_forall contDiffAt_const, .zero slope_ne, fun _ _ _ => .zero slope_ne⟩

theorem congr (hu : Digit l q k u) (e : Ev (u' =ᶠ[𝓝 q] u)) : Digit l q k u' :=
  ⟨filter_all _ => (¡hu.cd).congr_of_eventuallyEq ¡e,
    hu.tilt.congr e, fun h p n => (hu.rapid h p n).congr e⟩

theorem add (hu : Digit l q k u) (hv : Digit l q k u') : Digit l q k (u + u') :=
  ⟨filter_all _ => (¡hu.cd).add ¡hv.cd, hu.tilt.add hv.tilt,
    fun h p n => (hu.rapid h p n).add (hv.rapid h p n)⟩

theorem map (hu : Digit l q k u) (L : E →L[ℝ] F) : Digit l q k (fun x => L (u x)) :=
  ⟨hu.cd.mono fun c => L.contDiff.comp_contDiffAt _ c, hu.tilt.map L,
    fun h p n => (hu.rapid h p n).map L⟩

theorem sum {I : Type} {s : Hy (Finset I)} {f : Hy (I → V 4 → E)}
    (hs : Nat.cast s.card ≲[loss] 1)
    (hf : ∀ i : Hy I, Ev (i ∈ s) → Digit l q k (f i)) :
    Digit l q k (fun x => ∑ i ∈ s, f i x) :=
  ⟨by
    have : Ev (∀ i ∈ s, ContDiffAt ℝ ∞ (f i) q) :=
      ev_forall.mpr fun i => ev_imp.mpr fun h => (hf i h).cd
    exact this.mono fun c => ContDiffAt.sum c,
   tilt_sum hs slope_ne fun i h => (hf i h).tilt,
   fun p r n => tilt_sum hs slope_ne fun i h => (hf i h).rapid p r n⟩

theorem max (hu : Digit l q k u) (hq : r.At q) :
    TiltAt loss l.max (slope q) u q :=
  hu.tilt.mono (hq.fee_bounds _ _).2

theorem muted (hu : Muted r u) (hv : Digit l q k v) (hq : r.At q)
    (B : E →L[ℝ] F →L[ℝ] G) : Digit l q k (fun x => B (u x) (v x)) := by
  have t := TiltAt.of_all (hu.jet hq) fun i => (hq.slope_cost i).1
  exact ⟨filter_all _ =>
      (B.contDiff.comp_contDiffAt _ ¡(hu.cd hq)).clm_apply ¡hv.cd,
    (t.bilinear B hv.tilt).mono (by simp only [one_mul]; exact .refl _),
    fun p g n => (t.bilinear B (hv.rapid p g n)).mono (by simp only [one_mul]; exact .refl _)⟩

theorem bi {i j : Hy Charge} (hu : Digit low q i u) (hv : Digit l q j v)
    (hq : r.At q) (he : Ev (i + j = k))
    (B : E →L[ℝ] F →L[ℝ] G) : Digit l q k (fun x => B (u x) (v x)) := by
  refine ⟨filter_all _ =>
      (B.contDiff.comp_contDiffAt _ ¡hu.cd).clm_apply ¡hv.cd,
    ((hu.max hq).bilinear B (hv.max hq)).mono (hq.fee_bounds l k).1,
    fun p g n => ?_⟩
  have : Ev (i ≠ 0 ∨ j ≠ 0) := by
    filter_upwards [he, p] with m e p
    exact or_iff_not_imp_left.mpr fun hi hj => p (by rw [← e, not_not.mp hi, hj, zero_add])
  rcases ev_or.mp this with z | z
  · exact ((hu.rapid z g n).bilinear B (hv.max hq)).mono (by aprice [l.scale])
  · exact ((hu.max hq).bilinear B (hv.rapid z g n)).mono (by aprice [low.scale])

end Digit

/-! ## Playing a tape -/

omit [Request] [Design] [Scene] [NormedSpace ℝ E] in
theorem cell_subset {f : Tape E} {s : Finset Charge}
    (hf : Function.support f ⊆ s) (x : V 4) :
    Function.support (fun k => f k x) ⊆ (s : Set Charge) :=
  fun _ e => hf fun h => e (congrFun h x)

namespace Cut

theorem harmonic (ht : Cut r l t) :
    Ev (∀ x, Tube.Harmonic (fun k => t k x)) := by
  filter_upwards [ht.range.subset, ht.real] with i f c x
  exact ⟨(Finset.finite_toSet _).subset (cell_subset f x), fun k => (c k x).symm⟩

theorem zero : Cut (E := E) r l 0 :=
  ⟨Range.zero, .of_forall fun _ _ => Tube.conjC_lin.map_zero,
    .of_forall fun _ _ => rfl, fun _ _ => .zero⟩

theorem add (ht : Cut r l t) (ht' : Cut r l t') : Cut r l (t + t') := by
  refine ⟨.of_vanish fun k h => ?_, ?_, ?_, fun k h => (ht.digit k h).add (ht'.digit k h)⟩
  · filter_upwards [ht.range.vanish h, ht'.range.vanish h] with i e f
    rw [Pi.add_apply, e, f, add_zero]
  · filter_upwards [ht.real, ht'.real] with i c d k q
    simp only [Pi.add_apply, Tube.conjC_lin.map_add, c, d]
  · filter_upwards [ht.wrap, ht'.wrap] with i c d k q
    exact congrArg₂ (·+·) (c k q) (d k q)

theorem play_add (ht : Cut r l t) (ht' : Cut r l t') :
    Ev (play r (t + t') = play r t + play r t') := by
  filter_upwards [ht.harmonic, ht'.harmonic] with i c d
  exact funext fun x => Tube.sing_add _ (c x).finite (d x).finite

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {B : E → F → G}

theorem muted (hu : Muted r u) (hs : Cut r l s) (hB : IsBilinearMap ℝ B) :
    ∃ a : Hy (Tape G), Cut r l a ∧ Ev (∀ x, play r a x = B (u x) (play r s x)) := by
  refine ⟨fun k x => Tube.leftC B (u x) (s k x),
    ⟨.of_vanish fun k h => ?_, ?_, ?_, fun k h =>
      Digit.muted hu (hs.digit k h) h (Tube.leftC_bi hB).toContinuousBilinearMap⟩, ?_⟩
  · filter_upwards [hs.range.vanish h] with i e
    rw [e]
    exact funext fun x => (Tube.linearRight (Tube.leftC_bi hB) _).map_zero
  · filter_upwards [hs.real] with i c k x
    rw [← c]
    exact Tube.conjC_map (Tube.linearRight hB _) _
  · filter_upwards [hu.wrap, hs.wrap] with i c d k x
    exact congrArg₂ _ (c x) (d k x)
  · filter_upwards [hs.harmonic] with i c x
    exact Tube.sing_map _ (Tube.linearRight hB _) (c x).finite

theorem bi (ht : Cut r low t) (hs : Cut r l s) (hB : IsBilinearMap ℝ B) :
    ∃ a : Hy (Tape G), Cut r l a ∧ Ev (∀ x, play r a x = B (play r t x) (play r s x)) := by
  refine ⟨fun k x => Tube.convolveC B (fun i => t i x) (fun j => s j x) k,
    ⟨fun k h => ?_, ?_, ?_, fun k hq => ?_⟩, ?_⟩
  · have : Ev (∃ i j, t i ≠ 0 ∧ s j ≠ 0 ∧ i + j = k) := by
      filter_upwards [h] with n h
      obtain ⟨x, hx⟩ := Function.ne_iff.mp h
      obtain ⟨i, hi, j, hj, e⟩ := Tube.support_convolveC hB hx
      exact ⟨i, j, fun h => hi (congrFun h _), fun h => hj (congrFun h _), e⟩
    simp only [ev_exists, ev_and] at this
    obtain ⟨i, j, hi, hj, e⟩ := this
    exact (ht.range i hi).sum (hs.range j hj) e
  · filter_upwards [ht.harmonic, hs.harmonic] with n c d k x
    exact (((c x).convolve (d x) hB).reality k).symm
  · filter_upwards [ht.wrap, hs.wrap] with n c d k x
    dsimp
    simp only [c _ _, d _ _]
  · refine (Digit.sum (f := fun i x => Tube.biC B (t i x) (s (k - i) x))
      r.count fun i _ => (ht.digit i hq).bi (hs.digit (k - i) hq) hq
        (.of_forall (add_sub_cancel ..))
        (Tube.biC_bi hB).toContinuousBilinearMap).congr ?_
    filter_upwards [ht.range.subset] with n e
    exact .of_forall fun x => Tube.convolveC_finset hB _ (cell_subset e x) _ k
  · filter_upwards [ht.harmonic, hs.harmonic] with n c d x
    exact Tube.sing_convolveC _ hB (c x) (d x)
end Cut

theorem turn_bound (hk : Ev (k ∈ r.list)) (s : Bool) :
    Int.cast (r.w.turns s (k s)) ≲[loss] (h ^ 2)⁻¹ := by
  by_cases z : Ev (k s = 0)
  · have : Ev ((r.w.turns s (k s) : ℝ) = 0) :=
      z.mono fun e => by rw [e, map_zero, Int.cast_zero]
    aprice [this]
  · exact (r.tune.gap s (k s) (ev_and.mpr
      ⟨ev_not.mpr z, hk.mono fun e => (norm_le_pi_norm _ _).trans ((Reel.mem k).mp e)⟩)).1

theorem phase (hk : Ev (k ∈ r.list)) (q : Hy (V 4)) :
    TiltAt loss 1 crash (fun x => wave r x k - wave r q k) q := by
  have a (i : Fin 4) : TiltAt loss (h ^ 2) crash (fun x => x i - q i) q := by
    simpa only [crash, inv_inv] using TiltAt.coord (b := loss) (x := q) crash_ne i
  simp only [wave, AddMonoidHom.coe_mk, ZeroHom.coe_mk, angle, ← Finset.sum_sub_distrib,
    ← mul_sub]
  apply TiltAt.sum crash_ne
  intro s _
  have d : TiltAt loss (h ^ 2) crash (fun x => psi (r.spin s) x - psi (r.spin s) q) q := by
    refine ((a 1).sub ((((a 0).add ((a 2).add (a 2))).const_smul
      (c := r.spin s) (B := 1) (by aprice [r.lim s])).mono (by aprice []))).congr ?_
    exact .of_forall (.of_forall fun x => by simp only [psi, smul_eq_mul]; ring)
  exact (d.const_smul (turn_bound hk s)).mono (by aprice [hThin])

theorem tilt_spin [FiniteDimensional ℝ E] {R : Hy (V 4)} {f : Fx (Tube.CX E)}
    {θ : Fx ℝ}
    (ht : TiltAt loss 1 R (fun x => θ x - θ q) q)
    (hf : TiltAt loss a R f q) :
    TiltAt loss a R (fun x => Tube.spinC (θ x) (f x)) q := by
  have b := ht.post_smooth (z := 0) Tube.cd_unitC.contDiffAt
    (by simp; exact tendsto_const_nhds)
  have c : TiltAt loss 1 R (fun _ => Tube.unitC (θ q)) q :=
    .const hf.nz (.of_le (.of_forall (norm_nonneg _)) (.of_forall (Tube.norm_unitC_le _)))
  let B := (Tube.scaleC_bi (E := E)).toContinuousBilinearMap
  refine (((b.bilinear B (c.bilinear B hf))).mono (by aprice [])).congr ?_
  exact .of_forall (.of_forall fun x => by
    change _ = Tube.spinC _ (Tube.spinC _ _)
    rw [← Tube.spinC_add, sub_add_cancel])

theorem play_list [UIdx] {t : Tape E} (ht : Function.support t ⊆ r.list) (x : V 4) :
    play r t x = ∑ k ∈ r.list, (Tube.spinC (wave r x k) (t k x)).1 := by
  change (∑ᶠ k, (Tube.spinC (wave r x k) (t k x)).1) = _
  apply finsum_eq_sum_of_support_subset
  intro k h
  apply cell_subset ht x
  intro e
  beta_reduce at e
  exact h (by beta_reduce; rw [e, (Tube.spinC_lin _).map_zero]; rfl)

theorem Cut.cost [FiniteDimensional ℝ E] (ht : Cut r l t) :
    Cost r l.max (play r t) := by
  intro q hq
  refine (tilt_sum (f := fun k x => (Tube.spinC (wave r x k) (t k x)).1)
    r.count crash_ne fun k hk => (tilt_spin (phase hk q)
      (((ht.digit k hq).max hq).mono_rate hq.cost_crash)).fst).congr ?_
  exact ht.range.subset.mono fun e => .of_forall (play_list e)

/-! ## Tape algebra -/

namespace Cost

theorem mono (hu : Cost r a u) (h : a ≲[loss] b) : Cost r b u :=
  fun _ hx => (hu hx).mono h

theorem congr (hu : Cost r a u) (e : Ev (∀ x, u' x = u x)) : Cost r a u' :=
  fun _ hx => (hu hx).congr (e.mono fun h => .of_forall h)

theorem add (hu : Cost r a u) (hv : Cost r a u') : Cost r a (u + u') :=
  fun _ hx => (hu hx).add (hv hx)

theorem bilinear (hu : Cost r a u) (hv : Cost r b v)
    (B : E →L[ℝ] F →L[ℝ] G) : Cost r (a * b) (fun x => B (u x) (v x)) :=
  fun _ hx => (hu hx).bilinear B (hv hx)

end Cost

theorem Muted.cost (hu : Muted r u) : Cost r 1 u :=
  fun _ hx => .of_all (hu.jet hx) crash_one

namespace Taped

theorem cost [FiniteDimensional ℝ E] (hu : Taped r l u) : Cost r l.max u := by
  obtain ⟨t, ht, e⟩ := hu
  exact (((e 2).mono l.scale.1).add ht.cost).congr
    (.of_forall fun _ => (sub_add_cancel _ _).symm)

theorem congr (hu : Taped r l u)
    (e : ∀ q : Hy (V 4), r.At q → Ev (u' =ᶠ[𝓝 q] u)) : Taped r l u' := by
  obtain ⟨t, ht, c⟩ := hu
  exact ⟨t, ht, fun n q hx => (c n hx).congr ((e q hx).mono fun h => h.sub .rfl)⟩

theorem zero : Taped (E := E) r l 0 := by
  refine ⟨0, .zero, fun n q _ => (TiltAt.zero crash_ne).congr ?_⟩
  exact .of_forall (.of_forall fun x => sub_eq_zero.mpr (Tube.sing_zero _).symm)

theorem add (hu : Taped r l u) (hv : Taped r l u') : Taped r l (u + u') := by
  obtain ⟨t, ht, c⟩ := hu
  obtain ⟨t', ht', c'⟩ := hv
  refine ⟨t + t', ht.add ht', fun n => ((c n).add (c' n)).congr ?_⟩
  filter_upwards [ht.play_add ht'] with i e x
  simp only [e, Pi.add_apply, Pi.sub_apply]
  abel

omit [Request] [Design] [Scene] in
private theorem curried (B : E →L[ℝ] F →L[ℝ] G) :
    IsBilinearMap ℝ (fun x y => B x y) :=
  ⟨fun x y z => congrArg (fun (p : F →L[ℝ] G) => p z) (B.isLinear.map_add x y),
    fun a x z => congrArg (fun (p : F →L[ℝ] G) => p z) (B.isLinear.map_smul a x),
    fun x => (B x).isLinear.map_add, fun a x => (B x).isLinear.map_smul a⟩

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem muted (hu : Muted r u) (hv : Taped r l v) (B : E →L[ℝ] F →L[ℝ] G) :
    Taped r l (fun x => B (u x) (v x)) := by
  obtain ⟨s, hs, c⟩ := hv
  obtain ⟨t, ht, e⟩ := Cut.muted hu hs (curried B)
  refine ⟨t, ht, fun n => ((hu.cost.bilinear (c n) B).mono (by aprice [])).congr ?_⟩
  filter_upwards [e] with i h x
  simp only [Pi.sub_apply, h, map_sub]

theorem bi (hu : Taped r low u) (hv : Taped r l v) (B : E →L[ℝ] F →L[ℝ] G) :
    Taped r l (fun x => B (u x) (v x)) := by
  have h := hu.cost
  obtain ⟨t, ht, c⟩ := hu
  obtain ⟨s, hs, c'⟩ := hv
  obtain ⟨a, ha, e⟩ := Cut.bi ht hs (curried B)
  refine ⟨a, ha, fun n => ?_⟩
  refine (((h.bilinear (c' n) B).mono (by aprice [low.scale])).add
    (((c n).bilinear hs.cost B).mono (by aprice [l.scale]))).congr ?_
  filter_upwards [e] with i h x
  simp only [Pi.sub_apply, Pi.add_apply, h, map_sub, sub_apply]
  abel

end
end Taped

theorem Muted.const (x : E) : Muted r (fun _ => x) :=
  ⟨.of_forall fun _ => rfl, fun _ => .of_forall contDiffAt_const, fun _ => .const (by aprice [])⟩

theorem Taped.map [FiniteDimensional ℝ E] (hu : Taped r l u) (L : E →L[ℝ] F) :
    Taped r l (fun x => L (u x)) := by
  let B := ContinuousLinearMap.toSpanSingleton ℝ L
  refine (Taped.muted (Muted.const (1 : ℝ)) hu B).congr fun _ _ =>
    .of_forall (.of_forall fun x => ?_)
  exact (one_smul ℝ _).symm

private theorem plat_loss {X : Type} (f g : Hy (X → ℝ)) :
    Plateau (fun x : Hy X => f x ≲[loss] g x) :=
  Plateau.bound_subpow (fun _ => h⁻¹) f g fun _ => hHuge

omit [Request] [Design] [Scene] in
private theorem plat_strict {X : Type} (f g : Hy (X → ℝ)) :
    Plateau (fun x : Hy X => f x ≺ g x) := by
  have p : Plateau (fun x : Hy X => ∀ n : ℕ, Ev (n*|f x| < |g x|)) := by plateau
  refine p.congr fun x => ⟨fun h e => ?_, fun h n => ?_⟩
  · obtain ⟨C, c⟩ := e
    obtain ⟨n, hn⟩ := exists_nat_gt C
    aprice [c, hn, h n]
  · aprice [h]

/-- Closure under high-order approximation. -/
theorem Taped.close
    (h : ∀ n : ℕ, ∃ v : Fx E, Taped r l v ∧ Cost r (ADS.h ^ n) (u - v)) :
    Taped r l u := by
  have p (n : ℕ) : Plateau
      (fun t : Hy (Tape E) => Cut r l t ∧ Cost r (ADS.h ^ n) (u - play r t)) := by
    plateau [plat_loss, plat_strict]
  obtain ⟨t, g⟩ := Plateau.diag p fun n => by
    obtain ⟨v, ⟨t, ht, c⟩, e⟩ := h n
    refine ⟨t, fun m hm => ⟨ht, ?_⟩⟩
    exact (((e.mono (by aprice [hm, hThin])).add (c m))).congr
      (.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  exact ⟨t, (g 0).1, fun n => (g n).2⟩

/-! ## Smooth substitution -/

def Acts (r : Reel) (u : Fx E) (f : E → F) : Prop :=
  ∀ ⦃q : Hy (V 4)⦄, r.At q →
    ∃ x, Near (𝓝 x) (u q) ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

theorem Muted.pair (hu : Muted r u) (hv : Muted r v) :
    Muted r (fun x => (u x, v x)) :=
  ⟨filter_all _ => fun _ => Prod.ext ((¡hu.wrap) _) ((¡hv.wrap) _),
    fun h => filter_all _ => (¡(hu.cd h)).prodMk ¡(hv.cd h),
    fun h => (hu.jet h).prodMk (hv.jet h)⟩

theorem Muted.post {f : E → F} (hu : Muted r u) (hf : Acts r u f) :
    Muted r (f ∘ u) := by
  refine ⟨hu.wrap.mono (fun e x => congrArg f (e x)), fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, n, c⟩ := hf h
    filter_upwards [n.ev c, hu.cd h] with i f g using f.comp _ g
  · obtain ⟨x, n, c⟩ := hf h
    exact TiltAt.unit_iff.mp ((TiltAt.unit_iff.mpr (hu.jet h)).post_smooth
      c.self_of_nhds n)

private theorem Acts.sec {f : E → F} (hf : Acts r u f) :
    Acts r (fun x => (u x, u x)) (chord f) := by
  intro q hq
  obtain ⟨x, n, c⟩ := hf hq
  obtain ⟨δ, d, p⟩ := Metric.eventually_nhds_iff.mp c
  refine ⟨_, n.prodMk n, ?_⟩
  refine Metric.eventually_nhds_iff.mpr ⟨δ, d, ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨ha, hb⟩ := max_lt_iff.mp (show max (dist a x) (dist b x) < δ from h)
  refine contDiffAt_chord (fun z hz => ?_) (by simp)
  simpa using (p ((convex_ball x δ).segment_subset ha hb hz))

section
variable [FiniteDimensional ℝ E]

theorem Taped.near (hd : Taped r low (u'-u)) {x : E} (hq : r.At q)
    (n : Near (𝓝 x) (u q)) : Near (𝓝 x) (u' q) := by
  have d : Near (𝓝 (0 : E)) (u' q - u q) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [dist_zero_right]
    change Ev (‖(u'-u) q‖ < ε)
    have b : ‖(u'-u) q‖ ≲[loss] h ^ 2 := (hd.cost hq).val
    aprice [b, hThin, hε]
  simpa using d.add n

theorem Muted.promote (hu : Muted r u) (hd : Taped r low (u'-u)) : Cost r 1 u' :=
  ((hd.cost.mono low.scale.2).add hu.cost).congr
    (.of_forall fun _ => (sub_add_cancel _ _).symm)

variable [FiniteDimensional ℝ F]

private theorem secant {f : E → F} (hu : Muted r u) (hf : Acts r u f)
    (hd : Taped r low (u'-u)) (hq : r.At q) :
    Ev (∀ᶠ x in 𝓝 q, chord f (u' x, u x) (u' x - u x) = f (u' x) - f (u x)) := by
  obtain ⟨x, n, c⟩ := hf hq
  have t := (hd.near hq n).prodMk n
  have p : ∀ z ∈ segment ℝ x x, ContDiffAt ℝ 1 f z := by
    simpa using c.self_of_nhds.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  filter_upwards [t.ev (eventually_eventually_nhds.mpr (eventually_chord_apply_sub p)),
    (hu.promote hd hq).cd 0, hu.cd hq] with i e s t
  exact (s.continuousAt.prodMk_nhds t.continuousAt).eventually e

private theorem smoothApprox {f : E → F}
    (hu : Muted r u) (hf : Acts r u f) (hd : Taped r low (u'-u)) (n : ℕ) :
    ∃ v : Fx F, Taped r low v ∧ Cost r (h ^ n) (f ∘ u' - f ∘ u - v) := by
  induction n generalizing E F with
  | zero =>
    refine ⟨0, .zero, ?_⟩
    simp only [pow_zero, sub_zero]
    intro q hq
    obtain ⟨x, n, c⟩ := hf hq
    exact ((hu.promote hd hq).post_smooth c.self_of_nhds (hd.near hq n)).sub
      ((hu.post hf).cost hq)
  | succ n ih =>

    have p : Taped r low ((fun x => (u' x, u x)) - (fun x => (u x, u x))) :=
      (hd.map (ContinuousLinearMap.inl ℝ E E)).congr
        fun _ _ => .of_forall (.of_forall fun _ => Prod.ext rfl (sub_self _))
    obtain ⟨v, t, c⟩ := ih (hu.pair hu) hf.sec p
    let B := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
    refine ⟨_, (Taped.muted ((hu.pair hu).post hf.sec) hd B).add (t.bi hd B), ?_⟩
    intro q hq
    have d : h ^ n * low.max ≲[loss] h ^ (n + 1) := by
      simp only [Level.max]
      aprice [hThin]
    refine (((c.bilinear hd.cost B).mono d) hq).congr ?_
    filter_upwards [secant hu hf hd hq] with i e
    filter_upwards [e] with x e
    simp only [B, Pi.sub_apply, Pi.add_apply, Function.comp_apply,
      ContinuousLinearMap.id_apply, sub_apply, e]
    abel

theorem Taped.post {f : E → F} (hu : Muted r u) (hf : Acts r u f)
    (hd : Taped r low (u'-u)) : Taped r low (f ∘ u' - f ∘ u) :=
  Taped.close (smoothApprox hu hf hd)

end

/-! ## Differentiation -/

omit [Request] [Design] [Scene] in
theorem Wrap.partial {f : V 4 → E} (hf : Wrap f) (i : Fin 4) :
    Wrap (pd i f) := by
  let z := vec4 0 (2 * Real.pi) 0 0
  have shift (x : V 4) : Ax.shiftZ (2 * Real.pi) x = x + z := by
    apply ext4 <;> simp [z, Ax.shiftZ]
  have e : (fun x => f (x + z)) = f := funext fun x => by rw [← shift, hf]
  intro q
  unfold pd
  rw [shift, ← fderiv_comp_add_right, e]

section
variable (r : Reel) [UIdx]

def freq (i : Fin 4) (k : Charge) : ℝ :=
  pd i (fun x => wave r x k) 0

theorem freq_zero (i : Fin 4) : freq r i 0 = 0 := by
  simp only [freq, map_zero, pd_const]

theorem freq_neg (i : Fin 4) (k : Charge) : freq r i (-k) = -freq r i k := by
  simp only [freq, map_neg]
  exact pd_neg

theorem pd_wave (i : Fin 4) (k : Charge) (x : V 4) :
    pd i (fun x => wave r x k) x = freq r i k := by
  have e : (fun y => wave r (y + x) k) = (fun y => wave r y k - (wave r 0 k - wave r x k)) := by
    funext y
    simp only [wave, AddMonoidHom.coe_mk, ZeroHom.coe_mk, angle, ←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [psi, Pi.add_apply, Pi.zero_apply]
    ring
  have h := congrArg (fun f => pd i f 0) e
  rw [pd_sub_const, pd, fderiv_comp_add_right (f := fun y => wave r y k), zero_add] at h
  exact h

theorem smooth_wave (k : Charge) : ContDiff ℝ ∞ (fun x => wave r x k) := by
  simp only [wave, AddMonoidHom.coe_mk, ZeroHom.coe_mk, angle, psi]
  fun_prop

def diff (i : Fin 4) (t : Tape E) : Tape E := fun k x =>
  pd i (t k) x + freq r i k • Tube.rotC (t k x)

theorem diff_zero (i : Fin 4) {t : Tape E} {k : Charge} (z : t k = 0) : diff r i t k = 0 := by
  funext x
  rw [diff, z, Pi.zero_apply, show pd i (0 : V 4 → Tube.CX E) x = 0 from pd_const _,
    Tube.rotC_lin.map_zero, smul_zero, add_zero]

end

theorem freq_bound (hk : Ev (k ∈ r.list)) (i : Fin 4) :
    freq r i k ≲[loss] (h ^ 2)⁻¹ := by
  have b := ((phase hk 0).pd i).val
  simp only [pd_sub_const, pd_wave, one_mul, crash] at b
  aprice [b]

theorem fee_gain (hq : r.At q) (k : Hy Charge) :
    (width q)⁻¹ * fee low q k ≲[loss] fee high q k ∧
    (Ev (k ≠ 0) → (h ^ 2)⁻¹ * fee low q k ≲[loss] fee high q k) := by
  by_cases z : Ev (k = 0)
  · have : Ev (fee low q k = h ^ 2 ∧ fee high q k = h ^ 2 / width q) :=
      z.mono fun e => by simp [fee, e, Level.soft]
    exact ⟨by aprice [this], fun d => (ev_not.mp d z).elim⟩
  · have : Ev (fee low q k = fee high q k * h ^ 2) :=
      (ev_not.mpr z).mono fun e => by simp [fee, e, Level.max]
    exact ⟨by aprice [this, hq.widths, hThin], fun _ => by aprice [this]⟩

namespace Cut
variable [FiniteDimensional ℝ E]

theorem diff_digit (ht : Cut r low t) (i : Fin 4) (hq : r.At q)
    (hk : Ev (k ∈ r.list)) : Digit high q k (diff r i t k) := by
  have d := ht.digit k hq
  let I := (Tube.rotC_lin (E := E)).tubeCL
  have b := freq_bound hk i
  refine ⟨d.cd.mono (fun c =>
    (c.pd i (by simp)).add ((contDiffAt_const (c := freq r i k)).smul (I.contDiff.comp_contDiffAt _ c))), ?_, ?_⟩
  · refine ((d.tilt.pd i).mono ?_).add (((d.tilt.map I).const_smul (c := freq r i k) (.refl _)).mono ?_)

    · aprice [(fee_gain hq k).1, hq.slope_cost i]
    · by_cases z : Ev (k = 0)
      · have : Ev (freq r i k = 0) := z.mono fun e => by rw [e, freq_zero]
        aprice [this]
      · aprice [b, (fee_gain hq k).2 (ev_not.mpr z)]
  · intro z f n
    have g := d.rapid z f (n + 2)
    refine ((g.pd i).mono ?_).add (((g.map I).const_smul b).mono ?_)
    · have a := hq.cost_crash i
      unfold crash at a
      aprice [a]
    · aprice []

theorem diff_cut (ht : Cut r low t) (i : Fin 4) :
    Cut r high (diff r i t) := by
  have a : Range r (diff r i t) :=
    .of_vanish fun _ h => (ht.range.vanish h).mono (diff_zero r i)
  refine ⟨a, ?_, ?_, fun k hq => ?_⟩
  · let L : Tube.CX E ≃L[ℝ] Tube.CX E :=
      (LinearEquiv.ofInvolutive (Tube.conjC_lin.mk' _) Tube.conjC_conj).toContinuousLinearEquiv
    filter_upwards [ht.real] with j g k q
    have e : pd i (t (-k)) q = Tube.conjC (pd i (t k) q) := by
      rw [show t (-k) = L ∘ t k from (funext (g k)).symm, pd, L.comp_fderiv]
      rfl
    rw [diff, diff, e, Tube.conjC_lin.map_add, Tube.conjC_lin.map_smul, Tube.conjC_rot, g,
      freq_neg, neg_smul, smul_neg]
  · filter_upwards [ht.wrap] with j g k q
    rw [diff, diff, g, (g k).partial i]

  · by_cases z : r.Small k
    · exact ht.diff_digit i hq z.mem
    exact Digit.zero.congr ((a.vanish z).mono fun e => .of_forall (congrFun e))

end Cut

section
variable [FiniteDimensional ℝ E]

private theorem play_diff [UIdx] {t : Tape E} (i : Fin 4) {x : V 4}
    (ht : Function.support t ⊆ r.list) (hd : Function.support (diff r i t) ⊆ r.list)
    (c : ∀ k ∈ r.list, DifferentiableAt ℝ (t k) x) :
    pd i (play r t) x = play r (diff r i t) x := by
  let f := fun k y => Tube.spinC (wave r y k) (t k y)
  have e : play r t = ∑ k ∈ r.list, (fun y => (f k y).1) :=
    funext fun y => by rw [Finset.sum_apply]; exact play_list ht y
  have w (k) := (smooth_wave r k).contDiffAt (x := x)
  have df (k) (h : k ∈ r.list) : DifferentiableAt ℝ (f k) x :=
    (((Tube.scaleC_bi (E := E)).toContinuousBilinearMap.contDiff.comp_contDiffAt _
      (Tube.cd_unitC.comp_contDiffAt _ (w k))).differentiableAt (by simp)).clm_apply (c k h)
  rw [play_list hd, e, pd_sum (fun k h => (df k h).fst)]
  refine Finset.sum_congr rfl fun k h => ?_
  rw [pd_fst (df k h)]
  unfold f
  rw [Tube.pd_spinC ((w k).differentiableAt (by simp)) (c k h), pd_wave, diff]

theorem Taped.partial (hu : Taped r low u) (i : Fin 4) :
    Taped r high (pd i u) := by
  have h := hu.cost
  obtain ⟨t, ht, z⟩ := hu
  have hd := ht.diff_cut i
  refine ⟨_, hd, fun n q hq => ?_⟩
  refine ((((z (n + 2) hq).pd i).mono (by unfold crash; aprice []))).congr ?_
  have c : Ev (∀ k, ContDiffAt ℝ 1 (t k) q) :=
    ev_forall.mpr fun k => (ht.digit k hq).cd.mono fun c => c.of_le (by simp)
  filter_upwards [ht.range.subset, hd.range.subset, c, (h hq).cd 1, (ht.cost hq).cd 1] with m a b c d e
  have ci : ∀ᶠ x in 𝓝 q, ∀ k ∈ r.list, DifferentiableAt ℝ (t k) x :=
    r.list.finite_toSet.eventually_all.mpr fun k _ =>
      ((c k).eventually (by simp)).mono fun _ g => g.differentiableAt (by simp)
  filter_upwards [ci, d.eventually (by simp), e.eventually (by simp)] with x c d e
  rw [pd_sub (d.differentiableAt (by simp)) (e.differentiableAt (by simp)),
    play_diff i a b c]
  rfl

end

theorem Muted.partial (hu : Muted r u) (i : Fin 4) :
    Muted r (pd i u) :=
  ⟨hu.wrap.mono fun e => e.partial i,
    fun h => (hu.cd h).mono fun c => c.pd i (by simp),
    fun h => (hu.jet h).pd i⟩

theorem Taped.high (hu : Taped r low u) : Taped r high u := by
  obtain ⟨t, ht, e⟩ := hu
  refine ⟨t, ⟨ht.range, ht.real, ht.wrap, ?_⟩, e⟩
  intro q k hq
  have g := ht.digit k hq
  exact ⟨g.cd, g.tilt.mono (by aprice [(fee_gain hq k).1, hq.widths, hThin]), g.rapid⟩

theorem Taped.sum {I : Type} (s : Finset I) (f : Hy (I → V 4 → E))
    (hf : ∀ i, Taped r l (f i)) : Taped r l (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/-! ## Away estimates -/

theorem crash_rapid
    (d : ∀ n : ℕ, TiltAt loss (h ^ n) crash u q) (n : ℕ) :
    AllJetAt loss (h ^ n) u q := by
  intro k
  exact ((d (n + 2 * k)).jet (q := crash 0) (fun _ => .refl _) (crash_one _) k).mono
    (by unfold crash; simp only [pow_add, pow_mul, inv_pow]; aprice [])

theorem Digit.hard (g : Digit l q k u) (hq : r.At q) (hk : Ev (k ≠ 0))
    (hw : ¬ width q ≲[loss] h) (n : ℕ) : AllJetAt loss (h ^ n) u q :=
  crash_rapid (fun n => (g.rapid hk hw n).mono_rate hq.cost_crash) n

theorem Taped.away [FiniteDimensional ℝ E] (hu : Taped r l u)
    (hq : r.At q) (hw : ¬ width q ≲[loss] h) :
    TiltAt loss (l.soft q) (slope q) u q := by
  have pay := (hq.soft l).1
  have rate := fun i => (hq.slope_cost i).1
  obtain ⟨t, ht, e⟩ := hu
  have read (k : Hy Charge) (hk : Ev (k ∈ r.list)) :
      TiltAt loss (l.soft q) (slope q)
        (fun x => (Tube.spinC (wave r x k) (t k x)).1) q := by
    have g := ht.digit k hq
    by_cases z : Ev (k = 0)
    · have : Ev (fee l q k = l.soft q) := z.mono fun e => by simp [fee, e]
      exact (g.tilt.fst.mono (by aprice [this])).congr
        (z.mono fun e => .of_forall fun _ => by simp only [e, map_zero, Tube.spinC_zero])

    · refine (TiltAt.of_all (crash_rapid (fun n => ?_) 2) rate).mono pay
      exact (tilt_spin (phase hk q)
        ((g.rapid (ev_not.mpr z) hw n).mono_rate hq.cost_crash)).fst
  have err := (TiltAt.of_all (crash_rapid (fun n => e n hq) 2) rate).mono pay
  refine (err.add (tilt_sum (f := fun k x => (Tube.spinC (wave r x k) (t k x)).1)
    r.count slope_ne read)).congr ?_
  filter_upwards [ht.range.subset] with i p
  exact .of_forall fun x => by simp only [← play_list p, Pi.sub_apply, sub_add_cancel]

/-! ## Loading the tape -/

theorem Taped.play {t : Hy (Tape E)} (ht : Cut r l t) : Taped r l (play r t) :=
  ⟨t, ht, fun _ _ _ =>
    (TiltAt.zero crash_ne).congr (.of_forall (.of_forall fun _ => sub_self _))⟩

theorem Taped.shift (hu : Taped r l u)
    (e : ∀ q : Hy (V 4), r.At q → ∀ n : ℕ, AllJetAt loss (h ^ n) (u'-u) q) :
    Taped r l u' := by
  obtain ⟨t, ht, g⟩ := hu
  exact ⟨t, ht, fun n q h =>
    ((TiltAt.of_all (e q h n) crash_one).add (g n h)).congr
      (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))⟩

theorem fee_neg (l : Level) [UIdx] (q : V 4) (k : Charge) :
    fee l q (-k) = fee l q k := by
  simp [fee, Mixed]

theorem Taped.ofPlay [FiniteDimensional ℝ E]
    (range : Range r t) (wrap : Ev (∀ k, Wrap (t k)))
    (digit : ∀ ⦃q : Hy (V 4)⦄ (k : Hy Charge), r.At q → Digit l q k (t k)) :
    Taped r l (Peel.play r t) := by
  let s : Hy (Tape E) := fun k x => Tube.conjC (t (-k) x)
  have sr : Range r s := by
    refine .of_vanish fun k h => ?_
    have : ¬r.Small (-k) := by simpa only [Reel.Small, norm_neg] using h
    exact (range.vanish this).mono fun e => by
      funext x; dsimp [s]; rw [e]; exact Tube.conjC_lin.map_zero

  have c : Cut r l (t + s) := by
    refine ⟨.of_vanish fun k h => ?_, ?_, ?_, fun k hq => ?_⟩
    · filter_upwards [range.vanish h, sr.vanish h] with i e f
      rw [Pi.add_apply, e, f, zero_add]
    · refine .of_forall fun k x => ?_
      simp only [Pi.add_apply, s, Tube.conjC_lin.map_add, Tube.conjC_conj, neg_neg]
      exact add_comm ..
    · exact wrap.mono fun e k q => congrArg₂ (·+·) (e k q) (congrArg Tube.conjC (e (-k) q))
    · refine (digit k hq).add ?_
      have d := (digit (-k) hq).map Tube.conjC_lin.tubeCL
      exact ⟨d.cd, d.tilt.mono (by simp only [fee_neg]; exact .refl _),
        fun h => d.rapid (h.mono neg_ne_zero.mpr)⟩
  refine ((Taped.play c).map ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E)).congr fun _ _ => ?_
  filter_upwards [range.subset, sr.subset] with i g h
  refine .of_forall fun x => ?_
  have e : Peel.play r (t + s) x = Peel.play r t x + Peel.play r s x :=
    Tube.sing_add _ ((Finset.finite_toSet _).subset (cell_subset g x))
      ((Finset.finite_toSet _).subset (cell_subset h x))
  have f : Peel.play r s x = Peel.play r t x := by
    unfold Peel.play Tube.sing
    rw [← finsum_comp_equiv (Equiv.neg Charge)]
    apply finsum_congr
    intro k
    change (Tube.spinC (wave r x (-k)) (Tube.conjC (t (- -k) x))).1 = _
    rw [map_neg, neg_neg, ← Tube.conjC_spin]
    rfl
  beta_reduce
  rw [e, f]
  rw [←two_smul ℝ]
  exact (inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) _).symm

namespace Load

omit [Request] [Design] [Scene] in
theorem belt_nhds {a : ℝ} {q : V 4} (h : Belt a q) : ∀ᶠ x in 𝓝 q, Belt a x :=
  ((isOpen_lt (by fun_prop : Continuous (fun q : V 4 => |q 0 - q 2|)) continuous_const).inter
    (isOpen_lt (by unfold normalGap; fun_prop : Continuous normalGap)
      continuous_const)).mem_nhds h

open Classical in
private def trim (a : ℝ) (f : V 4 → E) (q : V 4) : E :=
  if Belt a q then f q else 0

omit [Request] [Design] [Scene] [NormedSpace ℝ E] in
private theorem trim_wrap {a : ℝ} {f : V 4 → E}
    (hf : ∀ q, Belt a q → f (Ax.shiftZ (2 * Real.pi) q) = f q) : Wrap (trim a f) := by
  intro q
  classical
  unfold trim
  change (if Belt a q then _ else _) = _
  split
  · exact hf _ ‹_›
  · rfl

variable {radius : ℝ} {w : Hy Bands}
variable (amp : Amplitudes radius r.w w)
variable (inset : ∀ ⦃q : Hy (V 4)⦄, r.At q → Ev (Belt radius q))
include amp inset

private theorem soft : Taped r low w.soft := by
  classical
  let f : Hy (V 4 → Tube.CX (Mat 4 4)) :=
    fun q => Tube.embedC (trim radius w.soft q)
  let t : Hy (Tape (Mat 4 4)) := fun k => if k = 0 then f else 0
  have a : Range r t := by
    intro k e
    have : Ev (‖k‖ = 0) := by
      filter_upwards [e] with i e
      rw [norm_eq_zero]
      by_contra z
      exact e (ite_eq_right z)
    aprice [this, r.tune.many]
  have b : Ev (∀ k, Wrap (t k)) := by
    filter_upwards [amp.regular] with i g k
    dsimp [t]
    split
    · exact fun q => congrArg Tube.embedC (trim_wrap g.soft_per q)
    · exact fun _ => rfl
  have d {q : Hy (V 4)} (k : Hy Charge) (hq : r.At q) : Digit low q k (t k) := by
    by_cases z : Ev (k = 0)
    · have u := inset hq
      have hz : Ev (fee low q k = h ^ 2) := z.mono fun e => by simp [e, fee, Level.soft]
      have g : Digit low q k w.soft :=
        ⟨filter_all _ => (¡amp.regular).soft_cd q ¡u,
          (amp.soft q u).mono (by aprice [hz]), fun e => (ev_not.mp e z).elim⟩
      refine (g.map Tube.embedC_lin.tubeCL).congr ?_
      filter_upwards [z, u] with i z u
      filter_upwards [belt_nhds u] with x p
      simp only [t, ite_eq_left z, f, trim, ite_eq_left p]
      rfl
    · exact Digit.zero.congr ((ev_not.mpr z).mono fun n => .of_forall (congrFun (ite_eq_right n)))
  refine (Taped.ofPlay a b @d).congr fun q hq => ?_

  filter_upwards [inset hq] with i u
  filter_upwards [belt_nhds u] with x p
  rw [play, Tube.sing, finsum_eq_single _ (0 : Charge)]
  · simp [t, f, trim, p, Tube.realMod, Tube.embedC]
  · intro k hk
    simp [t, hk, Tube.realMod]

private theorem amp_digit (hq : r.At q) (k : Hy Charge) : Digit low q k (w.amp k) := by
  have u := inset hq
  have d (hw : ¬ width q ≲[loss] h) (n : ℕ) :=
    TiltAt.of_all (amp.rapid k q u
      (by unfold width at hw; aprice [hw]) n) fun i => (hq.slope_cost i).1
  refine ⟨filter_all _ => (¡amp.regular).amp_cd k q ¡u, ?_, fun _ => d⟩
  by_cases hw : width q ≲[loss] h
  · have e (i) : rate h i ≲[loss] slope q i := by
      by_cases z : i < 2 <;> simp only [slope, rate, z, ↓reduceIte] <;>
        aprice [hq.widths, hThin, hw]
    by_cases z : Ev (Mixed k)
    · have : Ev (fee low q k = h ^ 2 ∨ fee low q k = h * h ^ 2) :=
        .of_forall (by intro; unfold fee; split_ifs <;> simp [Level.soft, Level.max])
      exact ((amp.mixed k q z u).mono_rate e).mono (by aprice [this, hThin])
    · have : Ev (fee low q k = h ^ 2) :=
        (ev_not.mpr z).mono fun n => by simp [fee, n, Level.soft, Level.max]
      exact ((amp.hard k q u).mono_rate e).mono (by aprice [this])
  · exact (d hw 4).mono (hq.floor _ _)

private theorem oscillations : Taped r low (hard r.spin r.w w) := by
  let L : (Fin 4 → Fin 4 → ℂ) → Tube.CX (Mat 4 4) :=
    fun m => (Matrix.of fun i j => (m i j).re, Matrix.of fun i j => (m i j).im)
  have lin : IsLinearMap ℝ L := by
    constructor <;> intros <;> apply Prod.ext <;> ext <;> simp [L]
  let t : Hy (Tape (Mat 4 4)) := fun k => L ∘ trim radius (w.amp k)
  have z : Range r w.amp := amp.range
  have a : Range r t := by
    refine .of_vanish fun k h => ?_
    filter_upwards [z.vanish h] with i e
    funext x
    simp [t, e, trim, lin.map_zero]
  have b : Ev (∀ k, Wrap (t k)) :=
    amp.regular.mono fun g k x => congrArg L (trim_wrap (g.amp_per k) x)
  have d ⦃q : Hy (V 4)⦄ (k : Hy Charge) (hq : r.At q) : Digit low q k (t k) := by
    refine ((amp_digit amp inset hq k).map lin.tubeCL).congr ?_
    filter_upwards [inset hq] with i u
    filter_upwards [belt_nhds u] with x p
    simp only [t, Function.comp_apply, trim, ite_eq_left p]
    rfl
  refine (Taped.ofPlay a b d).congr fun q hq => ?_
  filter_upwards [a.subset, z.subset, inset hq] with i ht hz u
  filter_upwards [belt_nhds u] with x p
  rw [play_list ht]
  ext i j
  rw [hard, Matrix.of_apply, finsum_eq_sum_of_support_subset _ (s := r.list)]

  · rw [Complex.re_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Tube.spinC_fst, mul_comm Complex.I, Complex.mul_re]
    simp [Tube.realMod, wave, t, L, trim, p]
  · intro k h
    exact hz fun e => h (by simp [e])

theorem taped : Taped r low (w.soft + hard r.spin r.w w) :=
  (soft amp inset).add (oscillations amp inset)

end Load

def Reel.narrow (r : Reel) (s : Hy (Set (V 4))) : Reel :=
  { r with set := r.set ∩ s
           cap := fun q h => r.cap q (h.mono fun e => e.1) }

theorem Taped.narrow (h : Taped r l u) (s : Hy (Set (V 4))) : Taped (r.narrow s) l u := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ⟨ht.range, ht.real, ht.wrap,
    fun k h => ht.digit k (h.mono fun g => g.1)⟩,
    fun n _ h => e n (h.mono fun g => g.1)⟩

/-- Repackage the exterior-expansion hypothesis as a metric tape. -/
structure OnRing (r : Reel) (k : Hy KCore) (actual : Hy Chamber.Field) : Prop where
  speeds : Speeds k.g r.spin
  belt (q : Hy (V 4)) : Ev (|q 0 - q 2| < 2) → normalGap q ≺ 1 → r.At q
  metric : Taped r low ((actual - k.g) ∘ Ax.polar)

theorem onRing {k : Hy KCore} {actual : Hy Chamber.Field}
    (h : RingGood k actual) : ∃ r : Reel, OnRing r k actual := by
  obtain ⟨spin, sp, R, w, a, p, t, g, e⟩ := h
  let r : Reel :=
    { spin := spin
      w := w
      set := {q | Belt R q}
      lim := fun b => by aprice [sp.error b, hThin]
      tune := t
      cap := fun q h =>
        have nn : Ev (0 ≤ normalGap q ∧ normalGap q < R) :=
          h.mono fun e => ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), e.2⟩
        by aprice [nn] }
  refine ⟨r, sp, fun q t x => ?_, (Load.taped (r := r) g (fun _ h => h)).shift e⟩
  have : Ev (normalGap q < R) := by aprice [p, x]
  exact filter_all _ => ⟨¡t, ¡this⟩

end

open scoped PolyFamily VRing

open _root_.Set _root_.Filter _root_.Matrix Ultra CEFE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## A utility to track prices under polynomial operations

We specialize the CEFE grading calculus once, to control differences
in tilted estimates, e.g. for splitting and unsplitting the fields.
-/

section Price
open PolyFamily

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Preserves membership in coefficient algebras. -/
def Graded (f : E → F) : Prop :=
  ∀ {X : Type} (T : Test X) (g : X → E), Good T .k g → Good T .k (fun x => f (g x))

variable {b : Budget} {a : Hy ℝ} {r q : Hy (V 4)}

private theorem from_scalars [FiniteDimensional ℝ F]
    {u : Fx F} (hn : Ev (∀ i, r i ≠ 0))
    (h : ∀ L : F →ₗ[ℝ] ℝ, TiltAt b a r (fun y => L (u y)) q) :
    TiltAt b a r u q := by
  let B := Module.finBasis ℝ F
  refine (TiltAt.sum (s := Finset.univ) hn (fun i _ =>
    (h (B.coord i)).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (B i)))).congr ?_
  exact .of_forall (.of_forall fun y => (B.sum_repr (u y)).symm)

private theorem Graded.price [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F}
    (hf : Graded f) {u v : Fx E}
    (hu : TiltAt b 1 r u q) (hv : TiltAt b 1 r v q)
    (hd : TiltAt b a r (fun y => u y - v y) q) :
    TiltAt b 1 r (fun y => f (u y)) q ∧
    TiltAt b a r (fun y => f (u y) - f (v y)) q := by
  let P (z : E → ℝ) :=
    TiltAt b 1 r (fun y => z (u y)) q ∧ TiltAt b 1 r (fun y => z (v y)) q ∧
    TiltAt b a r (fun y => z (u y) - z (v y)) q
  have cst (c : ℝ) : P (fun _ => c) :=
    ⟨.const hu.nz (.const _), .const hu.nz (.const _),
      (TiltAt.zero hu.nz).congr (.of_forall (.of_forall fun _ => sub_self _))⟩
  have mul {z w} (h : P z) (g : P w) : P (z * w) := by
    refine ⟨by simpa using h.1.mul g.1, by simpa using h.2.1.mul g.2.1, ?_⟩
    have e := h.1.mul g.2.2
    have e' := h.2.2.mul g.2.1
    simp only [one_mul] at e
    simp only [mul_one] at e'
    exact (e.add e').congr (.of_forall (.of_forall fun y => by simp only [Pi.mul_apply]; ring))
  let T : Test E := {
    coeff := {
      carrier := {z | P z}
      zero_mem' := cst 0
      add_mem' := fun h g => ⟨h.1.add g.1, h.2.1.add g.2.1, (h.2.2.add g.2.2).congr
        (.of_forall (.of_forall fun _ => add_sub_add_comm ..))⟩
      smul_mem' := fun c _ h => mul (z := fun _ => c) (cst c) h }
    high := ⊤
    allows z := ∃ c, z = fun _ => c
    const := cst
    mul := mul
    act := fun _ _ => trivial
    allows_const := fun _ => ⟨_, rfl⟩
    inv := by rintro _ _ ⟨_, rfl⟩; exact cst _ }
  have gid : Good T .k id := fun L =>
    ⟨hu.map L.toContinuousLinearMap, hv.map L.toContinuousLinearMap,
     (hd.map L.toContinuousLinearMap).congr
      (.of_forall (.of_forall fun _ => (L.map_sub ..).symm))⟩
  exact ⟨from_scalars hu.nz (fun L => (hf T id gid L).1), from_scalars hu.nz fun L =>
    (hf T id gid L).2.2.congr (.of_forall (.of_forall fun _ => L.map_sub ..))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F} {u v : Fx E}

theorem Graded.tilt (hf : Graded f) (hu : TiltAt b 1 r u q) :
    TiltAt b 1 r (fun y => f (u y)) q :=
  (hf.price hu hu (hu.sub hu)).1

theorem Graded.diff (hf : Graded f) (hu : TiltAt b 1 r u q)
    (hv : TiltAt b 1 r v q) (hd : TiltAt b a r (fun y => u y - v y) q) :
    TiltAt b a r (fun y => f (u y) - f (v y)) q :=
  (hf.price hu hv hd).2

end Price

/-! ## Splitting according to connection difference -/

section Real

def gamma (u : Raw) : Frm LorAlg := fun i => (u.A i).γ

def dSpin (u v : V 4 → Raw) (x : V 4) : Frm LorAlg :=
  gamma (u x - v x)

def prep (u v : V 4 → Raw) (x : V 4) : Split :=
  (u x).split (dSpin u v x) (d₁ (parts (dSpin u v) x))

def offset (u v : V 4 → Raw) (x : V 4) : Split :=
  prep u v x - (v x).toSplit

variable {u v : V 4 → Raw} {x : V 4}

theorem gamma_lin : IsLinearMap ℝ gamma := by poly_fam

theorem split_zero (a : Raw) :
    a.split 0 (d₁ 0) = a.toSplit := by vring

theorem prep_self (u : V 4 → Raw) (x) : prep u u x = (u x).toSplit := by
  rw [prep, show dSpin u u = fun _ => 0 from funext fun y => by
    rw [dSpin, sub_self, gamma_lin.map_zero]]
  convert split_zero _
  funext i; simp [parts, pd]

theorem prep_congr {w z} (h : u =ᶠ[𝓝 x] w) (g : v =ᶠ[𝓝 x] z) :
    prep u v x = prep w z x := by
  have e : dSpin u v =ᶠ[𝓝 x] dSpin w z := (h.sub g).fun_comp gamma
  rw [prep, prep, h.eq_of_nhds, e.eq_of_nhds,
    show parts (dSpin u v) x = parts (dSpin w z) x from funext fun _ => e.pd_eq]

private def assemble (p : Raw × Frm LorAlg × Frm (Frm LorAlg)) : Split :=
  p.1.split p.2.1 (d₁ p.2.2)

private theorem cd_assemble : ContDiff ℝ ∞ assemble := by poly_fam
private theorem graded_assemble : Graded assemble := by
  intro X T g hg; poly_fam; exact hg

theorem prep_family {P : Type} {l : Filter P} {a b : P → V 4 → Raw}
    (hu : TendsCAt ∞ l a u x) (hv : TendsCAt ∞ l b v x) :
    TendsCAt ∞ l (fun p => prep (a p) (b p)) (prep u v) x := by
  have d : TendsCAt ∞ l (fun p => dSpin (a p) (b p)) (dSpin u v) x :=
    (hu.sub hv).post (gamma_lin.mk' gamma).toContinuousLinearMap.contDiff.contDiffAt
  exact (hu.prodMk (d.prodMk (TendsCAt.pi (fun _ =>
    (d.fderiv_right (by simp)).clm_apply tendsCAt_fixed)))).post cd_assemble.contDiffAt

theorem prep_cd (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (prep u v) x :=
  (prep_family (l := pure ()) hu.tendsCAt hv.tendsCAt).contDiffAt

theorem prep_raw (h : ContDiffAt ℝ ∞ (prep u v) x) :
    raw (prep u v) x = u x := by
  rw [raw, splitD_da (h.differentiableAt (by decide))]
  exact Raw.split_raw ..

theorem prep_unsplit [DivAPI] (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (prep u v) y) :
    toUnsplit (prep u v x).a (resAt (prep u v) x 0) = unsplitAt u x 0 := by
  have g := h.self_of_nhds
  rw [← DivAPI.unsplit_raw (g.of_le (by decide))
    (g.snd.snd.snd.of_le (by decide))]
  exact unsplitAt_congr (h.mono fun _ => prep_raw) 0

theorem prep_res [DivAPI] {κ}
    (hu : ∀ᶠ y in 𝓝 x, TrueAt κ u y)
    (hv : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) :
    resAt (prep u v) x 0 = 0 := by
  have ce : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (prep u v) y :=
    (hu.and hv).mono fun _ hy => prep_cd hy.1.cd hy.2
  rw [← toUnsplit_eq_zero (prep u v x).a, prep_unsplit ce, hu.self_of_nhds.exact.eqn]

end Real

/-! ## Prices for splitting -/

section Price
variable {b : Budget} {a t : Hy ℝ} {x : Hy (V 4)} {u v : Fx Raw}

theorem offset_tilt (ht : 1 ≲[b] t) (hs : a * t ≲[b] 1)
    (hv : TiltAt b 1 (fun _ => t) v x)
    (hu : TiltAt b a (fun _ => t) (u - v) x) :
    TiltAt b (a * t) (fun _ => t) (offset u v) x := by
  let I : Fx (Raw × Frm LorAlg × Frm (Frm LorAlg)) :=
    fun y => (u y, dSpin u v y, parts (dSpin u v) y)
  let I' : Fx (Raw × Frm LorAlg × Frm (Frm LorAlg)) :=
    fun y => (v y, 0, 0)
  have i' : TiltAt b 1 (fun _ => t) I' x :=
    hv.prodMk (.zero hv.nz)
  have d : TiltAt b a (fun _ => t) (dSpin u v) x :=
    hu.map (gamma_lin.mk' gamma).toContinuousLinearMap
  have ht' : a ≲[b] a * t := by aprice [ht]
  have id : TiltAt b (a * t) (fun _ => t) (I - I') x :=
    ((hu.mono ht').prodMk ((d.mono ht').prodMk
      (TiltAt.pi d.nz (fun i => d.pd i)))).congr (.of_forall (.of_forall fun y =>
        Prod.ext rfl (sub_zero _)))
  have i : TiltAt b 1 (fun _ => t) I x :=
    ((id.mono hs).add i').congr (.of_forall (.of_forall fun y => (sub_add_cancel ..).symm))
  exact (graded_assemble.diff i i' id).congr (.of_forall (.of_forall fun y => by
    rw [offset, ← split_zero]; rfl))

theorem promote_lin : IsLinearMap ℝ Raw.toSplit := by poly_fam

private def unpack (p : Split × Frm (Frm LorAlg)) : Raw :=
  p.1.raw (d₁ p.2)

private theorem graded_unpack : Graded unpack := by
  intro X T g hg; poly_fam; exact hg

theorem tilt_of_offset (ht : 1 ≲[b] t) (hs : a * t ≲[b] 1)
    (hv : TiltAt b 1 (fun _ => t) v x)
    (ho : TiltAt b a (fun _ => t) (offset u v) x) :
    TiltAt b (a * t) (fun _ => t) (u - v) x := by
  let I : Fx (Split × Frm (Frm LorAlg)) :=
    fun y => (prep u v y, parts (dSpin u v) y)
  let I' : Fx (Split × Frm (Frm LorAlg)) :=
    fun y => ((v y).toSplit, 0)
  have i' : TiltAt b 1 (fun _ => t) I' x :=
    (hv.map (promote_lin.mk' _).toContinuousLinearMap).prodMk (.zero hv.nz)
  have d : TiltAt b a (fun _ => t) (dSpin u v) x :=
    (ho.map Split.aCL).congr (.of_forall (.of_forall fun _ => (sub_zero _).symm))
  have id : TiltAt b (a * t) (fun _ => t) (I - I') x :=
    ((ho.mono (show a ≲[b] a * t by aprice [ht])).prodMk
      (TiltAt.pi d.nz (fun i => d.pd i))).congr (.of_forall (.of_forall fun y =>
        Prod.ext rfl (sub_zero _)))
  have i : TiltAt b 1 (fun _ => t) I x :=
    ((id.mono hs).add i').congr (.of_forall (.of_forall fun y => (sub_add_cancel ..).symm))
  refine (graded_unpack.diff i i' id).congr (.of_forall (.of_forall fun y => ?_))
  change _ = ((u y).split _ _).raw _ - ((v y).toSplit).raw (d₁ 0)
  rw [Raw.split_raw, ← split_zero, Raw.split_raw]
  rfl

end Price

/-! ## The splitting on a metric rig -/

abbrev Matrix4 := Mat 4 4

structure Regular (u : V 4 → Raw) (κ : ℝ) (x : V 4) : Prop extends TrueAt κ u x where
  cof : (u x).cof = sliceCoframe (u x).metric
  omega : (u x).I.Ω = 1
  lam (i) : ((u x).A i).lam = 0

section Regular

variable {u v : V 4 → Raw} {κ : ℝ} {x : V 4}

theorem regular [InitialAPI] {D : Deck} {g : Chamber.Field}
    (hu : ∀ᶠ y in 𝓝 x, TrueAt κ u y) (hr : ∀ᶠ y in 𝓝 x, D.Rigged g u y) :
    Regular u κ x := by
  have h := hu.self_of_nhds
  have r := hr.self_of_nhds
  refine ⟨h, r.metric.symm ▸ r.cof, r.omega, fun i => ?_⟩
  let c : Cartan.Cap := { g := D.fromNative g, Ω := fun _ => 1, d := 0 }
  have m : ContDiffAt ℝ ∞ c.g x :=
    (cd_rawmetric h.cd).congr_of_eventuallyEq (hr.mono fun _ => (·.metric.symm))
  have s : ∀ᶠ y in 𝓝 x, Sliced (D.fromNative g y) :=
    (hr.and hu).mono fun _ z => z.1.metric ▸ z.2.thread.toTimeFrame.sliced
  have p := make_lam (c := c) (Cartan.Framed.slice (m.of_le (by decide)) s) 0 i
  rw [make, matterP_zero] at p
  rw [r.conn i]
  exact p

private def scaleOne (κ : ℝ) : Tcr := (1, 0, κ / 2)

private theorem regI (h : ∀ᶠ y in 𝓝 x, Regular u κ y) :
    (u x).I = scaleOne κ := by
  have hz := h.self_of_nhds
  have p : parts (cap u).Ω x = 0 :=
    let e : (cap u).Ω =ᶠ[𝓝 x] (fun _ => 1) := h.mono fun _ => Regular.omega
    funext fun _ => e.pd_eq.trans (pd_const _)
  have n : (u x).I.n = 0 := by
    rw [← normal_from_scale (Y := 0) (hz.cd.differentiableAt (by decide)) hz.exact.det
      (by rw [hz.exact.eqn]; exact fun _ => rfl), p, funext hz.lam]
    simp [show (fun _ : Fin 4 => (0 : ℝ)) = 0 from rfl]
  have b := hz.exact.normEq
  rw [Tcr.dot, hz.omega, n, show mdot 0 0 = 0 by vring] at b
  refine Prod.ext hz.omega (Prod.ext n (show (u x).I.s = κ / 2 by linarith))

private def buildU (κ : ℝ) (e : Matrix4) (a : Frm LorAlg) : Frm TAlg :=
  fun i => (0, e.col i, -((κ / 2) • e.col i), a i)

private theorem regU (h : ∀ᶠ y in 𝓝 x, Regular u κ y) :
    (prep u v x).U = buildU κ (u x).cof (gamma (v x)) := by
  have hz := h.self_of_nhds
  have ih : (fun y => (u y).I) =ᶠ[𝓝 x] (fun _ => scaleOne κ) :=
    (eventually_eventually_nhds.mpr h).mono fun _ => regI
  have a : (u x).A = buildU κ (u x).cof (gamma (u x)) := by
    funext i
    refine Prod.ext (hz.lam i) (Prod.ext rfl (Prod.ext ?_ rfl))
    let t := (u x).A i
    change t.p = -((κ / 2) • t.e)
    have e : pd i (fun y => (u y).I) x + t.act (u x).I = 0 :=
      congrArg (fun r => r.E i) hz.exact.eqn
    rw [ih.pd_eq, pd_const, zero_add, regI h] at e
    rw [← add_eq_zero_iff_eq_neg]
    have : t.p + (κ / 2) • t.e = (t.act (scaleOne κ)).n := by vring
    rw [this, e]
    rfl
  change (u x).A - insertJ₁ (u x).I (gamma (u x - v x)) = _
  rw [a, regI h, gamma_lin.map_sub]
  exact aux _ _ _ _
where
  aux (e : Matrix4) (a b : Frm LorAlg) (t : ℝ) :
    buildU t e a - insertJ₁ (scaleOne t) (a - b) = buildU t e b := by vring

private def gammaU (u : Split) : Frm LorAlg := fun i => (u.U i).γ

private theorem gamma_d {s : V 4 → Split} (hs : ContDiffAt ℝ ∞ s x) :
    map₂ TAlg.γ (splitD s x).dU = d₁ (parts (fun y => gammaU (s y)) x) := by
  let L := ((plin% gammaU).mk' gammaU).toContinuousLinearMap
  have h : parts (fun y => gammaU (s y)) x = fun i => gammaU (parts s x i) :=
    funext fun _ => pd_clm_comp L (hs.differentiableAt (by decide))
  rw [h]
  exact aux (parts s x)
where
  aux (w : Frm Split) :
    map₂ TAlg.γ (ofPartials w).dU = d₁ (fun i => gammaU (w i)) := by vring

/-- Coefficient in the γ-curvature from the κ part. -/
def contact (e : Matrix4) := two (fun i j => skew (e.col i) (e.col j))

private theorem gamma_f {s : Split} (e : Matrix4) (a : Frm LorAlg)
    (hi : s.I = scaleOne κ)
    (hu : s.U = buildU κ e a) :
    map₂ TAlg.γ s.fLow = lSquare a + κ • contact e - s.b := by
  rw [Split.fLow, hu, hi, Split.m]
  exact aux _ _ _ _ _
where
  aux (e : Matrix4) (a : Frm LorAlg) (t : ℝ) (b : Two LorAlg) (l : Two HP) :
    map₂ TAlg.γ (tSquare (buildU t e a) + map₂ (couple (scaleOne t)) (pair₂ b l)) =
      lSquare a + t • contact e - b := by vring

private theorem reg_b [DivAPI] (hu : ∀ᶠ y in 𝓝 x, Regular u κ y)
    (hv : ∀ᶠ y in 𝓝 x, Regular v 0 y) :
    (prep u v x).b =
      d₁ (parts (fun y => gamma (v y)) x) +
        (lSquare (gamma (v x)) + κ • contact (u x).cof) := by
  have e := congrArg Res.F (prep_res
    (hu.mono fun _ z => z.toTrueAt) (hv.mono fun _ z => z.cd))
  change (splitD (prep u v) x).dU + (prep u v x).fLow = 0 at e
  have f : IsLinearMap ℝ (map₂ TAlg.γ) := by poly_fam
  replace e := congrArg (map₂ TAlg.γ) e
  have heq : (fun y => gammaU (prep u v y)) =ᶠ[𝓝 x] (fun y => gamma (v y)) :=
    (eventually_eventually_nhds.mpr hu).mono fun y h => by
      funext i; change ((prep u v y).U i).γ = _
      rw [regU h]
      rfl
  rw [f.map_add, f.map_zero,
    gamma_f (s := prep u v x) _ _ (regI hu) (regU hu),
    gamma_d (prep_cd hu.self_of_nhds.cd hv.self_of_nhds.cd),
    show parts (fun y => gammaU (prep u v y)) x = parts (fun y => gamma (v y)) x from funext fun _ => heq.pd_eq,
    ← add_sub_assoc] at e
  exact (sub_eq_zero.mp e).symm

/-- Everything but the potential. -/
def Hold := Tcr × Frm TAlg × Two LorAlg
cefe_inst Hold as Tcr × Frm TAlg × Two LorAlg

def hold (s : Split) : Hold := (s.I, s.U, s.b)

def stuff (h : Hold) (a : Frm LorAlg) : Split := (h.1, h.2.1, h.2.2, a)

private def reads (p : ℝ × Matrix4) : Hold :=
  (scaleOne p.1, buildU p.1 p.2 0, p.1 • contact p.2)

private theorem readout [DivAPI] (hu : ∀ᶠ y in 𝓝 x, Regular u κ y)
    (hv : ∀ᶠ y in 𝓝 x, Regular v 0 y) :
    hold (offset u v x) = reads (κ, (u x).cof) - reads (0, (v x).cof) := by
  rw [offset, ← prep_self v]
  change ((u x).I - (v x).I, (prep u v x).U - (prep v v x).U,
    (prep u v x).b - (prep v v x).b) = _
  rw [reg_b hu hv, reg_b hv hv, regU hu, regU hv, regI hu, regI hv]
  refine Prod.ext rfl (Prod.ext (aux ..) ?_)
  change (_ + (_ + _)) - (_ + (_ + _)) = κ • contact (u x).cof - (0 : ℝ) • contact (v x).cof
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
where
  aux (e f : Matrix4) (t : ℝ) (a : Frm LorAlg) :
    buildU t e a - buildU 0 f a = buildU t e 0 - buildU 0 f 0 := by vring

end Regular

/-! ## Reading spin in a chart -/

abbrev Shape := Matrix4 × Matrix4
abbrev Tripod := Shape × Matrix4

def shape (u : Raw) : Shape := (u.metric, u.cof)

private def spinAt (p : Shape) (d : Frm Shape) : Frm LorAlg :=
  let g := p.1
  let e := p.2
  let Γ := Coord.christAlg (g, fun i => (d i).1)
  fun i =>
    let mat : Matrix4 := of fun k j => Γ k i j
    LorAlg.ofMat ((e * mat - (d i).2) * e⁻¹)

private theorem spin_lin (p : Shape) : IsLinearMap ℝ (spinAt p) := by
  change IsLinearMap ℝ (fun d => spinAt p d)
  simp only [spinAt, Coord.christAlg]
  poly_fam

private def coeff (p : Tripod) : Frm Shape →L[ℝ] Frm LorAlg :=
  let L := fun d => pull₁ p.2⁻¹ d
  (spin_lin p.1 |>.mk' _).toContinuousLinearMap.comp
    ((plin% (fun d : Frm Shape => pull₁ p.2⁻¹ d)).mk' L).toContinuousLinearMap

private theorem coeff_apply (p d) :
    coeff p d = spinAt p.1 (pull₁ p.2⁻¹ d) := by
  simp only [coeff, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    IsLinearMap.mk'_apply]

private theorem coeff_cd {p : Tripod} (hg : p.1.1.det ≠ 0) (he : p.1.2.det ≠ 0) (hj : p.2.det ≠ 0) :
    ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ coeff z := by
  let s := {z : Tripod | z.1.1.det ≠ 0 ∧ z.1.2.det ≠ 0 ∧ z.2.det ≠ 0}
  have hs : IsOpen s :=
    (isOpen_ne_fun continuous_fst.fst.matrix_det continuous_const).inter
      ((isOpen_ne_fun continuous_fst.snd.matrix_det continuous_const).inter
        (isOpen_ne_fun continuous_snd.matrix_det continuous_const))
  have c : ContDiffOn ℝ ∞ coeff s := by
    refine contDiffOn_clm_apply.mpr fun d z h => ContDiffAt.contDiffWithinAt ?_
    simp only [coeff_apply]
    simp only [spinAt, Coord.christAlg]
    poly_fam
    · exact h.1
    · exact h.2.2
    · exact h.2.1
  filter_upwards [hs.mem_nhds ⟨hg, he, hj⟩] with _ h
  exact c.contDiffAt (hs.mem_nhds h)

section Real
variable [BridgeAPI] {u : V 4 → Raw} {κ : ℝ} {x : V 4}

private theorem spin_read (h : Regular u κ x) :
    gamma (u x) = spinAt (shape (u x)) (parts (shape ∘ u) x) := by
  let d := parts (shape ∘ u) x
  let e := (u x).cof
  let g := (u x).metric
  have hs : DifferentiableAt ℝ (shape ∘ u) x :=
    ((cd_rawmetric h.cd).prodMk (cd_rawcof h.cd)).differentiableAt (by decide)
  have cg : Coord.christAlg (g, fun i => (d i).1) = Coord.christ (cap u).g x := by
    have : (fun i => (d i).1) = fun i => pd i (cap u).g x :=
      funext fun _ => (pd_clm_comp (ContinuousLinearMap.fst ℝ _ _) hs).symm
    rw [this]; rfl
  funext i
  let Γ : Matrix4 := of fun k j => Coord.christ (cap u).g x k i j
  let z := gamma (u x) i
  have t : z.mat * e + (d i).2 = e * Γ := by
    ext k j
    change (z.mat *ᵥ e.col j + (d i).2.col j) k = (e *ᵥ Γ.col j) k
    rw [z.mat_mulVec, add_comm]
    have de : (d i).2.col j = pd i (fun y => ((u y).A j).e) x :=
      (pd_clm_comp ((plin% (fun p : Shape => p.2.col j)).mk' _).toContinuousLinearMap hs).symm
    rw [de]
    have eq := spin_torsion (h.cd.differentiableAt (by decide)) h.exact.det (by
      rw [h.exact.eqn]
      exact fun k l => (plin% (fun r : Res => (r.F.get k l).e)).map_zero) i j
    dsimp only at eq
    rw [show (fun a => ((u x).A a).lam) = 0 from funext h.lam, h.lam j,
        zero_smul, mulVec_zero, mulVec_zero, smul_zero, sub_zero, add_zero] at eq
    exact congrFun eq k
  change z = LorAlg.ofMat ((e * of (fun k j => Coord.christAlg (g, fun i => (d i).1) k i j) -
    (d i).2) * e⁻¹)
  rw [cg]
  change z = LorAlg.ofMat ((e * Γ - (d i).2) * e⁻¹)
  rw [← t, add_sub_cancel_right, mul_assoc, mat_mul_inv h.exact.det, mul_one, LorAlg.ofMat_mat]

private theorem in_chart {φ : V 4 → V 4} (h : Regular u κ (φ x))
    (hc : DifferentiableAt ℝ φ x) (hd : (jacmat φ x).det ≠ 0) :
    gamma (u (φ x)) =
      coeff (shape (u (φ x)), jacmat φ x) (parts ((shape ∘ u) ∘ φ) x) := by
  have hs : DifferentiableAt ℝ (shape ∘ u) (φ x) :=
    ((cd_rawmetric h.cd).prodMk (cd_rawcof h.cd)).differentiableAt (by decide)
  have cp : parts ((shape ∘ u) ∘ φ) x =
      pull₁ (jacmat φ x) (parts (shape ∘ u) (φ x)) := by
    funext i
    rw [parts, pd_comp hs hc, fderiv_apply_eq_sum_pd, pull₁, push, sum4_eq]
    rfl
  rw [spin_read h, coeff_apply, cp]
  dsimp only
  rw [← pull₁_mul, mat_mul_inv hd, pull₁_one]

end Real

/-! ## Differenced tape rules -/

open Level
variable [Request] [Design] [Scene]

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {r : Reel} {l : Level} {u u' : Fx E} {v v' : Fx F}

theorem Muted.congr (hu : Muted r u) (hw : Ev (Wrap u'))
    (e : ∀ q : Hy (V 4), r.At q → Ev (u' =ᶠ[𝓝 q] u)) : Muted r u' :=
  ⟨hw, fun h => filter_all _ => (¡(hu.cd h)).congr_of_eventuallyEq ¡(e _ h),
    fun h => (hu.jet h).congr (e _ h)⟩

structure Swap (r : Reel) (l : Level) (u u' : Fx E) : Prop where
  base : Muted r u
  delta : Taped r l (u' - u)

theorem Muted.stay (hu : Muted r u) : Swap r l u u :=
  ⟨hu, by simp; exact .zero⟩

theorem Swap.congr {w w' : Fx E} (s : Swap r l u u') (hw : Ev (Wrap w))
    (e : ∀ q : Hy (V 4), r.At q → Ev (w =ᶠ[𝓝 q] u))
    (e' : ∀ q : Hy (V 4), r.At q → Ev (w' =ᶠ[𝓝 q] u')) :
    Swap r l w w' :=
  ⟨s.base.congr hw e, s.delta.congr (fun q h =>
    filter_all _ => (¡(e' q h)).sub ¡(e q h))⟩

theorem Muted.bi (hu : Muted r u) (hv : Muted r v) (B : E →L[ℝ] F →L[ℝ] G) :
    Muted r (fun x => B (u x) (v x)) :=
  ⟨filter_all _ => fun x =>
      congrArg₂ (fun a b => B a b) ((¡hu.wrap) x) ((¡hv.wrap) x),
   fun h => filter_all _ =>
     (B.contDiff.comp_contDiffAt _ ¡(hu.cd h)).clm_apply ¡(hv.cd h),
   fun h => by simpa only [one_mul] using (hu.jet h).bilinear B (hv.jet h)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem Swap.post {f : E → F} (s : Swap r low u u') (a : Acts r u f) :
    Swap r low (f ∘ u) (f ∘ u') :=
  ⟨s.base.post a, Taped.post s.base a s.delta⟩

theorem Taped.pair (hu : Taped r l u) (hv : Taped r l v) :
    Taped r l (fun y => (u y, v y)) :=
  ((hu.map (.inl ℝ E F)).add (hv.map (.inr ℝ E F))).congr fun _ _ =>
    .of_forall (.of_forall fun _ => Prod.ext (add_zero _).symm (zero_add _).symm)

theorem Swap.pair (s : Swap r l u u') (t : Swap r l v v') :
    Swap r l (fun y => (u y, v y)) (fun y => (u' y, v' y)) :=
  ⟨s.base.pair t.base, s.delta.pair t.delta⟩

theorem Swap.bi (s : Swap r low u u') (t : Swap r high v v')
    (B : E →L[ℝ] F →L[ℝ] G) :
    Swap r high (fun y => B (u y) (v y)) (fun y => B (u' y) (v' y)) := by
  refine ⟨s.base.bi t.base B, ?_⟩
  refine (((Taped.muted s.base t.delta B).add (Taped.muted t.base s.delta.high B.flip)).add
    (s.delta.bi t.delta B)).congr fun _ _ => .of_forall (.of_forall fun y => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.flip_apply, map_sub,
    _root_.sub_apply]
  abel

theorem Swap.parts (s : Swap r low u u') :
    Swap r high (parts u) (parts u') := by
  constructor
  · refine ⟨?_, fun h => (s.base.cd h).mono fun c => cd_parts (by simpa using c),
      fun h => AllJetAt.pi (fun i => (s.base.partial i).jet h)⟩
    exact s.base.wrap.mono fun e x => funext fun i => e.partial i x
  have d (i : Fin 4) : Taped r high (pd i u' - pd i u) := by
    refine (s.delta.partial i).congr fun q h => ?_
    filter_upwards [s.base.cd h, ((s.base.promote s.delta) h).cd 1] with j a b
    filter_upwards [(a.of_le (show (↑(1 : ℕ) : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide),
      b.eventually (by decide)] with _ c d
    exact (pd_sub (d.differentiableAt (by decide)) (c.differentiableAt (by decide))).symm
  let I := ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E)
  refine (Taped.sum Finset.univ (fun i y => I i ((pd i u' - pd i u) y))
    (fun i => (d i).map (I i))).congr fun _ _ => .of_forall (.of_forall fun y => ?_)
  funext i
  simp [Finset.sum_apply, I, Pi.single_apply]
  rfl

end

/-! ## The two tapes of the prepared offset -/

structure Tapes (r : Reel) (u : Fx Split) : Prop where
  soft : Taped r low (hold ∘ u)
  sharp : Taped r high (Split.a ∘ u)

omit [Request] [Design] [Scene] in
theorem stuff_lin : IsLinearMap ℝ (Function.uncurry stuff) := by poly_fam

theorem Tapes.high {r : Reel} {u : Fx Split} (h : Tapes r u) : Taped r high u :=
  (h.soft.high.pair h.sharp).map (stuff_lin.mk' _).toContinuousLinearMap

section
variable {r : Reel} {u v : Fx Raw} {φ : Fx (V 4)}

structure Calibrated (r : Reel) (φ : Fx (V 4)) (u v : Fx Raw) : Prop where
  wrap : Ev (Wrap φ)
  metric : Swap r low (fun q => (v (φ q)).metric) (fun q => (u (φ q)).metric)
  jac : Muted r (jacmat φ)
  near {q : Hy (V 4)} : r.At q → ∃ g j, Near (𝓝 g) ((v (φ q)).metric) ∧
    Near (𝓝 j) (jacmat φ q) ∧ Sliced g ∧ j.det ≠ 0
  rig {q : Hy (V 4)} : r.At q → Ev (
    ContDiffAt ℝ ∞ φ q ∧ ∀ᶠ x in 𝓝 (φ q), Regular u (m ^ 2) x ∧ Regular v 0 x)

namespace Calibrated

variable (c : Calibrated r φ u v)
include c

theorem coframe :
    Swap r low (fun q => (v (φ q)).cof) (fun q => (u (φ q)).cof) := by
  refine (c.metric.post (f := sliceCoframe) ?_).congr
    (c.wrap.mono fun e x => congrArg (fun z => (v z).cof) (e x))
    (fun _ h => (c.rig h).mono fun p =>
      (p.1.continuousAt.eventually p.2).mono fun _ z => z.2.cof)
    (fun _ h => (c.rig h).mono fun p =>
      (p.1.continuousAt.eventually p.2).mono fun _ z => z.1.cof)
  intro q hq
  obtain ⟨g, _, n, _, s, _⟩ := c.near hq
  exact ⟨g, n,
    (s.contDiffAt_sliceCoframe (k := ⊤) |>.eventually (by decide)).mono
      fun _ h => h.of_le le_top⟩

private theorem near_coframe {q : Hy (V 4)} (hq : r.At q) {g}
    (hg : Near (𝓝 g) ((v (φ q)).metric)) (hs : Sliced g) :
    Near (𝓝 (sliceCoframe g)) ((v (φ q)).cof) :=
  (hg.map (hs.contDiffAt_sliceCoframe (k := ⊤)).continuousAt).congr
    ((c.rig hq).mono fun p => p.2.self_of_nhds.2.cof.symm)

theorem low [DivAPI] (tiny : ∀ n : ℕ, m ^ 2 ≲[loss] h ^ n) :
    Taped r .low (hold ∘ offset u v ∘ φ) := by
  have s : Swap r .low (fun _ => 0) (fun _ => m ^ 2) := by
    refine ⟨.const 0, Taped.zero.shift fun _ _ n => ?_⟩
    change AllJetAt _ _ (fun _ => m ^ 2 - 0 - 0) _
    simp only [sub_zero]
    exact .const (by aprice [tiny n])
  refine ((s.pair c.coframe).post (f := reads) ?_).delta.congr fun _ h => (c.rig h).mono ?_
  swap
  · intro i p
    filter_upwards [p.1.continuousAt.eventually (eventually_eventually_nhds.mpr p.2)]
      with _ z using readout (z.mono fun _ h => h.1) (z.mono fun _ h => h.2)
  · intro q hq
    obtain ⟨_, _, n, _, s, _⟩ := c.near hq
    exact ⟨_, Near.prodMk (.const 0) (c.near_coframe hq n s),
      .of_forall (fun _ => by poly_fam)⟩

private theorem gate {q : Hy (V 4)} (hq : r.At q) :
    Ev (∀ᶠ y in 𝓝 q, DifferentiableAt ℝ φ y ∧ (jacmat φ y).det ≠ 0 ∧
      Regular u (m ^ 2) (φ y) ∧ Regular v 0 (φ y)) := by
  obtain ⟨_, _, _, n, _, j⟩ := c.near hq
  filter_upwards [c.rig hq, n.ev (continuousAt_id.matrix_det.eventually_ne j)] with i p d
  filter_upwards [(p.1.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide),
    (p.1.jacmat (r := ∞) (by simp)).continuousAt.matrix_det.eventually_ne d,
    p.1.continuousAt.eventually p.2] with _ a b w using ⟨a.differentiableAt (by decide), b, w⟩

theorem spin [BridgeAPI] :
    Swap r high (fun q => gamma (v (φ q))) (fun q => gamma (u (φ q))) := by
  have p : Swap r .low ((shape ∘ v) ∘ φ) ((shape ∘ u) ∘ φ) :=
    c.metric.pair c.coframe
  refine ((((p.pair c.jac.stay).post (f := coeff) ?_).bi p.parts
    (ContinuousLinearMap.id _ _))).congr
      (c.wrap.mono fun e x => congrArg (fun z => gamma (v z)) (e x))
      (fun _ h => (c.gate h).mono fun p => p.mono fun _ z => in_chart z.2.2.2 z.1 z.2.1)
      (fun _ h => (c.gate h).mono fun p => p.mono fun _ z => in_chart z.2.2.1 z.1 z.2.1)
  intro q hq
  obtain ⟨_, _, g, j, s, d⟩ := c.near hq
  exact ⟨_, (g.prodMk (c.near_coframe hq g s)).prodMk j,
    coeff_cd s.toLorentz.det_ne s.det_sliceCoframe_pos.ne' d⟩

theorem tapes [BridgeAPI] [DivAPI] (tiny : ∀ n : ℕ, m ^ 2 ≲[loss] h ^ n) :
    Tapes r (offset u v ∘ φ) :=
  ⟨c.low tiny, c.spin.delta.congr (fun _ _ =>
    .of_forall (.of_forall fun _ => (sub_zero _).trans (gamma_lin.map_sub ..)))⟩

end Calibrated
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Peel
