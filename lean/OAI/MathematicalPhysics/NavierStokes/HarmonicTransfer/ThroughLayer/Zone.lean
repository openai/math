module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.SmoothSawtooth
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Chords, cutoffs and rates

Background lemmas for working with regions, fields and estimates on
the short segments. Especially: the torus symmetries on both segments,
the switch transitioning to Ends, and the rate budgets throughout Far.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Set
open scoped FastPack
variable [Scale]

open Filter Topology

/-! ## Chords -/

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Frame X]
    {a : Segment → Tile X}
    {f g : ∀ s, TrigonometricField (a s)}

/-- Agreement through early times is occurring within both domains. -/
class Double (a : Segment → Tile X) : Prop where
  pre ⦃x⦄ : x ∈ (a .full).dom → Early (Frame.t x) → x ∈ (a .pre).dom

instance : Double Segment.skin where
  pre _ hx he := (Segment.skin_mem _).mpr (Segment.mem_pre ((Segment.skin_mem _).mp hx) he)

instance : Double Segment.flimsy where
  pre _ hx he := Double.pre (a := Segment.skin) hx he

instance [Double a] (b : Tile Y) : Double (fun s => (a s).prod b) where
  pre _ hx he := ⟨Double.pre hx.1 he, hx.2⟩

variable [EmissionCurve]

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Chord
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.chord_iff

variable {v : X} {w : Y}

theorem isClosed_chord (a : Segment → Tile X) (v : X) :
    IsClosed {f | Chord (b := a) v f} := by
  simp only [chord_iff, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun s => ?_).inter ((isClosed_iInter fun s => ?_).inter (.inter ?_ ?_))
  · exact isClosed_eq (continuous_apply s).star (continuous_apply s)
  · exact (TrigonometricField.isClosed_periodic _ _).preimage
      (show Continuous (fun f : ∀ s, TrigonometricField (a s) => f s) from continuous_apply s)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((TrigonometricField.continuous_apply x).comp (continuous_apply _))
        ((TrigonometricField.continuous_apply x).comp (continuous_apply _))
  · exact isClosed_iInter fun s => (TrigonometricField.isClosed_trig v).preimage
      (show Continuous (fun f : ∀ s, TrigonometricField (a s) => f s) from continuous_apply s)

namespace Chord

theorem zero : Chord (b := a) v (fun _ => 0) where
  real _ := star_zero _
  periodic _ := TrigonometricField.Periodic.zero
  sync _ _ _ := rfl
  trig _ := .zero

theorem one : Chord (b := a) v (fun _ => 1) where
  real _ := star_one _
  periodic _ := TrigonometricField.Periodic.one
  sync _ _ _ := rfl
  trig _ := .one

theorem add (h : Chord v f) (k : Chord v g) : Chord v (fun s => f s + g s) where
  real s := by rw [star_add, h.real, k.real]
  periodic s := (h.periodic s).add (k.periodic s)
  sync x hx he := congrArg₂ (· + ·) (h.sync x hx he) (k.sync x hx he)
  trig s := (h.trig s).add (k.trig s)

theorem neg (h : Chord v f) : Chord v (fun s => -f s) where
  real s := by rw [star_neg, h.real]
  periodic s := (h.periodic s).neg
  sync x hx he := congrArg (- ·) (h.sync x hx he)
  trig s := (h.trig s).neg

theorem sub (h : Chord v f) (k : Chord v g) : Chord v (fun s => f s - g s) := by
  simp_rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Chord v f) (k : Chord v g) : Chord v (fun s => f s * g s) where
  real s := by rw [star_mul', h.real, k.real]
  periodic s := (h.periodic s).mul (k.periodic s)
  sync x hx he := congrArg₂ (· * ·) (h.sync x hx he) (k.sync x hx he)
  trig s := (h.trig s).mul (k.trig s)

theorem smul (h : Chord v f) (z : 𝓡) : Chord v (fun s => z • f s) where
  real s := by rw [star_smul, h.real, star_trivial]
  periodic s := (h.periodic s).smul _
  sync x hx he := congrArg (z • ·) (h.sync x hx he)
  trig s := (h.trig s).real_smul _

theorem pd [Double a] (h : Chord v f) (u : X) : Chord v (fun s => TrigonometricField.pd u (f s)) where
  real s := by rw [← TrigonometricField.pd_star, h.real]
  periodic s := (h.periodic s).pd _
  sync x hx he := by
    refine TrigonometricField.pd_congr (Double.pre hx he) hx ?_ u
    filter_upwards [(a .full).isOpen.mem_nhds hx,
      (isOpen_early.preimage Frame.t.continuous).mem_nhds he] with y hy he
    exact h.sync y hy he
  trig s := (h.trig s).pd _

theorem pow (h : Chord v f) (n : ℕ) : Chord v (fun s => f s ^ n) := by
  induction n with
  | zero => simp_rw [pow_zero]; exact .one
  | succ n ih => simp_rw [pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (I : Finset ι) (F : ι → ∀ s, TrigonometricField (a s))
    (h : ∀ i ∈ I, Chord v (F i)) : Chord v (fun s => ∑ i ∈ I, F i s) := by
  classical
  induction I using Finset.induction with
  | empty => simp_rw [Finset.sum_empty]; exact .zero
  | insert i I hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h _ (by simp [hj]))

theorem series {ι : Type*} (F : ι → ∀ s, TrigonometricField (a s))
    (h : ∀ i, Chord v (F i)) (hs : ∀ s, HasSum (fun i => F i s) (f s)) :
    Chord v f :=
  (isClosed_chord a v).mem_of_tendsto
    (show Tendsto (fun I s => ∑ i ∈ I, F i s) atTop (𝓝 f) from tendsto_pi_nhds.mpr hs)
    (.of_forall fun I => sum I F fun i _ => h i)

theorem pull [Frame Y] {b : Segment → Tile Y} [Double b] (h : Chord v f)
    {φ : Y → X} (hm : ∀ s, (b s).Maps (a s) φ)
    (ht : ∀ y, Early (Frame.t y) → Early (Frame.t (φ y)))
    (hz : ∀ y, φ (y + EmissionCurve.per • Frame.ez) = φ y + EmissionCurve.per • Frame.ez)
    (hw : ∀ y r, φ (y + r • w) = φ y + (r : 𝓡) • v) :
    Chord w (fun s => TrigonometricField.pull (hm s) (f s)) where
  real s := by rw [← TrigonometricField.pull_star, h.real]
  periodic s := (h.periodic s).pull (hm s) fun y _ _ => hz y
  sync y hy he := by
    rw [TrigonometricField.pull_apply _ _ (Double.pre hy he), TrigonometricField.pull_apply _ _ hy]
    exact h.sync _ ((hm _).mapsTo hy) (ht _ he)
  trig s := (h.trig s).pull (hm s) fun y _ r _ => hw y r

theorem restrict {b : Segment → Tile X} [Double b] (h : Chord v f)
    (hd : ∀ s, (b s).dom ⊆ (a s).dom) (hc : ∀ s, (b s).cap ⊆ (a s).cap) :
    Chord v (fun s => TrigonometricField.restrict (hd s) (hc s) (f s)) :=
  h.pull _ (fun _ => id) (fun _ => rfl) (fun _ _ => rfl)

theorem fst [Double a] (h : Chord v f) {b : Tile Y} :
    Chord (v, w) (fun s => TrigonometricField.fst (b := b) (f s)) :=
  h.pull _ (fun _ => id) (fun _ => rfl) (fun _ _ => rfl)

theorem slice [Double a] {b : Tile Y} {g : ∀ s, TrigonometricField ((a s).prod b)}
    (h : Chord (v, 0) g) (y : Y) :
    Chord v (fun s => TrigonometricField.slice y (g s)) := by
  refine h.pull _ (fun _ => id) ?_ ?_
  · intro x
    refine Prod.ext rfl ?_
    simp [Frame.ez_prod]
  · intro x r
    refine Prod.ext rfl ?_
    simp

/-- A common real function, already periodic and stationary in the angle. -/
theorem common [Double a] (G : X → 𝓒)
    (e : ∀ s x, x ∈ (a s).dom → f s x = G x)
    (r : ∀ x, star (G x) = G x)
    (p : ∀ x, G (x + EmissionCurve.per • Frame.ez) = G x)
    (t : ∀ x (z : 𝓡), G (x + z • v) = G x) :
    Chord v f where
  real s := TrigonometricField.ext fun _ hx => by rw [TrigonometricField.star_apply, e s _ hx, r]
  sync _ hx he := by rw [e _ _ hx, e _ _ (Double.pre hx he)]
  periodic _ _ hx hy := by rw [e _ _ hx, e _ _ hy, p]
  trig _ := TrigonometricField.trig_of_const fun _ hx _ hy => by rw [e _ _ hx, e _ _ hy, t]

end Chord

end

section
variable [EmissionCurve]

namespace PairedChord
variable {a b : Sky}

theorem zero : PairedChord 0 := ⟨.zero, .zero, .zero, .zero⟩

theorem add (h : PairedChord a) (k : PairedChord b) : PairedChord (a + b) :=
  ⟨h.φ.add k.φ, h.r.add k.r, h.z.add k.z, h.ang.add k.ang⟩

theorem sub (h : PairedChord a) (k : PairedChord b) : PairedChord (a - b) :=
  ⟨h.φ.sub k.φ, h.r.sub k.r, h.z.sub k.z, h.ang.sub k.ang⟩

theorem smul (h : PairedChord a) (z : 𝓡) : PairedChord (z • a) :=
  ⟨h.φ.smul z, h.r.smul z, h.z.smul z, h.ang.smul z⟩

end PairedChord

end

section

/-! ## Thick zones -/

/-- Safety margin, in valuation norm. -/
abbrev buffer : ℝ := scalePowerNorm 0.08

/-- Zone thickness as a stability property in meridian coordinate. -/
def Broad (r : 𝓡 → Prop) :=
  ∀ ⦃x y⦄, ‖y - x‖ ≤ buffer → r x → r y

namespace Broad
variable {r t : 𝓡 → Prop}

theorem iff (h : Broad r) {x y} (hy : ‖y - x‖ ≤ buffer) : r x ↔ r y :=
  ⟨h hy, h (by rwa [norm_sub_rev])⟩

theorem and (h : Broad r) (k : Broad t) : Broad fun x => r x ∧ t x :=
  fun _ _ a b => ⟨h a b.1, k a b.2⟩

theorem not (h : Broad r) : Broad fun x => ¬ r x :=
  fun _ _ a => mt (h.iff a).mpr

theorem isOpen (h : Broad r) : IsOpen {x | r x} :=
  Metric.isOpen_iff.mpr fun _ hx => ⟨buffer, Real.exp_pos _, fun _ hy => h (by
    rw [← dist_eq_norm]; exact hy.le) hx⟩

theorem zone (h : Broad r) (s : Segment) : IsOpen (s.zone r) :=
  s.skin.isOpen.inter (h.isOpen.preimage continuous_fst.snd)

end Broad

variable [EmissionCurve] {x y : 𝓡}

lemma bar_le : ‖bar y‖ ≤ max ‖bar x‖ ‖y - x‖ := by
  calc _ = ‖bar (x + (y - x))‖ := by rw [add_sub_cancel]
       _ ≤ _ := (norm_cbar_add_le ..).trans (max_le_max le_rfl (norm_cbar_le ..))

lemma broad_near {r : ℝ} (hr : buffer ≤ r) : Broad (fun x => ‖bar x‖ ≤ r) :=
  fun _ _ h hx => bar_le.trans (max_le hx (h.trans hr))

lemma broad_far_away {r : ℝ} (hr : buffer < r) : Broad (fun x => r ≤ ‖bar x‖) := by
  intro x y h hx
  rcases le_max_iff.mp (hx.trans (bar_le (x := y))) with hy | hy
  · exact hy
  · rw [norm_sub_rev] at hy
    exact (hr.not_ge (hy.trans h)).elim

lemma broad_mid : Broad Mid := broad_near (by tfast)
lemma broad_ends : Broad Ends := broad_far_away (by tfast)
lemma broad_belt : Broad Belt := broad_mid.and broad_ends
lemma broad_core : Broad Core := broad_near (by tfast)
lemma broad_far : Broad Far := broad_far_away (by tfast)
lemma broad_valley : Broad Valley := broad_core.and broad_far

namespace Segment
variable (s : Segment)

lemma open_mid : IsOpen (s.zone Mid) := broad_mid.zone s
lemma open_ends : IsOpen (s.zone Ends) := broad_ends.zone s
lemma open_belt : IsOpen (s.zone Belt) := broad_belt.zone s
lemma open_core : IsOpen (s.zone Core) := broad_core.zone s
lemma open_far : IsOpen (s.zone Far) := broad_far.zone s
lemma open_valley : IsOpen (s.zone Valley) := broad_valley.zone s

end Segment

lemma Mid.core (h : Mid x) : Core x := le_trans h (by tfast)
lemma Ends.far (h : Ends x) : Far x := le_trans (by tfast) h
lemma Belt.valley (h : Belt x) : Valley x := ⟨h.1.core, h.2.far⟩

lemma mid_or_ends (x) : Mid x ∨ Ends x := le_total ..

/-! ## A meridian cutoff -/

variable {r : 𝓡}

lemma periodic_iris (hp : 0 ≤ EmissionCurve.per) (r) :
    Function.Periodic (iris r) EmissionCurve.per := by
  intro x; rw [iris, iris, bar, cbar_periodic hp]

lemma iris_zero (hx : ‖bar x‖ < ‖r‖) : iris r x = 0 := by
  have h := half_pos (abs_pos.mpr (norm_pos_iff.mp ((norm_nonneg _).trans_lt hx)))
  rw [iris, cgate.one_of_abs_le h, sub_self]
  rw [sub_half]
  refine (col_abs_lt h.le ?_).le
  rwa [norm_div, norm_ofNat_col, div_one, norm_abs_eq_norm]

lemma iris_one (hr : 0 < ‖r‖) (hx : ‖r‖ < ‖bar x‖) : iris r x = 1 := by
  have h := half_pos (abs_pos.mpr (norm_pos_iff.mp hr))
  have e : cgate (-|r|) |r| (|r|/2) (bar x) = 0 := by
    by_contra hh
    have w := norm_mono (abs_nonneg _) (cgate.abs_lt h hh).le
    rw [norm_abs_eq_norm, norm_abs_eq_norm] at w
    exact hx.not_ge w
  rw [iris, e, sub_zero]

lemma regular_iris (hp : 0 < EmissionCurve.per) (hr : 0 < ‖r‖) (hs : ‖r‖ < ‖EmissionCurve.per‖) :
    Regular (iris r) ∧ ∀ x, JetBound {v | ‖v‖ ≤ ‖r‖} (iris r) x 1 := by
  have small : |r| < EmissionCurve.per / 2 :=
    col_abs_lt (half_pos hp).le (by rwa [norm_div, norm_ofNat_col, div_one])
  have h := half_pos (abs_pos.mpr (norm_pos_iff.mp hr))
  have w : ‖r‖ ≤ ‖ |r| / 2‖ := by rw [norm_div, norm_ofNat_col, div_one, norm_abs_eq_norm]
  have k := Saw.fold_regular hp (cgate.reg (-|r|) |r| _) small
    (fun y hy => Classical.byContradiction fun q => (cgate.abs_lt h q).asymm hy)
    (fun _ _ => cgate.jetNorm w)
  exact ⟨(RegularOn.const 1).sub k.1, fun x =>
    ((JetBound.const 1).sub (k.2 x)).mono (by rw [norm_one, max_self])⟩

lemma Chord.axial {b : Segment → Tile Face} [Double b] {f : ∀ s, TrigonometricField (b s)}
    (g : 𝓡 → 𝓡) (hp : Function.Periodic g EmissionCurve.per)
    (hf : ∀ s x, x ∈ (b s).dom → f s x = g x.1.2) : Chord Face.ea f := by
  refine common (fun x => g (Frame.z x)) hf (by simp) ?_ ?_
  · intro x; rw [map_add, map_smul, Frame.z_ez, smul_eq_mul, mul_one, hp]
  · intro x z; rw [map_add, map_smul, show Frame.z Face.ea = 0 from rfl, smul_zero, add_zero]

namespace Segment
variable (s : Segment)

/-- Width admissible for a meridian cutoff on the vacuum tiles. -/
structure Admissible (r : 𝓡) : Prop where
  period : 0 < EmissionCurve.per
  cap : ‖K‖⁻¹ ≤ ‖r‖
  short : ‖r‖ < ‖EmissionCurve.per‖

lemma Admissible.pos (h : Admissible r) : 0 < ‖r‖ :=
  lt_of_lt_of_le (by tfast) h.cap

section
variable (h : Admissible r) (a : 𝓡)
include h

private lemma face_iris (x : Face) :
    JetBound {v | ‖v.1.2‖ ≤ ‖r‖} (fun y => (iris r (y.1.2 - a) : 𝓒)) x 1 := by
  refine (((regular_iris h.period h.pos h.short).2 _).comp ?_).ofReal
  apply PositiveOrderJetBound.sub_const
  exact PositiveOrderJetBound.of_clm Frame.z (norm_zero.trans_le h.pos.le) fun _ hv => hv

lemma mask_apply {x} (hx : x ∈ s.skin.dom) :
    s.mask r a x = iris r (x.1.2 - a) := by
  refine TrigonometricField.build_apply (a := s.skin) ⟨?_, 1, fun x _ => (face_iris h a x).mono_set
    (fun _ hv => le_trans hv.1.2 h.cap)⟩ hx
  exact ((regular_iris h.period h.pos h.short).1.after
    ((RegularOn.id.clm Frame.z).sub (.const a))).ofReal

lemma mask_zero {x} (hx : x ∈ s.skin.dom) (lt : ‖bar (x.1.2 - a)‖ < ‖r‖) : s.mask r a x = 0 := by
  rw [s.mask_apply h _ hx, iris_zero lt, map_zero]

lemma mask_one {x} (hx : x ∈ s.skin.dom) (gt : ‖r‖ < ‖bar (x.1.2 - a)‖) : s.mask r a x = 1 := by
  rw [s.mask_apply h _ hx, iris_one h.pos gt, map_one]

lemma cjet_mask {x} (hx : x ∈ s.skin.dom) :
    JetBound {v | ‖v.1.2‖ ≤ ‖r‖} (s.mask r a) x 1 :=
  (face_iris h a x).congr (mem_of_superset (s.skin.isOpen.mem_nhds hx) fun _ => s.mask_apply h a)

lemma chord_mask : Chord Face.ea (fun s => s.mask r a) :=
  Chord.axial (fun x => iris r (x - a)) (fun x => by
    dsimp only
    rw [add_sub_right_comm, periodic_iris h.period.le]) fun s _ => s.mask_apply h a

end

variable [Params] [FarApart] [EmissionCurve.Props]

lemma admissible_switch : Admissible (ns 0.1) :=
  ⟨EmissionCurve.per_pos, by tfast, by rw [EmissionCurve.norm_per]; tfast⟩

lemma cjet_switch {x} (hx : x ∈ s.skin.dom) :
    JetBound {v | ‖v.1.2‖ ≤ scalePowerNorm 0.1} s.switch x 1 :=
  (s.cjet_mask admissible_switch 0 hx).mono_set fun _ h =>
    le_trans (b := scalePowerNorm 0.1) h (by tfast)

lemma chord_switch : Chord Face.ea switch := chord_mask admissible_switch 0

lemma switch_zero {x} (hx : x ∈ s.skin.dom) (h : ¬ Ends x.1.2) :
    s.switch x = 0 := by
  apply s.mask_zero admissible_switch _ hx
  rw [sub_zero]
  exact lt_of_lt_of_le (not_le.mp h) (by tfast)

lemma switch_one {x} (hx : x ∈ s.skin.dom) (h : ¬ Mid x.1.2) :
    s.switch x = 1 := by
  apply s.mask_one admissible_switch _ hx
  rw [sub_zero]
  exact lt_of_le_of_lt (by tfast) (not_le.mp h)

end Segment

end

/-!
## Frequencies for the far region

The far rates can be very slow, and distinguish two halves of the valley.
The coarse rates are used only for matching. For both we need monotonicity
as we look back in time and stability under movement at the given widths.
-/

variable {t u x y : 𝓡} {v : Face}

section Sign

lemma sign_of_small (h : ‖y - x‖ < ‖x‖) : y < 0 ↔ x < 0 := by
  have H := h.not_ge
  constructor
  · intro hy
    by_contra! hx
    rw [norm_sub_rev] at H
    exact H (norm_mono hx (by simp [hy.le]))
  · intro hx
    by_contra! hy
    exact H ((norm_neg _).symm.trans_le (norm_mono (neg_nonneg.mpr hx.le) (by simpa using hy)))

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]

lemma half_per (hx : ‖x‖ ≤ scalePowerNorm 0.105) : |x| < EmissionCurve.per / 2 :=
  col_abs_lt (half_pos EmissionCurve.per_pos).le (hx.trans_lt (by
    rw [norm_div, norm_ofNat_col, div_one, EmissionCurve.norm_per]
    tfast))

lemma bar_self (hx : ‖x‖ ≤ scalePowerNorm 0.105) : bar x = x :=
  cbar_of_mem ⟨(abs_lt.mp (half_per hx)).1.le, (abs_lt.mp (half_per hx)).2⟩

lemma bar_sub (hx : Core x) (hy : ‖y - x‖ ≤ scalePowerNorm 0.105) :
    bar y - bar x = y - x := by
  rw [sub_eq_iff_eq_add', ← bar_self (um_add hx hy)]
  rw [bar, cbar_cbar_add, add_sub_cancel]

lemma broad_shaded : Broad (fun x => Valley x ∧ bar x < 0) := by
  intro x y hy hx
  refine ⟨broad_valley hy hx.1, (sign_of_small ?_).mpr hx.2⟩
  rw [bar_sub hx.1.1 (hy.trans (by tfast))]
  exact lt_of_le_of_lt hy (lt_of_lt_of_le (by tfast) hx.1.2)

end Sign

namespace Segment
variable {s : Segment}

private lemma bp : 0 < ‖B‖ := by tfast
private lemma pp : 0 < ‖P‖ := by tfast
private lemma tp : 0 < ‖emissionTimescale‖ := by tfast

/-! ### Time -/

/-- Flat floor for time weights. -/
abbrev floorTime (t : 𝓡) := max ‖t‖ ‖emissionTimescale‖

lemma floor_pos : 0 < floorTime t := tp.trans_le (le_max_right ..)
lemma floor_one : 1 ≤ floorTime t := le_trans (by tfast) (le_max_right ..)
lemma floor_le (ht : t ∈ s.tile.dom) : floorTime t ≤ ‖Dawn‖ :=
  max_le (norm_le ht) norm_emissionTimescale_lt_Dawn.le

lemma floor_focus (ht : t ∈ s.tile.dom) (h : s.Focusing t) : floorTime t = ‖t‖ :=
  max_eq_left (h.le ht)

lemma floor_last (ht : t ∈ s.tile.dom) (h : ¬ s.Focusing t) : floorTime t = ‖emissionTimescale‖ :=
  max_eq_right (Time.norm_le (mem_last ht (mt Or.inr h)))

lemma floor_back (ht : t ∈ s.tile.dom) (hu : u ≤ t) : floorTime t ≤ floorTime u := by
  by_cases h : Early t
  · have e := norm_mono (neg_nonneg.mpr h.neg.le) (neg_le_neg hu)
    rw [norm_neg, norm_neg] at e
    exact max_le_max e le_rfl
  exact le_trans (max_le (Time.norm_le (mem_last ht h)) le_rfl) (le_max_right ..)

lemma emissionTimescale_bound (ht : t ∈ s.tile.dom) :
    s.tFreq t ≤ ‖emissionTimescale‖ / floorTime t := by
  by_cases h : s.Focusing t
  · rw [floor_focus ht h, h.time]
    exact div_le_div_of_nonneg_right (by tfast) (norm_nonneg t)
  rw [floor_last ht h, div_self tp.ne']
  exact t_one ht

lemma t_span (ht : t ∈ s.tile.dom) : (s.tFreq t)⁻¹ < floorTime t := by
  by_cases h : s.Focusing t
  · rw [floor_focus ht h]
    exact h.t_inv ht
  rw [floor_last ht h, tFreq, ite_eq_right h]
  tfast

lemma floor_shift (hu : ‖u - t‖ < floorTime t) :
    floorTime u = floorTime t := by
  rcases lt_max_iff.mp hu with h | h
  · rw [floorTime, um_eq_of_near h]
  · exact um_max_eq h.le

lemma Focusing.back (h : s.Focusing t) (hu : u ≤ t) : s.Focusing u :=
  h.imp_right (fun e => e.mono hu)

lemma t_back (ht : t ∈ s.tile.dom) (hu : u ∈ s.tile.dom) (he : u ≤ t) :
    s.tFreq u ≤ s.tFreq t := by
  by_cases h : s.Focusing t
  · rw [h.time, (h.back he).time, ← floor_focus ht h, ← floor_focus hu (h.back he)]
    exact div_le_div_of_nonneg_left bp.le floor_pos (floor_back ht he)
  rw [show s.tFreq t = ‖Om‖ by rw [tFreq, ite_eq_right h]]
  exact t_le hu

section Far
variable [EmissionCurve]

lemma Focusing.far (h : s.Focusing t) : s.farFreq t x = ‖B‖ / max ‖t‖ ‖P‖ := by
  rw [farFreq, ite_eq_left h]

lemma far_lo (ht : t ∈ s.tile.dom) : ‖B‖ / ‖Dawn‖ ≤ s.farFreq t x := by
  unfold farFreq
  split
  · exact div_le_div_of_nonneg_left bp.le (pp.trans_le (le_max_right ..))
      (max_le (norm_le ht) (by tfast))
  split <;> tfast

lemma far_pos (ht : t ∈ s.tile.dom) : 0 < s.farFreq t x :=
  lt_of_lt_of_le (by tfast) (far_lo ht)

lemma far_le : s.farFreq t x ≤ ‖emissionTimescale‖ / ‖P‖ := by
  unfold farFreq
  split
  · exact div_le_div₀ tp.le (by tfast) pp (le_max_right ..)
  split <;> tfast

lemma far_one : s.farFreq t x ≤ 1 := far_le.trans (by tfast)

lemma far_le_t (ht : t ∈ s.tile.dom) : s.farFreq t x ≤ s.tFreq t := by
  by_cases h : s.Focusing t
  · rw [h.time, h.far]
    exact div_le_div_of_nonneg_left bp.le (h.pos ht) (le_max_left ..)
  rw [tFreq, ite_eq_right h]
  exact far_le.trans (by tfast)

lemma far_cap (hx : v ∈ s.skin.dom) : s.skin.cap ⊆ s.farDirs v := by
  have h := hx.1.1
  exact fun _ hv =>
    ⟨le_trans hv.1.1 (inv_anti₀ (t_pos h) ((t_one h).trans (by tfast))),
     le_trans hv.1.2 (inv_anti₀ (far_pos h) (far_one.trans (by tfast))), hv.2⟩

lemma far_max (ht : t ∈ s.tile.dom) : (s.farFreq t x)⁻¹ ≤ ‖Dawn‖ / ‖B‖ :=
  (inv_anti₀ (by tfast) (far_lo ht)).trans_eq (inv_div ..)

lemma far_in_seam (hx : v ∈ s.skin.dom) : s.farDirs v ⊆ seamDirs v :=
  fun _ h =>
    ⟨h.1.trans ((inv_anti₀ (by tfast) (t_lo hx.1.1)).trans_eq (inv_div ..)),
      h.2.1.trans (far_max hx.1.1), h.2.2⟩

lemma far_earlier (ht : t ∈ s.tile.dom) (hu : u ∈ s.tile.dom) (he : u ≤ t) :
    s.farFreq u x ≤ s.farFreq t x := by
  by_cases h : s.Focusing t
  · rw [h.far, (h.back he).far, ← floor_focus ht h, ← floor_focus hu (h.back he)]
    exact div_le_div_of_nonneg_left bp.le (pp.trans_le (le_max_right ..))
      (max_le_max (floor_back ht he) le_rfl)
  rw [farFreq, farFreq, ite_eq_right h]
  split
  · refine (div_le_div_of_nonneg_left bp.le pp (le_max_right ..)).trans ?_
    split <;> tfast
  · exact le_rfl

variable [Params] [FarApart] [EmissionCurve.Props]

lemma far_shift (ht : t ∈ s.tile.dom) (hu : ‖u - t‖ ≤ (s.tFreq t)⁻¹)
    (hy : ‖y - x‖ ≤ buffer) :
    s.farFreq u y = s.farFreq t x := by
  by_cases h : s.Focusing t
  · rw [h.far, ((focus_iff ht hu).mpr h).far, um_eq_of_near (hu.trans_lt (h.t_inv ht))]
  unfold farFreq
  rw [ite_eq_right h, ite_eq_right (mt (focus_iff ht hu).mp h)]
  classical
  exact if_congr (broad_shaded.iff hy).symm rfl rfl

omit [Params] [FarApart] [EmissionCurve.Props] in
lemma far_eq (hx : Valley x) (hy : ‖y - bar x‖ ≤ buffer) :
    s.farFreq t x = s.zFreq t y := by
  have h : ‖y - bar x‖ < ‖bar x‖ :=
    hy.trans_lt (lt_of_lt_of_le (by tfast) hx.2)
  have big : ‖P‖ ≤ ‖y‖ := by rw [um_eq_of_near h]; exact le_trans (by tfast) hx.2
  unfold farFreq zFreq
  split
  · rw [min_eq_left big]
  change _ = min 1 (_ / min ‖P‖ _)
  rw [min_eq_left (big.trans (le_max_right ..)), Width.zNum]
  by_cases hb : bar x < 0
  · rw [ite_eq_left ⟨hx, hb⟩, ite_eq_left ((sign_of_small h).mpr hb), min_eq_right (by tfast)]
  · rw [ite_eq_right (mt And.right hb), ite_eq_right
      (mt (sign_of_small h).mp hb), min_eq_right (by tfast)]

end Far

/-! ### Coarse rates -/

abbrev coarseTime (t) := min ‖physK‖ (cost 0.002 / floorTime t)

lemma coarse_pos : 0 < coarseTime t :=
  lt_min (by tfast) (div_pos (by tfast) floor_pos)

lemma coarse_le : coarseTime t ≤ ‖physK‖ := min_le_left ..

lemma coarse_bound : coarseTime t ≤ cost 0.002 / floorTime t := min_le_right ..

lemma t_coarse (ht : t ∈ s.tile.dom) : s.tFreq t ≤ coarseTime t :=
  le_min ((t_one ht).trans (by tfast))
    ((emissionTimescale_bound ht).trans (div_le_div_of_nonneg_right (by tfast) floor_pos.le))

lemma coarse_back (ht : t ∈ s.tile.dom) (hu : u ≤ t) : coarseTime u ≤ coarseTime t :=
  min_le_min le_rfl (div_le_div_of_nonneg_left (by tfast) floor_pos (floor_back ht hu))

lemma coarse_cap : s.flimsy.cap ⊆ coarseDirs v :=
  fun _ h =>
    ⟨h.1.1.width.trans (inv_anti₀ coarse_pos coarse_le),
     h.1.2.width.trans (inv_anti₀ coarse_pos coarse_le), h.2.width⟩

lemma coarse_in_far [EmissionCurve] (hx : v ∈ s.skin.dom) : coarseDirs v ⊆ s.farDirs v :=
  fun _ h =>
    ⟨h.1.trans (inv_anti₀ (t_pos hx.1.1) (t_coarse hx.1.1)),
     h.2.1.trans (inv_anti₀ (far_pos hx.1.1)
       ((far_le_t hx.1.1).trans (t_coarse hx.1.1))),
     h.2.2.trans physK_le⟩

end Segment
end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
