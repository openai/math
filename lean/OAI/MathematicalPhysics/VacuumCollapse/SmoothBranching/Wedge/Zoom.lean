module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Asymptotically aligned operators

Hh and V.H. We work on a sector in the aligned chart, with the pure and
smooth classes of `Defs`. `Zoom` packages a wave operator expansion in
comoving variables, to its leading term. In particular, one power cost
on pure fields; an extra gain after subtracting the indicial operator.
All expansions are used differentially.

`InverseGap` adds hypotheses allowing indicial inversion. We have
a corresponding inverse modulo smooth fields, also with twist.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open WJ Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable (l : V 4 → LC ι ℝ)

def applyLC (u : V 4 → ι → ℝ) (x : V 4) : ι → ℝ :=
  (l x).resid (j2 u x)

def redLC (t : ℝ) : LC ι ℝ :=
  l (tx t 0)

def indC (t : ℝ) : ℝ :=
  -2 * (redLC l t).w

end

section
variable (r : Frame.Rates) (l : V 4 → LC ι ℝ)

def indR (t : ℝ) : Matrix ι ι ℝ :=
  (redLC l t).redR r

def topLC (x : V 4) : LC ι ℝ :=
  (redLC l (x 0)).leading r

end

/-- Region for the zoomed operator expansion.

In the band we ask only about the scale adapted to the angular radius.
Below the band we allow larger scales too. -/
structure ZoomAt (S : Hy Sector) (p : Hy ℝ) (x : Hy (V 4)) : Prop where
  domain : Ev (S.r.roll p x ∈ S.domain)
  sp_bound : ‖sp x‖ ≲ 1
  d_bound : S.r.d p (x 0) ≲ 1
  adapted : S.r.d p (x 0) ≲ S.ρ (sp (S.r.roll p x)) ∨ Ev (S.r.roll p x ∈ S.lower)

/-- Asymptotically aligned with gain `δ` and amplitude bound `A`.

Use also with a first variation operator (so no nondegeneracy conditions).
Only uses `l` on the open sector and on the red ray. -/
structure Zoom (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ))
    (δ : Hy ℝ) (l : Hy (V 4 → LC ι ℝ)) : Prop where
  valid : WValid S
  delta : δ ≐ 1
  pos : Ev (0 < δ)
  red (t : Hy ℝ) : Ev (t ∈ S.time) → AllJetAt B (A t) (redLC l) t
  error {p : Hy ℝ} {x : Hy (V 4)} : ZoomAt S p x →
    AllJetAt B (A (x 0) * S.r.d p (x 0) ^ δ) (S.r.zLC p l - topLC S.r l) x

/-- Along with the zoom expansion, a weight gap for the indicial inverse. -/
structure InverseGap (B : Budget) (S : Hy Sector) (δ : Hy ℝ) (l : Hy (V 4 → LC ι ℝ))
    (A : Hy (ℝ → ℝ)) (b : Hy ℝ) : Prop where
  zoom : Zoom B S 1 δ l
  ind : Indicial B S (indC l) (indR S.r l) A b
  cont : Ev (ContinuousOn A S.time)

variable {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b δ : Hy ℝ}
variable {l : Hy (V 4 → LC ι ℝ)}

lemma InverseGap.mono_b (h : InverseGap B S δ l A b)
    {b' : Hy ℝ} (hbb : Ev (b ≤ b')) (hwt : b' ≲ 1) : InverseGap B S δ l A b' :=
  ⟨h.zoom, h.ind.mono_b hbb hwt, h.cont⟩

structure Zoom.Rules (B : Budget) (S : Hy Sector) (A : Hy (ℝ → ℝ))
    (δ : Hy ℝ) (l : Hy (V 4 → LC ι ℝ)) : Prop where
  total {p : Hy ℝ} {x : Hy (V 4)} : ZoomAt S p x →
    AllJetAt B (A (x 0)) (S.r.zLC p l) x
  principal (i j : Fin 4) :
    WBand B S A (S.r.weight4 i + S.r.weight4 j - 1) (fun x => (l x).a i j)
  op {A' : Hy (ℝ → ℝ)} {b : Hy ℝ} {u : Hy (V 4 → ι → ℝ)} :
    WPure B S A' b u → WPure B S (A * A') (b - 1) (applyLC l u)
  diff {A' : Hy (ℝ → ℝ)} {b : Hy ℝ} {u : Hy (V 4 → ι → ℝ)} :
    Ev (∀ t ∈ S.time, indC l t ≠ 0) →
    WPure B S A' b u →
    WPure B S (A * A') (b - 1 + δ)
      (applyLC l u - lzero S.r (indC l) (indR S.r l) u)

class ZoomAPI : Prop where
  rules {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {δ : Hy ℝ}
      {l : Hy (V 4 → LC ι ℝ)} :
      Zoom B S A δ l → Zoom.Rules B S A δ l

  gap {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b δ : Hy ℝ}
      {l : Hy (V 4 → LC ι ℝ)}
      (h : Zoom B S 1 δ l)
      (htime : Ev (IsLowerSet S.time))
      (hb : b ≲ 1)
      (hc : ∀ t : Hy ℝ, Ev (t ∈ S.time) → 1 ≲[B] indC l t)
      (hcont : Ev (ContinuousOn A S.time))
      (hpos : Ev (∀ t ∈ S.time, 0 < A t))
      (hloc : ∀ s t : Hy ℝ, Ev (s ∈ S.time) → Ev (t ∈ S.time) → Ev (|s - t| ≤ 1) →
        A s ≲[B] A t)
      (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ s t : Hy ℝ, Ev (t ∈ S.time) → Ev (s ≤ t) →
        ‖Micro.ampAlong (indR S.r l) s t‖ * A s ≲[B]
          Real.exp ((b * S.r.κ - ε) * (t - s)) * A t) :
      InverseGap B S δ l A b

  /-- Improved-weight source gives improved weight. -/
  gain {ι : Type} [Fintype ι] [DecidableEq ι]
      {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b b' δ : Hy ℝ}
      {l : Hy (V 4 → LC ι ℝ)} {u : Hy (V 4 → ι → ℝ)}
      (h : InverseGap B S δ l A b)
      (hu : WPure B S A b u) (hb' : b' ≲ 1)
      (hf : WField B S A (b' - 1) (applyLC l u)) :
      WPure B S A b' u

namespace Zoom
export ZoomAPI (rules gap)
end Zoom

namespace InverseGap
export ZoomAPI (gain)
end InverseGap

/-! ## Inverse modulo smooth fields

An ordinary operation, not a choice depending on the external family.
The construction preserves echoes; the echo result here concerns ordinary
inputs satisfying the estimates, not merely families satisfying them externally.
-/

namespace Correct

local notation "H" => V 4 → ι → ℝ

abbrev Op (ι : Type) :=
  Sector → (V 4 → LC ι ℝ) → ℝ → (ℝ → ℝ) → ℝ → ℝ →
  Cx (V 4 → ι → ℝ) → Cx (V 4 → ι → ℝ)

structure Works (T : Op ι) : Prop where
  support (S l δ A b ε f w) {x} :
    ε ≤ ‖sp x‖ → T S l δ A b ε f w x = 0
  solves {B : Budget} {S : Hy Sector} {A : Hy (ℝ → ℝ)} {b δ : Hy ℝ}
      {l : Hy (V 4 → LC ι ℝ)} {ε : ℝ} {f : Hy (Cx H)}
      (h : InverseGap B S δ l A b) (hε : 0 < ε)
      (hf : ∀ w : ℂ, WField B S A (b - 1) (f w)) (w : ℂ) :
      WPure B S A b (T S l δ A b ε f w) ∧
      WSmooth B S.domain A (applyLC l (T S l δ A b ε f w) - f w)
  echo {S : Sector} {A : ℝ → ℝ} {b δ : ℝ} {l : V 4 → LC ι ℝ}
      {P ε : ℝ} {z : ℂ} {f : Cx H}
      (h : InverseGap .base S δ l A b) (hε : 0 < ε)
      (hf : ∀ w, WField.Std S A (b - 1) (f w))
      (htime : S.time = Set.univ)
      (hl : ∀ t y, y ∈ S.space ∨ y = 0 → l (tx (t + P) y) = l (tx t y))
      (he : ∀ w t y, y ∈ S.space → f w (tx (t + P) y) = f (w * z) (tx t y)) (w t y) :
      T S l δ A b ε f w (tx (t + P) y) = T S l δ A b ε f (w * z) (tx t y)

end Correct

class CorrectAPI : Prop where
  exists_op (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ T : Correct.Op ι, Correct.Works T

namespace Sector

/-- Correct a source modulo smooth fields. Arguments
`S.correct l δ A b ε f` include the amplitude, *output* weight, and support radius. -/
@[no_expose] def correct : Correct.Op ι :=
  Classical.epsilon Correct.Works

lemma correct_works [CorrectAPI] : Correct.Works (correct (ι := ι)) :=
  Classical.epsilon_spec (CorrectAPI.exists_op ι)

end Sector

/-! ## Changing bounds -/

lemma ZoomAt.time {p : Hy ℝ} {x : Hy (V 4)} (h : ZoomAt S p x) :
    Ev (x 0 ∈ S.time) :=
  h.domain.mono fun hx => hx.1

lemma Zoom.mono_budget {B' : Budget} (h : Zoom B S A δ l) (hle : B ≤ B') :
    Zoom B' S A δ l :=
  { h with
    red := fun t ht => (h.red t ht).mono_budget hle
    error := fun hx => (h.error hx).mono_budget hle }

lemma Zoom.mono {A' : Hy (ℝ → ℝ)} (h : Zoom B S A δ l)
    (hle : ∀ t : Hy ℝ, Ev (t ∈ S.time) → A t ≲[B] A' t) :
    Zoom B S A' δ l :=
  { h with
    red := fun t ht => (h.red t ht).mono (hle t ht)
    error := fun hx => (h.error hx).mono (.mul (hle _ hx.time) .rfl) }

lemma InverseGap.mono_budget {B' : Budget} (h : InverseGap B S δ l A b) (hle : B ≤ B') :
    InverseGap B' S δ l A b := by
  refine ⟨h.zoom.mono_budget hle, { h.ind with
    local_bound := fun s t hs ht hd => (h.ind.local_bound s t hs ht hd).mono hle
    jet_c := fun t ht => (h.ind.jet_c t ht).mono_budget hle
    jet_inv := fun t ht => (h.ind.jet_inv t ht).mono_budget hle
    jet_R := fun t ht => (h.ind.jet_R t ht).mono_budget hle
    gap := ?_ }, h.cont⟩
  obtain ⟨ε, he, hg⟩ := h.ind.gap
  exact ⟨ε, he, fun s t ht hst => (hg s t ht hst).mono hle⟩

lemma Zoom.congr {l' : Hy (V 4 → LC ι ℝ)} (h : Zoom B S A δ l)
    (hd : Ev (Set.EqOn l' l S.domain))
    (hr : Ev (Set.EqOn (redLC l') (redLC l) S.time)) :
    Zoom B S A δ l' := by
  refine { h with red := fun t ht => (h.red t ht).congr ?_
                  error := fun hx => (h.error hx).congr ?_ }
  · filter_upwards [h.valid.valid, ht, hr] with _ hv ht hr
    filter_upwards [hv.time.mem_nhds ht] with y hy using hr hy
  · filter_upwards [h.valid.valid, hx.domain, hd, hr] with _ hv hx hd hr
    filter_upwards [((Frame.Rates.contDiff_roll (k := 0) _ _).continuous.continuousAt.eventually
      (hv.isOpen_domain.eventually_mem hx))] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, Frame.Rates.zLC, Frame.Rates.zLC, hd hy, topLC, topLC,
      hr (show y 0 ∈ S.time from hy.1)]

/-! ## Roll and zoom charts

On the band these two charts can be used interchangeably for jet bounds,
at comparable scale. We give some helpers for changing variables.
-/

section

variable {x y a : Hy ℝ}

private lemma std_ceil (h : a ≲ 1) : Std 0 ⌈a⌉₊ := by
  obtain ⟨C, _, h⟩ := h
  refine (Std.const ⌈C⌉₊).of_le ?_
  simp only [abs_one, mul_one] at h
  exact h.mono fun h => Nat.ceil_mono ((le_abs_self _).trans h)

private lemma std_pow (B : Budget) : B.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  have he : Ev (x ^ d = x ^ n) := hn.mono fun h => by rw [h]
  exact .trans (.of_ev_eq he) (by simpa only [one_pow] using hx.pow n)

lemma rpow_bound_budget (h : x ≲[B] y) (hy : Ev (0 ≤ y)) (ha : a ≲ 1) (hp : Ev (0 ≤ a)) :
    x ^ a ≲[B] y ^ a :=
  h.rpow' (std_pow B) (std_ceil ha) hp hy

lemma rpow_same_budget (h : x ≐[B] y) (hx : Ev (0 < x)) (hy : Ev (0 < y)) (ha : a ≲ 1) :
    x ^ a ≐[B] y ^ a :=
  h.rpow' (std_pow B) (std_ceil ha.abs) hx hy

lemma rpow_bound (h : x ≲ y) (hy : Ev (0 ≤ y)) (ha : a ≲ 1) (hp : Ev (0 ≤ a)) :
    x ^ a ≲ y ^ a :=
  Budget.bound_base.mp (rpow_bound_budget (Budget.bound_base.mpr h) hy ha hp)

lemma rpow_same (h : x ≐ y) (hx : Ev (0 < x)) (hy : Ev (0 < y)) (ha : a ≲ 1) :
    x ^ a ≐ y ^ a := by
  have hb : x ≐[Budget.base] y := ⟨Budget.bound_base.mpr h.1, Budget.bound_base.mpr h.2⟩
  have hr := rpow_same_budget hb hx hy ha
  exact ⟨Budget.bound_base.mp hr.1, Budget.bound_base.mp hr.2⟩

end

lemma weight_bound (hs : WValid S) (i : Hy (Fin 3)) : S.r.weight i ≲ 1 := by
  refine .of_abs_le (hs.valid.mono fun hs => ?_)
  have h := hs.weights.weight4 i.succ
  rw [Frame.Rates.weight4_succ] at h
  rw [abs_of_nonneg h.1, abs_one]
  exact h.2

section

variable (r : Frame.Rates)

lemma sp_roll (p : ℝ) (x : V 4) : sp (r.roll p x) = r.dil (x 0 - p) * sp x :=
  sp_tx _ _

lemma sp_unroll (p : ℝ) (x : V 4) :
    sp (r.unroll p x) = (r.dil (x 0 - p))⁻¹ * sp x := by
  ext i
  change r.unroll p x i.succ = (r.dil _ i)⁻¹ * _
  rw [Frame.Rates.unroll_apply, Frame.Rates.dil4_succ, ← neg_sub (x 0), Frame.Rates.dil_neg]
  rfl

variable {r}

lemma scale_d (hr : r.Weights) (p t : ℝ) :
    r.scale (r.d p t) = r.dil (t - p) :=
  hr.scale_exp _

lemma Sector.Valid.ρ_roll {S : Sector} (hs : S.Valid) (p : ℝ) (x : V 4) :
    S.ρ (sp (S.r.roll p x)) = S.r.d p (x 0) * S.ρ (sp x) := by
  rw [sp_roll, ← scale_d hs.weights, hs.ρ_scale (S.r.d_pos ..)]

end

variable {p : Hy ℝ} {x y : Hy (V 4)}

lemma ev_d_pos (r : Hy Frame.Rates) (p t : Hy ℝ) : Ev (0 < r.d p t) :=
  .of_forall (r.d_pos ..)

namespace WValid

lemma rho_pos (hs : WValid S) (hx : Ev (x ∈ S.band)) :
    Ev (0 < S.ρ (sp x)) := by
  filter_upwards [hs.valid, hx] with _ hs hx using hs.ρ_pos hx

lemma rho_bound (hs : WValid S) (hx : Ev (x ∈ S.band)) :
    S.ρ (sp x) ≲ 1 := by
  refine .of_le ((hs.rho_pos hx).mono le_of_lt) ?_
  filter_upwards [hs.valid, hx] with _ hs hx using (hs.ρ_lt_one_band hx).le

lemma exists_roll (hs : WValid S) (hx : Ev (x ∈ S.band)) :
    ∃ p : Hy ℝ, Ev (S.r.d p (x 0) = S.ρ (sp x)) := by
  refine ⟨x 0 - Real.log (S.ρ (sp x)) / S.r.κ, ?_⟩
  filter_upwards [hs.valid, hx] with _ hs hx
  rw [Frame.Rates.d_eq, sub_sub_cancel, div_mul_cancel₀ _ hs.κ.ne', Real.exp_log (hs.ρ_pos hx)]

lemma dil_same (hs : WValid S) {d t : Hy ℝ} (hd : S.r.d p t ≐ d)
    (hp : Ev (0 < d)) (i : Hy (Fin 3)) :
    S.r.dil (t - p) i ≐ S.r.scale d i := by
  have he : Ev (S.r.dil (t - p) i = S.r.d p t ^ S.r.weight i) :=
    hs.valid.mono fun hv => congrFun (scale_d hv.weights p t).symm i
  exact (SameOrder.of_ev_eq he).trans (rpow_same hd (ev_d_pos ..) hp (weight_bound hs i))

lemma unroll_sp (hs : WValid S) (hy : Ev (y ∈ S.band))
    (hd : S.r.d p (y 0) ≐ S.ρ (sp y)) : ‖sp (S.r.unroll p y)‖ ≲ 1 := by
  suffices AllJetAt .base 1 (fun _ : ℝ => sp (S.r.unroll p y)) 0 from
    Budget.bound_base.mp this.val
  simp_rw [sp_unroll]
  refine .pi fun i => .const (Budget.bound_base.mpr ?_)
  simp only [Pi.mul_apply, Pi.inv_apply, Real.norm_eq_abs]
  have hp := (hs.coord hy i).trans (hs.dil_same hd (hs.rho_pos hy) i).2
  exact .abs (.trans (.mul .rfl hp)
    (.of_ev_eq (.of_forall (inv_mul_cancel₀ (S.r.dil_pos ..).ne'))))

lemma zoomAt_unroll (hs : WValid S) (hy : Ev (y ∈ S.band))
    (hd : S.r.d p (y 0) ≐ S.ρ (sp y)) : ZoomAt S p (S.r.unroll p y) where
  domain := by
    simp only [Frame.Rates.roll_unroll]
    exact hy.mono fun h => h.1
  sp_bound := hs.unroll_sp hy hd
  d_bound := hd.1.trans (hs.rho_bound hy)
  adapted := Or.inl (by simpa only [Frame.Rates.roll_unroll, Frame.Rates.unroll_time] using hd.1)

end WValid

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : Hy E}

lemma jet_sub_id : AllJetAt B 1 (fun v => v - z) z := by
  simpa only [sub_eq_neg_add] using AllJetAt.comp_add_left (b := B) (x := z) (-z)
    (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))

lemma jet_exp {t : Hy (E → ℝ)} (ht : AllJetAt B 1 (fun v => t v - t z) z) :
    AllJetAt B (Real.exp (t z)) (fun v => Real.exp (t v)) z := by
  have he : AllJetAt B 1 Real.exp (t z - t z) :=
    .of_compact (s := {0}) isCompact_singleton (fun _ _ => Real.contDiff_exp.contDiffAt)
      (.of_forall (Set.mem_singleton_iff.mpr (sub_self _)))
  have := (ht.comp_left he).const_smul (c := Real.exp (t z)) .rfl
  simpa only [mul_one, smul_eq_mul, ← Real.exp_add, add_sub_cancel] using this

lemma jet_aff_exp {t : Hy (E → ℝ)} (ht : AllJetAt B 1 (fun v => t v - t z) z)
    (p : Hy ℝ) {a : Hy ℝ} (ha : a ≲[B] 1) :
    AllJetAt B (Real.exp ((t z - p) * a)) (fun v => Real.exp ((t v - p) * a)) z := by
  apply jet_exp (t := fun v => (t v - p) * a)
  simp only [← sub_mul, sub_sub_sub_cancel_right]
  simpa only [mul_one] using ht.mul (.const ha.abs)

lemma jet_aff_exp_inv {t : Hy (E → ℝ)} (ht : AllJetAt B 1 (fun v => t v - t z) z)
    (p : Hy ℝ) {a : Hy ℝ} (ha : a ≲[B] 1) :
    AllJetAt B (Real.exp ((t z - p) * a))⁻¹ (fun v => (Real.exp ((t v - p) * a))⁻¹) z := by
  simpa only [mul_neg, Real.exp_neg] using jet_aff_exp ht p ha.neg

lemma WValid.jet_roll_sp (hs : WValid S)
    {X : Hy (E → V 4)} (hsp : AllJetAt B 1 (fun v => sp (X v)) z)
    (ht : AllJetAt B 1 (fun v => X v 0 - X z 0) z) (p : Hy ℝ) (i : Fin 3) :
    AllJetAt B (S.r.dil (X z 0 - p) i)
      (fun v => sp (S.r.roll p (X v)) i) z := by
  simp only [sp_roll, Pi.mul_apply]
  have hd := jet_aff_exp (t := fun v => X v 0) ht p (B.of_bound (hs.speed_bound i))
  have hm := hd.mul (hsp.apply i)
  simp only [mul_one] at hm
  exact hm

end

lemma jet_sp (hx : ‖sp x‖ ≲[B] 1) :
    AllJetAt B 1 sp x :=
  AllJetAt.of_clm (L := spCLM 3) (.const _) hx

namespace WValid

lemma rollToZoom (hs : WValid S) (hy : Ev (y ∈ S.band))
    (hd : S.r.d p (y 0) ≐ S.ρ (sp y)) :
    AllJetAt B 1 (S.unzoom y ∘ S.r.roll p) (S.r.unroll p y) := by
  have ht : AllJetAt B 1 (fun v => v 0 - y 0) (S.r.unroll p y) :=
    (jet_sub_id (z := S.r.unroll p y)).apply 0
  apply AllJetAt.pi
  intro i
  simp only [Function.comp_apply, Sector.unzoom, Frame.Rates.scaleL_apply, Pi.mul_apply,
    Pi.sub_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [Frame.Rates.scale4_zero, one_mul, Frame.Rates.roll_time] using ht
  · have hroll := hs.jet_roll_sp (X := id) (jet_sp (B.of_bound (hs.unroll_sp hy hd))) ht p i
    have h := (hroll.mono (B.of_bound (hs.dil_same hd (hs.rho_pos hy) i).1)).sub
      (.const (B.of_bound (hs.coord hy i).abs))
    refine (h.const_smul (c := S.r.scale (S.ρ (sp y))⁻¹ i) .rfl).mono (.of_ev_eq ?_)
    filter_upwards [hs.rho_pos hy] with _ hp
    rw [Frame.Rates.scale_inv _ hp.le, Pi.inv_apply, inv_mul_cancel₀ (S.r.scale_pos hp _).ne']

lemma zoomToRoll (hs : WValid S) (hy : Ev (y ∈ S.band))
    (hd : S.r.d p (y 0) ≐ S.ρ (sp y)) :
    AllJetAt B 1 (fun v => S.r.unroll p (S.zoom y v) - S.r.unroll p y) 0 := by
  have hid : AllJetAt B 1 (fun v : V 4 => v) 0 := .id (.const _)
  have ht : AllJetAt B 1 (fun v => S.zoom y v 0 - S.zoom y 0 0) 0 := by
    simpa [Sector.zoom] using hid.apply 0
  apply AllJetAt.pi
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [Sector.zoom_zero, Pi.sub_apply, Frame.Rates.unroll_time] using ht
  · have hdil := jet_aff_exp_inv (t := fun v => S.zoom y v 0) ht p (B.of_bound (hs.speed_bound i))
    simp only [Sector.zoom_zero] at hdil
    have hx := (WBand.coord (B := B) hs i) y hy
    simp only [Pi.one_apply, one_mul] at hx
    have hx' := hx.mono (B.of_bound (hs.dil_same hd (hs.rho_pos hy) i).2)
    have hu : AllJetAt B 1 (fun v => sp (S.r.unroll p (S.zoom y v)) i) 0 := by
      simp only [sp_unroll, Pi.mul_apply, Pi.inv_apply]
      exact (hdil.mul hx').mono (.of_ev_eq (.of_forall (inv_mul_cancel₀ (S.r.dil_pos ..).ne')))
    have hv := hu.val
    simp only [Sector.zoom_zero] at hv
    exact hu.sub (.const hv)

variable {a : Hy ℝ} {E P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma roll_iff {f : Hy (V 4 → E)}
    (hs : WValid S) (hy : Ev (y ∈ S.band)) (hd : S.r.d p (y 0) ≐ S.ρ (sp y)) :
    AllJetAt B a (f ∘ S.r.roll p) (S.r.unroll p y) ↔
    AllJetAt B a (f ∘ S.zoom y) 0 := by
  constructor
  · intro h
    have h' := AllJetAt.comp_centered (f := S.r.unroll p ∘ S.zoom y) (x := 0)
      (g := f ∘ S.r.roll p) (b := B) (A := a)
      (by simpa using h) (by simpa using hs.zoomToRoll hy hd)
    simpa only [Function.comp_def, Frame.Rates.roll_unroll] using h'
  · intro h
    refine ((hs.rollToZoom hy hd).comp_left (g := f ∘ S.zoom y) (by simpa using h)).congr ?_
    filter_upwards [hs.valid, hy] with _ hs hy
    simp only [Function.comp_def, hs.zoom_unzoom hy]
    exact .rfl

private lemma pair_center {q : Hy P} {g : Hy (V 4 → V 4)}
    (h : AllJetAt B 1 (fun u => g u - g x) x) :
    AllJetAt B 1 (fun z : P × V 4 => (z.1, g z.2) - (q, g x)) (q, x) := by
  have hid := jet_sub_id (B := B) (z := (q, x))
  exact hid.fst.prodMk (AllJetAt.comp_centered (f := Prod.snd) h hid.snd)

lemma roll_iff_pair {q : Hy P} {f : Hy (P → V 4 → E)}
    (hs : WValid S) (hy : Ev (y ∈ S.band)) (hd : S.r.d p (y 0) ≐ S.ρ (sp y)) :
    AllJetAt B a (fun z : P × V 4 => f z.1 (S.r.roll p z.2)) (q, S.r.unroll p y) ↔
    AllJetAt B a (fun z : P × V 4 => f z.1 (S.zoom y z.2)) (q, 0) := by
  constructor
  · intro h
    have h' := AllJetAt.comp_centered (f := fun z : P × V 4 => (z.1, S.r.unroll p (S.zoom y z.2)))
      (x := (q, 0)) (g := fun z => f z.1 (S.r.roll p z.2)) (b := B) (A := a)
      (by simpa using h)
      (pair_center (g := S.r.unroll p ∘ S.zoom y) (by simpa using hs.zoomToRoll hy hd))
    simpa using h'
  · intro h
    refine (AllJetAt.comp_centered (f := fun z : P × V 4 => (z.1, S.unzoom y (S.r.roll p z.2)))
      (g := fun z => f z.1 (S.zoom y z.2)) (by simpa using h)
      (pair_center (g := S.unzoom y ∘ S.r.roll p)
        (by simpa [Function.comp_def] using hs.rollToZoom hy hd))).congr ?_
    filter_upwards [hs.valid, hy] with _ hs hy
    simp only [hs.zoom_unzoom hy]
    exact .rfl

end WValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
