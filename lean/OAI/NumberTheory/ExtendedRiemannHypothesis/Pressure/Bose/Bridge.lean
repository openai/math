module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure

/-!
# From sector operations to Bose pressure comparisons

We give some variants of the sector kernel lemma used to prove the Bose laws.
For coefficient calculations it helps to work over the pricing field after
sending each signal to a series.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]

/-! ## Coefficient formulas -/

/-- Realize a signal as a series at a label. -/
def series (P : Pricing R K) (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map P.map))

section
variable (P : Pricing R K) (l : L)

lemma series_def (z : Signal R L X) :
    series P l z = ↑(Signal.map P.map z l) := rfl

lemma series_C (z : L → R) :
    series P l (X := X) (Signal.C z) = MvPowerSeries.C (P.map (z l)) := by
  rw [series_def, Signal.map_C, Signal.C_apply, MvPolynomial.coe_C]
  rfl

lemma series_var (x : X) : series P l (Signal.var x) = MvPowerSeries.X x := by
  rw [series_def, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma series_rename [Finite X] (f : X → Y) (z : Signal R L X) :
    series P l (Signal.rename f z) = MvPowerSeries.rename f (series P l z) := by
  rw [series_def, Signal.map_rename, Signal.rename_apply,
    series_def, MvPowerSeries.rename_coe]

end

section

variable (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)

/-- Single-copy coefficients for this pricing and weight. -/
def entry (l : L) (d : Deg X T.I) : K :=
  MvPowerSeries.coeff d.1 (w l * series P l (T.powers d.2))

/-- The priced graded array. -/
def table : Graded K L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.entry P w

/-- We can always work with this array. -/
lemma table_pressure [Finite L] [Finite X] :
    (T.table P t w).pressure P.price = T.press P t w := by
  have h : T.table P t w = (T.map P.map).graded t w := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X =>
      MvPowerSeries.coeff d.1 (w l * (z l : MvPowerSeries X K))) (T.powers_map P.map d.2).symm
  rw [h]
  rfl

/-- Degree leg placement. Independent of prices etc. -/
def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0 1).degreeView

lemma seat_rel [Finite X] (s : OAI.NumberTheory.Transcendence.Tensor.Plane) (d e : Deg X T.I) :
    T.seat.rel s d e ↔
      (∀ x, s = (T.row x).site → d.1 x = e.1 x) ∧
      (∀ i, s = (T.loc i).site → d.2 i = e.2 i) := Iff.rfl

end

/-! ## Kernel comparisons -/

variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)
  (T : Bose R L X) (U : Bose R L Y)
  (w : BoseWeight K L X) (v : BoseWeight K L Y)

open Function

/-- Branching rule for pressure comparison. To produce target entries
(sum over branches indexed by `J`), each branch requests one source degree.
Require that the branch can be recovered (`pick`) and each site can check
its own degree coordinates (`hreq`); also allow local multipliers depending
on the label, target degree, and branch.

These are conditions on single-copy coefficients; sector estimates handle
the sums on arbitrary powers. -/
lemma press_le_branch {J : Type}
    (req : Deg Y U.I → J → Deg X T.I) (pick : Deg X T.I → J)
    (m : L → Deg Y U.I → J → R)
    (hl : U.label.center ≤ T.label.center)
    (hi : ∀ e j, pick (req e j) = j)
    (hreq : T.seat.comap (fun p => req p.2 (pick p.1)) ≤ T.seat.prod U.seat)
    (hm : (T.label.center.prod (T.seat.prod U.seat)).Pure (fun z =>
      m z.1 z.2.2 (pick z.2.1)))
    (hfin : ∀ l e, (support fun j => T.entry P w l (req e j) * P.map (m l e j)).Finite)
    (hc : ∀ l e, U.entry P v l e = ∑ᶠ j, T.entry P w l (req e j) * P.map (m l e j))
    (hs : ∀ l e j, T.entry P w l (req e j) * P.map (m l e j) ≠ 0 →
      U.score t e ≤ T.score t (req e j)) :
    U.press P t v ≤ T.press P t w := by
  classical
  -- Write the branch formula as a degree kernel.
  let k (l : L) (d : Deg X T.I) (e : Deg Y U.I) :=
    (if req e (pick d) = d then 1 else 0) * m l e (pick d)
  let g l e d := T.entry P w l d * P.map (k l d e)
  let f l e j := T.entry P w l (req e j) * P.map (m l e j)
  have hg l e j : g l e (req e j) = f l e j := by simp [g, k, hi, f]
  have hp l e d (hd : g l e d ≠ 0) : req e (pick d) = d := by
    by_contra h
    simp [g, k, h] at hd
  have bij l e : Set.BijOn (req e) (support (f l e)) (support (g l e)) := by
    refine ⟨fun j h => ?_, (LeftInverse.injective (hi e)).injOn, fun d h => ?_⟩
    · simpa only [mem_support, hg] using h
    · have r := hp l e d h
      exact ⟨pick d, by rwa [mem_support, ← hg, r], r⟩
  rw [← T.table_pressure, ← U.table_pressure, ← add_zero ((T.table ..).pressure P.price),
    ← EReal.coe_zero]
  refine (Graded.Law.press P.price).kernel _ _ _ P.integral k hl ?_ ?_ ?_ ?_
  · have sep : T.seat.Separates := (T.graded 0 1).degreeView_separates
    refine View.Pure.mul ?_ hm
    refine View.pure_eq sep ?_ ?_
    · exact fun _ _ _ h => hreq h.2
    · exact fun _ _ _ h => h.2.1
  · intro l e
    change (support (g l e)).Finite
    rw [← (bij l e).image_eq]
    exact (hfin l e).image _
  · intro l e
    change U.entry P v l e = ∑ᶠ d, g l e d
    refine (hc l e).trans (show (∑ᶠ j, f l e j) = _ from ?_)
    rw [← finsum_mem_support (f l e), ← finsum_mem_support (g l e)]
    exact finsum_mem_eq_of_bijOn _ (bij l e) fun _ _ => (hg _ _ _).symm
  · intro l d e h
    obtain ⟨j, hj, rfl⟩ := (bij l e).surjOn h
    rw [add_zero]
    exact hs l e j hj


/-- Deterministic request with local multipliers. -/
lemma press_le_pull (req : Deg Y U.I → Deg X T.I) (m : L → Deg Y U.I → R)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hm : (T.label.center.prod U.seat).Pure (fun z => m z.1 z.2))
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e) * P.map (m l e))
    (hs : ∀ l e, T.entry P w l (req e) * P.map (m l e) ≠ 0 →
      U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_branch P t T U w v (fun e _ => req e) (fun _ => ())
    (fun l e _ => m l e) hl (fun _ _ => rfl) (fun _ _ _ h => hreq h.2) ?_
    (fun _ _ => Set.toFinite _) (fun l e => ?_) (fun l e _ => hs l e)
  · exact hm.pull (W := T.label.center.prod (T.seat.prod U.seat))
      (f := fun z => (z.1, z.2.2)) (fun _ _ _ h => ⟨h.1, h.2.2⟩)
  · simpa [finsum_eq_sum_of_fintype] using hc l e

/-- Deterministic request without multipliers. -/
lemma press_le_copy (req : Deg Y U.I → Deg X T.I)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e))
    (hs : ∀ l e, T.entry P w l (req e) ≠ 0 → U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_pull P t T U w v req (fun _ _ => 1) hl hreq (View.pure_const ..) ?_ ?_
  · simpa using hc
  · simpa using hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
