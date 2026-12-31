module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Checking prices through the neck

For matched profiles in ADS qscreen. Price estimates on narrow bands on
the outside and inside suffice, by the rigidity from the convergent
Laurent-log expansions. This lets errors in matching be controlled even
in the intermediate region, given outer and inner controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

/- Implementation lemmas use uniform sections with the full parameter set as needed
for the theory contracts. -/

set_option linter.unusedSectionVars false

namespace HearWork
open scoped ZoomCalc.KGrow

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

theorem to_belt (hr : R.Valid j) {x : KV 4} (hp : 0 < rhoDisk x)
    (hx : High 0 (xRat R.P.s j x)) (hy : High 0 (yRat m R.T x)) :
    xRat R.P.s j x ∈ Neck.belt (gapScale R.P.s m R.T j (x 0)) := by
  have h := div_pos hp (b_pos hr (x 0))
  refine ⟨h, hx, ?_⟩
  rw [← ray_y hr (x 0) (rayDir x) (show 0 < xRat _ _ _ from h), ray_self hr]
  exact hy

theorem neck_all (hu : R.Mantle m j v u) (hr : R.Valid j) (θ t n) :
    Neck.Both (gapScale R.P.s m R.T j t) (ray R.P.s j u θ t n) :=
  (hu.neck t n).congr fun _ h => (hu.neutral _ (ray_mem hr n h).1 θ).symm

variable [ArcTheory] [KmanTheory] [Neck.ExpansionTheory] {q D : ℝ}

/-- Enough to test where either of the two radial variables X, Y
is not too small. -/
theorem check_ratios (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m)
    {d e} (hd : 0 < d) (he : 0 < e)
    (hp : ∀ θ x, x ∈ fieldSet m →
      ¬ Price d (xRat R.P.s j x) ∨ ¬ Price e (yRat m R.T x) → Price q (u θ x)) :
    R.FieldOK m j q u := by
  apply reprice hu hr hm
  intro θ x hx
  by_cases h : ¬ Price d (xRat R.P.s j x) ∨ ¬ Price e (yRat m R.T x)
  · exact hp θ x hx h
  rw [not_or, not_not, not_not] at h
  have hb := to_belt hr hx.1 (h.1.high hd) (h.2.high he)
  rw [← ray_self hr x]
  refine (neck_all hu.mantle hr θ (x 0) (rayDir x)).sentinel ?_ ?_ _ hb
  · intro r hr'
    refine ⟨d, hd, fun ξ hξ low =>
      (hp _ _ (ray_mem hr (rayDir x) hξ).2 (.inl ?_)).mono hr'.le⟩
    rw [ray_rat hr _ _ hξ.1]
    exact low
  · intro r hr'
    refine ⟨e, he, fun ξ hξ low =>
      (hp _ _ (ray_mem hr (rayDir x) hξ).2 (.inr ?_)).mono hr'.le⟩
    rw [ray_y hr _ _ hξ.1]
    exact low

theorem inner_test (ht : m ≠ 0 → High (-D) R.T) :
    ∃ e : ℝ, 0 < e ∧ ∀ x, ¬ Price e (yRat m R.T x) →
      m ≠ 0 ∧ Price (-D) (rhoDisk x / m) := by
  unfold yRat
  by_cases hm : m ≠ 0
  · obtain ⟨p, hp, h⟩ := ht hm
    exact ⟨_, sub_pos.mpr hp, fun _ low => ⟨hm, by zprice [h, low]⟩⟩
  · rw [not_ne_iff.mp hm, zero_mul]
    exact ⟨1, one_pos, fun _ low => (low (by rw [zero_div]; exact .zero)).elim⟩

theorem sentinel (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m)
    (hd : 2 * R.k < D) (ht : m ≠ 0 → High (-D) R.T)
    (hp : ∀ θ x, x ∈ fieldSet m → Test m D x → Price q (u θ x)) :
    R.FieldOK m j q u := by
  obtain ⟨e, he, inner⟩ := inner_test ht
  apply check_ratios hu hr hm (sub_pos.mpr hd) he
  intro θ x hx h
  refine hp θ x hx (h.imp ?_ (inner x))
  unfold xRat
  intro low
  zprice [low, inv_b hr (x 0), j_lt hr]

/-- Enough to test in an inner band as before and beyond the
outer-norm cutoff for a *higher* heat. -/
theorem sentinelHeat (hu : R.FieldOK m j v u) (hr : R.Valid j) (hm : Mass m)
    (_hd : 2 * R.k < D) (ht : m ≠ 0 → High (-D) R.T) {j'} (hj : j < j')
    (hp : ∀ θ x, x ∈ fieldSet m →
      1 ≤ xRat R.P.s j' x ∨ m ≠ 0 ∧ Price (-D) (rhoDisk x / m) → Price q (u θ x)) :
    R.FieldOK m j q u := by
  obtain ⟨e, he, inner⟩ := inner_test ht
  apply check_ratios hu hr hm (sub_pos.mpr hj) he
  intro θ x hx h
  refine hp θ x hx (h.imp ?_ (inner x))
  unfold xRat b
  intro low
  kgrow [hx.1, hr.plan.strip.pos (x 0), low]

/-! ## Outlook and Unity -/

variable [GenericTheory]

theorem makeOutlook : HearAPI.Outlook where
  perT := per_thru
  deck_thru := deck_thru
  price_thru hu hr hm θ _ hx := extrap_price hr hm hu θ (hu.price θ) hx
  lifts := lifts
  regularZ := regularZ
  germ hu hr _ x hx :=
    let ⟨d, hd, hi⟩ := exists_size _ x
    ⟨d, fun _ => thru_thick hr hx hd hi, germ hr hu hx hd hi⟩
  sentinel := sentinel
  reprice hu hr hm := reprice hu hr hm

theorem makeUnity (hid : ∀ x ∈ kTube, Box.turnT id x = x) : HearAPI.Unity where
  eval hu hs _ := eval hu hs
  agree := sync_thru
  joint hu hs _ := joint hu hs
  arc hu hs hm := arc hid hu hs hm
  reprice hu hs hm := reprice_scope hu hs hm
  sentinel hu hs hm hd ht hp := reprice_scope hu hs hm fun a ha =>
    (sentinel (eval hu hs a ha) (hs.range a ha) hm hd ht (hp a ha)).price

end HearWork

namespace Range.FieldOK

export HearWork (sentinelHeat)

end Range.FieldOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
