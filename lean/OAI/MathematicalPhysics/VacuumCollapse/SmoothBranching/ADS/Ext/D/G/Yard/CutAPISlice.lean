module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIYard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Transition waves: slice Fourier calculus

Projection to frequencies with given values off one mask clock, i.e.,
having these values on all the hard clocks, other mask clocks, and extra
clocks. Formula also as synthesis in the selected mask clock only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

open scoped ZoomCalc.ZRead

section
variable {A R B S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

variable [FourierTheory] {g : A → KC} {T : B → A}

/-- Translating along one clock family and projecting.
Frequency support on a fiber of the dual map. -/
theorem fourierCoeffZ_fiber (lift : Lifts g) (per : PeriodicZ g) (lt : Lifts T)
    {k : B} (ik : CartInt k) {j : A} (ij : CartInt j)
    {i : B} (ii : CartInt i) (dual : ∀ z, pairZ j (T z) = pairZ i z) :
    fourierCoeffZ (fun x => fourierCoeffZ (fun z => g (x + T z)) k) j =
      if k = i then fourierCoeffZ g j else 0 := by
  have lm : LiftsOn (fun x : A × B => g (x.1 + T x.2)) unitZ.set := by zread [lift, lt]
  refine (fourierCoeffZ_prod lm (j, k)).symm.trans ((fourierCoeffZ_prod' lm _).trans ?_)
  rw [← fourierCoeffZ_waveZ_smul (fourierCoeffZ g j) ii ik]
  dsimp only
  have e : ∀ z, fourierCoeffZ (fun x => g (x + T z)) j = waveZ i z • fourierCoeffZ g j :=
    fun z => by rw [fourierCoeffZ_translate lift per _ ij, waveZ, dual]; rfl
  rw [funext e]

theorem lifts_fiber (lift : Lifts g) (lt : Lifts T) (k : B) :
    Lifts (fun x => fourierCoeffZ (fun z => g (x + T z)) k) := by
  refine liftsOn_fourierCoeffZ ?_ (.const _)
  unfold Function.uncurry
  zread [lift, lt]

omit [FourierTheory] [Reps A R] [Reps B S] in
theorem periodic_fiber (per : PeriodicZ g) (T : B → A) (k : B) :
    PeriodicZ (fun x => fourierCoeffZ (fun z => g (x + T z)) k) := by
  intro x y iy
  have e : ∀ z, g (x + y + T z) = g (x + T z) :=
    fun z => by rw [add_right_comm]; exact per _ _ iy
  dsimp only
  rw [funext e]

theorem fiber_single (lift : Lifts g) (per : PeriodicZ g) (lt : Lifts T)
    {k : B} (ik : CartInt k) {j : A} (ij : CartInt j)
    (single : ∀ u, CartInt u → ∃ i, CartInt i ∧ (k = i ↔ u = j) ∧
      ∀ z, pairZ u (T z) = pairZ i z) :
    (fun x => fourierCoeffZ (fun z => g (x + T z)) k) =
      (fun x => waveZ j x • fourierCoeffZ g j) := by
  refine fourierCoeffZ_inj (lifts_fiber lift lt k) (periodic_fiber per T k) ?_ ?_ ?_
  · exact (((LiftsOn.const j).pairZ .id).wave).smul (.const _)
  · intro x y iy
    dsimp only
    rw [periodicZ_waveZ ij x y iy]
  · intro u iu
    obtain ⟨i, ii, iff, e⟩ := single u iu
    rw [fourierCoeffZ_fiber lift per lt ik iu ii e, fourierCoeffZ_waveZ_smul _ ij iu]
    simp only [iff]
    split
    · congr 1
    · rfl
end

variable [Request] [Design] [Forecast] {m : Menu} [E.Size]

abbrev maskClock (h : Hue m) := clock h .mask

theorem pairZ_mode (j k : Mode m K) : pairZ j k = j ⬝ᵥ k := by
  simp only [pairZ_pi, pairZ_k, dotProduct]

abbrev spot (h : Hue m) (t : K) : Mode m K :=
  Pi.single (maskClock h) t

variable (h : Hue m)

theorem spot_mask (t : K) : spot h t (maskClock h) = t := Pi.single_eq_same _ _
theorem spot_add (s t : K) : spot h (s + t) = spot h s + spot h t := Pi.single_add _ _ _
theorem pairZ_spot (k : Mode m K) (t) :
    pairZ k (spot h t) = k (maskClock h) * t := by rw [pairZ_mode, spot, dotProduct_single]

theorem lifts_spot : Lifts (spot h) := by
  have : spot h = (fun t i => if i = maskClock h then t else 0) := by
    funext t i; simp [spot, Pi.single_apply]
  rw [this]
  zread

theorem cartInt_spot {t : K} (it : CartInt t) : CartInt (spot h t) := by
  refine cartInt_pi.mpr fun i => ?_
  rw [spot, Pi.single_apply]
  split
  · exact it
  · exact .zero

theorem trim_sub (k : Mode m K) : trim h k = k - spot h (k (maskClock h)) := by
  funext i
  by_cases e : i = maskClock h
  · subst i
    simp [maskClock, trim, spot]
  · rw [trim, Function.update_of_ne e, Pi.sub_apply, spot,
      Pi.single_eq_of_ne e, sub_zero]

theorem lifts_trim : Lifts (trim h) := by
  rw [funext (trim_sub h)]
  zread [lifts_spot h]

theorem trim_mask (k : Mode m K) : trim h k (maskClock h) = 0 :=
  Function.update_self _ _ _

theorem trim_add (j k : Mode m K) : trim h (j + k) = trim h j + trim h k := by
  rw [trim_sub, Pi.add_apply, spot_add, add_sub_add_comm, trim_sub, trim_sub]

theorem pairZ_trim (j k : Mode m K) : pairZ j (trim h k) = pairZ (trim h j) k := by
  rw [trim_sub, trim_sub, pairZ_sub_right, pairZ_sub_left,
    pairZ_comm (spot h _), pairZ_spot, pairZ_spot, mul_comm]

theorem cartInt_trim {k : Mode m K} (ik : CartInt k) : CartInt (trim h k) :=
  trim_sub h k ▸ ik.sub (cartInt_spot h (cartInt_pi.mp ik _))

/-! ## Slice spectrum -/

variable {X : Type} {f : Mode m K × X → KC} {x : X}

variable [FourierTheory]

theorem lifts_slice' (lift : Lifts (fun θ => f (θ, x))) (k) :
    Lifts (fun θ => slice h f k (θ, x)) :=
  lifts_fiber lift (lifts_trim h) k

omit [FourierTheory] in
theorem periodic_slice' (per : PeriodicZ (fun θ => f (θ, x))) (k) :
    PeriodicZ (fun θ => slice h f k (θ, x)) :=
  periodic_fiber per (trim h) k

theorem mode_slice (lift : Lifts (fun θ => f (θ, x))) (per : PeriodicZ (fun θ => f (θ, x)))
    {j k} (ij : CartInt j) (ik : CartInt k) :
    Clock.mode (slice h f k) j x =
      if k = trim h j then Clock.mode f j x else 0 := by
  refine (fourierCoeffZ_fiber lift per (lifts_trim h) ik ij (cartInt_trim h ij)
    (pairZ_trim h j)).trans ?_
  split <;> rfl

section
variable (lift : Lifts (fun θ => f (θ, x))) (per : PeriodicZ (fun θ => f (θ, x)))
include lift per

theorem slice_mask_coeff (θ) {k} (ik : CartInt k) (hk : k (maskClock h) = 0) {t : K}
    (it : CartInt t) :
    fourierCoeffZ (fun u => slice h f k (θ + spot h u, x)) t =
      waveZ (k + spot h t) θ * Clock.mode f (k + spot h t) x := by
  have lm : LiftsOn (fun z : K × Mode m K => f (θ + spot h z.1 + trim h z.2, x))
      unitZ.set := by
    -- lift is only of a fixing x
    refine lift.comp ?_ (Set.mapsTo_univ _ _)
    zread [lifts_spot h, lifts_trim h]
  refine (fourierCoeffZ_prod lm (t, k)).symm.trans ?_
  let T := fun z : K × Mode m K => spot h z.1 + trim h z.2
  have lt : Lifts T := by unfold T; zread [lifts_spot h, lifts_trim h]
  simp only [add_assoc]
  refine congrFun (fiber_single lift per lt (cartInt_prod.mpr ⟨it, ik⟩)
    (ik.add (cartInt_spot h it)) ?_) θ
  intro j ij
  refine ⟨(j (maskClock h), trim h j),
    cartInt_prod.mpr ⟨cartInt_pi.mp ij _, cartInt_trim h ij⟩, ?_, ?_⟩
  · rw [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      rw [trim_sub, sub_add_cancel]
    · rintro rfl
      rw [trim_sub, Pi.add_apply, spot_mask, hk, zero_add, add_sub_cancel_right]
      exact ⟨rfl, rfl⟩
  · intro z
    rw [pairZ_prod]
    dsimp only [T]
    rw [pairZ_add_right, pairZ_spot, pairZ_trim, pairZ_k]

def chain (f : Mode m K × X → KC) (k : Mode m K) (x : X) (t : K) :=
  Clock.mode f (k + spot h t) x

omit per in
theorem lifts_chain (k : Mode m K) : Lifts (chain h f k x) := by
  refine (lifts_fourierCoeffZ lift).comp ?_ (Set.mapsTo_univ _ _)
  zread [lifts_spot h]

omit lift per [FourierTheory] in
theorem grid_chain (supp : GridSupportZ (fun j => Clock.mode f j x)) {k}
    (ik : CartInt k) (hk : k (maskClock h) = 0) :
    GridSupportZ (chain h f k x) := by
  obtain ⟨p, b⟩ := supp
  refine ⟨p, fun t it a => ?_⟩
  have q := (b _ (ik.add (cartInt_spot h it)) a).apply (maskClock h)
  rwa [Pi.add_apply, hk, zero_add, spot_mask] at q

/-- Slice as a synthesis only in the selected mask clock. -/
theorem slice_synth (supp : GridSupportZ (fun j => Clock.mode f j x))
    (θ : Mode m K) {k} (ik : CartInt k) (hk : k (maskClock h) = 0) :
    slice h f k (θ, x) =
      waveZ k θ * synthZ (chain h f k x) (θ (maskClock h)) := by
  have l : LiftsOn (chain h f k x) gridZ.set := (lifts_chain h lift k).mono (Set.subset_univ _)
  have b := grid_chain h supp ik hk
  suffices e : (fun u => slice h f k (trim h θ + spot h u, x)) =
      (fun u => waveZ k θ • synthZ (chain h f k x) u) by
    have q := congrFun e (θ (maskClock h))
    rwa [trim_sub, sub_add_cancel] at q
  refine fourierCoeffZ_inj
    ((lifts_slice' h lift k).comp ((LiftsOn.const _).add (lifts_spot h)) (Set.mapsTo_univ _ _))
    ?_ (.smul (.const _) (lifts_synthZ l b)) ?_ ?_
  · intro x z iz
    dsimp only
    rw [spot_add, ← add_assoc]
    exact periodic_slice' h per k _ _ (cartInt_spot h iz)
  · intro x z iz
    dsimp only
    rw [periodicZ_synthZ _ _ _ iz]
  · intro t it
    rw [fourierCoeffZ_smul, fourierCoeffZ_synthZ l b it,
      slice_mask_coeff h lift per _ ik hk it,
      waveZ, pairZ_trim, trim_sub, Pi.add_apply, spot_mask, hk,
      zero_add, add_sub_cancel_right]
    rfl

theorem slice_ne_mode {k} (ik : CartInt k) {θ}
    (s : slice h f k (θ, x) ≠ 0) :
    ∃ j, CartInt j ∧ k = trim h j ∧ Clock.mode f j x ≠ 0 := by
  by_contra! a
  apply s
  refine congrFun (fourierCoeffZ_inj (lifts_slice' h lift k) (periodic_slice' h per k)
    (.const (0 : KC)) (fun _ _ _ => rfl) ?_) θ
  intro j ij
  rw [fourierCoeffZ_const _ ij, ite_self]
  change Clock.mode (slice h f k) j x = 0
  rw [mode_slice h lift per ij ik]
  exact ite_eq_right_iff.mpr (a j ij)

theorem mode_ne_slice {j} (ij : CartInt j) (a : Clock.mode f j x ≠ 0) :
    ∃ θ, slice h f (trim h j) (θ, x) ≠ 0 := by
  by_contra! s
  apply a
  have d := mode_slice h lift per ij (cartInt_trim h ij)
  rw [ite_eq_left rfl, Clock.mode, funext s, fourierCoeffZ_const _ ij, ite_self] at d
  exact d.symm

theorem slice_multiply {Y : Type} {g : Mode m K × Y → KC} {y : Y}
    (lg : Lifts (fun θ => g (θ, y))) (pg : PeriodicZ (fun θ => g (θ, y)))
    {k} (ik : CartInt k) {c : KC}
    (mode : ∀ j, CartInt j → k = trim h j → Clock.mode g j y = c * Clock.mode f j x) (θ) :
    slice h g k (θ, y) = c * slice h f k (θ, x) := by
  refine congrFun (fourierCoeffZ_inj (lifts_slice' h lg k) (periodic_slice' h pg k)
    (.smul (.const c) (lifts_slice' h lift k)) ?_ ?_) θ
  · intro a b ib
    exact congrArg (c • ·) (periodic_slice' h per k a b ib)
  · intro j ij
    rw [fourierCoeffZ_smul]
    change Clock.mode (slice h g k) j y = c * Clock.mode (slice h f k) j x
    rw [mode_slice h lg pg ij ik, mode_slice h lift per ij ik]
    split
    · exact mode _ ij ‹_›
    · rw [mul_zero]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard
