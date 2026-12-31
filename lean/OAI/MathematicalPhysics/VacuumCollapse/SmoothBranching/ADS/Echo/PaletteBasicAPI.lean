module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Echo palette: basic interface

The single-charge level, for spatial analysis and as a foundation
for phase calculus (ADS qecho):

* strict boxes, disc geometry;
* alternative wavefront and through-width criteria;
* algebra at a charge, products with charge addition;
* integrals and uniform limits.

After elementary lemmas, further results are packaged
in `BasicPaletteTheory` and exported into respective namespaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Wave Rays

variable [Request] [Design] [Block] [Loom]

namespace Plan

/-! ## Linear spaces -/

variable {P : Plan} {ν : Phase}

namespace Paint

variable {u v : KESU → KC}

theorem zero : P.Paint ν (fun _ => 0) where
  neutral _ _ _ h := (h rfl).elim
  core _ _ _ := .const _
  allow _ _ _ _ h := (Box.not_saw_zero h).elim
  rim _ _ _ := .const _

theorem add (h : P.Paint ν u) (g : P.Paint ν v) : P.Paint ν (fun x => u x + v x) where
  neutral x hx hc hne := by
    by_cases hz : u x = 0
    · rw [hz, zero_add] at hne
      exact g.neutral x hx hc hne
    · exact h.neutral x hx hc hz
  core x hx hc := (h.core x hx hc).add (g.core x hx hc)
  allow x hx hc η e := e.of_add.elim (h.allow x hx hc η) (g.allow x hx hc η)
  rim x hx hr := (h.rim x hx hr).add (g.rim x hx hr)

theorem const_mul (h : P.Paint ν u) (z : KC) : P.Paint ν (fun x => z * u x) where
  neutral x hx hc hne := h.neutral x hx hc (right_ne_zero_of_mul hne)
  core x hx hc := (Hol.const z).mul (h.core x hx hc)
  allow x hx hc η e := h.allow x hx hc η e.of_const_mul
  rim x hx hr := (Hol.const z).mul (h.rim x hx hr)

theorem mul_const (h : P.Paint ν u) (z : KC) : P.Paint ν (fun x => u x * z) := by
  simpa only [mul_comm z] using h.const_mul z

theorem neg (h : P.Paint ν u) : P.Paint ν (fun x => -u x) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

theorem sub (h : P.Paint ν u) (g : P.Paint ν v) : P.Paint ν (fun x => u x - v x) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {u : ι → KESU → KC}
    (h : ∀ i ∈ s, P.Paint ν (u i)) :
    P.Paint ν (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Paint

namespace Brush

variable {u v : KCyl → KC}

theorem zero : P.Brush ν (fun _ => 0) :=
  fun _ _ _ e => (Box.not_saw_zero e).elim

theorem add (h : P.Brush ν u) (g : P.Brush ν v) : P.Brush ν (fun x => u x + v x) :=
  fun x hx η e => e.of_add.elim (h x hx η) (g x hx η)

theorem const_mul (h : P.Brush ν u) (z : KC) : P.Brush ν (fun x => z * u x) :=
  fun x hx η e => h x hx η e.of_const_mul

theorem mul_const (h : P.Brush ν u) (z : KC) : P.Brush ν (fun x => u x * z) := by
  simpa only [mul_comm z] using h.const_mul z

theorem neg (h : P.Brush ν u) : P.Brush ν (fun x => -u x) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

theorem sub (h : P.Brush ν u) (g : P.Brush ν v) : P.Brush ν (fun x => u x - v x) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {u : ι → KCyl → KC}
    (h : ∀ i ∈ s, P.Brush ν (u i)) :
    P.Brush ν (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Brush

end Plan

/-! ## Further operations -/

open scoped ComplexConjugate in
/-- Disc geometry, wavefront criteria, algebra and limits at single charges. -/
class BasicPaletteTheory : Prop where
  -- Rates and disc geometry for valid plans.
  core_rate {P : Plan} {k x} : P.Valid k → Core P.s.L x →
    ExactPrice (P.rate x) (P.coreWidth x / P.s.L x.1)
  rim_rate {P : Plan} {k x} : P.Valid k → x ∈ KESU.half → Rim P.s.L P.p x →
    ExactPrice (P.rate x) (P.rimDepth x / P.s.L (mid x))

  rimWidth_eq {P : Plan} {k x y} : P.Valid k → Adj P.s.L P.p x y →
    P.rimWidth y = P.rimWidth x

  rimWidth_le_rate {P : Plan} {k x} : P.Valid k → x ∈ KESU.half →
    P.rimWidth x ≤ P.rate x
  rate_upper {P : Plan} {k x} : P.Valid k → x ∈ KESU.half → P.rate x ≤ 17

  -- The discs are between strict boxes at the isotropic rate and at the plan tier.
  isoDisc_core {P : Plan} {k x} : P.Valid k → x ∈ KESU.half → Core P.s.L x →
    P.isoDisc x ⊆ P.coreDisc x
  isoDisc_rim {P : Plan} {k x} : P.Valid k → x ∈ KESU.half → Rim P.s.L P.p x →
    P.isoDisc x ⊆ P.rimDisc x
  coreDisc_strict {P : Plan} {k x} : P.Valid k → x ∈ KESU.half → Core P.s.L x →
    P.coreDisc x ⊆ Box.strict P.s.L P.p x
  rimDisc_strict {P : Plan} {k x} : P.Valid k → x ∈ KESU.half → Rim P.s.L P.p x →
    P.rimDisc x ⊆ Box.strict P.s.L (P.rimWidth x) x

  -- Rates and discs are stable throughout their respective through-disc.
  core_rate_eq {P : Plan} {k x y} : P.Valid k → x ∈ KESU.half → Core P.s.L x →
    y ∈ P.coreDisc x → P.rate y = P.rate x
  rim_rate_eq {P : Plan} {k x y} : P.Valid k → x ∈ KESU.half → Rim P.s.L P.p x →
    y ∈ P.rimDisc x → P.rate y = P.rate x
  coreDisc_eq {P : Plan} {k x y} : P.Valid k → x ∈ KESU.half → Core P.s.L x →
    y ∈ P.coreDisc x → P.coreDisc y = P.coreDisc x
  rimDisc_eq {P : Plan} {k x y} : P.Valid k → x ∈ KESU.half → Rim P.s.L P.p x →
    y ∈ P.rimDisc x → P.rimDisc y = P.rimDisc x

  rate_eq {P : Plan} {k x y} : P.Valid k → x ∈ KESU.half →
    y ∈ P.isoDisc x → P.rate y = P.rate x
  isoDisc_eq {P : Plan} {k x y} : P.Valid k → x ∈ KESU.half →
    y ∈ P.isoDisc x → P.isoDisc y = P.isoDisc x

  -- The isotropic width is stronger than ambient regularity of width d^(2k).
  ball_isoDisc {P : Plan} {k x} : P.Valid k → x ∈ KESU.half →
    kBall (2*k) x ∩ KESU.half ⊆ P.isoDisc x

  -- Hue
  /-- Wavefront version of the core rule (no constraint here on spatial frequencies). -/
  core_saw {P : Plan} {ν u k x η} : P.Hue ν u → P.Valid k → LiftsOn u KESU.half →
    x ∈ KESU.half → Core P.s.L x →
    Box.Saw P.s.L P.p x u η → ν = 0 ∧ Price 0 η.1
  of_core_saw {P : Plan} {k u ν} : P.Valid k → LiftsOn u KESU.half →
    (∀ x ∈ KESU.half, Core P.s.L x →
      ∀ η, Box.Saw P.s.L P.p x u η → ν = 0 ∧ Price 0 η.1) →
    (∀ x ∈ KESU.half, ¬ Core P.s.L x →
      ∀ η, Box.Saw P.s.L P.p x u η → Allow P x ν (Box.dual P.s.L P.p x η)) →
    P.Hue ν u

  hol_polar {P : Plan} {ν u k x} : P.Hue ν u → P.Valid k → LiftsOn u KESU.half →
    x ∈ KESU.half → ¬ Core P.s.L x → ¬ Rim P.s.L P.p x →
    Hol u (P.isoDisc x)
  hol_slice {P : Plan} {ν u k x} : P.Hue ν u → P.Valid k → LiftsOn u KESU.half →
    x ∈ KESU.half → Rim P.s.L P.p x →
    Hol u (Box.strict P.s.L (P.rimWidth x) x ∩ {y | χ y = χ x})

  /-- Restoring isotropic width at the core and rim suffices for the full condition. -/
  paint {P : Plan} {ν u k} : P.Hue ν u → P.Valid k → LiftsOn u KESU.half →
    (∀ x ∈ KESU.half, Core P.s.L x ∨ Rim P.s.L P.p x → Hol u (P.isoDisc x)) →
    P.Paint ν u

  -- Paint
  congr_half {P : Plan} {ν u k v} : P.Paint ν u → P.Valid k →
    Set.EqOn u v KESU.half → P.Paint ν v

  value {P : Plan} {ν u k x} : P.Paint ν u → P.Valid k → LiftsOn u KESU.half →
    x ∈ KESU.half → u x ≠ 0 → ∃ v, Allow P x ν v

  /-- Neutral criterion using the full width of the boxes. -/
  of_strict {P : Plan} {k u} : P.Valid k → LiftsOn u KESU.half →
    (∀ x ∈ KESU.half, Hol u (Box.strict P.s.L P.p x ∩ KESU.half)) →
    P.Paint 0 u

  paint_conj {P : Plan} {ν u} : P.Paint ν u → P.Paint (-ν) (fun x => conj (u x))

  mul {P : Plan} {ν u ν' v k} : P.Paint ν u → P.Paint ν' v → P.Valid k →
    LiftsOn u KESU.half → LiftsOn v KESU.half →
    P.Paint (ν + ν') (fun x => u x * v x)

  paint_integralZ {P : Plan} {k} : P.Valid k →
    ∀ {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
      {u : X → KESU → KC} {ν},
      (∀ a ∈ μ.set, P.Paint ν (u a)) →
      LiftsOn (Function.uncurry u) (μ.set ×ˢ KESU.half) →
      P.Paint ν (fun x => ∫ᶻ a, u a x ∂μ)

  limit {P : Plan} {k ν u} : P.Valid k →
    (∀ p, ∃ v, P.Paint ν v ∧ LiftsOn v KESU.half ∧
      ∀ x ∈ KESU.half, Price p (v x - u x)) →
    P.Paint ν u

  -- Brush
  hol_wall {P : Plan} {ν u k x} : P.Brush ν u → P.Valid k → Lifts u →
    KESU.z x = 0 →
    Hol (fun y => u (y.1, KSph.toSph (KS3.xyz y.2)))
      (Box.strict P.s.L (P.rimWidth x) x ∩ {y | KESU.z y = 0})
  brush_hol_ball {P : Plan} {ν u k} : P.Brush ν u → P.Valid k → Lifts u →
    ∀ x, Hol u (kBall (2*k) x)
  brush_value {P : Plan} {ν u k x} : P.Brush ν u → P.Valid k → Lifts u →
    KESU.z x = 0 → u (x.1, KSph.toSph (KS3.xyz x.2)) ≠ 0 → ∃ v, Allow P x ν v

  brush {P : Plan} {ν u k} : P.Paint ν u → P.Valid k →
    P.Brush ν (fun x => u (KESU.unstereo (kCylMap x)))

  brush_conj {P : Plan} {ν u} : P.Brush ν u → P.Brush (-ν) (fun x => conj (u x))

  brush_mul {P : Plan} {ν u ν' v k} : P.Brush ν u → P.Brush ν' v → P.Valid k →
    Lifts u → Lifts v →
    P.Brush (ν + ν') (fun x => u x * v x)

  brush_integralZ {P : Plan} {k} : P.Valid k →
    ∀ {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
      {u : X → KCyl → KC} {ν},
      (∀ a ∈ μ.set, P.Brush ν (u a)) →
      LiftsOn (Function.uncurry u) (μ.set ×ˢ Set.univ) →
      P.Brush ν (fun x => ∫ᶻ a, u a x ∂μ)

  brush_limit {P : Plan} {k ν u} : P.Valid k →
    (∀ p, ∃ v, P.Brush ν v ∧ Lifts v ∧ ∀ x, Price p (v x - u x)) →
    P.Brush ν u

namespace Plan

namespace Valid

export BasicPaletteTheory (core_rate rim_rate rimWidth_eq rimWidth_le_rate rate_upper
  isoDisc_core isoDisc_rim coreDisc_strict rimDisc_strict core_rate_eq rim_rate_eq
  coreDisc_eq rimDisc_eq rate_eq isoDisc_eq ball_isoDisc)

end Valid

namespace Hue

export BasicPaletteTheory (core_saw of_core_saw hol_polar hol_slice paint)

end Hue

namespace Paint

export BasicPaletteTheory (congr_half value of_strict mul limit brush)
alias conj := BasicPaletteTheory.paint_conj
alias integralZ := BasicPaletteTheory.paint_integralZ

end Paint

namespace Brush

export BasicPaletteTheory (hol_wall)
alias hol_ball := BasicPaletteTheory.brush_hol_ball
alias value := BasicPaletteTheory.brush_value
alias conj := BasicPaletteTheory.brush_conj
alias mul := BasicPaletteTheory.brush_mul
alias integralZ := BasicPaletteTheory.brush_integralZ
alias limit := BasicPaletteTheory.brush_limit

end Brush

/-! ## Consequences -/

variable {P : Plan} {ν : Phase} {u : KESU → KC} {k : ℝ} {x : KESU}

theorem Valid.rimWidth_lower (h : P.Valid k) (x : KESU) : P.p ≤ P.rimWidth x := by
  unfold rimWidth
  split
  · rw [two_mul]
    exact le_add_of_nonneg_right h.pos.le
  · exact le_rfl

theorem Valid.rimWidth_upper (h : P.Valid k) (x : KESU) : P.rimWidth x ≤ 2*P.p := by
  unfold rimWidth
  split
  · exact le_rfl
  · rw [two_mul]
    exact le_add_of_nonneg_right h.pos.le

variable [BasicPaletteTheory]

theorem Valid.rate_lower (h : P.Valid k) (hx : x ∈ KESU.half) : P.p ≤ P.rate x :=
  (h.rimWidth_lower x).trans (h.rimWidth_le_rate hx)

theorem Valid.isoDisc_strict (h : P.Valid k) (hx : x ∈ KESU.half) :
    P.isoDisc x ⊆ Box.strict P.s.L P.p x :=
  fun _ hy => Box.strict_mono (h.rate_lower hx) hy.1

theorem Paint.const (hP : P.Valid k) (c : KC) : P.Paint 0 (fun _ => c) :=
  .of_strict hP (.const _) (fun _ _ => .const _)

theorem Brush.const (hP : P.Valid k) (c : KC) : P.Brush 0 (fun _ => c) :=
  (Paint.const hP c).brush hP

theorem Paint.hol_isoDisc (h : P.Paint ν u) (hP : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) : Hol u (P.isoDisc x) := by
  by_cases hc : Core P.s.L x
  · exact (h.core x hx hc).mono (hP.isoDisc_core hx hc)
  by_cases hr : Rim P.s.L P.p x
  · exact (h.rim x hx hr).mono (hP.isoDisc_rim hx hr)
  exact h.hue.hol_polar hP hl hx hc hr

/-- After obtaining the wavefront rule, we can work at a single width
(instead of working at mixed widths in different directions). -/
theorem paint_iff (hP : P.Valid k) (hl : LiftsOn u KESU.half) :
    P.Paint ν u ↔ P.Hue ν u ∧ ∀ x ∈ KESU.half, Hol u (P.isoDisc x) :=
  ⟨fun h => ⟨h.hue, fun _ => h.hol_isoDisc hP hl⟩,
    fun h => h.1.paint hP hl (fun x hx _ => h.2 x hx)⟩

theorem Paint.hol_ball (h : P.Paint ν u) (hP : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) : Hol u (kBall (2*k) x ∩ KESU.half) :=
  (h.hol_isoDisc hP hl hx).mono (hP.ball_isoDisc hx)

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
