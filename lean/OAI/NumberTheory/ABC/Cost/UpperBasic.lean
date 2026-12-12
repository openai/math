module

public import OAI.NumberTheory.ABC.Cost.UpperDefs
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! # One-sided cheapness rules -/

public section

namespace OAI.NumberTheory.ABC.Cost.UpperPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {F X Y : Type} [Field F]
variable {R : UpperPrice F}
variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T T' : X → F} {U : Y → F} {b c : ℝ}

namespace Cheap

section
variable [Finite X] [Finite Y] (h : R.Cheap L T b)
include h

theorem mono (bc : b ≤ c) : R.Cheap L T c :=
  R.mono' h bc

theorem res (hr : L.Res T M U) : R.Cheap M U b :=
  R.res' h hr

theorem tmul (h' : R.Cheap M U c) :
    R.Cheap (L.prod M) (tmul T U) (b+c) :=
  R.tmul' h h'

theorem tpow (n : ℕ) :
    R.Cheap (L.pow n) (tpow T n) (n*b) := by
  simpa using R.tpi (fun (_ : Fin n) => h)

theorem congr {L' : Layout Plane X}
    (hL : L = L') (hT : ∀ x, T x = T' x) (hb : b = c) :
    R.Cheap L' T' c :=
  hL ▸ funext hT ▸ hb ▸ h

theorem neg : R.Cheap L (-T) b := by
  apply h.res
  change L.Res T L (fun x => -T x)
  simpa using Layout.res_mul T (L.pure_const (-1))

theorem pull {f : Y → X} (hf : M.Local L f) :
    R.Cheap M (fun y => T (f y)) b :=
  h.res (Layout.res_pull T hf)

theorem of_pull (f : Y → X) (hf : M.Local L f) (he : ∀ y, U y = T (f y)) :
    R.Cheap M U b :=
  funext he ▸ h.pull hf

theorem of_pull_mul (f : Y → X) (g : Y → F)
    (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_mul T hf hg)

/-- Local substitution with summation over auxiliary variables. -/
theorem of_pull_contract {Z : Type} [Fintype Z] (N : Layout Plane Z)
    (f : Y × Z → X) (g : Y × Z → F)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_contract T hf hg)

variable {s : Finset Plane}

theorem add (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T + T') (max b c + Flat.width s * Real.log 2) := by
  have hi : ∀ i, R.Cheap L (![T,T'] i) (max b c) := by
    intro i
    fin_cases i
    · exact h.mono (le_max_left ..)
    · exact h'.mono (le_max_right ..)
  simpa [Fin.sum_univ_two] using R.sum hs hL hi

theorem sub (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T - T') (max b c + Flat.width s * Real.log 2) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hs hL

end

theorem of_kernel [Fintype X] [Finite Y] (h : R.Cheap L T b)
    (f : X × Y → F) (hf : (L.prod M).Pure f)
    (he : ∀ y, U y = ∑ x, T x * f (x,y)) :
    R.Cheap M U b :=
  h.res ((L.res_iff M _ _).mpr ⟨f, hf, he⟩)

end Cheap

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Recovers.upper [Finite X] [Finite Y]
    {w n} {K : Type} [Field K] [NumberField K] {H : ColdPrice K} {red : 𝓞 K →+* F}
    {T : X → 𝓞 K} (h : R.Recovers w n H red L T) (M : Layout Plane Y) (U : Y → 𝓞 K) :
    R.Cheap M (red ∘ U) (H.real M (algebraMap _ K ∘ U)) :=
  h.reduce (H.val_le_real ..)

end OAI.NumberTheory.ABC.Cost.UpperPrice
