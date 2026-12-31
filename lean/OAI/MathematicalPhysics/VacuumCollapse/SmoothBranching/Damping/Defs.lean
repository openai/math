module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Damping rates

We measure long-block growth in **chamber time**. Instead of a hypothesis on
trapped invariant measures, we use the estimate on all ray segments through
the given chamber region, with a strict rate (see SB Za4.3, Ma2.1).

There are two versions: one bounding frequency and one bounding also the
derivative of the flow on directions (needed for gas). Always both directions
in time. In `Damped k`, k binds *residual* orders, so the power in the
outgoing-frequency estimate as in Zb2.1 can be k+1/2.

The rate conditions themselves do not include any periodicity or regularity
requirements; in use the metric is at least C², with spacelike slices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping

set_option autoImplicit false

open Bichar Cyl Set Real

/-- The frequency rate estimate at a given constant. `mult` is the inverse
of the frequency gain, so the absolute estimate gives both bounds. -/
def FreqBound (b C : ℝ) (g : Met) (K : Set (V 3)) : Prop :=
  ∀ ⦃s : ℝ⦄ ⦃e : Phase⦄ ⦃t : ℝ⦄, Through g {z | sp z ∈ K} s e t →
    |log (mult g s e t)| ≤ C + b * |t - s|

/-- All-ray frequency rate, strictly below ν. -/
def Freq (ν : ℝ) (g : Met) (K : Set (V 3)) : Prop :=
  ∃ b ∈ Ioo 0 ν, ∃ C, FreqBound b C g K

structure CalmBound (b C : ℝ) (g : Met) (K : Set (V 3)) : Prop where
  freq : FreqBound b C g K
  phase ⦃s : ℝ⦄ ⦃e : Phase⦄ ⦃t : ℝ⦄ :
    Through g {z | sp z ∈ K} s e t → rad e.2 = 1 →
      ‖phaseD (pRay g) s e t‖ ≤ exp (C + b * |t - s|)

/-- Also bound the projective ray flow differential. -/
def Calm (ν : ℝ) (g : Met) (K : Set (V 3)) : Prop :=
  ∃ b ∈ Ioo 0 ν, ∃ C, CalmBound b C g K

/-- Core regions in the shrinking chamber and the full expanding
chamber (disk chart). The radius of `coreD` corresponds to radius .115
in annular coordinates. -/
def coreI : Set (V 3) := {x | rad x ≤ 0.138}

def radiusD : ℝ := 0.115 * exp (-(100 * log (8 * 0.115)))

def coreD : Set (V 3) := {x | rad x ≤ radiusD}

/-- Both chambers. Cf. (Ma-damp), which takes ν = 1.01/S. -/
structure Ma (ν : ℝ) (g : Fabric) : Prop where
  base : Base g
  i : Freq ν (gi g) coreI
  d : Freq ν (gd g) coreD

def Damped (k : ℕ) (g : Fabric) : Prop :=
  Ma (1 / (k + 0.5 : ℝ)) g

structure Gentle (k : ℕ) (g : Fabric) : Prop where
  base : Base g
  i : Calm (1 / (k + 5 : ℝ)) (gi g) coreI
  d : Calm (1 / (k + 5 : ℝ)) (gd g) coreD

section

variable {b b' C C' ν ν' : ℝ} {g : Met} {K K' : Set (V 3)}

theorem FreqBound.freq (h : FreqBound b C g K) (hb : b ∈ Ioo 0 ν) :
    Freq ν g K :=
  ⟨b, hb, C, h⟩

theorem FreqBound.subset (h : FreqBound b C g K) (hK : K' ⊆ K) :
    FreqBound b C g K' :=
  fun _ _ _ ht => h ⟨ht.lives, fun u hu => hK (ht.mem u hu)⟩

theorem FreqBound.mono (h : FreqBound b C g K) (hb : b ≤ b') (hC : C ≤ C') :
    FreqBound b' C' g K :=
  fun _ _ _ ht => (h ht).trans <|
    add_le_add hC (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem CalmBound.calm (h : CalmBound b C g K) (hb : b ∈ Ioo 0 ν) :
    Calm ν g K :=
  ⟨b, hb, C, h⟩

theorem CalmBound.subset (h : CalmBound b C g K) (hK : K' ⊆ K) :
    CalmBound b C g K' :=
  ⟨h.freq.subset hK,
   fun _ _ _ ht => h.phase ⟨ht.lives, fun u hu => hK (ht.mem u hu)⟩⟩

theorem CalmBound.mono (h : CalmBound b C g K) (hb : b ≤ b') (hC : C ≤ C') :
    CalmBound b' C' g K :=
  ⟨h.freq.mono hb hC, fun _ _ _ ht he => (h.phase ht he).trans <|
    exp_le_exp.mpr (add_le_add hC (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))⟩

theorem Calm.freq (h : Calm ν g K) : Freq ν g K := by
  obtain ⟨b, hb, C, h⟩ := h
  exact h.freq.freq hb

theorem Freq.mono (h : Freq ν g K) (hle : ν ≤ ν') : Freq ν' g K := by
  obtain ⟨b, ⟨hb, hb'⟩, C, h⟩ := h
  exact ⟨b, ⟨hb, hb'.trans_le hle⟩, C, h⟩

theorem Freq.subset (h : Freq ν g K) (hK : K' ⊆ K) : Freq ν g K' := by
  obtain ⟨b, hb, C, h⟩ := h
  exact ⟨b, hb, C, h.subset hK⟩

theorem Calm.mono (h : Calm ν g K) (hle : ν ≤ ν') : Calm ν' g K := by
  obtain ⟨b, ⟨hb, hb'⟩, C, h⟩ := h
  exact ⟨b, ⟨hb, hb'.trans_le hle⟩, C, h⟩

theorem Calm.subset (h : Calm ν g K) (hK : K' ⊆ K) : Calm ν g K' := by
  obtain ⟨b, hb, C, h⟩ := h
  exact ⟨b, hb, C, h.subset hK⟩

end

variable {k k' : ℕ} {ν ν' : ℝ} {g : Fabric}

theorem Ma.mono (h : Ma ν g) (hle : ν ≤ ν') : Ma ν' g :=
  ⟨h.base, h.i.mono hle, h.d.mono hle⟩

theorem Ma.damped (h : Ma ν g) (hle : ν ≤ 1 / (k + 0.5 : ℝ)) : Damped k g :=
  h.mono hle

theorem Damped.ma (h : Damped k g) : Ma (1 / (k + 0.5 : ℝ)) g := h

theorem Damped.of_le (h : Damped k g) (hle : k' ≤ k) : Damped k' g :=
  h.ma.damped (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hle) _))

theorem Gentle.ma (h : Gentle k g) : Ma (1 / (k + 5 : ℝ)) g :=
  ⟨h.base, h.i.freq, h.d.freq⟩

theorem Gentle.damped (h : Gentle k g) : Damped k g :=
  h.ma.damped (one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (by norm_num) _))

theorem Gentle.of_le (h : Gentle k g) (hle : k' ≤ k) : Gentle k' g := by
  have hm : 1 / (k + 5 : ℝ) ≤ 1 / (k' + 5 : ℝ) :=
    one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hle) _)
  exact ⟨h.base, h.i.mono hm, h.d.mono hm⟩

theorem isCompact_coreI : IsCompact coreI := isCompact_rad_le _

theorem isCompact_coreD : IsCompact coreD := isCompact_rad_le _

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping
