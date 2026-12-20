module

public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Layer extension of a Lipschitz charge

We control the flag charge (`spread`) in L¹, allowing approximation by
simple flags. In particular, `spread_cadd_le` for a submodular charge
extends beyond simple flags; the needed submodularity can be local.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open HeckeWeil.AR MeasureTheory Set Filter

variable {X Y : Type*} [Flags X] [Flags Y] {x y : X}

/-- Lipschitz charge on a rank lattice for extension to flags. -/
structure ChargeLip {L : Type*} [RankLat L] (f : L → ℝ) (c : ℝ) : Prop where
  bot : f ⊥ = 0
  lip (x y : L) : |f x - f y| ≤ c * dist x y

section general

variable {f : Obj X → ℝ} {g : Obj Y → ℝ}

/-- Congruence for layer extensions, including across spaces. -/
theorem spread_congr_levels (x : X) (y : Y)
    (ht : f ⊤ = g ⊤) (h : ∀ t, f (cut x t) = g (cut y t)) :
    spread f x = spread g y := by
  simp [spread, layer, ht, h]

theorem spread_nonneg_of_forall_cut (x : X) (ht : f ⊤ = 0)
    (hn : ∀ t, 0 ≤ f (cut x t)) :
    0 ≤ spread f x := by
  rw [spread_eq_integral ht]
  exact integral_nonneg hn

theorem spread_zero_of_forall_cut (x : X) (ht : f ⊤ = 0)
    (h : ∀ t, f (cut x t) = 0) :
    spread f x = 0 := by simp [spread_eq_integral ht x, h]

theorem spread_shift_of_top (ht : f ⊤ = 0) (x : X) (s : ℝ) :
    spread f (shift x s) = spread f x := by
  simp_rw [spread_eq_integral ht, cut_shift]
  exact integral_sub_right_eq_self (fun t => f (cut x t)) s

end general

namespace ChargeLip

variable {c : ℝ}

section
variable {L : Type*} [RankLat L] {f : L → ℝ}

theorem one (h : f ⊥ = 0) (h' : ∀ x y, |f x - f y| ≤ dist x y) :
    ChargeLip f 1 := ⟨h, fun x y => (h' x y).trans_eq (one_mul _).symm⟩

theorem mono (h : ChargeLip f c) {c'} (hc : c ≤ c') : ChargeLip f c' :=
  ⟨h.bot, fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right hc dist_nonneg)⟩

theorem continuous (h : ChargeLip f c) : Continuous f :=
  LipschitzWith.continuous (K := c.toNNReal) (LipschitzWith.of_dist_le_mul
    fun x y => (Real.dist_eq _ _).trans_le ((h.mono (Real.le_coe_toNNReal _)).lip x y))

end

variable {f : Obj X → ℝ} [CutTheory X] (h : ChargeLip f c)
include h

theorem integrable_sub (x y : X) :
    Integrable (fun t => f (cut x t) - f (cut y t)) :=
  ((integrable_dist_cut x y).const_mul c).mono'
    ((h.continuous.comp_stronglyMeasurable (measurable_cut x)).sub
      (h.continuous.comp_stronglyMeasurable (measurable_cut y))).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (h.lip ..))

theorem integrable_layer (x : X) :
    Integrable (layer f x) := by
  rw [funext (layer_eq h.bot x)]
  exact h.integrable_sub x 0

theorem integrable_cuts (ht : f ⊤ = 0) (x : X) :
    Integrable (fun t => f (cut x t)) := by
  convert h.integrable_layer x using 1
  funext t; simp [layer, ht]

theorem spread_sub_spread (x y : X) :
    spread f x - spread f y = ∫ t, f (cut x t) - f (cut y t) := by
  rw [spread, spread, ← integral_sub (h.integrable_layer x) (h.integrable_layer y)]
  simp [layer]

/-- L¹ control. -/
theorem spread_lip (x y : X) :
    |spread f x - spread f y| ≤ c * d1 x y := by
  rw [h.spread_sub_spread, ← integral_dist_cut, ← integral_const_mul]
  exact (abs_integral_le_integral_abs ..).trans (integral_mono (h.integrable_sub x y).abs
    ((integrable_dist_cut x y).const_mul _) fun t => h.lip ..)

theorem spread_shift (x : X) (s : ℝ) :
    spread f (shift x s) = spread f x + s * f ⊤ := by
  rw [← sub_eq_iff_eq_add, ← spread_anchor (X := X) h.bot, anchor,
    h.spread_sub_spread]
  simp_rw [cut_shift, ← layer_eq h.bot]
  exact integral_sub_right_eq_self _ _

theorem continuous_spread : Continuous (spread (X := X) f) := by
  let K : NNReal := ⟨|c| * √(rate X), by positivity⟩
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply ((h.mono (le_abs_self c)).spread_lip x y).trans
  change _ ≤ |c| * √(rate X) * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (d1_le x y) (abs_nonneg _)

variable [ScoreTheory X]

omit h in
private lemma le_extend {A : Type*} [TopologicalSpace A] {x y : A}
    {D : Set A} (f g : A → A → ℝ)
    (hf : Continuous fun p : A × A => f p.1 p.2)
    (hg : Continuous fun p : A × A => g p.1 p.2)
    (h : ∀ x ∈ D, ∀ y ∈ D, f x y ≤ g x y)
    (hx : x ∈ closure D) (hy : y ∈ closure D) :
    f x y ≤ g x y :=
  le_on_closure (fun _ hp => h _ hp.1 _ hp.2)
    hf.continuousOn hg.continuousOn
    (show (x, y) ∈ closure (D ×ˢ D) by rw [closure_prod_eq]; exact ⟨hx, hy⟩)

/-- Convexity on flags with levels in the closure of a sublattice on
which the charge is submodular. -/
theorem spread_cadd_le {D : Set (Obj X)} (hD : IsBasisLattice D)
    (hs : ∀ a ∈ D, ∀ b ∈ D, f (a ⊓ b) + f (a ⊔ b) ≤ f a + f b)
    (hx : ∀ t, cut x t ∈ closure D)
    (hy : ∀ t, cut y t ∈ closure D) :
    spread f (cadd x y) ≤ spread f x + spread f y := by
  have hc := h.continuous_spread (X := X)
  exact le_extend (D := {x : X | SimpleOn D x})
    (fun x y => spread f (cadd x y)) (fun x y => spread f x + spread f y)
    (hc.comp continuous_cadd)
    ((hc.comp continuous_fst).add (hc.comp continuous_snd))
    (fun _ hx' _ hy' => SimpleOn.spread_cadd_le hx' hy' hD.toIsSublattice h.bot hs)
    (hD.mem_closure_simpleOn_iff.mpr hx) (hD.mem_closure_simpleOn_iff.mpr hy)

end ChargeLip
end OAI.NumberTheory.ShaFiniteness
