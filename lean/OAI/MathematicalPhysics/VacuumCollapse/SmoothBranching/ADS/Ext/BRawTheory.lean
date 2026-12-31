module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules

/-!
# WKB layer estimates

API (contract `RawTheory`) for:
* calculus with `UniformZ`, with clocks and their projections;
* operator estimates;
* propagating estimates through layers for WKB vacuum inversion.

See ADS bchirp, breact; `Core`, `Rules` for vocabulary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

namespace Raw

variable [Zoom]

/-- Crude assumptions to use operator price estimates on a patch, paying a
cost proportional to width `w`. Note convention that price `-w` permits
growth, whereas `Low w` is a lower *size* bound (an upper price bound). -/
structure Patch (w : ℝ) (g : MF) (x : K4) : Prop where
  nonneg : 0 ≤ w
  hol : Hol g (disc w x)
  price : PriceOn (disc w x) (-w) g
  symm : ∀ y ∈ disc w x, (g y).IsSymm
  pos : 0 < (-(g x).det).re
  low : Low w (-(g x).det).re

theorem Patch.mono {w v : ℝ} {g : MF} {x : K4} (h : Patch w g x) (hw : w ≤ v) :
    Patch v g x where
  nonneg := h.nonneg.trans hw
  hol := by
    intro f hf hg
    exact h.hol hf (fun _ ht => disc_anti hw (hg ht))
  price := (h.price.subset (disc_anti hw)).mono (neg_le_neg hw)
  symm _ hy := h.symm _ (disc_anti hw hy)
  pos := h.pos
  low := h.low.mono hw

end Raw

open Raw

-- Binder macros to share the shape hypotheses.

local macro "∀shape " A:ident " / " R:ident ", " e:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $e)

local macro "∀axes " α:ident " / " ι:ident ", " e:term : term =>
  `(∀ {$α : Type} {$ι : $α → Type} [LinearOrder $α] [Finite $α] [∀ a, Finite ($ι a)], $e)

class RawTheory : Prop where
  -- Regularity.
  mono : ∀ [Zoom], ∀shape A / R, ∀shape B / S, ∀ {w v} {f : A → B},
    UniformZ w f → w ≤ v → UniformZ v f
  of_const : ∀ [Zoom], ∀shape A / R, ∀shape B / S, ∀ {w} (b : B),
    UniformZ w (fun _ : A => b)
  linear : ∀ [Zoom], ∀shape A / R, ∀shape B / S, ∀shape C / T,
    ∀ {w} {f : A → B}, UniformZ w f → ∀ l : B →ₗ[K] C, UniformZ w (fun x => l (f x))
  add : ∀ [Zoom], ∀shape A / R, ∀shape B / S, ∀ {w} {f g : A → B},
    UniformZ w f → UniformZ w g → UniformZ w (f + g)
  neg : ∀ [Zoom], ∀shape A / R, ∀shape B / S, ∀ {w} {f : A → B},
    UniformZ w f → UniformZ w (-f)
  mul : ∀ [Zoom], ∀shape A / R, ∀ {w} {f g : A → KC},
    UniformZ w f → UniformZ w g → UniformZ w (f * g)
  uniform_matrix : ∀ [Zoom], ∀shape A / R, ∀shape B / S, ∀ {m n : Type} [Finite m] [Finite n]
    {w} {f : A → Matrix m n B},
    UniformZ w f ↔ ∀ i j, UniformZ w (fun x => f x i j)
  uniform_of_convs : ∀ [Zoom], ∀shape A / R, ∀shape B / S,
    ∀ {w} {f : ℕ → A → B} {g : A → B},
    (∀ n, UniformZ w (f n)) → Convs f g → UniformZ w g
  freeze : ∀ [Zoom], ∀shape Θ / R, ∀shape X / S, ∀shape B / T,
    ∀ {w} {f : Θ × X → B}, UniformZ w f → ∀ t, UniformZ w (freeze f t)
  inert : ∀ [Zoom], ∀shape Θ / R, ∀shape X / S, ∀shape B / T,
    ∀ {w} {f : X → B}, UniformZ w f → UniformZ w (inert (θ := Θ) f)
  dx : ∀ [Zoom], ∀shape Θ / R, ∀shape B / S,
    ∀ {w} {f : Θ × K4 → B}, UniformZ w f → ∀ j, UniformZ w (dx j f)
  dx_price : ∀ [Zoom], ∀shape Θ / R, ∀shape B / S,
    ∀ {w p} {f : Θ × K4 → B}, UniformZ w f → Price p f → ∀ j, Price (p - w) (Ext.dx j f)

  -- Means preserve regularity and price.
  clockMean : ∀ [Zoom], ∀shape X / R, ∀shape B / S,
    ∀ {i} [Finite i] {w} {f : Clock i × X → B}, UniformZ w f → UniformZ w (Clock.mean f)
  clockMean_price : ∀ [Zoom], ∀shape B / S,
    ∀ {X i} [Finite i] {p} {f : Clock i × X → B} {x : X},
    Lifts (fun t => f (t, x)) → Price p (fun t => f (t, x)) →
    Price p (Clock.mean f x)
  focus : ∀ [Zoom], ∀axes α / ι, ∀shape X / R, ∀shape B / S,
    ∀ {w} {f : Clocks ι × X → B}, UniformZ w f → ∀ a θ, UniformZ w (Clocks.focus a f θ)
  mean : ∀ [Zoom], ∀axes α / ι, ∀shape X / R, ∀shape B / S,
    ∀ {w} {f : Clocks ι × X → B}, UniformZ w f → ∀ a, UniformZ w (Clocks.mean a f)
  before : ∀ [Zoom], ∀axes α / ι, ∀shape X / R, ∀shape B / S,
    ∀ {w} {f : Clocks ι × X → B}, UniformZ w f → ∀ s, UniformZ w (Clocks.before s f)
  proj : ∀ [Zoom], ∀axes α / ι, ∀shape X / R, ∀shape B / S,
    ∀ {w} {f : Clocks ι × X → B}, UniformZ w f → ∀ a, UniformZ w (Clocks.proj a f)
  before_price_at : ∀ [Zoom], ∀axes α / ι, ∀shape B / S,
    ∀ {X p} {f : Clocks ι × X → B} {x : X},
    Lifts (fun θ => f (θ, x)) → Price p (fun θ => f (θ, x)) →
    ∀ s, Price p (fun θ => Clocks.before s f (θ, x))
  before_price : ∀ [Zoom], ∀axes α / ι, ∀shape X / R, ∀shape B / S,
    ∀ {w p} {f : Clocks ι × X → B}, UniformZ w f → Price p f →
    ∀ s, Price p (Clocks.before s f)
  dx_before : ∀ [Zoom], ∀axes α / ι, ∀shape B / S,
    ∀ {w} {f : Clocks ι × K4 → B}, UniformZ w f →
    ∀ j s, Ext.dx j (Clocks.before s f) = Clocks.before s (Ext.dx j f)
  dx_proj : ∀ [Zoom], ∀axes α / ι, ∀shape B / S,
    ∀ {w} {f : Clocks ι × K4 → B}, UniformZ w f →
    ∀ j a, Ext.dx j (Clocks.proj a f) = Clocks.proj a (Ext.dx j f)

  -- Linear operators.
  L_zero : ∀ [Zoom] (Λ) (g : MF), L Λ g 0 = 0
  L_add : ∀ [Zoom] {w v} {Y Z : MF}, UniformZ w Y → UniformZ v Z →
    ∀ Λ g, L Λ g (Y + Z) = L Λ g Y + L Λ g Z
  L_sub : ∀ [Zoom] {w v} {Y Z : MF}, UniformZ w Y → UniformZ v Z →
    ∀ Λ g, L Λ g (Y - Z) = L Λ g Y - L Λ g Z
  clockMean_lin : ∀ [Zoom] {i} [Finite i] {w} {Y : MP i},
    UniformZ w Y → ∀ Λ g, Clock.mean (lin Λ g Y) = L Λ g (Clock.mean Y)
  before_lin : ∀ [Zoom], ∀axes α / ι,
    ∀ {w} {Y : GM ι}, UniformZ w Y →
    ∀ Λ g s, Clocks.before s (lin Λ g Y) = lin Λ g (Clocks.before s Y)
  proj_lin : ∀ [Zoom], ∀axes α / ι,
    ∀ {w} {Y : GM ι}, UniformZ w Y →
    ∀ Λ g a, Clocks.proj a (lin Λ g Y) = lin Λ g (Clocks.proj a Y)

  -- Operator estimates on widths. Constants deliberately ample.
  gamma_sub : ∀ [Zoom] {w p} {g g' : MF} {x},
    Patch w g x → Patch w g' x → PriceOn (disc w x) p (g - g') →
    Price (p - 10000 * w) (gamma g x - gamma g' x)
  E_sub : ∀ [Zoom] {w p Λ} {g g' : MF} {x},
    Patch w g x → Patch w g' x → Price (-w) Λ → PriceOn (disc w x) p (g - g') →
    Price (p - 10000 * w) (E Λ g x - E Λ g' x)
  E_sub_sub : ∀ [Zoom] {w p r Λ} {g g' Y Y' : MF} {x},
    Patch w g x → Patch w g' x → Price (-w) Λ →
    Hol Y (disc w x) → Hol Y' (disc w x) →
    PriceOn (disc w x) r Y → PriceOn (disc w x) r Y' → 100 * w < r →
    PriceOn (disc w x) p (g - g') → PriceOn (disc w x) p (Y - Y') →
    Price (p + r - 10000 * w)
      (((E Λ (g + Y) x - E Λ g x) - (E Λ (g' + Y') x - E Λ g' x))
        - L Λ g (Y - Y') x)
  patch_add : ∀ [Zoom] {w r} {g Y : MF} {x},
    Patch w g x → Hol Y (disc w x) → (∀ y ∈ disc w x, (Y y).IsSymm) →
    PriceOn (disc w x) r Y → 100 * w < r → Patch w (g + Y) x
  L_price : ∀ [Zoom] {w p Λ} {g Y : MF} {x},
    Patch w g x → Price (-w) Λ → Hol Y (disc w x) → PriceOn (disc w x) p Y →
    Price (p - 10000 * w) (L Λ g Y x)
  L_change : ∀ [Zoom] {w p q Λ} {g g' Y : MF} {x},
    Patch w g x → Patch w g' x → Price (-w) Λ → PriceOn (disc w x) p (g - g') →
    Hol Y (disc w x) → PriceOn (disc w x) q Y →
    Price (p + q - 10000 * w) (L Λ g Y x - L Λ g' Y x)
  /-- Bianchi with an error. -/
  div_of_error : ∀ [Zoom] {w p Λ} {g F : MF} {x},
    Patch w g x → Hol F (disc w x) → PriceOn (disc w x) p (F - E Λ g) →
    Price (p - 10000 * w) (Raw.div g F x)

  -- Propagation. No cumulative loss!
  lip_more : ∀ [Zoom] {i} [Finite i] {s s' : Step i} {prev prev' Λ U e gain cost},
    Step.Lip s s' Λ U e gain cost →
    (∀ t, Layer.Lip (prev t) (prev' t) Λ U e gain) →
    Layer.Lip (more s prev) (more s' prev') Λ U e gain
  rec_more : ∀ [Zoom] {i} [Finite i] {s : Step i} {prev U e gain cost},
    Step.Rec s U e gain cost →
    (∀ t, Layer.Rec (prev t) U e gain) →
    Layer.Rec (more s prev) U e gain
  light_more : ∀ [Zoom] {i} [Finite i] {s s' : Step i} {prev prev' Λ U Ω Q e gain cost},
    Step.Light s s' U Ω Q e gain →
    (∀ t, Layer.Light (prev t) (prev' t) U Ω Q e gain) →
    Step.Lip s s' Λ U e gain cost →
    (∀ t, Layer.Lip (prev t) (prev' t) Λ U e gain) →
    Layer.Light (more s prev) (more s' prev') U Ω Q e gain

  -- Estimates in the step itself, e.g., used when peeling.
  price_sub_Y : ∀ [Zoom] {i} [Finite i] {s s' : Step i} {prev prev' Λ U e gain cost}
    {g F H Y A J g' F' H' Y' A' J' p},
    Pass s prev g F H Y A J → Pass s' prev' g' F' H' Y' A' J' →
    Step.Lip s s' Λ U e gain cost →
    (∀ t, Layer.Lip (prev t) (prev' t) Λ U e gain) →
    PriceOn U p (g - g') →
    Above U (min e (p + gain) - cost) (Y - Y')
  price_A : ∀ [Zoom] {i} [Finite i] {s : Step i} {prev U e gain cost} {g F H Y A J p},
    Pass s prev g F H Y A J →
    Step.Rec s U e gain cost →
    (∀ t, Layer.Rec (prev t) U e gain) →
    PriceOn U p F → Above U (min p (e - cost)) A

export RawTheory (uniform_matrix uniform_of_convs)
namespace UniformZ
export RawTheory (mono of_const linear add neg mul freeze inert dx dx_price clockMean
  focus mean before proj before_price dx_before dx_proj L_add L_sub clockMean_lin
  before_lin proj_lin)
end UniformZ

namespace Raw
export RawTheory (clockMean_price before_price_at L_zero gamma_sub E_sub E_sub_sub patch_add
  L_price L_change div_of_error lip_more rec_more light_more)
namespace Pass
export RawTheory (price_sub_Y price_A)
end Pass
end Raw

variable [RawTheory] [Zoom]

namespace UniformZ

variable {X B R S : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {w v p : ℝ}

theorem zero : UniformZ w (0 : X → B) := of_const 0

theorem sub {f g : X → B} (hf : UniformZ w f) (hg : UniformZ w g) :
    UniformZ w (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {I : Type*} {s : Finset I} {f : I → X → B} (hf : ∀ j ∈ s, UniformZ w (f j)) :
    UniformZ w (∑ j ∈ s, f j) :=
  Finset.sum_induction f _ (fun _ _ => add) zero hf

theorem lin_add {Y Z : Profile X} (hY : UniformZ w Y) (hZ : UniformZ v Z)
    (Λ : KC) (g : MF) :
    lin Λ g (Y + Z) = lin Λ g Y + lin Λ g Z := by
  funext ⟨t, x⟩
  simp only [lin, freeze_add, Pi.add_apply, (hY.freeze t).L_add (hZ.freeze t)]

theorem lin_sub {Y Z : Profile X} (hY : UniformZ w Y) (hZ : UniformZ v Z)
    (Λ : KC) (g : MF) :
    lin Λ g (Y - Z) = lin Λ g Y - lin Λ g Z := by
  funext ⟨t, x⟩
  simp only [lin, freeze_sub, Pi.sub_apply, (hY.freeze t).L_sub (hZ.freeze t)]

variable {α : Type} {ι : α → Type} [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

theorem proj_price {f : Clocks ι × X → B}
    (hf : UniformZ w f) (hp : Price p f) (a : α) :
    Price p (Clocks.proj a f) := by
  rw [Clocks.proj_eq]
  exact (hf.before_price hp _).sub (hf.before_price hp _)

theorem mean_price {f : Clocks ι × X → B}
    (hf : UniformZ w f) (hp : Price p f) (a : α) :
    Price p (Clocks.mean a f) := by
  simpa only [Clocks.before_singleton] using hf.before_price hp {a}

end UniformZ

namespace Raw

theorem lin_zero {Θ : Type} (Λ : KC) (g : MF) :
    lin Λ g (0 : Profile Θ) = 0 := by
  funext z
  simp only [lin, freeze_zero, L_zero, Pi.zero_apply]

theorem lin_sum {Θ R : Type} [AddCommGroup Θ] [Module K Θ] [Prices Θ] [Arcs Θ] [Cart Θ]
    [Reps Θ R] [AddCommGroup R] [Module ℝ R] [RepsCart Θ R]
    {I : Type*} {s : Finset I} {Y : I → Profile Θ} {w : ℝ} (hY : ∀ j ∈ s, UniformZ w (Y j))
    (Λ : KC) (g : MF) :
    lin Λ g (∑ j ∈ s, Y j) = ∑ j ∈ s, lin Λ g (Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, lin_zero]
  | @insert j s hj ih =>
    have hs := fun i hi => hY i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      (hY j (Finset.mem_insert_self ..)).lin_add (UniformZ.sum hs), ih hs]

variable {α : Type} {ι : α → Type} [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]

theorem proj_price_at {B S X : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {p : ℝ} {f : Clocks ι × X → B} {x : X}
    (hf : Lifts (fun θ => f (θ, x))) (hp : Price p (fun θ => f (θ, x))) (a : α) :
    Price p (fun θ => Clocks.proj a f (θ, x)) := by
  rw [Clocks.proj_eq]
  exact (before_price_at hf hp (Set.Iio a)).sub (before_price_at hf hp (Set.Iic a))

/-! ## Towers -/

open Clocks

/-- Construct a joint certificate with less bookkeeping of fields. -/
theorem joint_of_uniform {base : Clocks ι → Layer} {steps : (a : α) → Clocks ι → Step (ι a)}
    {g A : GM ι} {H : Set α → GO ι} {w v : ℝ}
    (hg : UniformZ w g) (hA : UniformZ v A)
    (hb : ∀ θ, base θ (freeze g θ) (freeze A θ) (freeze (H ∅) θ))
    (hv : ∀ a θ, (steps a θ).vac
      (freeze (before (Set.Iic a) g) θ)
      (focus a (proj a g) θ)
      (focus a (proj a A) θ))
    (ho : ∀ a θ, (steps a θ).opt
      (freeze (before (Set.Iic a) g) θ)
      (focus a (proj a g) θ)
      (focus a (H (Set.Iio a)) θ)
      (freeze (H (Set.Iic a)) θ)) :
    Joint base steps g A H where
  start := hb
  regularY a θ := ⟨w, (hg.proj a).focus a θ⟩
  regularA a θ := ⟨v, (hA.before _).focus a θ⟩
  vac := hv
  opt := ho

variable {base base' : Clocks ι → Layer} {steps steps' : (a : α) → Clocks ι → Step (ι a)}
variable {s : Set α} {Λ : KC} {U : Set K4} {Ω : Set (K4 × K4)} {Q : MF → OH} {e gain : ℝ}

theorem lip_tower (hs : IsLowerSet s) (hb : ∀ θ, Layer.Lip (base θ) (base' θ) Λ U e gain)
    (hv : ∀ a ∈ s, ∀ θ, ∃ cost, (steps a θ).Lip (steps' a θ) Λ U e gain cost)
    (θ : Clocks ι) :
    Layer.Lip (tower base steps s θ) (tower base' steps' s θ) Λ U e gain := by
  induction s, hs using cutInduction generalizing θ with
  | empty => simpa only [tower_empty] using hb θ
  | step a ih =>
    rw [tower_Iic, tower_Iic]
    obtain ⟨_, ha⟩ := hv a le_rfl θ
    exact lip_more ha fun _ => ih (fun _ h => hv _ (le_of_lt h)) _

theorem rec_tower (hs : IsLowerSet s) (hb : ∀ θ, Layer.Rec (base θ) U e gain)
    (hv : ∀ a ∈ s, ∀ θ, ∃ cost, (steps a θ).Rec U e gain cost)
    (θ : Clocks ι) :
    Layer.Rec (tower base steps s θ) U e gain := by
  induction s, hs using cutInduction generalizing θ with
  | empty => simpa only [tower_empty] using hb θ
  | step a ih =>
    rw [tower_Iic]
    obtain ⟨_, ha⟩ := hv a le_rfl θ
    exact rec_more ha fun _ => ih (fun _ h => hv _ h.le) _

theorem light_tower (hs : IsLowerSet s)
    (hb : ∀ θ, Layer.Lip (base θ) (base' θ) Λ U e gain)
    (hv : ∀ a ∈ s, ∀ θ, ∃ cost, (steps a θ).Lip (steps' a θ) Λ U e gain cost)
    (hb' : ∀ θ, Layer.Light (base θ) (base' θ) U Ω Q e gain)
    (hv' : ∀ a ∈ s, ∀ θ, (steps a θ).Light (steps' a θ) U Ω Q e gain)
    (θ : Clocks ι) :
    Layer.Light (tower base steps s θ) (tower base' steps' s θ) U Ω Q e gain := by
  induction s, hs using cutInduction generalizing θ with
  | empty => simpa only [tower_empty] using hb' θ
  | step a ih =>
    rw [tower_Iic, tower_Iic]
    obtain ⟨_, ha⟩ := hv a le_rfl θ
    have hx := fun b (h : b ∈ Set.Iio a) => hv b (le_of_lt h)
    exact light_more (hv' a le_rfl θ) (fun _ => ih hx (fun _ h => hv' _ (le_of_lt h)) _)
      ha (fun _ => lip_tower (isLowerSet_Iio a) hb hx _)

/-- A bare-layer certificate from the equation through the threshold plus a
width allowance. -/
theorem bare_of_error {g F : MF} {H : OH}
    (hv : ∀ x ∈ U, ∃ w, Patch w g x ∧ Hol F (disc w x) ∧
      PriceOn (disc w x) (e + 10000 * w) (F - E Λ g))
    (ho : PriceOn Ω e (H - Q g)) :
    bare Λ U Ω Q e g F H := by
  refine ⟨?_, ?_, ho⟩
  · intro x hx
    obtain ⟨w, hg, _, hp⟩ := hv x hx
    exact (hp x (mem_disc_self ..)).mono
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) hg.nonneg))
  · intro x hx
    obtain ⟨w, hg, hF, hp⟩ := hv x hx
    simpa only [add_sub_cancel_right] using div_of_error hg hF hp

namespace Step

variable {i : Type}

/-- A convenient joint hypothesis for using the Taylor estimates.
Widths may be taken very crude over open sets on which the wave
correction is known to vanish. -/
def Small (s : Step i) (U : Set K4) (width : K4 → ℝ) (gain : ℝ) : Prop :=
  ∀ ⦃g Y B⦄, s.vac g Y B → ∀ x ∈ U,
    Patch (width x) g x ∧
    ∀ t,
      Hol (freeze Y t) (disc (width x) x) ∧
      (∀ y ∈ disc (width x) x, (freeze Y t y).IsSymm) ∧
      PriceOn (disc (width x) x) (gain + 10000 * width x) (freeze Y t)

variable {u v : Step i} {width : K4 → ℝ} {cost : ℝ}

omit [RawTheory] in
theorem Small.price (h : u.Small U width gain) {g : MF} {Y B : MP i}
    (hv : u.vac g Y B) : Above U gain Y := by
  rintro ⟨t, x⟩ hx
  obtain ⟨hg, hY⟩ := h hv x hx
  exact ((hY t).2.2 x (mem_disc_self ..)).mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hg.nonneg))

theorem lip_of_small
    (hpos : 0 < gain) (hc : cost < gain)
    (hd : ∀ x ∈ U, disc (width x) x ⊆ U ∧ Price (-width x) Λ)
    (hu : u.Small U width gain) (hv : v.Small U width gain)
    (hi : u.Inverts v Λ U e cost) :
    u.Lip v Λ U e gain cost where
  lt := hc
  inverts := hi
  bound _ _ _ _ _ _ h h' := ⟨gain, (hu.price h).sub (hv.price h')⟩
  taylor g Y _ g' Y' _ p h h' hdg hdY t x hx := by
    obtain ⟨hg, hy⟩ := hu h x hx
    obtain ⟨hg', hy'⟩ := hv h' x hx
    obtain ⟨hU, hΛ⟩ := hd x hx
    have hh := E_sub_sub hg hg' hΛ
      (hy t).1 (hy' t).1 (hy t).2.2 (hy' t).2.2 (by linarith only [hg.nonneg, hpos])
      (hdg.subset hU) ((hdY.freeze t).subset hU)
    simp only [freeze_sub, Pi.sub_apply]
    exact hh.mono ((min_le_right ..).trans (by linarith))

theorem rec_of_small
    (hpos : 0 < gain) (hc : cost < gain)
    (hu : u.Small U width gain)
    (hb : ∀ ⦃g Y B⦄, u.vac g Y B → ∃ b, Above U b B)
    (hi : u.RecInv U e cost) :
    u.Rec U e gain cost where
  lt := hc
  recInv := hi
  bound := hb
  small g Y _ h t x hx := by
    obtain ⟨hg, hy⟩ := hu h x hx
    obtain ⟨hh, hs, hp⟩ := hy t
    have hg' := patch_add hg hh hs hp (by linarith only [hg.nonneg, hpos])
    have hdiff : PriceOn (disc (width x) x) (gain + 10000 * width x)
        ((g + freeze Y t) - g) := by rwa [add_sub_cancel_left]
    simpa only [Pi.sub_apply, add_sub_cancel_right] using gamma_sub hg' hg hdiff

end Step

end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
