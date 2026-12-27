module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MarchDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Pack

/-!
# Press: scores in a Pad world

The [proof of `Printing`](Press/Printing.lean) bounds
the score in a single packet. [Delivery](Middle/Delivery.lean)
uses this bound when comparing packets. This file:

* `Press`: working setup for a packet: index, digit schedule, worlds, band widths.
* `score` in middle (evaluated via rank on band).
* `print` (here `plate`): application of a frame to selected nodes on a grid.
* `Printing`: the required geometric result. In each such packet, the score
  for that print satisfies the bounds, under size / lifting hypotheses.

This separates the arguments:

1. geometric bounds (`Printing`), in a single packet;
2. selecting packets with comparison, and converting the resulting
   score comparisons into our Post criterion.

Rank in this development is normally kept in raw Ad units (length above
cold divided by width 1/2), also in `bite` below; score however divides
this by 2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend

open Ad Macro Rank _root_.Filter Filter Topology _root_.Matrix Matrix

structure Press where
  s : Schedule
  air : ℕ → Ambient
  ℓ : ℕ
  r : ℕ

namespace Press

variable (p : Press)

/-- Macro setup (definitionally `dial`). -/
abbrev e : Macro ℕ where
  u := p.s.u
  s n := ⟨p.air n, 2 ^ p.s.m n, by positivity⟩
  large := (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp p.s.large

abbrev D := Dim p.e.full.u

abbrev d := Dim.ofReal p.e.full.u


abbrev breadth := p.ℓ + p.r

abbrev pages (n : ℕ) : Band := Cal.band p.ℓ p.r (p.s.m n)

abbrev depth (n : ℕ) := (p.pages n).width

abbrev strip {α : Type} : Strip ℕ α := fun n _ => p.pages n

abbrev Stock (α : Type) [Fintype α] [DecidableEq α] := p.e.Roll Span.core α

abbrev Sheet := p.Stock (Fin 2)

abbrev Book (ι : Type) [Fintype ι] [DecidableEq ι] := p.Stock (ι × Fin 2)

abbrev Letters (α : Type) := (p.strip (α := α)).outer.L

abbrev Test (α : Type) := Subwire (p.Letters α)

lemma depth_eq (n) : p.depth n = step p.s p.breadth n :=
  Cal.band_width ..

lemma rate (n) : ((p.e.s n).k : ℝ) = p.s.k n := by
  simp [Schedule.k]

lemma eventually_r :
    ∀ᶠ n in p.e.filter, (p.e.s n).r = Real.log (p.s.k n) := by
  filter_upwards [p.s.log_k_top.eventually_ge_atTop 1] with n hn
  rw [World.r, rate, max_eq_right hn]

lemma dense_bits {a α} (h : Ratio p.s a α) :
    p.e.dense (fun n => a n * Real.log 2) = p.d α := by
  apply p.e.dense_eq_ofReal.mpr
  apply h.tendsto.congr'
  filter_upwards [p.eventually_r] with n hn
  rw [hn, p.s.log_k, mul_div_mul_right _ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']


lemma dense_log :
    p.e.dense (fun n => Real.log (p.s.k n)) = 1 := by
  refine (p.e.dense_congr ?_).trans p.e.dense_r
  exact p.eventually_r.mono fun _ h => h.symm

variable {p}

section Rank

variable {α : Type} [Fintype α]

abbrev banded [DecidableEq α] (x : p.Stock α) : p.e.full.Obj (p.Letters α) :=
  x.restrict p.strip

/-- Raw macro rank on restriction to the working band. -/
abbrev bite [DecidableEq α] (x : p.Stock α) (H : p.Test α) : p.D :=
  (banded x).rank Span.core.lo Span.core.hi H

end Rank

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Packed test on the band. -/
def packed (p : Press) (t : Split ι) (H : ℕ → Cell t.V) : p.Test (ι × Fin 2) :=
  fun j => pack t (p.depth j.1) (H j.1)

/-- Score: rank in middle (units: capacity counts per complex wire). -/
def score (t : Split ι) (Z : p.Book ι) : Score t.V :=
  fun H => ((bite Z (p.packed t H)).real - (bite Z (p.packed t ⊥)).real) / 2

abbrev Board (p : Press) := ℤ → ℤ → p.Sheet

/-- State from grid and frame. -/
def plate (W : p.Board) (w : ι → ℤ) (g : ℕ → Matrix ι ι ℂ) : p.Book ι :=
  (Roll.multi (fun i => W (w i) (-w i))).turn g

/-- Post parameters for a grid with range [-N,N]. -/
def postmark (N : ℤ) (C : ℝ) : Post :=
  ⟨resolution N, 8 * N, C⟩


/-- Geometric hypotheses on the assignment. -/
structure Fit (N : ℤ) (C : ℝ) (W : p.Board) (w : ι → ℤ)
    (g : ℕ → Matrix ι ι ℂ) (H : ℕ) : Prop extends p.e.Frame N C W where
  weights : ∀ i, w i ∈ Set.Icc (-N) N
  unit : ∀ᶠ n in p.e.filter, IsUnit (g n)
  growth : p.s.Bifit g H
  left : H + resolution N ≤ p.ℓ
  right : H + resolution N ≤ p.r

/-- The bounds hold in any such assignment. -/
def Printing : Prop :=
  ∀ {p : Press} {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : ℤ} {C : ℝ} {W : p.Board} {w : ι → ℤ} {g : ℕ → Matrix ι ι ℂ} {H : ℕ},
    Fit N C W w g H →
    ∀ (t : Split ι) (h : p.s.Shift),
      let R := score t (plate W w g)
      Law p.s p.breadth R ∧
      (postmark N C).Bounds t w p.s h p.ℓ p.r g R


/-! ## Transport under change of basis -/

lemma banded_congr {α : Type} [Fintype α] [DecidableEq α]
    {x y : p.Stock α} (h : x.full = y.full) : banded x = banded y :=
  Roll.peek_congr h _

variable {g k : ℕ → Matrix ι ι ℂ}

lemma ulabels {g} (hg : IsUnit (g : Matrix ι ι ℂ)) : (labels g).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp (labels_isUnit hg)).ne_zero

lemma full_turn_turn (Z : p.Book ι)
    (hg : ∀ᶠ n in p.e.filter, IsUnit (g n)) (hk : ∀ᶠ n in p.e.filter, IsUnit (k n)) :
    ((Z.turn g).turn k).full = (Z.turn (k * g)).full := by
  unfold Roll.turn
  rw [Roll.full_act_act Z (hg.mono fun _ => ulabels) (hk.mono fun _ => ulabels)]
  simp only [Pi.mul_apply, labels_mul]
  rfl

lemma full_turn_plate (W : p.Board) (w : ι → ℤ)
    (hg : ∀ᶠ n in p.e.filter, IsUnit (g n)) (hk : ∀ᶠ n in p.e.filter, IsUnit (k n)) :
    ((plate W w g).turn k).full = (plate W w (k * g)).full :=
  full_turn_turn _ hg hk


/-- Unimodular change-of-basis on band. `g` maps old coordinates to new;
on labels we thus have an isomorphism by `send` with `g` inverse. -/
lemma iso_turn (Z : p.Book ι) (g : Matrix ι ι ℤ) (hg : IsUnit g) :
    (banded Z).Iso
      (fun j => Cal.send (p.depth j.1) ((g.map (Int.castRingHom ℤ_[2]))⁻¹))
      (banded (Z.turn (fun _ => g.map (Int.castRingHom ℂ)))) := by
  let k := fun _ : ℕ => labels (g.map (Int.castRingHom ℂ))
  have hc : p.e.full.Carries p.strip.outer p.strip.outer (fun j => k j.1) :=
    Eventually.of_forall fun j => Cal.stamp_fits g hg (p.pages j.1)
  refine (Z.peek_act (g := k) hc).congr (Eventually.of_forall fun j => ?_)
  have h := Cal.stamp_fits g hg (p.pages j.1)
  apply AddMonoidHom.ext; intro x
  rw [Wire.run_eq h.pass]
  exact DFunLike.congr_fun (Cal.stamp_map g hg (p.pages j.1)) x

end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
