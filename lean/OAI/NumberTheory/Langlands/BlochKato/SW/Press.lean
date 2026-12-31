module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Office
public import Mathlib.Analysis.Real.Sqrt
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Pressure approximate maximization and proximal bound (SW E2/E3)

Rather than bounding the value of a regularized maximum, directly
produce a point with slope bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Langlands

open Langlands.Lab Langlands.EN

variable {K : LabelKit} {G : Geo K} {Y Z : Lab K}
variable {b : Concave (State G (Y.prod Z))} {m : State G Z} {s δ : ℝ}

private lemma near_top {X : Type} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
    (f : Concave X) {C : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ f.dom, f x ≤ C) :
    ∃ x, f.SlopeLe x δ := by
  have hb : BddAbove (f '' f.dom) := ⟨C, Set.forall_mem_image.mpr h⟩
  obtain ⟨_, ⟨x,hx,rfl⟩, hx'⟩ := exists_lt_of_lt_csSup
    (f.nonempty.image f.val) (sub_lt_self _ (sq_pos_of_pos hδ))
  refine ⟨_, (f.slopeLe_prox zero_lt_one x).mono ?_⟩
  rw [div_one]
  have h₁ := le_csSup hb ⟨_,f.prox_mem zero_lt_one x,rfl⟩
  have h₂ := f.gap' zero_lt_one x hx
  rw [dist_self, dist_comm _ x] at h₂
  nlinarith only [h₁, h₂, hx', hδ]

/-- If the pressure has finite supremum, we can approximately press. -/
lemma exists_pressed {C : ℝ} (hd : ∃ y, y ⊗ₑ m ∈ b.dom)
    (hc : ∀ y, y ⊗ₑ m ∈ b.dom → b (y ⊗ₑ m) - s * lon y ≤ C)
    (hδ : 0 < δ) :
    ∃ y, Pressed b s δ m y := by
  let f : Concave (State G Y) := {
    dom := {y | y ⊗ₑ m ∈ b.dom}
    val := fun y => b (y ⊗ₑ m)
    nonempty := hd
    concave := ⟨by
      intro x hx y hy t ht ht'
      simpa only [Set.mem_ofPred, interp_tens, interp_self] using b.concave.1 hx hy ht ht', by
      intro x hx y hy t ht ht'
      simpa only [interp_tens, interp_self] using b.concave.2 hx hy ht ht'⟩
    isClosed a := (b.isClosed a).preimage (continuous_id.tens continuous_const)
  }
  let g := f.perturb (fun y => -(s * lon y))
  have val (y) : g y = b (y ⊗ₑ m) - s * lon y := by
    rw [sub_eq_add_neg]
    refine f.perturb_apply (by fun_prop) ⟨f.concave.1, ?_⟩ _
    intro x hx z hz t ht ht'
    dsimp only
    rw [lon_interp _ _ ht ht']
    linarith only [f.concave.2 hx hz ht ht']
  obtain ⟨y, hy⟩ := near_top g hδ (fun x hx => (val x).le.trans (hc x hx))
  refine ⟨_, hy.mem, fun {x} hx => ?_⟩
  have h := hy.le (y := x) hx
  rw [val, val] at h
  linarith only [h]

/-- Pressure bound on velocity. -/
lemma Pressed.warm_le {y : State G Y} (hp : Pressed b s δ m y)
    (a : ℝ) {τ : ℝ} (hτ : 0 < τ) (hd : warm y (τ * a) ⊗ₑ m ∈ b.dom) :
    (b (warm y (τ * a) ⊗ₑ m) - b (y ⊗ₑ m)) / τ ≤
      s * a * rate G Y + δ * |a| * √(rate G Y) := by
  rw [div_le_iff₀ hτ]
  refine (hp.optimal hd).trans_eq ?_
  rw [lon_warm, dist_comm y, ← Real.sqrt_sq dist_nonneg, dist_warm_self_sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hτ]
  ring

namespace Office

variable {B : Office G (Y.prod Z)} {C σ : ℝ}

/-- The non-passive references have uniformly bounded cost. -/
def Buffered (B : Office G (Y.prod Z)) (C : ℝ) : Prop :=
  ∃ r : B.t.Refs Y, B.t.error B.ref (B.t.tens r 0) ≤ C

lemma Buffered.nonneg (hb : Buffered B C) (h : B.Works) : 0 ≤ C :=
  (h.testLaw.error_nonneg _ _).trans hb.choose_spec

/-- The consequence of buffering we need: compare an arbitrary test
with its projection and with marker factor replaced. -/
lemma Buffered.replace (hb : Buffered B C) (h : B.Works) (hm : m ∈ (B.f Z).dom)
    {z} (hz : z ∈ B.obj.dom) :
    let w := (split z).1 ⊗ₑ m
    w ∈ B.obj.dom ∧ (split z).2 ∈ (B.f Z).dom ∧
    B.obj z - B.obj w ≤ B.f Z (split z).2 - B.f Z m + C * dist z w := by
  intro w
  obtain ⟨r,hC⟩ := hb
  obtain ⟨h₁,h₂,hz'⟩ := h.aug_split r 0 hz
  refine ⟨(h.adds.dom ..).mpr ⟨h₁,hm⟩, h₂, ?_⟩
  have hw := h.aug_tens r 0 h₁ hm
  rw [h.aug_nil] at hz' hw
  have he := (le_of_abs_le (h.aug_lip B.ref (B.t.tens r 0) z w)).trans
    (mul_le_mul_of_nonneg_right hC dist_nonneg)
  unfold obj
  linear_combination he + hz' - hw

lemma Works.press (h : B.Works) (hs : 0 ≤ s)
    (hco : ∀ y, y ⊗ₑ 0 ∈ B.obj.dom → B.obj (y ⊗ₑ 0) ≤ s * lon y)
    (hb : Buffered B C) (hm : (B.f Z).SlopeLe m σ) (hδ : 0 < δ) :
    ∃ y, Pressed B.obj s δ m y ∧
      B.obj.SlopeLe (y ⊗ₑ m) (2*C + σ + s * √(rate G Y) + δ) := by
  have cap (y) (hy : y ⊗ₑ m ∈ B.obj.dom) :
      B.obj (y ⊗ₑ m) - s * lon y ≤ C * dist m 0 := by
    have he := hb.replace h (h.law.zero_mem Z) hy
    rw [split_tens] at he
    obtain ⟨hu, -, he⟩ := he
    dsimp only at he hu
    rw [h.law.zero, dist_tens_tens_left] at he
    linarith only [he, h.law.nonpos hm.mem, hco _ hu]
  have h0 : 0 ⊗ₑ m ∈ B.obj.dom := (h.adds.dom ..).mpr ⟨h.law.zero_mem Y, hm.mem⟩
  obtain ⟨y,hp⟩ := exists_pressed ⟨_,h0⟩ cap hδ
  have hC := hb.nonneg h
  have hσ := hm.nonneg
  refine ⟨_, hp, hp.mem, by positivity, ?_⟩
  intro z hz
  obtain ⟨hw, hu, hz'⟩ := hb.replace h hm.mem hz
  have h₁ := dist_split_fst_le (y ⊗ₑ m) z
  have h₂ := dist_split_snd_le (y ⊗ₑ m) z
  rw [split_tens] at h₁ h₂
  have h₃ : dist z ((split z).1 ⊗ₑ m) ≤ 2 * dist (y ⊗ₑ m) z := by
    refine (dist_triangle _ (y ⊗ₑ m) _).trans ?_
    rw [two_mul, dist_tens_tens_right, dist_comm z]
    exact add_le_add le_rfl h₁
  have hl := le_of_abs_le (abs_lon_sub_le (split z).1 y)
  rw [dist_comm _ y] at hl
  linear_combination hz' + hp.optimal hw + hm.le hu + C * h₃ + s * hl +
    (s * √(rate G Y) + δ) * h₁ + σ * h₂

end Office

/-! ### Finite-time bound for the pressure comparison (SW E3) -/

variable {y : State G Y} {τ S v : ℝ}

private lemma test_step (hτ : 0 < τ) (hS : b.SlopeLe (y ⊗ₑ m) S)
    (htest : warm y (τ * -v) ⊗ₑ m ∈ b.dom) :
    let x := y ⊗ₑ m
    let p := b.prox τ x
    let q := warm y (τ * -v) ⊗ₑ m
    let y' := (split p).1
    dist y y' ≤ S * τ ∧
    v * (lon y' - lon y) ≤ S ^ 2 * τ - (b q - b x) := by
  intro x p q y'
  have hp : dist x p ≤ S * τ := (div_le_iff₀ hτ).mp (hS.speed_le hτ)
  constructor
  · refine le_trans ?_ hp
    simpa only [x, split_tens] using dist_split_fst_le x p
  have hgeo : dist x q ^ 2 + 2 * τ * v * (lon y' - lon y) ≤ dist p q ^ 2 := by
    rw [dist_comm x, dist_comm p]
    refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg (dist_split_fst_le q p) 2)
    unfold q x y'
    rw [split_tens, dist_tens_tens_right, dist_warm_self_sq, dist_warm_sq]
    linear_combination sq_nonneg (dist y (split p).1)
  have hu := hS.le (b.prox_mem hτ x)
  have hs := hS.nonneg
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * τ)
  linear_combination hgeo + b.gap' hτ x htest + sq_nonneg (dist x p)
    + 2 * τ * hu + 2 * τ * S * hp

/-- The bound, with `v > 0` a parameter eventually to be sent to infinity. -/
lemma Swaps.pressure [Split G] {ι : Type} [Fintype ι] {a b : ι → ℝ} {d : ℝ}
    {e : Finset ι → Gate ((Y.prod Z).prod (Z.prod Z)) ((Y.prod Z).prod (Z.prod Z))}
    (he : Swaps e m)
    {A B : Office G (Y.prod Z)} (hA : A.Works) (hB : B.Works)
    (hdom : A.obj.dom ⊆ B.obj.dom)
    (ha : ∀ i, (A.ghost (Z.prod Z)).cost (e {i}) ≤ a i)
    (hb : ∀ i, (B.ghost (Z.prod Z)).cost (e {i}) ≤ b i)
    (hm : (A.f Z).SlopeLe m d)
    (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hp : Pressed B.obj s δ m y)
    (hS : A.obj.SlopeLe (y ⊗ₑ m) S)
    (hτ : 0 < τ) (hv : 0 < v)
    (htest : warm y (τ * -v) ⊗ₑ m ∈ A.obj.dom) :
    let x := y ⊗ₑ m
    let q := warm y (τ * -v) ⊗ₑ m
    (B.obj (A.obj.prox τ x) - B.obj x) / τ ≤
      s / v * (S ^ 2 - (A.obj q - A.obj x) / τ) + δ * S +
        (∑ i, b i * (a i / 2 + d)) - B.f Z m / τ := by
  intro x q
  have hm' := ((hB.adds.dom ..).mp hp.mem).2
  obtain ⟨hz,hmove⟩ := he.move hA hB ha hb hm hm' hτ (hdom (A.obj.prox_mem hτ x))
  obtain ⟨hd,hl⟩ := test_step hτ hS htest
  generalize (∑ i, b i * (a i / 2 + d)) = w at *
  field_simp
  linear_combination v * hmove + v * hp.optimal hz + s * hl + v * δ * hd

end OAI.NumberTheory.Langlands.BlochKato.SW
