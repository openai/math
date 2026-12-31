module

public import OAI.NumberTheory.Langlands.EN.SwapDefs
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Partial swap implies splitting

Spectator argument of P1, `realization:En:swap`. We assume pad descent
and a supply of large spectators (`Absorb`). Say y is good if x split
after adjoining y on two spectators (grouped on the two registers).
There is a good y by hypothesis; after doubling spectators, place y on
two disjoint pairs of spectators and take midpoints. This halves the
squared size and preserves goodness by convexity. With large spectators
and closedness we get goodness of zero. Then pad descent finishes.
-/

namespace OAI.NumberTheory.Langlands.EN

open Langlands

open Langlands.Lab

variable {K : LabelKit} {G : Geo K}
  {A B C D C' D' : Lab K}

private def pair (x : State G (A.prod B)) (y : State G (C.prod D)) :=
  push (.shuffle ..) (x ⊗ₑ y)

variable {x : State G (A.prod B)} {y : State G (C.prod D)}
  {a : State G (A.prod C)} {b : State G (B.prod D)}

private def good (x : State G (A.prod B)) (y : State G (C.prod D)) : Prop :=
  IsSplit (pair x y)

-- Most gate identities are definitional.
private theorem good_swap
    (h : push (swapFirst A B) (x ⊗ₑ x) = x ⊗ₑ x) :
    good x (push (.swap ..) x) := by
  refine ⟨x, push (.swap ..) x, ?_⟩
  have he := push_prod (.refl _) (.swap ..) x x
  rw [push_refl] at he
  unfold pair
  rw [← he, ← push_trans]
  change push ((Gate.swap ..).trans
    ((swapFirst A B).trans ((Gate.refl _).prod (.swap ..)))) _ = _
  rw [push_trans, push_trans, push_swap, h]

private theorem pair_push (x : State G (A.prod B)) (y : State G (C.prod D))
    (e : Gate C C') (f : Gate D D') :
    pair x (push (e.prod f) y) =
    push (((Gate.refl A).prod e).prod ((Gate.refl B).prod f)) (pair x y) := by
  have he := push_prod (.refl _) (e.prod f) x y
  rw [push_refl] at he
  unfold pair
  rw [← he, ← push_trans, ← push_trans]
  rfl

private theorem good_push (h : good x y) (e : Gate C C') (f : Gate D D') :
    good x (push (e.prod f) y) := by
  obtain ⟨a, b, h⟩ := h
  unfold good
  rw [pair_push, h, push_prod]
  exact ⟨_, _, rfl⟩

private theorem pair_assoc (x : State G (A.prod B)) (y : State G (C.prod D))
    (z : State G (C'.prod D')) :
    pair x (pair y z) =
    push ((Gate.assoc A C C').prod (.assoc B D D')) (pair (pair x y) z) := by
  have hl := push_prod (.refl _) (.shuffle ..) x (y ⊗ₑ z)
  have hr := push_prod (.shuffle ..) (.refl _) (x ⊗ₑ y) z
  rw [push_refl] at hl hr
  unfold pair
  rw [← hl, ← hr, ← push_assoc]
  simp only [← push_trans]
  rfl

private theorem pair_tens (a : State G A) (b : State G B)
    (c : State G C) (d : State G D) :
    pair (a ⊗ₑ b) (c ⊗ₑ d) = (a ⊗ₑ c) ⊗ₑ (b ⊗ₑ d) :=
  push_shuffle ..

private theorem pair_pad (C' D' : Lab K) (h : pair x y = a ⊗ₑ b) :
    pair x (pair y (0 : State G (C'.prod D'))) =
    push (.assoc A C C') (a ⊗ₑ 0) ⊗ₑ push (.assoc B D D') (b ⊗ₑ 0) := by
  rw [pair_assoc, h, ← zero_tens_zero G C' D', pair_tens, push_prod]

private theorem good_pad (C' D' : Lab K) (h : good x y) :
    good x (pair y (0 : State G (C'.prod D'))) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨_, _, pair_pad C' D' h⟩

private theorem good_pad' (C' D' : Lab K) (h : good x y) :
    good x (pair (0 : State G (C'.prod D')) y) := by
  have q := good_push (good_pad C' D' h) (.swap ..) (.swap ..)
  unfold pair at *
  rw [← push_swap, ← push_trans]
  rw [← push_trans] at q
  exact q

private theorem pad_fixed
    {a : State G (A.prod C)}
    (h : push ((Gate.refl A).prod (.swap C C)) (push (.assoc ..) (a ⊗ₑ 0)) =
      push (.assoc ..) (a ⊗ₑ 0)) :
    push (swapPad A C) (a ⊗ₑ 0) = a ⊗ₑ 0 := by
  rw [swapPad, push_trans, push_trans, h, push_symm_push]

private theorem descend (hd : PadDescend G)
    (h : good x (0 : State G (C.prod D))) :
    ∃ a b, x = a ⊗ₑ b := by
  obtain ⟨a, b, h⟩ := h
  have hp := pair_pad C D h
  have he : pair (0 : State G (C.prod D)) (0 : State G (C.prod D)) = 0 := by
    rw [pair, zero_tens_zero, push_zero]
  rw [he] at hp
  have hf := (pair_push x 0 (.swap C C) (.swap D D)).symm
  rw [push_zero, hp, push_prod, tens_inj] at hf
  obtain ⟨u, rfl⟩ := hd a (pad_fixed hf.1)
  obtain ⟨v, rfl⟩ := hd b (pad_fixed hf.2)
  rw [← pair_tens, zero_tens_zero, pair, pair, push_inj, tens_inj] at h
  exact ⟨u, v, h.1⟩

/-- Spectator fits in any member of this chain with room left over for
another member of the chain. -/
private def Fits (W : ℕ → Lab K) (C : Lab K) : Prop :=
  ∀ n, ∃ j, Nonempty (Gate (C.prod (W j)) (W n))

private theorem Fits.double {W : ℕ → Lab K} (h : Fits W C) : Fits W (C.prod C) := by
  intro n
  obtain ⟨m, ⟨e⟩⟩ := h n
  obtain ⟨k, ⟨f⟩⟩ := h m
  exact ⟨k, ⟨(Gate.assoc ..).trans (((Gate.refl C).prod f).trans e)⟩⟩

private theorem isometry_pair (x : State G (A.prod B)) :
    Isometry (pair x (C := C) (D := D)) := by
  refine Isometry.of_dist_eq fun _ _ => ?_
  rw [pair, pair, dist_push, dist_tens_tens_left]

private theorem midpoint (h : good x y) :
    ∃ z : State G ((C.prod C).prod (D.prod D)),
      good x z ∧ dist z 0 ^ 2 ≤ dist y 0 ^ 2 / 2 := by
  let o : State G (C.prod D) := 0
  have ht : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ht' : (1 : ℝ) / 2 ≤ 1 := by norm_num
  refine ⟨interp (pair y o) (pair o y) (1/2), ?_, ?_⟩
  · unfold good
    rw [(isometry_pair x).interp]
    exact geoConvex_isSplit G _ _ (good_pad C D h) (good_pad' C D h) ht ht'
  · have hn := dist_interp_sq_le (pair y o) (pair o y) 0 ht ht'
    simp only [pair, o, dist_push_zero, dist_push, dist_tens_sq, dist_tens_zero_sq,
      dist_self, dist_comm 0 y] at hn
    unfold pair
    linear_combination hn

private theorem zero_good (h : good x y)
    {W V : ℕ → Lab K} (hw : Fits W C) (hv : Fits V D) :
    good x (0 : State G ((W 0).prod (V 0))) := by
  let E := dist y 0 ^ 2 + 1
  have iter (n : ℕ) : ∃ C D, Fits W C ∧ Fits V D ∧
      ∃ z : State G (C.prod D), good x z ∧ dist z 0 ^ 2 ≤ (1/2)^n * E := by
    induction n with
    | zero =>
      exact ⟨C, D, hw, hv, y, h, by simp [E]⟩
    | succ n ih =>
      obtain ⟨C, D, hC, hD, z, hz, dz⟩ := ih
      obtain ⟨z', hz', dz'⟩ := midpoint hz
      refine ⟨_, _, hC.double, hD.double, z', hz', dz'.trans ?_⟩
      rw [pow_succ]
      linear_combination dz / 2
  have hc' : IsClosed {z : State G ((W 0).prod (V 0)) | good x z} :=
    (isClosed_isSplit G _ _).preimage (isometry_pair x).continuous
  apply hc'.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (pow_pos hε 2) hE) (by norm_num : (1 : ℝ) / 2 < 1)
  obtain ⟨C, D, hC, hD, z, hz, dz⟩ := iter n
  obtain ⟨j, ⟨e⟩⟩ := hC 0
  obtain ⟨k, ⟨f⟩⟩ := hD 0
  refine ⟨_, good_push (good_pad _ _ hz) e f, ?_⟩
  rw [dist_comm, ← sq_lt_sq₀ dist_nonneg hε.le, dist_push_zero, pair, dist_push_zero,
    dist_tens_zero_sq, dist_self, zero_pow (by decide), add_zero]
  exact dz.trans_lt ((lt_div_iff₀ hE).mp hn)

public theorem PadDescend.swapSplit
    (hd : PadDescend G) (ha : Absorb K) : SwapSplit G := by
  intro A B x h
  obtain ⟨W, hw⟩ := ha B
  obtain ⟨V, hv⟩ := ha A
  have fw : Fits W B := fun n => ⟨_, (hw n).map Gate.symm⟩
  have fv : Fits V A := fun n => ⟨_, (hv n).map Gate.symm⟩
  exact descend hd (zero_good (good_swap h) fw fv)


end OAI.NumberTheory.Langlands.EN
