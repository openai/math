module

public import OAI.NumberTheory.BSD.C05.Energy.Paint
public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import OAI.NumberTheory.BSD.C05.Var.Call.RankCompletion
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open Classical in
/-- Determinantal mass multiplier. -/
def factor (g X : P.Swatch) : ℝ :=
  ∏ i, (1 + (X i).mat * (g i).mat).det

lemma factor_eq [d : ∀ i, DecidableEq (P.axis i)] (g X : P.Swatch) :
    factor g X = ∏ i, (1 + (X i).mat * (g i).mat).det := by
  obtain rfl : d = fun i => Classical.typeDecidableEq (P.axis i) := Subsingleton.elim ..
  rfl

lemma factor_zero (g : P.Swatch) : factor g 0 = 1 := by simp [factor]

universe u

structure Canvas (P : Paint) where
  Cut : Type u
  [lattice : Lattice Cut]
  [bounded : BoundedOrder Cut]

  /-- Shift domain (only a small PSD neighbourhood matters). -/
  dom : Set P.Swatch
  dom_nhds : dom ∈ 𝓝[Set.Ici 0] (0 : P.Swatch)

  /-- Shifted mass, a bottom-zero valuation on the domain. -/
  r : P.Swatch → Cut → ℝ
  r_bot {X} : X ∈ dom → r X ⊥ = 0
  r_mono {X} : X ∈ dom → Monotone (r X)
  r_split {X} : X ∈ dom → ∀ U V, r X (U ⊓ V) + r X (U ⊔ V) = r X U + r X V

  /-- Presentation degree matrix. -/
  d : Cut → P.Swatch
  deriv {X} : 0 ≤ X → ∀ U,
    HasDerivWithinAt (fun t => r (t • X) U) (X ⬝ₘ d U) (Set.Ici 0) (0 : ℝ)

  Lane : Type
  [laneFintype : Fintype Lane]
  /-- Boolean skeleton. -/
  piece : BoundedLatticeHom (Set Lane) Cut
  /-- Lane weight. -/
  w : Lane → ℝ
  w_pos (i) : 0 < w i
  /-- Lane slope matrix. -/
  g : Lane → P.Swatch
  r_lane {X} : X ∈ dom → ∀ i, r X (piece {i}) = w i * factor (g i) X
  /-- A lane cut can't increase its fraction as X increases (single-probe steps suffice). -/
  fraction (i) {U} (h : U ≤ piece {i}) (j) (y : P.axis j → ℝ)
      {X Y} (hX : X ∈ dom) (hY : Y ∈ dom) (eq_ : Y = X + P.probe j y) :
    r Y U / factor (g i) Y ≤ r X U / factor (g i) X

attribute [instance] Canvas.lattice Canvas.bounded Canvas.laneFintype

/-- Spectator parameters (v,L). -/
abbrev Param (P : Paint) (i : P.I) := (P.axis i → ℝ) × ℝ

variable {i : P.I}

/-- The extra source shift [v]/L. -/
def jump (p : Param P i) : P.Swatch := p.2⁻¹ • P.probe i p.1

/-- Parameter change from end to start by shear b on target. -/
def shear (p : Param P i) (X : P.Swatch) (b : P.axis i → ℝ) : Param P i :=
  (p.1 - (X i).mat *ᵥ b, p.2 + b ⬝ᵥ ((X i).mat *ᵥ b))

namespace Canvas
variable (C : Canvas P)

lemma zero_mem : (0 : P.Swatch) ∈ C.dom :=
  mem_of_mem_nhdsWithin Set.self_mem_Ici C.dom_nhds

lemma piece_empty : C.piece ∅ = ⊥ := map_bot C.piece

lemma piece_univ : C.piece Set.univ = ⊤ := map_top C.piece

lemma r_nonneg {X} (h : X ∈ C.dom) (U) : 0 ≤ C.r X U :=
  (C.r_bot h) ▸ C.r_mono h (show ⊥ ≤ U from bot_le)

lemma r_piece {X} (h : X ∈ C.dom) (s : Finset C.Lane) :
    C.r X (C.piece s) = ∑ i ∈ s, C.w i * factor (C.g i) X := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.coe_empty, piece_empty, C.r_bot h, Finset.sum_empty]
  | @insert i s hi ih =>
    have he : ({i} : Set C.Lane) ⊓ ↑s = ⊥ := by
      ext; simp; rintro rfl; exact hi
    rw [Finset.sum_insert hi, ← ih, ← C.r_lane h, Finset.coe_insert,
      ← C.r_split h, ← map_inf, he, map_bot, C.r_bot h, zero_add, ← map_sup]
    rfl

lemma r_top {X} (h : X ∈ C.dom) :
    C.r X ⊤ = ∑ i, C.w i * factor (C.g i) X := by
  simpa [piece_univ] using C.r_piece h Finset.univ

/-! ### Rank completion -/

def valuation : Val C.Cut :=
  ⟨C.r 0, C.r_mono C.zero_mem, C.r_split C.zero_mem⟩

def completion : RankCompletion C.valuation :=
  rankCompletion _ (C.r_bot C.zero_mem)

/-- The completed lattice at zero. -/
abbrev L := C.completion.L

def cut : BoundedLatticeHom C.Cut C.L := C.completion.cut

lemma dense_cut : DenseRange C.cut := C.completion.dense

lemma len_cut (U) : len (C.cut U) = C.r 0 U := C.completion.len_cut U

lemma dist_cut (U V) : dist (C.cut U) (C.cut V) = C.r 0 (U ⊔ V) - C.r 0 (U ⊓ V) :=
  C.completion.dist_cut U V

lemma cut_eq_of {U V}
    (h : C.r 0 U = C.r 0 V) (k : C.r 0 (U ⊓ V) = C.r 0 U) : C.cut U = C.cut V := by
  rw [← dist_eq_zero, C.dist_cut, k]
  have := C.r_split C.zero_mem U V
  linarith

lemma len_piece (s : Finset C.Lane) :
    len (C.cut (C.piece s)) = ∑ i ∈ s, C.w i := by
  rw [len_cut, C.r_piece C.zero_mem]
  simp [factor_zero]

lemma mass_eq : total C.L = ∑ i, C.w i := by simpa [piece_univ] using C.len_piece Finset.univ

/-! ### Spectator hypotheses -/

structure Fits (p : Param P i) (X : P.Swatch) : Prop where
  pos : 0 < p.2
  small : p.2 ≤ 1
  target : X ∈ C.dom
  source : X + jump p ∈ C.dom
  lane (j) : p.2 * factor (C.g j) (X + jump p) ≤ factor (C.g j) X

/-- Drop a cut inside itself and see the source mass at the target
(multiplied by L), compatibly at all shifts where the comparison fits. -/
def Drop : Prop :=
  ∀ {i} {p : Param P i}, C.Fits p 0 → ∀ U,
    ∃ V, V ≤ U ∧ ∀ {X}, C.Fits p X → C.r X V = p.2 * C.r (X + jump p) U

/-- Valid comparisons at both shifts, with room for reversing the source
via a shear start of reciprocal ratio L₁⁻¹ = L⁻¹−zᵀ(X+J)z > 1. -/
structure Room (p : Param P i) (X : P.Swatch) : Prop where
  start : C.Fits p 0
  finish : C.Fits p X
  room : ∃ z : P.axis i → ℝ, ((X + jump p) i).mat *ᵥ z = p.2⁻¹ • p.1 ∧
    1 < p.2⁻¹ - z ⬝ᵥ (((X + jump p) i).mat *ᵥ z)

/-- Two mass tables for the same spectator comparison, measured at either
endpoint 0 or X on intersections with selected cuts S. Only finitely many
parameters are in play (K). -/
structure TiltSpec (X : P.Swatch) (K : Set (Param P i)) (S : Set C.Cut)
    (m₀ m₁ : Param P i → C.Cut → ℝ) : Prop where
  top₀ {p} : p ∈ K → m₀ p ⊤ = p.2 * C.r (jump p) ⊤
  top₁ {p} : p ∈ K → m₁ p ⊤ = p.2 * C.r (X + jump p) ⊤
  lower₀ {p U} : p ∈ K → U ∈ S → p.2 * C.r (jump p) U ≤ m₀ p U
  lower₁ {p U} : p ∈ K → U ∈ S → p.2 * C.r (X + jump p) U ≤ m₁ p U
  /-- Shear the target: keep the end table fixed, shift the start. -/
  realize {p q} : p ∈ K → q ∈ K → ∀ b, shear p X b = q →
    ∃ V, ∀ U ∈ S, m₀ q U = C.r 0 (V ⊓ U) ∧ m₁ p U = C.r X (V ⊓ U)
  /-- Shear the source: bound the end table by source mass (with factor L)
  on a cut having the same class at zero as the original cut. -/
  reverse {p U} : p ∈ K → U ∈ S →
    ∃ V, C.cut V = C.cut U ∧ m₁ p U ≤ p.2 * C.r (X + jump p) V

def Tilt : Prop :=
  ∀ {i} {X} {K : Set (Param P i)} {S : Set C.Cut}, X ∈ C.dom → K.Finite → S.Finite → ⊤ ∈ S →
    (∀ p ∈ K, C.Room p X) → ∃ m₀ m₁, C.TiltSpec X K S m₀ m₁

end Canvas
end OAI.NumberTheory.BSD.C05.Variation
