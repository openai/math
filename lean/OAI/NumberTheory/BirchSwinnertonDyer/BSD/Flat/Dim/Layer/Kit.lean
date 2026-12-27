module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Motif.Motif
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MatcherAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
### Toolkit for short tape simulation

All parameters used within the short device construction, bundled.
Fix the radix width ratio H and a frame with slack 1/H before choosing
B to cover the frame constants. Only then choose the tile and path
accuracies. Take n large enough to pay for the resulting lookup tables.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer

noncomputable section
open Motif

/-- Accuracy needed from path batch. Needs to overcome even first
exponent shifts; in second stage no bounds on produced exponent
shifts enter stopping accuracy. -/
def late (B R₁ : ℕ) := B^1020 + B^100 * R₁^3

structure Kit extends Base where
  /-- Width ratio. -/
  H : ℕ
  F : Frame k
  u : ℕ
  R₁ : ℕ
  R₂ : ℕ
  tile : F.Tile u
  path (c) : F.Path c u
  radius : M = F.M
  copies_eq : r = F.r
  tile_ok : F.GoodTile (B^200) R₁ tile
  path_ok (c) : F.GoodPath (B^200) R₂ (path c)
  combined : F.b₁ + F.b₂ ≤ 8 * (k : ℝ) * F.M * F.r + 1/(H : ℝ)
  rate₁ : Expansion.rate (B^8) (B^1010) (B^200) ≤ R₁
  rate₂ : Expansion.rate (B^8) (2 * late B R₁) (B^200) ≤ R₂
  big : 2^20 ≤ B
  kpos : 1 ≤ k
  Hpos : 1 ≤ H
  upos : 1 ≤ u
  k_le : k ≤ B
  H_le : H ≤ B
  L_le : F.L ≤ B
  M_le : F.M ≤ B
  r_le : F.r ≤ B
  D_le : F.D ≤ B
  C_le : F.C ≤ B
  level_le : Fintype.card (Level k) ≤ B
  profile_le : Fintype.card F.Profile ≤ B
  match_le : matchConst ≤ B
  /-- Vast allowance, e.g. for fixed-size lookup circuits after choosing
  template accuracy. Not for entropy. -/
  fixed : 2^(B^1000 * (F.D*u + R₁ + R₂ + 1)^100) ≤ n
  p_eq : p = H * v
  length_div : F.L ∣ 2^g
  micro_div : F.D * u ∣ p
  width_lb : B^400 * g ≤ v
  width_ub : v ≤ 2^(3*n)
  height : n^2 ≤ g

namespace Kit

variable (s : Kit)

def e := s.F.D * s.u
def reps := s.p / s.e
def stripes := s.N / s.F.L

/-- Bits per micro label. -/
def bits := s.e / s.D

/-- Generous buffer width: for arithmetic internal to one slot
(or path), not indexing g-bit indices. -/
def low := 32 * s.n

/-- Width for counts, indices up to N, and other short tape totals. -/
def high := 8 * s.g

/-- Brief labels. -/
abbrev Code := BitVec s.bits
abbrev Label := Fin s.reps → s.Code

abbrev Phase := Fin s.F.L
abbrev Stripe := Fin s.stripes
abbrev Grid := s.Phase × s.Stripe

/-- Bit lanes per cable. -/
abbrev Z := Fin s.reps × Fin (s.B^2*s.e)
abbrev Word := s.Z → Bool

lemma Dpos : 1 ≤ s.F.D := by obtain ⟨_,h⟩ := s.F.D_pow; rw [h]; exact Nat.one_le_two_pow

lemma rpos : 1 ≤ s.F.r := by obtain ⟨_,h⟩ := s.F.r_pow; rw [h]; exact Nat.one_le_two_pow

lemma Mpos : 1 ≤ s.F.M := s.F.m_pos.trans s.F.m_lt

lemma reps_eq : s.reps * s.e = s.p := Nat.div_mul_cancel s.micro_div

lemma stripe_eq : s.stripes * s.F.L = s.N := Nat.div_mul_cancel s.length_div

lemma bits_le : s.bits * s.D ≤ s.e := Nat.div_mul_le_self ..

lemma fixed_caps :
    s.B^1000 ≤ s.n ∧ s.e^100 ≤ s.n ∧ s.R₁^100 ≤ s.n ∧ s.R₂^100 ≤ s.n := by
  have h := Nat.lt_two_pow_self.trans_le s.fixed
  refine ⟨?_,?_,?_,?_⟩ <;> trop (unfold := [e]) [s.big]

lemma length_gt : 2 ≤ s.F.L := s.F.L_two


lemma scale_link :
    s.N = 2^s.g ∧
    s.v^10 ≤ 2^s.low ∧
    (2^s.low : ℕ)^2 ≤ s.N ∧
    (2^s.high : ℕ) = s.N^8 := by
  refine ⟨rfl, (Nat.pow_le_pow_left s.width_ub 10).trans ?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold low; omega)
  · rw [← pow_mul]; unfold Base.N
    exact Nat.pow_le_pow_right (by decide) (by trop (unfold := [low]) [s.big,s.fixed_caps,s.height])
  · rw [Base.N, ← pow_mul, high, mul_comm]

/-- Size inequalities tactic in the Kit namespace. Uses `trop`
with Kit bounds. By default does *not* use incidental hypotheses. -/
syntax "kit_bounds " term:max (" (" &"unfold" " := " "[" ident,* "]" ")")? (" [" term,* "]")? : tactic
elab_rules : tactic
 | `(tactic| kit_bounds  $s:term $[(unfold := [$us,*])]? $[[$facts,*]]?) =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let s ← Lean.Elab.Tactic.elabTermEnsuringType s (some (Lean.mkConst ``Kit))
    let extra ← (facts.map (·.getElems) |>.getD #[]).mapM fun stx => do
      Lean.instantiateMVars (← Lean.Elab.Tactic.elabTerm stx none)
    let props := #[
      ``big, ``kpos, ``Hpos, ``upos, ``k_le, ``H_le,
      ``L_le, ``M_le, ``r_le, ``D_le, ``C_le, ``level_le,
      ``profile_le, ``match_le, ``radius, ``copies_eq, ``length_gt, ``Dpos,
      ``rpos, ``Mpos, ``reps_eq, ``stripe_eq, ``bits_le, ``fixed_caps,
      ``p_eq, ``width_lb, ``width_ub, ``height, ``scale_link]
    let fs := props.map (fun p => Lean.mkApp (Lean.mkConst p) s)
    let unfold := #[
      ``Base.A, ``Base.D, ``Base.R, ``Base.V, ``Base.cats, ``e,
      ``low, ``high]
    let more ← (us.map (·.getElems) |>.getD #[]).mapM fun id =>
      Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
    let unfold := unfold ++ more
    Lean.Elab.Tactic.liftMetaFinishingTactic fun g => do
      unless g == goal do throwError "kit_bounds goal changed"
      BSD.Trop.prove g (fs ++ extra) unfold

/-- Bit width for a report field; so `limit` will be a power of two minus one. -/
def q := (s.n * s.R / 256).log2
def limit := 2^s.q - 1

theorem limit_add_one : s.limit + 1 = 2^s.q := Nat.sub_add_cancel Nat.one_le_two_pow

private lemma two_pow_log2_le {m : ℕ} (hm : 0 < m) : 2^m.log2 ≤ m := by
  by_contra! h
  exact Nat.lt_irrefl _ ((Nat.log2_lt hm.ne').mpr h)

theorem limit_le : 256 * s.limit ≤ s.n * s.R := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by decide)]
  exact (Nat.sub_le ..).trans (two_pow_log2_le (by kit_bounds s))

theorem limit_ge : s.n * s.R ≤ 2048 * s.limit := by
  have h : s.n * s.R / 256 < (2^s.q)*2 := by
    rw [← pow_succ]; exact Nat.lt_log2_self
  rw [← s.limit_add_one] at h
  have hp : 4096 ≤ s.n * s.R := by kit_bounds s
  omega

theorem q_le : s.q ≤ s.high := by
  refine ((Nat.log2_lt ?_).mpr ?_).le
  · exact (show 0 < s.n * s.R / 256 from by kit_bounds s).ne'
  · change s.n * s.R / 256 < 2^s.high; kit_bounds s

lemma card_Label : Fintype.card s.Label = 2^(s.reps*s.bits) := by
  simp [Label, Code, ← pow_mul, mul_comm]

lemma card_Z : Fintype.card s.Z = s.B^2 * s.p := by
  simp [Z, mul_left_comm s.reps, s.reps_eq]

lemma card_Grid : Fintype.card s.Grid = s.N := by
  simp [Grid,Phase,Stripe,mul_comm _ s.stripes,s.stripe_eq]

/-- Fixed wire identification, can be arbitrary at this point. -/
def raw : s.Grid ≃ s.Raw := Fintype.equivFinOfCardEq s.card_Grid

end Kit
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
