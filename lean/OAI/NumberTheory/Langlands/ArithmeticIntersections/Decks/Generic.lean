module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Rendering
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Palette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size
import OAI.Probability.Langlands.CappedBasic
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-!
# Old decks: Generic

Part of P1 realization:F:comparison.

Palettes give deck splicings in the generic pricing comparison.
Each deck packs its palette legs by a direct sum. Each expensive
tag is compared to a plain-deck tag thanks to factorization.
Use the heated formula at zero height and the singular call
ceiling criterion to bound the price paid in the switch of colors.
(The switch for input is from 0 to 1/Z; output, in the other
direction.)
-/

@[expose] public section

noncomputable section

/-! ## Instant prices from heat -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

open Directed PF
open scoped NNReal

/-- Ceiling test on singular numbers in the generic category. -/
def Ceiling (R : Arith) [Full R] : Prop :=
  ∀ {A B : R.G} (F : Score (Sb A)) (G : Score (Sb B))
    (f : Mor A B) (b : ℝ),
    (∀ t, f.push (F.ge t) ≤ G.ge (t-b)) →
    singLaw F G f (Set.Ioi b) = 0

private lemma size_bound {C : Ac.{0}} [Tensor C] {S : Type} [Zero S]
    {good : C → Prop} (s : Scene C S good) {r : ℝ} (hr : 0 < r)
    {A B : C} (a : good A) (b : good B)
    {c d} {f : Mor A B} {μ}
    (hh : s.Heated r c d f μ) {x : ℝ} (h : μ (Set.Ioi x) = 0) :
    s.size c d f ≤ ↑(r*x) := by
  rw [← s.law.cost_of_at (t := 0) (.leaf a) (.leaf b) .leaf .leaf, hh.cost le_rfl,
    sub_self, zero_div, WithBot.coe_mul]
  exact mul_le_mul_of_nonneg_left (hh.capped.thermal_zero_le.mpr h)
    (WithBot.coe_nonneg.mpr hr.le)

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  [Full B.R] {N : Type}
  {X : Roster B N} {r : ℝ} (hr : 0 < r) (cal : X.Q.Calibration r)
include hr cal

lemma loc_size [LocalSingAPI B.R] {p : Nat.Primes} (i : X.world p)
    {A D : (B.prime p).L} (a : Bundle.BoundedSlopes A) (d : Bundle.BoundedSlopes D)
    {f : Mor A D} {x : ℝ} (h : (B.prime p).HasBound f x) :
    (X.localD p i).size 0 0 f ≤ ↑(r*x) :=
  size_bound _ hr a d (cal.loc (post B p) i a d _ _ _) (Place.singLaw_ceiling _ _ h)

variable (ceil : Ceiling B.R) {A D : B.R.B}
    (a : Bundle.BoundedSlopes A) (d : Bundle.BoundedSlopes D)
    {f : Mor A D}
include ceil a d

private lemma gen_size {x : ℝ} {c e : ℝ≥0}
    (h : ∀ t, (B.R.gen.map f).push (((Bundle.hn A).scale c).ge t) ≤
      ((Bundle.hn D).scale e).ge (t-x)) :
    X.generic.size c e ((enter B).map f) ≤ ↑(r*x) :=
  size_bound X.generic hr a d (cal.gen a d c e ((enter B).map f)) (ceil _ _ _ _ h)

variable {Z v w : ℝ}

lemma gen_in (hz : 0 < Z)
    (h : (B.R.gen.map f).push ⊤ ≤ (Bundle.hn D).ge (Z*(v-w))) :
    X.generic.size 0 (Z⁻¹).toNNReal ((enter B).map f) ≤ ↑(r*w - r*v) := by
  rw [← mul_sub]
  apply gen_size hr cal ceil a d
  intro t
  rw [NNReal.coe_zero, Score.scale_zero, Real.coe_toNNReal _ (inv_pos.mpr hz).le,
    Score.ge_scale _ (inv_pos.mpr hz), div_inv_eq_mul]
  change (B.R.gen.map f).push (if t ≤ 0 then ⊤ else ⊥) ≤ _
  split
  · exact h.trans (Score.ge_antitone _ (by nlinarith))
  · rw [Mor.push_bot]; exact bot_le

lemma gen_out (hz : 0 < Z)
    (h : (B.R.gen.map f).push ((Bundle.hn A).ge (Z*(v-w))) ≤ ⊥) :
    X.generic.size (Z⁻¹).toNNReal 0 ((enter B).map f) ≤ ↑(r*v - r*w) := by
  rw [← mul_sub]
  apply gen_size hr cal ceil a d
  intro t
  rw [NNReal.coe_zero, Score.scale_zero, Real.coe_toNNReal _ (inv_pos.mpr hz).le,
    Score.ge_scale _ (inv_pos.mpr hz), div_inv_eq_mul]
  change _ ≤ if t - (v-w) ≤ 0 then ⊤ else ⊥
  split
  · exact le_top
  · exact le_trans ((B.R.gen.map f).push_mono (Score.ge_antitone _ (by nlinarith))) h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Generic splicing of palettes -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

open Directed PF
open scoped NNReal

section
variable {C : Ac.{0}} [Tensor C] {A : C} {good : C → Prop} {S : Type} [Zero S]
    {s : Scene C S good} {c c' : ℝ≥0}

lemma Input.splice_of_single {d e : Input A} (hd : good d.P) (he : good e.P)
    (h : ∀ i, ∃ j, ∃ u : Mor d.P e.P,
      d.leg i = u ≫ₐ e.leg j ∧ s.size c c' u ≤ ↑(e.score j - d.score i)) :
    d.Splice s e c c' := by
  classical
  choose j u h₁ h₂ using h
  refine ⟨fun i k => if k = j i then u i else 0, fun i => ?_, fun i k => ?_⟩
  · dsimp only
    rw [finsum_eq_single _ (j i)]
    · rw [ite_eq_left rfl, h₁]
    · intro k hk; rw [ite_eq_right hk, Mor.zero_seq]
  · dsimp only
    by_cases hk : k = j i
    · subst k; rw [ite_eq_left rfl]; exact h₂ i
    · rw [ite_eq_right hk, s.law.size_zero hd he]; exact bot_le

lemma Output.splice_of_single {d e : Output A} (hd : good d.P) (he : good e.P)
    (h : ∀ i, ∃ j, ∃ u : Mor e.P d.P,
      d.leg i = e.leg j ≫ₐ u ∧ s.size c' c u ≤ ↑(d.score i - e.score j)) :
    d.Splice s e c c' := by
  classical
  choose j u h₁ h₂ using h
  refine ⟨fun i k => if k = j i then u i else 0, fun i => ?_, fun i k => ?_⟩
  · dsimp only
    rw [finsum_eq_single _ (j i)]
    · rw [ite_eq_left rfl, h₁]
    · intro k hk; rw [ite_eq_right hk, Mor.seq_zero]
  · dsimp only
    by_cases hk : k = j i
    · subst k; rw [ite_eq_left rfl]; exact h₂ i
    · rw [ite_eq_right hk, s.law.size_zero he hd]; exact bot_le

end

section
variable {R : Arith} {A : R.Bundle}

abbrev Inks.deck (d : Inks A) : Input A.inB :=
  ⟨d.I, bipro d.raw, d.score, fun i => bipro.proj d.raw i ≫ₐ d.leg i⟩

abbrev Dyes.deck (d : Dyes A) : Output A.inB :=
  ⟨d.I, bipro d.raw, d.score, fun i => d.leg i ≫ₐ bipro.incl d.raw i⟩

lemma Palette.safe [Full R] [R.BsClosed] (d : Palette R) :
    Bundle.BoundedSlopes (bipro d.raw) := good_bipro d.good

lemma map_hn [Full R] {A D : R.B} (f : Mor A D) (t : ℝ) :
    (R.gen.map f).push ((Bundle.hn A).ge t) ≤ (Bundle.hn D).ge t :=
  Bundle.map_hn A D f t
end

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [Full B.R] [B.R.BsClosed] (ceil : Ceiling B.R)
    {N : Type} {X : Roster B N} {A : B.R.Bundle} {r Z : ℝ}
    (hr : 0 < r) (cal : X.Q.Calibration r) (hz : 0 < Z)
include ceil hr cal hz

lemma Inks.Factor.splice {d e : Inks A} (h : d.Factor e Z) :
    (d.deck.showAt (enter B) r).Splice X.generic (e.deck.showAt (enter B) r)
      0 (Z⁻¹).toNNReal := by
  refine Input.splice_of_single d.safe e.safe (fun i => ?_)
  obtain ⟨j, u, eq, hc⟩ := h i
  let p := bipro.proj d.raw i
  let q := bipro.incl e.raw j
  let φ := (enter B).map (p ≫ₐ u ≫ₐ q)
  refine ⟨j, φ, ?_, gen_in hr cal ceil d.safe e.safe (f := p ≫ₐ u ≫ₐ q) hz ?_⟩
  · simp only [Input.showAt, deck, φ, ← AF.map_seq, p, q, eq, Mor.seq_assoc, bipro.incl_proj_seq]
  · rw [AF.map_seq, AF.map_seq, Mor.seq_push, Mor.seq_push]
    refine le_trans ?_ (map_hn q _)
    exact Mor.push_mono _ (le_trans ((B.R.gen.map u).push_mono le_top) hc)

lemma Dyes.Factor.splice {d e : Dyes A} (h : d.Factor e Z) :
    (d.deck.showAt (enter B) r).Splice X.generic (e.deck.showAt (enter B) r)
      0 (Z⁻¹).toNNReal := by
  refine Output.splice_of_single d.safe e.safe (fun i => ?_)
  obtain ⟨j, u, eq, hc⟩ := h i
  let p := bipro.proj e.raw j
  let q := bipro.incl d.raw i
  let φ := (enter B).map (p ≫ₐ u ≫ₐ q)
  refine ⟨j, φ, ?_, gen_out hr cal ceil e.safe d.safe (f := p ≫ₐ u ≫ₐ q) hz ?_⟩
  · simp only [Output.showAt, deck, φ, ← AF.map_seq, p, q, eq, Mor.seq_assoc, bipro.incl_proj_seq]
  · rw [AF.map_seq, AF.map_seq, Mor.seq_push, Mor.seq_push]
    refine le_trans ?_ ((B.R.gen.map q).push_bot).le
    exact Mor.push_mono _ (le_trans ((B.R.gen.map u).push_mono (map_hn p _)) hc)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
