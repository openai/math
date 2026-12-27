module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Ibis.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol

namespace Stylus
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Polynomial

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {J : Type}

/-- A row-static polynomial recipe for jet entries to the given precision. -/
structure Palette (W : C) (O : Stylus J) (u lo hi prec : J → ℝ) where
  ink (j : J) : O.Ix j → O.Ix j → ℝ[X]
  depth : J → ℕ
  load : J → ℝ
  depth_moderate : Moderate u (fun j => depth j)
  load_moderate : Moderate u load
  degree (j s t) : (ink j s t).natDegree ≤ depth j
  bound (j s t) (x : ℝ) (hx : x ∈ Set.Icc (lo j) (hi j)) : |(ink j s t).eval x| ≤ load j
  tail {I : Type} (f : I → J) {w : I → ℝ} {F : I → Series W W}
    (ha : PMWeight (u ∘ f) (lo ∘ f) (hi ∘ f) w F) (s t : ∀ i, O.Ix (f i)) :
    Weight (u ∘ f) (fun i => w i - prec (f i)) (fun i =>
      (show W ⟶ W from O.block (f i) (F i) (s i) (t i)) - moment (F i) (ink (f i) (s i) (t i)))

variable {O : Stylus J} {u lo hi prec : J → ℝ}

open Ibis in
theorem Tame.palette [CostLinear ℝ C] (h : O.Tame u) (W : C)
    (hl : Poly u lo) (hh : Poly u hi) (hb : O.bend = true → ∀ j, 0 ≤ lo j)
    (hp : Moderate u prec) : Nonempty (Palette W O u lo hi prec) := by
  obtain ⟨B,hB⟩ := traj_half O.bend
  let s j := price (O.order j) (lo j) (hi j) (‖O.x j‖ + B)
  let d j := ⌈|s j| + |prec j| + 1⌉₊
  have hs : Moderate u s := moderate_price h hl hh B
  have hd : Moderate u (fun j => d j) := by
    have hm : Moderate u (fun j => |s j| + |prec j| + 1 + 1) := by growth_bound
    apply hm.of_le'
    exact fun _ => by rw [Nat.abs_cast]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have he j : s j + |prec j| + 1 ≤ d j :=
    le_trans (by gcongr; exact le_abs_self _) (Nat.le_ceil (|s j| + |prec j| + 1))
  refine ⟨⟨fun j i k => pigment (traj (O.x j) O.bend) i k (d j), d,
    fun j => 1 + Real.exp (bill (lo j) (hi j) (O.x j)),
    hd,(Moderate.const ..).add (poly_bill h hl hh).exp, fun _ _ _ => degree_pigment ..,?_,?_⟩⟩
  · intro j i k t ht
    have hr := ((hol_traj (O.x j) O.bend).edge t).rune_unit
      (edge_bill _ (fun e => hb e j) ht) i k
    have herr := pigment_error (hol_traj (O.x j) O.bend) (hB _) i k (d j) ht
    have h1 : Real.exp (s j - d j) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [he j, abs_nonneg (prec j)])
    exact (norm_le_norm_sub_add ..).trans (add_le_add (herr.trans h1) hr)
  · intro I f w F ha i k
    refine (Colors.tail (fun j => colors (hol_traj ..) (hB _) (i j) (k j) _ _
      (ha.isEntire j)) ha (hd.comp f)).of_le fun j => ?_
    change s (f j) + 1 - d (f j) + w j ≤ _
    linarith [he (f j), le_abs_self (prec (f j))]

end Stylus

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
