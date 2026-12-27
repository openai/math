module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GateScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Events
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length

/-! # Horizontal mask interface

In `Terminal.Events`:
* `cutFee`: centered negative degree + half reduction gaps
* `fee`: integrated by common threshold
* `HasMask`: existence of a horizontal mask at a given fee threshold,
  with gate action and an independence property.

For a landed series, a budget for the mask fee gives an upper bound
on the value of the contest action at the series flag, up to the
stated landing and delay errors. See
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest.Laws.upper_of_mask`. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Terminal

variable {A : Arith.{u}}

namespace Events
variable {ι : Type} [Fintype ι] (e : Events A ι) {B M : A.C}
open MeasureTheory

/-- Cost of one level of a horizontal mask: centered negative degree,
plus the sum of half discrepancies with targets at all events. -/
def cutFee (W : ι → Gate B M) (y : Cut M) (c : Cut (B ⊗ M)) : ℝ :=
  SimpleScore.cutCost c +
    (∑ i, dist ((e.depth i).spec c) ((e.depth i).spec ((W i).target y))) / 2

/-- Fee of a mask: the integral of `cutFee`.
See `fee_expand` for the d₁ formula (spelled out as integrals). -/
def fee (W : ι → Gate B M) (Y : SimpleScore (Cut M)) (J : SimpleScore (Cut (B ⊗ M))) : ℝ :=
  ∫ x, e.cutFee W (Y.level x) (J.level x)

section Mask

variable {V S : A.C}

/-- Existence of a mask at a given fee threshold.

This means there is a family of actions W on B⊗M
intertwining with the horizontal gates U,
and there is a bounded rational mask J obeying the fee budget,
independent of the generic cuts satisfying `ok`. -/
def HasMask (cap target : ℝ) (U : ι → Gate V M) (Y : SimpleScore (Cut M))
    (j : B ⟶ S ⊗ V) (ok : Cut B → Prop) : Prop :=
  ∃ (W : ι → Gate B M) (J : SimpleScore (Cut (B ⊗ M))),
    J.Rational ∧ 0 ≤ J ∧ J ≤ SimpleScore.const cap ∧
    e.fee W Y J ≤ target ∧
    (∀ i, Gate.Hom j (W i) ((U i).before S)) ∧
    ∀ C, ok C → ∀ x, size (C ⊗ₖ ⊤ ⊓ J.level x) = size C * (size (J.level x) / mass B)

theorem HasMask.transfer {e : Events A ι} {cap target : ℝ}
    {U : ι → Gate V M} {Y : SimpleScore (Cut M)}
    {j : B ⟶ S ⊗ V} {ok ok' : Cut B → Prop}
    (h : e.HasMask cap target U Y j ok) (h' : ∀ C, ok' C → ok C) :
    e.HasMask cap target U Y j ok' := by
  obtain ⟨W,J,hr,h₁,h₂,hf,hw,hi⟩ := h
  exact ⟨W,J,hr,h₁,h₂,hf,hw,fun C hc => hi C (h' C hc)⟩

end Mask

variable (W : ι → Gate B M) (Y : SimpleScore (Cut M)) (J : SimpleScore (Cut (B ⊗ M)))

section integral
variable [Bundle B] [Bundle M]

theorem cutFee_bot : e.cutFee W ⊥ ⊥ = 0 := by simp [cutFee, Gate.target_bot]
theorem cutFee_top : e.cutFee W ⊤ ⊤ = 0 := by simp [cutFee, Gate.target_top]

theorem fee_lovasz :
    e.fee W Y J = (Y.prod J).lovasz (Function.uncurry (e.cutFee W)) :=
  ((Y.prod J).lovasz_eq_integral (Function.uncurry (e.cutFee W))
    (e.cutFee_bot _) (e.cutFee_top _)).symm

theorem integrable_fee :
    Integrable fun x => e.cutFee W (Y.level x) (J.level x) :=
  (Y.prod J).integrable_level (Function.uncurry (e.cutFee W)) (e.cutFee_bot _) (e.cutFee_top _)

variable {Y J}

theorem fee_integral_Ioc {a b : ℝ}
    (ya : SimpleScore.const a ≤ Y) (yb : Y ≤ SimpleScore.const b)
    (ja : SimpleScore.const a ≤ J) (jb : J ≤ SimpleScore.const b) :
    e.fee W Y J = ∫ x in Set.Ioc a b, e.cutFee W (Y.level x) (J.level x) := by
  rw [e.fee_lovasz, (Y.prod J).lovasz_eq_integral_Ioc (Function.uncurry (e.cutFee W))
    (e.cutFee_bot _) (e.cutFee_top _) (a := a) (b := b)]
  · rfl
  · intro t
    have h := ya t
    have h' := ja t
    rw [SimpleScore.level_const] at *
    split_ifs at * <;> exact ⟨h,h'⟩
  · intro t
    have h := yb t
    have h' := jb t
    rw [SimpleScore.level_const] at *
    split_ifs at * <;> exact ⟨h,h'⟩

end integral

theorem cutFee_eq [Bundle B] [Neutral M] (hM : mass M = 1)
    (y : Cut M) (c : Cut (B ⊗ M)) :
    e.cutFee W y c = size c / mass B * deg B - cutDeg c +
      (∑ i, dist ((e.depth i).spec c) ((e.depth i).spec ((W i).target y))) / 2 := by
  have hm : deg M = 0 := Neutral.deg_zero
  rw [cutFee, SimpleScore.cutCost, deg_tensor, hm, mass_tensor, hM]
  ring

theorem integrable_gap (i) : Integrable fun x =>
    dist ((e.depth i).spec (J.level x)) ((e.depth i).spec ((W i).target (Y.level x))) :=
  (Y.prod J).integrable_level (fun c =>
    dist ((e.depth i).spec c.2) ((e.depth i).spec ((W i).target c.1)))
    (by simp [Gate.target_bot]) (by simp [Gate.target_top])

theorem fee_expand [Bundle B] [Bundle M] :
    e.fee W Y J = J.cost +
      (∑ i, ∫ x, dist ((e.depth i).spec (J.level x))
        ((e.depth i).spec ((W i).target (Y.level x)))) / 2 := by
  unfold fee cutFee
  rw [J.cost_integral, integral_add J.integrable_cost
    ((integrable_finsetSum _ fun i _ => e.integrable_gap W Y J i).div_const _),
    integral_div, integral_finsetSum _ (fun i _ => e.integrable_gap W Y J i)]

end Events
end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
