module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Quartz
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.RatchetCulmination
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Candidate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Polar

/-!
# Recovered actions

Absolute phase purity fulfills the last Ratchet hypothesis. Read the tilt
action. Horizontal matching extends to inertia translates (by changing
charts). Finally the interpolation actions match the recovered actions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory SharedCat P2 Common.Hodge Timepiece Escapement Hub
open BSDSpec.Timepiece.Comb
open BSDSpec.Timepiece (depth)

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)

local notation "κ" => Carousel.classic p
local notation "G" => Drama.grid (M.drama 1) (Carousel.fob κ)
local notation "T" => Drama.tick (M.drama 1) κ

/-- Recovery, giving field actions, finite-field constants, uniqueness,
and the matching law for thickness seams on J. -/
theorem recovers : (T).Recovers := by
  obtain ⟨S, h, pure⟩ := M.pure
  refine Tick.recovery _ ?_ (W_char ..) (h.pure _ pure)
  rw [len_W, cw, Nat.cast_one, mul_one]
  exact Real.log_pos (by exact_mod_cast p.2.one_lt)

/-- The field action from the seams on J (absolute normalization).
Specified entirely by satisfying `Action` (uniqueness on these data by
`recovers`). -/
def action : (G).Chart → Tilt p →+* LM Unit (End (W R p 1)) :=
  M.recovers.unique.exists.choose

theorem isAction : (T).Action M.action :=
  M.recovers.unique.exists.choose_spec

@[expose] def spinSlot (P : (G).Pair) (C : Cyc.Chart p) (σ : inert p) (a : ℤ) :
    Slot P (C.wt * (p : ℝ) ^ a) :=
  (M.drama 1).slot (κ).fob P.axis P.kind (spin C σ a) _ (spin_tight ..)

/-- Match scalars on a seam with uniform measure on σH of mass p^a d₀/[J:H].
Here H presented as `chartLevel C`; any open subgroup of J by
`Hub.exists_chartLevel`. -/
theorem agrees_spin (P : (G).Pair) (C : Cyc.Chart p) (σ : inert p) (a : ℤ)
    {x : Tilt p} (hx : x ∈ stage (chartLevel C)) :
    let π := (M.spinSlot P C σ a).rep
    let f := frobeniusEquiv (Tilt p) p ^ a
    π * onAxes (side false) (M.action (P.atChart false) (f (WeilGroup.gal σ.val • x))) =
      π * onAxes (side true) (M.action (P.atChart true) (f x)) := by
  intro π f
  let g (b : Bool) : WeilGroup p := if b then 1 else σ
  have deg (b : Bool) : (g b).deg = 0 := by
    cases b
    · exact σ.2
    · exact WeilGroup.deg_one
  have pos : 0 < Cyc.depth p * (p : ℝ)^a :=
    mul_pos (ratchet_depth_pos p) (zpow_pos (by exact_mod_cast p.2.pos) _)
  let m : Glaze p := ⟨BSpot C a, fun τ => by
    change 0 ≤ BSpot C a τ
    rw [BSpot_apply]
    split
    · exact pos.le
    · exact le_rfl⟩
  -- relift left chart by σ
  let Q : (G).Pair :=
    ⟨P.axis, fun b => if b then P.kind b else (κ).shift (P.kind b) σ⟩
  have e (b : Bool) : (κ).fob (Q.kind b) = ((κ).fob (P.kind b)).shift (g b) := by
    cases b
    · rfl
    · exact (Fob.shift_one _).symm
  have rep : π = ((T).slot Q m).rep := by
    refine (M.drama 1).slot_switch _ _ _ _ _ e (spin_tight ..) m.tight
      ⟨by rw [deg, deg], .of_forall ?_⟩ (mul_zero _).symm false
    intro l τ τ' h
    have : τ' = σ⁻¹ * τ := Subtype.ext (h.trans (mul_one _))
    rw [stride, deg, zpow_zero, neg_zero, Real.exp_zero, one_mul, one_mul, spin_apply, this]
    rfl
  have move : M.action (P.atChart false) (f (WeilGroup.gal σ.val • x)) =
      M.action (Q.atChart false) (f x) := by
    rw [show f (WeilGroup.gal σ.val • x) = wind σ.val (f x) by
      rw [wind_apply, inert.mem.mp σ.2, neg_zero, zpow_zero]
      exact (smul_frobenius_zpow ..).symm]
    exact (M.isAction.chart _ _ _).symm
  rw [rep, move]
  -- In Q the seam has labels in H; use Ratchet matching there.
  refine M.recovers.matching _ M.isAction Q m a (f x) (f x) ?_ ⟨x, hx.1, rfl⟩ ?_
  · intro τ
    change BSpot C a τ ≤ _
    rw [BSpot_apply]
    split
    · exact le_rfl
    · exact pos.le
  · intro τ h
    change 0 < BSpot C a τ at h
    rw [BSpot_apply] at h
    split at h
    · rename_i hτ
      exact (smul_frobenius_zpow _ a x).trans (congrArg f (hx.2 τ hτ))
    · exact (lt_irrefl _ h).elim

/-- Interpolation is the restriction to integral elements of the recovered action. -/
theorem action_pitch (i : (G).Chart) (x : TiltInt p) :
    M.action i x.val = M.pitch i x :=
  ((T).agree_of_promising M.recovers M.action M.isAction M.pitch M.promising i x).symm

-- Polar endpoints

open Prism

theorem action_phase (i : (G).Chart) (x : Tilt p) (a) :
    Commute (M.action i x) (M.beam 1 i.1 (((κ).fob i.2).wet R) a) :=
  M.field_commute _ i.2 _ (M.action_pitch i) _ (fun _ => M.beam_phase ..) x

variable {I : Type} [Fintype I] [LinearOrder I]

theorem action_test (B : Block z I) (i : I) (r : WeilGroup p) (x : Tilt p) (u) :
    Commute (M.action (B.k i,r) x)
      (focus _ (polarOp i (((κ).fob r).wet R) (M.drama 1) B u)) :=
  M.field_commute (B.k i) r _ (M.action_pitch (B.k i,r)) _
    (fun b => M.beam_polarized 1 b _ _ _ (polarOp_polarized i _ _ B u)) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
