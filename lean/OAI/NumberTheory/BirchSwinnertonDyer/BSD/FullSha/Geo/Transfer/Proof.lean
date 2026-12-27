module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Transfer.Fleet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Arc.Producer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Races
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Debt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.GoodAccess

universe u

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

set_option maxHeartbeats 50000
namespace Transfer
attribute [-simp] End.one_def End.mul_def

open SimpleScore
open scoped RHom

variable {X M : A.C} {m : Mask V N α b}

variable {d : Grain} {O : Type} {p : Packet d b O} {r : Probe b M}


/-!
# Assembly of the GeoAS transfer

Here we invoke lifting, arc analysis, and the fleet product estimates.
-/

open Filter

section

variable (h : Hull m X) (r : Probe b M)

/-- The spectator probe extends to the tensor by acting on the spectator
only. Its diagonal offset is now a cylinder. -/
private lemma offset :
    h.beat M + (r.blocks.whisker X).off r.w = h.span r := by
  have e : (r.blocks.whisker X).off r.w = r.off.cylR X :=
    SimpleScore.ext (r.blocks.level_whisker_off X r.w)
  rw [e]; rfl

private lemma splits : (r.blocks.whisker X).gen.Splits (h.beat M) := by
  intro t i
  rw [← Blocks.gen_rat_p, Blocks.whisker_rat_p]
  exact h.maps_beat _ t

private lemma invariant (U : RIso M M) :
    U.left X ▶ᵣ h.beat M = h.beat M := by
  rw [RIso.left, Hull.beat, RIso.act_tensor_cylL, RIso.act_refl]


variable [Bundle M] [Bundle X]

private lemma arc_rule : Criterion h r := by
  intro q T T' P P' δ hx hm fixed fixed' valid valid' sail small
  have ms : mass (X ⊗ M) = 1 := by rw [mass_tensor, hx, hm, one_mul]
  refine Arc.of_walk
    (h.rational_beat M) ms (r.blocks.whisker X) r.w r.low (splits h r)
    valid valid' sail.west sail.east
    ((r.valid q).left X) ((RIso.Valid.map _ r.swap).left X)
    ?_ ?_ (invariant ..) ?_ fixed.swap fixed'.swap (invariant ..)
    (fixed.trans q) ?_ ?_ ?_ ?_
  · intro i
    rw [← Blocks.rat_p, Blocks.whisker_rat_p]
    exact (fixed.blocks i).symm
  · intro i
    rw [← Blocks.rat_p, Blocks.whisker_rat_p]
    exact (fixed'.blocks i).symm
  · rw [RIso.left_hom, ← Blocks.rat_sel, ← Blocks.rat_sel,
      Blocks.whisker_rat_sel, Blocks.whisker_rat_sel,
      ← RHom.left_mul, ← RHom.left_mul]
    rw [Blocks.rat_sel, Blocks.rat_sel, RIso.map_hom, RHom.mul_def, ← RHom.map_comp,
      RHom.mul_def, ← RHom.map_comp, r.swaps]
  · intro D pos le
    rw [← Blocks.rat_sel, Blocks.whisker_rat_sel]
    exact (sail.lock D pos le).square.eq
  · rw [offset]
    exact sail.left.trans small
  · rw [offset]
    exact sail.right.trans small
  · intro i j
    obtain ⟨t,ht,step,zero⟩ := r.velocity q i j
    refine ⟨t,ht,by linarith only [step],?_⟩
    simp only [← Blocks.rat_p, Blocks.whisker_rat_p, RIso.left_hom,
      ← RHom.left_mul, RHom.debt_left, zero, mul_zero]


end

set_option maxHeartbeats 250000 in
private lemma budget (k : Knob) : ∀ᶠ s in k.life, Budget s := by
  abegin s =>
    constructor
    · simp only [Grain.fee, Grain.x]
      races
    · unfold Stage.arcErr
      simp only [Grain.x]
      races
    · simp only [Stage.arcErr, Stage.arcRate, Grain.x]
      races

public theorem proof {A : Arith.{u}} [Shifts A] [P2.H.Good A]
    (w : BSD.H.Mat.World A) : ∀ᶠ k in huge, ∀ᶠ s in k.life, Ready A s := by
  have := P2.H.Good.slope A
  filter_upwards [lifting.{u}] with k hk
  filter_upwards [hk, budget k] with s lifting_s budget_s
  intro _ _ _ _ _ _ _ _ _ plan m hv hn
  exact assemble w lifting_s m plan hv hn budget_s (fun h r => arc_rule h r)

end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
