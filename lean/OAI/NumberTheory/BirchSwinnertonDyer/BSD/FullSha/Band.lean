module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Events.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Region.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargePatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor

/-!
# Maskable band

API between RAM and Terminal. The charged slot lets us choose a
different transfer on each branch to match the shifted signal at the
horizontal events. For the band obtained from a loaded family of transfers,
see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.eventually_bandReady`.

At a stage, given V, M of mass 1, a family
of vertical marker scores Q on V at the places over p in K, horizontal
events and gates, and a signal Y on M, `Band` asks for runs at every
thermal scale t. The slot has to satisfy a degree estimate and admit a
mask with a fee estimate and independence property.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat P2 P2.H

variable {A : Arith} {V M : A.C} {K₀ K : Level} {p : Nat.Primes}
    {k : Knob} (s : Stage k) (Q : Pins K p → SimpleScore (Cut V))

namespace Stage

/-- Conditions on Q for the RAM argument. -/
structure InkOK : Prop where
  rational (v) : (Q v).Rational
  lower (v) : SimpleScore.const (-s.qWidth) ≤ Q v
  upper (v) : Q v ≤ SimpleScore.const (-s.tint)

def α : ℝ := s.P ^ (1.25 : ℝ)

/-- Horizontal charge per flag, accommodating a small vertical slack. -/
def ink (f : SimpleScore (Cut V)) : SimpleScore (Cut V) :=
  (f.scale s.α).shift 2


variable [Shifts A] {h : K₀ ≤ K}

/-- Branch charge modification. -/
def cell (σ : Branch h) : Subobject V :=
  (Region.pins A K p).modify fun v => s.ink (Q (σ.target v))

end Stage

/-- Preserved (as a cylinder) by every gate fixing Q. -/
def StableFor {D : A.C} (x : Cut (D ⊗ V)) : Prop :=
  ∀ {N : A.C}, [Neutral N] → ∀ g : Gate V N,
    (∀ v, g.Fixes (Q v)) → (g.before D).Preserves x

variable [Shifts A]

namespace Cubby

variable {s} {h : K₀ ≤ K} (c : Cubby s h) (T : Tape A)

/-- Slot: impose all branch charges on the face. -/
def slot : Subobject (c.S T ⊗ V) := by
  classical
  exact Finset.univ.inf fun σ : Branch h =>
    Subobject.pull (c.proj T σ ▷ V) (Subobject.tensor ⊤ (s.cell Q σ))

/-- Criterion to be independent of the mask. The projections to each
branch see all fractional ages exactly as much as expected, and have
gate stability. -/
def Regular (x : Cut (c.slot Q T : A.C)) : Prop :=
  ∀ σ,
    let y := pushCut ((c.slot Q T).arrow ≫ c.proj T σ ▷ V) x
    StableFor Q y ∧
      ∀ i : unitInterval,
        size (y ⊓ c.ageB T σ i ⊗ₖ ⊤) = (1 - i.val) * size x / Nat.card (Branch h)

/-- Upper bound required of the slot. -/
def Under : Prop :=
  subdeg (c.slot Q T) ≤ c.μ * (c.w / c.t + s.P ^ (0.55 : ℝ) + 2 +
    s.α * ∑ v : Pins K p, v.mass * (Q v).trace)

end Cubby


/-- Slot degrees and masks at every positive thermal scale. -/
structure Band {ι : Type} [Fintype ι] (T : Tape A) (h : K₀ ≤ K)
    (e : Terminal.Events A ι)
    (U : ι → Gate V M) (Y : SimpleScore (Cut M)) : Prop where
  under (c : Cubby s h) : c.Under Q T
  mask (c : Cubby s h) :
    e.HasMask (4*s.L) (c.μ*s.θ*s.L^(-10:ℝ)) U Y (c.slot Q T).arrow (c.Regular Q T)

namespace Cubby
variable {s} {h : K₀ ≤ K} (c : Cubby s h) (T : Tape A)

lemma le_slot {S : Subobject (c.S T ⊗ V)} :
    S ≤ c.slot Q T ↔ ∀ σ, S.push (c.proj T σ ▷ V) ≤ Subobject.tensor ⊤ (s.cell Q σ) := by
  classical
  simp only [slot, Finset.le_inf_iff, Finset.mem_univ, true_implies,
    Subobject.push_le_iff_le_pull]

lemma slot_push_le (σ : Branch h) :
    (c.slot Q T).push (c.proj T σ ▷ V) ≤ Subobject.tensor ⊤ (s.cell Q σ) :=
  (c.le_slot Q T).mp le_rfl σ

end Cubby

namespace Stage

section
omit [Shifts A]

lemma α_pos : 0 < s.α := by unfold α; positivity

lemma α_mul_tint : s.α * s.tint = s.P ^ (1.5 : ℝ) := by
  rw [α, tint, ← Real.rpow_add s.P_pos]; norm_num


open SimpleScore

variable {s Q}

lemma InkOK.rational_ink (hQ : s.InkOK Q) (v) : (s.ink (Q v)).Rational :=
  ((hQ.rational v).scale _).shift _

lemma InkOK.nonpos (hQ : s.InkOK Q) (v) : s.ink (Q v) ≤ 0 := by
  refine le_trans (shift_mono (scale_mono _ (hQ.upper v)) le_rfl) ?_
  rw [scale_const s.α_pos.le, shift_const, mul_neg, s.α_mul_tint]
  apply const_mono
  have ha : 2 ≤ s.P := by
    rw [← s.cast_base]
    exact_mod_cast (show 2 ≤ s.base from s.one_lt_base)
  linarith [Real.self_le_rpow_of_one_le s.one_lt_P.le (show (1:ℝ) ≤ 1.5 by norm_num)]

lemma InkOK.le_ink (hQ : s.InkOK Q) (v) :
    const (-(5 * s.P ^ (1.5 : ℝ))) ≤ s.ink (Q v) := by
  refine le_trans ?_ (shift_mono (scale_mono _ (hQ.lower v)) le_rfl)
  rw [scale_const s.α_pos.le, shift_const, qWidth]
  apply const_mono
  linarith [s.α_mul_tint]

end

variable {s Q} {h : K₀ ≤ K}

lemma InkOK.down_le_cell [Bundle V] (hQ : s.InkOK Q) (σ : Branch h) :
    (A.shiftP p (5 * s.P ^ (1.5 : ℝ))).down V ≤ s.cell Q σ := by
  simpa only [cell, neg_neg, Region.sum_pins] using
    ((Region.pins A K p).down_le_modify (fun v => hQ.le_ink (σ.target v)))


lemma liftCut_cell [Bundle V] (s : Stage k) (Q : Pins K p → SimpleScore (Cut V))
    (σ : Branch h) : liftCut (s.cell Q σ) = ⊤ :=
  Region.liftCut_modify ..

namespace InkOK

section Gate
variable [Bundle V] [Bundle M] (hQ : s.InkOK Q) (σ : Branch h)
    (g : Gate V M) (hg : ∀ v, g.Fixes (Q v))

include hQ hg

lemma liftable : ∃ f, Gate.Hom (s.cell Q σ).arrow f g :=
  (Region.pins A K p).exists_liftGate _
    (fun v => hQ.rational_ink (σ.target v)) (fun v => hQ.nonpos (σ.target v)) g
    (fun v => ((hg (σ.target v)).scale _).shift _)

/-- Lift a gate preserving Q to the charged branch. -/
def gate : Gate (s.cell Q σ : A.C) M :=
  (hQ.liftable σ g hg).choose

lemma hom_gate : Gate.Hom (s.cell Q σ).arrow (hQ.gate σ g hg) g :=
  (hQ.liftable σ g hg).choose_spec

end Gate

variable [Bundle V] (hQ : s.InkOK Q) (c : Cubby s h) (T : Tape A) [T.Base]

include hQ

lemma down_le_slot : (A.shiftP p (5 * s.P ^ (1.5 : ℝ))).down _ ≤ c.slot Q T := by
  rw [c.le_slot]
  intro σ
  rw [Depth.push_down_of_epi, ← Depth.onSub_top, ← Subobject.tensor_top_top,
    ← Depth.tensor_onSub, Depth.onSub_top]
  exact Subobject.tensor_mono le_rfl (hQ.down_le_cell σ)


lemma liftCut_slot : liftCut (c.slot Q T) = ⊤ := by
  have := liftCut_mono (hQ.down_le_slot c T)
  simpa using this

lemma mass_slot (hV : mass V = 1) : mass (c.slot Q T : A.C) = c.μ := by
  rw [← size_liftCut, hQ.liftCut_slot, size_top]
  change mass _ = _
  rw [mass_tensor, c.mass_S, hV, mul_one]

end InkOK

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
