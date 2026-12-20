module
public import OAI.NumberTheory.EllipticRank.Apex.Radar.API
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Type

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

open DeskTheory DeskTheory.Proof ANG Config

namespace Cabin
variable [NumberField K] {H : Config.Costs S K} {v : FinEmb K two}

variable (K) (P : Cabin C α)
variable (d : ℝ) (t : A.Wire → ℝ) (m : ℝ)

variable [Fintype A.Wire]
section
omit [NumberField K]

/-- Extra wall/back taps used to apply the literal comparison. -/
def guard : Config S K α :=
  (∑ q, ∑ f ∈ (C.color q).faces, record (here a (dab (C.color q) d f)) (P.send q))
    + ∑ i, record (S.core (-(t i))) (P.wire i)

lemma guard_comp {β : Type} (f : β → α) :
    pull f (P.guard K d t) = (P.comp f).guard K d t := by
  simp only [guard, map_add,map_sum,pull_record,send_comp]
  rfl

lemma good_guard : (P.guard K d t).Good := by simp [guard]

variable {K}

lemma shield_guard {x : Config S K α} (h : ∀ q, x.Holds (S.core 0) (P.send q)) :
    P.Shield d (x + P.guard K d t) :=
  ⟨fun q => (h q).add, fun q _ hf =>
    (holds_sum (Finset.mem_univ q) (holds_sum hf holds_record)).add.add_left⟩

lemma back_guard (x : Config S K α) :
    P.Back t (x + P.guard K d t) :=
  fun i => (holds_sum (Finset.mem_univ i) holds_record).add_left.add_left

end
variable {K}

/-- Free by hue moves. -/
lemma offer_guard (hd : 0 < d) (ht : ∀ i, 0 ≤ t i)
    {b : Booth H α} (col : ∀ q, Hue a b.x (C.color q) (P.send q))
    {x : Config S K α} (h : ∀ q, x.Holds (S.core m) (P.send q)) :
    Offer b x (shift m (P.guard K d t)) 0 := by
  have base (q) : Offer b x (tap a (P.send q) (m • coord none)) 0 := by
    rw [tap,here_vertical]
    exact Offer.read (h q)
  have sum0 {i : Type} {s : Finset i} {y : i → Config S K α}
      (hy : ∀ j ∈ s, Offer b x (y j) 0) :
      Offer b x (∑ j ∈ s, y j) 0 := by simpa using Offer.sum s y (fun _ => 0) hy
  rw [guard,map_add]
  refine (Offer.add (c := 0) (d := 0) ?_ ?_).weaken (by simp)
  · simp only [map_sum,shift_record]
    refine sum0 fun q _ => sum0 fun f hf => ?_
    rw [← here_add_vertical]
    refine (base q).move (col q) (fun s hs => ?_)
    exact (add_le_add_left (dab_low _ hd hf s hs) _).trans_eq (zero_add _)
  · simp only [map_sum,shift_record,Scene.shift_core]
    refine sum0 fun i _ => ?_
    rw [← here_vertical a]
    refine (base (.inl i)).move (col _) (fun s _ => ?_)
    simp [ht]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
