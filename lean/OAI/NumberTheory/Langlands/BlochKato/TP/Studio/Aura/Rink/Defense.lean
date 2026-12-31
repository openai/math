module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Goalie.Witness

/-!
# Defense against linear relations
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale _root_.Filter Horizontal
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable {r : A.Rink R χ} {I : Batch}
variable {s : A.Shines R} {a : A.Alloy} {q : QBatch I} {S : Finset (Place ℚ)}
variable (g : r.Goalie s a q S)

lemma two_up {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] (F : Fabric R D) {K a b c} (h : a ≤ b) (k : b ≤ c) (i x) :
    (F.up K k).H i ((F.up K h).H i x) = (F.up K (h.trans k)).H i x := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H,
    show (F.up K k).comp (F.up K h) = F.up K (h.trans k) from
      DC.Hom.ext_apply (F.up_up K h k)]

private lemma square {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] (F : Fabric R D) {K a b c d}
    (m : a ≤ b) (n : a ≤ c) (s : b ≤ d) (t : c ≤ d)
    {ι : Type} [Fintype ι] {i}
    {x : ι → (F.slot K a).H i} {y : ι → (F.slot K b).H i}
    (up : ∀ j, (F.up K m).H i (x j) = y j)
    (zero : (F.up K n).H i (∑ j, x j) = 0) :
    (F.up K s).H i (∑ j, y j) = 0 := by
  have h := congrArg ((F.up K t).H i) zero
  rw [map_zero, two_up] at h
  simp_rw [← up]
  rw [← map_sum, two_up]
  exact h

namespace Goalie

lemma up_fund {x p} (hx : r.active x) (hp : OnPitch χ p)
    {h k} (hh : 1 ≤ h) (hk : h ≤ k) (l) :
    ((A.dust I).X.up ∅ (neg_le_neg (badge_mono hk))).H 1 (g.fund x p k l) =
      g.fund x p h l := by
  simp only [g.fund_tail, Needle.tail]
  rw [← barb_natural _ (badge_nonneg (zero_le_one.trans hh)) (badge_mono hk),
    (g.fits hx hp l).compat hh hk]

variable {ι : Type} [Fintype ι]

/-- For inserted slides, no linear relations modulo small force, whenever the read retains
at least `D` depth at one particular place. -/
def Stop (x : ℕ) (v : Place ℚ) (p : ι → d → GaussRat) (ε D : ℝ) : Prop :=
  ∀ (l : ι → r.lamp.X) {h t}, HB.const I D ≤ h →
    (ht : -badge S x h ≤ t) →
    t ≤ -pun x v (HB.const I D) →
    ((A.dust I).X.up ∅ ht).H 1 (∑ i, g.fund x (p i) h (r.lamp.insert I (l i))) = 0 →
    ∀ i, A.Z.Force ε (fun z => z • l i = 0)

def Strong : Prop :=
  ∀ {x v}, r.active x → v ∈ S →
    ∀ {ι : Type} [Fintype ι] {p : ι → d → GaussRat}, (∀ i, OnPitch χ (p i)) →
    Ensemble χ p → ∀ {ε}, 0 < ε → ∃ D, 1 ≤ D ∧ g.Stop x v p ε D

lemma stop_of_fixed {x v} (hx : r.active x) (hv : v ∈ S)
    {p : ι → d → GaussRat} (hp : ∀ i, OnPitch χ (p i))
    {ε D} (hd : 1 ≤ HB.const I D)
    (fixed : ∀ l : ι → r.lamp.X,
      ((A.dust I).X.up ∅ (neg_le_neg (pun_le (zero_le_one.trans hd) hv))).H 1
          (∑ i, (g.pin x (p i) (r.lamp.insert I (l i))).tail (HB.const I D)) = 0 →
      ∀ i, A.Z.Force ε (fun z => z • l i = 0)) :
    g.Stop x v p ε D := by
  intro l h t hh ht kt van
  with_reducible exact fixed l (square (A.dust I).X
    (neg_le_neg (badge_mono hh)) ht
    (neg_le_neg (pun_le (zero_le_one.trans hd) hv)) kt
    (fun i => (g.up_fund hx (hp i) hd hh (r.lamp.insert I (l i))).trans (g.fund_tail ..)) van)

end Goalie
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
