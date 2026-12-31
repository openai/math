module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Multi

/-! # Rate-indexed sample stencil -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter Topology BLine

variable {K : LabelKit} {p : Nat.Primes}

local notation "Gr" => Tilt p (Cp p)

variable {σ : Samples finiteKit} {A : Lab finiteKit}

def Samples.Draw.multi (R : RateAtlas K) (w : PosReal) :
    σ.Draw p A → (σ.multi R).Draw p (R w A)
  | .mk i => Samples.Draw.mk (σ := σ.multi R) (w,i)

lemma Samples.Draw.multi_sq (R : RateAtlas K) (w : PosReal) (i : σ.Draw p A) :
    (i.multi R w).sq = w * i.sq := by cases i; rfl

lemma Samples.Draw.multi_term (R : RateAtlas K) (w : PosReal) (i : σ.Draw p A)
    (Y : Shots finiteKit) :
    (i.multi R w).term (Y.multi R) = (i.term Y).multi R w := by cases i; rfl

namespace Stencil

inductive Multi (d : Stencil σ) (R : RateAtlas K) (S : Study Gr) (U : Set (BLine Gr)) :
    ∀ A, (Gr → (σ.multi R).Draw p A) → Prop
  | mk (w : PosReal) {A : Lab finiteKit} (x) (hx : x ∈ d p S U A) :
      Multi d R S U (R w A) (fun z => (x z).multi R w)

def multi (d : Stencil σ) (R : RateAtlas K) : Stencil (σ.multi R) :=
  fun _ S U => Multi d R S U

theorem Valid.multi {s : Script finiteKit} {d : Stencil s.samples}
    (hf : d.Valid s) (R : RateAtlas K) :
    (d.multi R).Valid (s.multi R) := by
  intro p S U A hU h x hx
  cases hx with
  | mk w y hy =>
    obtain ⟨⟨M,hM⟩,hr⟩ := hf hU h y hy
    constructor
    · refine ⟨w * M, fun z hz => ?_⟩
      exact (Samples.Draw.multi_sq ..).trans_le (mul_le_mul_of_nonneg_left (hM z hz) w.2.le)
    · intro z hz ε hε
      filter_upwards [hr z hz (ε / w) (div_pos hε w.2)] with t ht
      obtain ⟨r,hr',test⟩ := ht
      refine ⟨w * r, (lt_div_iff₀' w.2).mp hr', ?_⟩
      change (s.multi R).test _ (((y t).multi R w).term (s.shots.multi R))
        (((y z).multi R w).term (s.shots.multi R)) _
      rw [Samples.Draw.multi_term, Samples.Draw.multi_term]
      exact Script.MultiTest.term w test

end Stencil

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
