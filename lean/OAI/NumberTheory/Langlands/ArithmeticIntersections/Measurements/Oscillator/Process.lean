module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

/-- Separation condition for feedback on a gate. Either the returned
outputs are gate slots and the corresponding inputs oscillator or rack endpoints,
or vice versa. (By preservation of slot times, these endpoints are all
at gate time.) -/
def Separated {s : Scale} {A B U V S T Z : Bundle s}
    (u : Iso (A ⊗ᵦ Z.opp) (U ⊗ᵦ S)) (v : Iso (B ⊗ᵦ Z) (V ⊗ᵦ T)) : Prop :=
  (∀ k, (u.slot.symm (.inr k)).isLeft ∧ (v.slot.symm (.inr k)).isRight) ∨
  (∀ k, (u.slot.symm (.inr k)).isRight ∧ (v.slot.symm (.inr k)).isLeft)

/-- Build break for Y:order. -/
class Process : Prop where
  valid {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} [Finite L]
    (f : Frame s) (d : Penalty) (c : Caps)
    {M : Osc p L} {T : Stamp s p N L} (hm : M.Valid) (ht : T.Legal M) :
    Valid (localBudget f p) (f.src M d c T) (f.dst M d c T) T.tag
      (f.entries M c T)

  validGate {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} [Finite L]
    (f : Frame s) (d : Penalty) (c : Caps)
    {M : Osc p L} {T : Stamp s p N L} {G : Gate s p L}
    (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M) :
    Valid (localBudget f p) (f.src M d c T ⊗ᵦ G.src) (f.dst M d c T ⊗ᵦ G.dst)
      (T.tag ⊗ₜₛ G.tag) (f.entriesGate M c T G)

  feedback {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} [Finite L]
    {D : ProbeData.{1}} {f : Frame s} {r : Reader s (QpBar p) N D}
    (law : r.Law (localBudget f p)) (d : Penalty) (c : Caps)
    {M : Osc p L} {T : Stamp s p N L} {G : Gate s p L}
    (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    {A B Z : Bundle s}
    (u : Iso (A ⊗ᵦ Z.opp) (f.src M d c T ⊗ᵦ G.src))
    (v : Iso (B ⊗ᵦ Z) (f.dst M d c T ⊗ᵦ G.dst))
    (sep : Separated u v)
    (e : Entries (QpBar p) L A B (T.tag ⊗ₜₛ G.tag))
    (he : ∀ l t, ∀ᶠ i in s.U, ∀ b a,
      e l t i b a = ∑ᶠ z, f.entriesGate M c T G l t i (v.row i (b, z)) (u.row i (a, z))) :
    Valid (localBudget f p) A B (T.tag ⊗ₜₛ G.tag) e ∧
    r.read A B (T.tag ⊗ₜₛ G.tag) e ≤ f.capGate r M d c T G

  growth {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} [Finite L]
    {D : ProbeData.{1}} {f : Frame s} {r : Reader s (QpBar p) N D}
    (law : r.Law (localBudget f p))
    {M : Osc p L} {T : Stamp s p N L} (hm : M.Valid) (ht : T.Legal M)
    (d : Penalty) (hd : ∀ o ∈ M.dom, (d o).isSome)
    (t cost : ℝ) (bg : D.Fam L) :
    ∃ C : ℝ, ∀ G : Gate s p L, G.time = t → G.Legal M → G.Fits f M cost →
      (f.dampGate r M d T G).eval bg ≤ C

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
