module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.PathMap

/-!
# Canonical trajectory: earlier angular replay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice

variable {n : ℕ} {s : Stage n} {Ang : Type} {P : Nat.Primes}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

variable (P) (x : s.Packet) (Ω : UFrame Ang) (ν : I → Multiplier)

abbrev windBack (b : U.Branch V) (ζ : J → Ang) :
    Ix s Ang P J → Ix s Ang P I :=
  VTraj.map (fun j => ⟨b.base j.1, ζ j.1⟩)

lemma bridgeBack {b : U.Branch V} {ζ : J → Ang}
    (h : Projection Ω b ζ) :
    (path P x U Ω ν).Bridges
      (b.trans (path P x V Ω (ν ∘ b.base))) id (windBack P b ζ) := by
  let c := VTraj.AddAngle.branch V Ω
  let f := fun j : VTraj.AddAngle.Index J Ang =>
    (⟨b.base j.1, ζ j.1⟩ : VTraj.AddAngle.Index I Ang)
  have m : (VTraj.AddAngle.branch U Ω).Bridges (b.trans c) id f :=
    VTraj.AddAngle.bridges_to (b.trans c) (ζ ∘ c.base) fun i =>
      (h.tendsto i).comp (c.tendsto_after _)
  exact m.seq (VTraj.bridges P x _ _ f (ν ∘ Sigma.fst))

abbrev rewind {b : U.Branch V} {ζ : J → Ang} (h : Projection Ω b ζ) :
    (frame P x V Ω (ν ∘ b.base)).Reindex (frame P x U Ω ν) :=
  ⟨windBack P b ζ, (bridgeBack P x Ω ν h).tendsto Filter.tendsto_id⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice
