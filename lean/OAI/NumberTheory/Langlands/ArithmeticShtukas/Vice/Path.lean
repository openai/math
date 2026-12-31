module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice.Book

/-!
# Canonical vertical trajectory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice

variable {n : ℕ} {s : Stage n} {Ang : Type} {P : Nat.Primes}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

open VTraj

abbrev Ix (s : Stage n) (Ang : Type) (P : Nat.Primes) (I : Type) :=
  VTraj.Ix P s.Packet (AddAngle.Index I Ang)

abbrev frame (P : Nat.Primes) (x : s.Packet)
    (U : UFrame I) (Ω : UFrame Ang) (ν : I → Multiplier) :
    UFrame (Ix s Ang P I) :=
  VTraj.frame P x (AddAngle.frame U Ω) (ν ∘ Sigma.fst)

abbrev path (P : Nat.Primes) (x : s.Packet)
    (U : UFrame I) (Ω : UFrame Ang) (ν : I → Multiplier) :
    U.Branch (frame P x U Ω ν) :=
  AddAngle.path P x U Ω (ν ∘ Sigma.fst)

abbrev logbook (ν : I → Multiplier) :
    Book s Ang P (Ix s Ang P I) :=
  ⟨VTraj.lag, VTraj.z, Sigma.snd ∘ VTraj.root, fun j =>
    ⟨VTraj.Q (ν ∘ Sigma.fst) j, VTraj.Q_pos _ _⟩⟩

abbrev width (d ν : I → Multiplier) (j : Ix s Ang P I) : Multiplier :=
  ⟨VTraj.W (ratio d ν ∘ Sigma.fst) j, VTraj.W_pos _ _⟩

lemma timing (P : Nat.Primes) (x : s.Packet)
    (U : UFrame I) (Ω : UFrame Ang) (d ν : I → Multiplier) :
    (logbook ν).Time x Ω (path P x U Ω ν) d (width d ν) where
  pace i := AddAngle.path_angle ..
  width j := by
    apply VTraj.W_eq (ratio d ν ∘ Sigma.fst) (ν ∘ Sigma.fst)
    let i := (VTraj.root j).1
    exact (mul_div_cancel₀ _ (ν i).2.ne').symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice
