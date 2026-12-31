module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Azimuth

/-!
# Pair receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable (z : Origin l a) (x y : ℕ)
variable {I : Type}

abbrev ticket (v : I → Venue l (fun _ => a)) (f g : Pose l) :
    (z.banner x y).Plaint v :=
  ⟨port f g, (f.price,g.price), (z.fleck f x v).center⟩

variable {z x y} {U : UFrame I} {v : I → Venue l (fun _ => a)}
variable {Ω : Plaque S} {f g : Pose l}

lemma Offer.good (h : z.Offer Ω f g) (k : z.Locked U x v) :
    (z.ticket x y v f g).Good U Ω where
  reads := h.reads
  fits := ⟨h.left.fare.1,h.right.fare.1,h.total⟩
  nears := h.left.nears k
  inside := h.inside

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
