module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

/-!
# Actual UV coupon invocation: ruby
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Cuisine Tide Oasis Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {I : Type}
variable {p : Nat.Primes} {l : S.Scope p}

/-- One point coupon (requested), at rational yaw. -/
structure Ruby (V : I → Venue l (fun _ => a)) (j : ℕ) where
  f : Fleck V j
  q : ℚ

variable {V : I → Venue l (fun _ => a)} {j : ℕ}

structure Ruby.Valid (d : Ruby V j) (g : Dial l a) (U : UFrame I) : Prop where
  first : d.f.FirstLight U g.n.ref
  same : d.f.blot.w = g.w
  pos : 0 < d.q
  lt : d.q < g.j

abbrev Ruby.rent (d : Ruby V j) : ℝ := d.f.blot.rent d.q

/-- Eligibility of one axis to run yaw services.
This can specialize to a subpalette, or a cut at higher threshold. -/
structure Ruby.Lane (g : Dial l a) (j : ℕ) {G : Face} (σ : Bay G) : Prop where
  sound : σ.Sound
  sub : G ⊆ g.pair.face
  slots : G.slots = {j}
  bound : g.hi * g.j ≤ σ.bound

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
