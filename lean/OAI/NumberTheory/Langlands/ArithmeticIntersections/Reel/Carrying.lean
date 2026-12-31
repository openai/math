module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Across
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Along
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal

/-!
# Carrying archives

API for carrying installed archives along strong extensions and
more generally through passages. No need to guess the central structure
in the target.

This file: via `Along`/`Across` (retains imprints and not arrows,
so sufficient when only the joint marking is to be prescribed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith

class CarryingAPI : Prop where
  diagonal {I : Type} {U : UFrame I} {R S : Arith} {p : ℕ} [Fact (Nat.Prime p)]
    {d : Passage U (fun _ => R) S} {m : Map R S} (diag : Diagonal d m)
    {v : R.Place} {w : S.Place} (h : m.place v = w) (br : PlaceBridge d (fun _ => v) w)
    (f : ReelCase p v) (g : ReelCase p w) :
    ReelCase.Along br (fun _ => f) g ↔ ReelCase.Across h f g
  carry {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    [∀ i, (R i).Full] [S.Full] {p : ℕ} [Fact (Nat.Prime p)]
    {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    {f : ∀ i, ReelCase p (v i)} (br : PlaceBridge d v w)
    (hf : ∀ i, (f i).Valid) :
    ∃ g : ReelCase p w, g.Valid ∧ ReelCase.Along br f g
  cross {R S : Arith} [R.Full] [S.Full] {p : ℕ} [Fact (Nat.Prime p)]
    {v : R.Place} {w : S.Place} {m : Map R S} (h : m.place v = w) (hs : m.Strong)
    {f : ReelCase p v} (hf : f.Valid) :
    ∃ g : ReelCase p w, g.Valid ∧ ReelCase.Across h f g
  /-- Adapt to an imposed central structure, without changing generators. -/
  center [LMS.RevalueAPI.{0}] {R : Arith} [R.Full] {p : ℕ} [Fact (Nat.Prime p)]
    {v : R.Place} [v.Central] {f : ReelCase p v} (hf : f.Valid) :
    ∃ d : Shelf p v.L,
      (ReelCase.mk d).Valid ∧ (ReelCase.mk d).generators = f.generators

namespace Archive

variable [CarryingAPI]
  {I : Type} {U : UFrame I} {A : I → Base} {B C : Base}
  {a : ∀ i, Archive (A i)} {b : Archive B} {c : Archive C}
  {m : Map B.R C.R} {r : Base.Relay U (fun _ => B) C}

theorem along_diagonal (d : Diagonal r.p m) (h : B.Preserves C m) :
    Along r (fun _ => b) c ↔ Across h b c :=
  forall_congr' fun p => CarryingAPI.diagonal d (prime_eq h p) (r.prime p) (b p) (c p)

theorem Along.across (k : Along r (fun _ => b) c) (d : Diagonal r.p m) (h : B.Preserves C m) :
    Across h b c :=
  (along_diagonal d h).mp k

theorem Across.along {h : B.Preserves C m} (k : Across h b c) (d : Diagonal r.p m) :
    Along r (fun _ => b) c :=
  (along_diagonal d h).mpr k

theorem exists_along [∀ i, (A i).R.Full] [B.R.Full]
    (r : Base.Relay U A B) (ha : ∀ i, (a i).Valid) :
    ∃ b : Archive B, b.Valid ∧ Along r a b := by
  choose g hg kg using fun p =>
    CarryingAPI.carry (f := fun i => a i p) (r.prime p) (fun i => ha i p)
  exact ⟨g, hg, kg⟩

theorem exists_across [B.R.Full] [C.R.Full]
    (h : B.Preserves C m) (hs : m.Strong) (hb : b.Valid) :
    ∃ c : Archive C, c.Valid ∧ Across h b c := by
  choose g hg kg using fun p =>
    CarryingAPI.cross (prime_eq h p) hs (hb p)
  exact ⟨g, hg, kg⟩

end Archive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
