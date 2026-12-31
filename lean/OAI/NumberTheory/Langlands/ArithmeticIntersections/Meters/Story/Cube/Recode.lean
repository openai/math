module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Game
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BasisRead

/-!
# Reading boxes in a chosen integral basis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Filter First
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

namespace Story.Cube

variable {J : Type} [Fintype J]
variable (x : Cube) (b : Basis J ℤ (𝓞 x.F)) (ι : x.F →+* Cp p)

def relay : Measurements.Reading p x.letters :=
  .arith (ι.comp x.color.toRingEquiv.toRingHom) x.q (BasisRead.rep b)

lemma relay_ok [ProfileAPI] : (x.relay b ι).Valid :=
  Measurements.Reading.valid_branch ..

def board : Game p x.letters Unit :=
  ⟨1,x.a,p,fun _ => (), x.relay b ι⟩

lemma board_ok (ha : 0 < x.a) (hd : p^x.q ∣ (x.N : ℕ)) :
    (x.board b ι).Valid := by
  refine ⟨one_ne_zero, ha, show 1 < (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt,
    .box rfl _ b x.q (fun _ => x.N)
      (fun _ => hd) (BasisRead.rep b) ?_ (Function.LeftInverse.injective (BasisRead.mk_rep b)) ?_ rfl⟩
  · intro j
    refine ⟨-(↑(x.N : ℕ):ℤ) / 2 + 1, fun i => ?_⟩
    obtain ⟨_,_⟩ := BasisRead.bound b i j
    exact ⟨by omega, by omega⟩
  · rw [OKMod.card, finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card,
      Nat.card_congr (b.indexEquiv (RingOfIntegers.basis x.F)), OKMod.card_index]

def fee := Real.log (Nat.card (Set.range fun i : x.letters => BasisRead.rep b i - i.rep))

end Story.Cube
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
