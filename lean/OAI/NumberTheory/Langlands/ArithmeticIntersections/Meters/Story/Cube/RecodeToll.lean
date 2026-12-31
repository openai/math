module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story.Cube.Recode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cuts.Toll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Handshake.CarryGame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Handshake.CarrySwitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# The small surcharge for changing integral basis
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

variable [VerticalSystem] [Pricing] [SaveAPI]
variable {N : Type} [Nontrivial N] (c : LocalScene p N) (a : Apt N)

open Handshake Cuts

theorem relay_toll (ha : 0 < x.a) (hle : x.b ≤ p*x.a) (hd : p^x.q ∣ (x.N : ℕ))
    (s : Rise) {M T} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    Toll c (putRead c a (x.radio ι) s x.a x.b 0 M T)
      (putRead c a (x.relay b ι) s x.a x.b 0 M T)
      ((M+T)^2 * x.fee b) := by
  have j := x.valid_game ι ha hd
  have k := x.board_ok b ι ha hd
  have one := fun t => (x.game ι _).play_putRead c a j rfl s le_rfl hle t hM hT
  have two := fun t => (x.board b ι).play_putRead c a k rfl s le_rfl hle t hM hT
  constructor
  · exact ((one 0).price j).trans ((two 0).price k).symm
  · intro H hH
    rw [both,both,vert_putRead _ _ (x.relay_ok b ι),vert_putRead _ _ (x.radio_valid _),
      zero_add, mul_div_right_comm]
    let f := Set.rangeFactorization fun i : x.letters => BasisRead.rep b i - i.rep
    exact cross c a _ _ j k rfl
      (g := fun q => M*q.re⁺) (h := peak s x.a x.b M T)
      (fun q => mul_nonneg hM (posPart_nonneg _))
      (fun q => add_nonneg (mul_nonneg hM (posPart_nonneg _))
        (mul_nonneg hT (tent_nonneg ..))) one two (le_sup_left.trans le_sup_left) f
      (read_switch c a _ _ f (v := Subtype.val) (fun i => by
        change _ = i.rep + (BasisRead.rep b i - i.rep)
        rw [add_sub_cancel]) s _ _ hM hT) hH

end Story.Cube
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
