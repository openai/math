module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.SlantSeq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Baseline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Orb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.ChipEll

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Flash.Conc

/-!
# Both readouts on one packet

Using the analytic formula for a packet and the reciprocity
construction, get the extension from a cup with both the
real and the finite readout. The real readout is an entry of
the imaginary part of the filtered lift. The finite readout is
in terms of **any** lifted match at slant level.

See `play` in Esis/Octave/Octave.lean.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Esis

open CategoryTheory Plate Common Spray Garden Sing ExtQ Edge Polar
open scoped Common.Analytic TensorProduct Real

section
variable (D t : ℕ) [Tall D]

def marking : Book.Deck (vine D t) (book D t here) :=
  ⟨fun g ↦ deck (incl D g) t, fun g M x hz ↦ by
    rw [book_ch, book_ch]
    exact deck_ch _ _ _ hz _⟩

/-- The canonical slant choice: signed for t positive;
degree zero in the marking for t zero. -/
def lamp : Lantern (vine D t) :=
  if 0 < t then (family D t).lantern else (marking D t).lantern

lemma lamp_pos {t} (ht : 0 < t) : lamp D t = (family D t).lantern :=
  _root_.ite_eq_left ht

lemma lamp_zero : lamp D 0 = (marking D 0).lantern := _root_.ite_eq_right (lt_irrefl 0)

lemma lamp_flash : Flash (book D t here) (lamp D t) := by
  unfold lamp
  split
  · exact .positive ‹_› _
  · exact .zero (by omega) _

lemma lamp_dark : (lamp D t).Dark :=
  (lamp_flash D t).slant_eq_zero Tall.tall

end

namespace Octave

variable {E : EC ℚ} {D t : ℕ} [Tall D]

def Sound (t : ℕ) (P : Tile D) : Prop := P ≠ 0 ∧ (t = 0 → Color P)

/-- Archimedean entry on the imaginary part of the filtered lift. -/
def tune (t : ℕ) (Λ : ℂ → ℂ) : ℂ :=
  -((-1)^(t*(t+1)/2+t) * ((rear Λ t).re : ℂ) / (2*π))

abbrev string (t : ℕ) (y : E.cofShape → ℤ) :=
  beam (E.coordinates (t+1)) y

variable {ι : Type} [Fintype ι]

/-- Slant extension before the global sign. -/
def hue (φ : PoseD D E) (t : ℕ) (P : ι → Tile D) (Q : Tile D) :
    (Cord.unit meshQ).Ext (E.qp.cordOne.twist (t+2:ℕ)) :=
  Classical.epsilon ((lamp D t).Casts (2*(t+1) : ℕ)
    ((φ.feedsHigh t here).pourOne ℚ) (∑ i, raw t (P i)) (raw t Q))

def proffer (φ : PoseD D E) (t : ℕ) (P : ι → Tile D) (Q : Tile D) :=
  hushSign t • hue φ t P Q

/-- The output on a packet. Includes origins, glow, and a recipe
for getting any finite-place readout from a match on one row at
a time. One extension for all of this. -/
structure Concert (φ : PoseD D E) (t : ℕ) (y : E.cofShape → ℤ)
    (P : ι → Tile D) (Q : Tile D) (Λ : ℂ → ℂ) where
  left (i) : Sound t (P i)
  right : Sound t Q
  ray_left (i) : (family _ t).Ray (dot (P i)) (raw t (P i))
  ray_right : (family _ t).Ray (dot Q) (raw t Q)
  T : OneTwin E.qp (t+2)
  casts : (lamp D t).Casts (2*(t+1) : ℕ)
    ((φ.feedsHigh t here).pourOne ℚ) (∑ i, raw t (P i)) (raw t Q) T.seq.cls
  glow : T.Glows (string t y) (tune t Λ)
  lift (p : Nat.Primes) (z : ι → GalAbs ℚ → E.qp.B here ℚ_[p]) :
    (∀ i, (lamp D t).Lit (φ.feedsHigh t here) p (raw t (P i)) (raw t Q) (z i)) →
      ∃ u, T.HasLift p u ∧ ∀ g, (inflateN _ _ 1 (u g)).val = ∑ i, z i g
  backlot : T.seq.cls ∈ PathMark.backlot E (t+2)
  pathed : PathMark.Pathed T.U T.p
  link_exists : Nonempty T.Link

namespace Concert

open _root_.Matrix Matrix P4

variable {φ : PoseD D E}
    {y : E.cofShape → ℤ} {Q : Tile D} {P : ι → Tile D}
    {Λ : ℂ → ℂ}
    (C : Concert φ t y P Q Λ)

theorem proffer_eq : proffer φ t P Q = hushSign t • C.T.seq.cls := by
  have e : hue φ t P Q = C.T.seq.cls :=
    (C.casts.unique (Classical.epsilon_spec ⟨_,C.casts⟩)).symm
  rw [proffer, e]

abbrev mark (L : C.T.Link) : Symbol (E.cof.shift (t+1)) :=
  L.mark (E.coordinates (t+1))

theorem backed (L : C.T.Link) : (C.mark L).Backed :=
  L.backed _ C.pathed

theorem arch (L : C.T.Link) (hy : E.cof.conj *ᵥ y = ((-1:ℤ)^(t+1)) • y) :
    E.brace (fun j ↦ (y j : ℂ)) (C.mark L).arch =
      Complex.I * tune t Λ :=
  L.arch_glows _ hy C.glow

theorem coin (L : C.T.Link) (q : Nat.Primes)
    (z : ι → GalAbs ℚ → E.qp.B here ℚ_[q])
    (hz : ∀ i, (lamp D t).Lit (φ.feedsHigh t here) q (raw t (P i)) (raw t Q) (z i)) :
    Patch.Coin ((E.cof.shift (t+1)).actQ q) ((C.mark L).z q)
      (∑ i, (E.fetch here ℚ_[q] ∘ z i)) := by
  obtain ⟨u,hu,h⟩ := C.lift q z hz
  convert L.gal_lift _ hu using 1
  funext g
  erw [E.coordinates_send, h, map_sum, Finset.sum_apply]
  rfl

end Concert

end Octave
end BSD.P6.Esis

namespace BSD.P6.Spray

lemma hushSign_choose (t : ℕ) : hushSign t = (-1) ^ t.choose 2 := by
  have m : t * (t+1) = t * (t-1) + 2*t := by
    cases t with
    | zero => rfl
    | succ k => rw [Nat.succ_sub_one]; ring
  rw [hushSign, Nat.choose_two_right, show t*(t+1)/2+t=t*(t-1)/2+2*t by omega,
    pow_add, pow_mul]
  simp

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
