module

public import OAI.NumberTheory.BSD.C02.Launch.Base
public import OAI.NumberTheory.BSD.C03.Flip
public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.C03.Place.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G
open AC

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : AC}

namespace Launch

/-- Isomorphism lifts integrally. -/
def Covers (B D : A.Bundle) (i : B.fiber ≅ₒ D.fiber) : Prop :=
  ∃ g, B.link.relIso D.link g i

@[implicit_reducible] def Covers.iso {B D : A.Bundle} {i} (h : Covers B D i) : B ≅ᵦ D :=
  ⟨h.choose, i, h.choose_spec⟩

/-- The two key measurements on generic cuts. -/
structure Badge [A.Tensor] (Λ : ℝ) (place : P → A.Place) (B : A.Bundle)
    {a} (p : Pixel S a B.fiber) : Prop where
  neutral : B.Neutral
  deg (x) : B.deg (p x) = negTop (↑(Λ * B.rank) * S.h (ind x))
  dlen_inf_spec (v : P) {t : ℝ} (ht : 0 ≤ t) (x y) :
    A.dlen ((place v).spec (Λ * t) B (p x) ⊓ (place v).spec (Λ * t) B (p y)) =
      ν v * (Λ * B.rank) * len (S.R v (dil t (ind x)) ⊓ S.R v (dil t (ind y)))

end Launch
open Launch

/-- Realization, with local distances scaled by `Λ`. -/
structure Launch (S : Stage ν) (Λ : ℝ) (A : AC) [A.Tensor] extends LaunchBase S A.G where
  pos : 0 < Λ
  place : P → A.Place
  weight (v) : (place v).n = ν v
  coprime {v w} : v ≠ w → (place v).coprime (place w)
  form (a) : A.Form (obj a)
  covers_gate {a b} (g : a ⟶ᵍ b) :
    Covers (form a).bundle (form b).bundle (gate g)
  covers_tens (a b) :
    Covers (form (a ▣ b)).bundle ((form a).bundle ⊗ᵦ (form b).bundle) (tens a b)
  covers_unit : Covers (form S.F.unit).bundle A.unit unit
  badge (a) : Badge Λ place (form a).bundle (gen a)
  badge_arr (a) (I : Slots) :
    Badge Λ place (Bundle.pi fun _ : I => (form a).bundle) (arr a I)
  /-- Rank adjusted realizations (not required coherent). -/
  scale (a : S.F) (r : ℝ) (hr : 0 < r) :
    ∃ (B : A.Bundle) (p : Pixel S a B.fiber), B.rank = r ∧ Badge Λ place B p

namespace Launch

variable [A.Tensor] {Λ : ℝ} (L : Launch S Λ A)

abbrev B (a : S.F) : A.Bundle := (L.form a).bundle
abbrev arrB (a : S.F) (I : Slots) : A.Bundle := Bundle.pi fun _ : I => L.B a

abbrev gateIso {a b} (g : a ⟶ᵍ b) : L.B a ≅ᵦ L.B b :=
  (L.covers_gate g).iso
abbrev tensIso (a b) : L.B (a ▣ b) ≅ᵦ L.B a ⊗ᵦ L.B b :=
  (L.covers_tens a b).iso
abbrev unitIso : L.B S.F.unit ≅ᵦ A.unit :=
  L.covers_unit.iso

theorem rank (a) : (L.B a).rank = 1 := L.vol_obj a
theorem rank_arr (a) (I : Slots) : (L.arrB a I).rank = Fintype.card I :=
  L.vol_arr a I

end Launch
end OAI.NumberTheory.BSD.C02
