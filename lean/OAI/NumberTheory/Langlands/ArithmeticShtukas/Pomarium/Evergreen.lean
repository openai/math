module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Turns
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Parcel

/-! # Evergreen criterion for path interchange -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
open LatticeModifications Supply PIT Emission Cuisine Stereo Lab
open _root_.CategoryTheory UpperHalfPlane
open Cache Mountain

set_option autoImplicit false

/-- A stationary trolley on its positive ray,
with a particular path generator: the active
row at a hot static packet. -/
structure Root (K : Ac.{0}) [Tensor K] {I : Type} {S : Theme I}
    (x : Years K S) (U : UFrame I) (t : Twin) (M : Type)
    [Serre.Available.{0}] where
  m : S.Records
  h : Perch x U t.fx t.fy m
  σ : Tide.Strait t
  r : Recipe U (x.lamp m) M
  Ω : M
  l : Aglet I
  q : h.tY.Packet
  H : t.fx → ℚ

namespace Root

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {M : Type}
    [Serre.Available.{0}] (o : Root K x U t M)

/-- Re-root on the same perch and ray, second operation. -/
abbrev alter (σ : Tide.Strait t) (r : Recipe U (x.lamp o.m) M)
    (Ω : M) (l : Aglet I) (q : o.h.tY.Packet) : Root K x U t M :=
  { o with σ, r, Ω, l, q }

abbrev cart := o.h.cart o.σ o.r o.Ω o.l

abbrev ray (z : ℍ) := o.h.vX.P.price ((z : ℂ) • rc (qr o.H))

variable [GeneralizedBooleanAlgebra M]

abbrev op := o.cart.rack.T o.q
abbrev path := cashBow o.Ω o.op

/-- Operational hypotheses at one aperture. -/
structure Lives (p : x.Buttons) (s : ℕ → ℕ) : Prop where
  pos (i) : 0 < o.H i
  listed : o.h.Listed p s o.σ o.r
  moon : o.h.Moon o.l
  voucher : Nonempty (o.cart.Voucher o.cart.hull)
  hot : o.cart.HotY o.q
  real : o.cart.Realizes o.cart.rack
  wind : Wind o.ray o.op.tgt.ob

end Root

class EvergreenLaw : Prop where
  turns {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
    [Serre.Available.{0}]
    {o : Root K x U t M} {p s} : o.Lives p s → Turns o.path
  shuffle {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {M : Type} [GeneralizedBooleanAlgebra M]
    [Serre.Available.{0}]
    {o : Root K x U t M} {p s} {σ r Ω l q} :
    o.Lives p s → (o.alter σ r Ω l q).Lives p s →
    ∀ v : o.h.X.Obj,
      Nonempty (o.path.T.obj ((o.alter σ r Ω l q).path.T.obj v) ≅
        (o.alter σ r Ω l q).path.T.obj (o.path.T.obj v))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
