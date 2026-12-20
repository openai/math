module

public import OAI.NumberTheory.HeckeWeil.Prism.Mask
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T MeasureTheory

variable {K : Type} [Field K]

/-- Root coefficient extraction in fresh variables (base-algebra valued). -/
def roots (K A : Type) [Field K] [CommRing A] [Algebra K A]
    {I : Type} [Fintype I] (r : I → Pair Site) :
    Feat (MvPolynomial I A →ₗ[K] A) :=
  let F (i : I) : Feat ℕ := .atom (r i).site (fun n : ℕ => n * -(r i).b) id
  (Feature.pi F).map fun d =>
    (MvPolynomial.lcoeff A (Finsupp.equivFunOnFinite.symm d)).restrictScalars K

/-- Bose premium. -/
def excess (f g : PL Site) : ℝ := ∫ x, (f x - g x)⁺ ∂bose 0

/-- Mask laws. -/
class MaskRules {T : Tariff K} (P : Price Site T) (A : Type) [CommRing A]
    [Algebra K A] : Prop where
  packet_tap (a : Pair Site) (y : A) :
    (Mask.tap a).packet P y = tap P y a
  packet_ge {m : Mask Site} (hm : m.Good) (y : A) :
    1 ≤ m.packet P y
  packet_read {m : Mask Site} (hm : m.Good) (y : A) :
    (m.packet P y).Read y m.profile

  read_mul {x : Bell P A} {y : A} {f} (h : x.Read y f) (x' : Bell P A) :
    (x * x').Read y f
  add_packet {m : Mask Site} (hm : m.Good) {x : Bell P A} {y : A} {f}
      (h : x.Read y f) (hb : m.main.b < f 0) :
    x * m.packet P y ≤ x * Bell.cash (excess m.profile f)
  add_free {m : Mask Site} (hm : m.Good) {x : Bell P A} {y : A} (h : x.Read y m.profile) :
    x * m.packet P y = x
  send_packet (m : Mask Site) (y : A) {B : Type} [CommRing B] [Algebra K B]
      (f : A →ₐ[K] B) :
    (m.packet P y).send f = m.packet P (f y)
  read_send {x : Bell P A} {y : A} {f} (h : x.Read y f)
      {B : Type} [CommRing B] [Algebra K B] (g : A →ₐ[K] B) :
    (x.send g).Read (g y) f
  tap_ge (a) (y : A) : 1 ≤ tap P y a
  tap_read (a : Pair Site) (y : A) : (tap P y a).Read y a.pl
  tap_free {x : Bell P A} {y : A} {a : Pair Site} (h : x.Read y a.pl) :
    x * tap P y a = x
  read_of_tap {x : Bell P A} {y : A} {a : Pair Site} (h : x * tap P y a ≤ x) :
    x.Read y a.pl

  bank_ge {b : Bank Site} (hb : b.Good) (y : A) : 1 ≤ b.packet P y
  add_bank {b : Bank Site} (hb : b.Good) {x : Bell P A} {y : A} {f}
      (h : x.Read y f) (h0 : b.Below (f 0)) :
    x * b.packet P y ≤ x * Bell.cash (excess (b.raise f) f)
  bank_read {b : Bank Site} (hb : b.Good) {x : Bell P A} {y : A} {f} (h : x.Read y f) :
    (x * b.packet P y).Read y (b.raise f)
  bank_free {b : Bank Site} (hb : b.Good) {x : Bell P A} {y : A}
      (h : ∀ i, x.Read y (b.mask i).profile) :
    x * b.packet P y = x
  via_root_tap {I : Type} [Fintype I] (r : I → Pair Site) (i)
      (x : Bell P (MvPolynomial I A)) :
    Bell.via (roots K A r) (x * tap P (MvPolynomial.X i) (r i)) = Bell.via (roots K A r) x
  via_roots [Quiet T] [SaleAPI]
      {I : Type} [Fintype I] (r : I → Pair Site) {b : I → Bank Site}
      (hb : ∀ i, (b i).Good) (h0 : ∀ i, (b i).Below (r i).b) :
    Bell.via (roots K A r) (∏ i, (b i).packet P (MvPolynomial.X i)) =
      Bell.cash (∑ i, excess ((b i).raise (r i).pl) (r i).pl)

/-- Mask laws globally. -/
class MaskAPI : Prop where
  rules {K : Type} [Field K] {T : Tariff K} [Quiet T] (P : Price Site T)
      (A : Type) [CommRing A] [Algebra K A] : MaskRules P A

attribute [instance] MaskAPI.rules

end OAI.NumberTheory.HeckeWeil.Prism
