module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Data of powers of the universal elliptic curve

See `Basic` for API. Here we package some of the basic properties
needed for downstream applications.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Edge Polar


class Tall (D : ℕ) : Prop where
  tall : 4 ≤ D

lemma Tall.min (D : ℕ) [Tall D] : 4 ≤ D := Tall.tall

instance (priority := low) (D : ℕ) [Tall D] : NeZero D :=
  ⟨(Nat.zero_lt_of_lt (show 3 < D from Tall.min D)).ne'⟩

lemma Tall.of_ge {D L : ℕ} [Tall D] (h : D ≤ L) : Tall L :=
  ⟨(Tall.min D).trans h⟩

lemma Tall.of_dvd {D L : ℕ} [Tall D] [NeZero L] (h : D ∣ L) : Tall L :=
  .of_ge (Nat.le_of_dvd (NeZero.pos _) h)

abbrev gmval (x : Additive ℂˣ) : ℂ :=
  x.toMul.val

/-- Data of all the powers at one level, with atlas, and the abscissa
differences W. -/
structure Seed (D : ℕ) [Tall D] where
  vine : ℕ → QP ℚ
  dim (t) : (vine t).Dim (t+1)
  aff : (vine 0).space.Aff
  dedekind : IsDedekindDomain (vine 0).space.Func
  book (t) (r : ℚ →+* ℂ) : Book D t ((vine t).scene r)
  ch {t} (r : ℚ →+* ℂ) (M : Label D) (z : ℂ) (x : Fin t → Tor) : (vine t).space.pt r
  book_ch {t} (r) (M) (q : Plane t) :
    (book t r).ch M q = ch r M q.1 (positions q.2)
  linear {s t : ℕ} (a : Fin s → Fin t → ℤ) (P : Fin s → Tile D) :
    vine t ⟶ vine s
  linear_ch {s t : ℕ} (a : Fin s → Fin t → ℤ) (P) (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (linear a P).hom.app r (ch r M z x) =
      ch r M z (fun i => (∑ j, a i j • x j) + spot M (P i))
  deck (g : Label D) (t) : vine t ⟶ vine t
  deck_ch {t} (g) (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (deck g t).hom.app r (ch r M z x) = ch r (g * M) z x
  W (h : Tile D) (M : Label D) (z : ℂ) (x : Tor) : ℂ
  frame_W {h : Tile D} (hh : h+h ≠ 0) (M) : Frame (spot M h) (W h M)
  alg_W {h : Tile D} (hh : h+h ≠ 0) (r) {U : QP ℚ} (f : U ⟶ vine 1) :
    (∀ y, ∃ M z x, 0 < z.im ∧ ord (spot M h) x = 0 ∧ f.hom.app r y = ch r M z (fun _ => x)) →
    ∃ u : U ⟶ QP.gm ℚ, ∀ y M (z : ℂ) x, 0 < z.im → x ≠ 0 →
      f.hom.app r y = ch r M z (fun _ => x) → gmval (u.hom.app r y) = W h M z x

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
