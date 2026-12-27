module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta

/-!
# The levers

Local correspondences, their incidence on markings, and the
identity they give after pouring. These will operate both on
the slant construction and in building Euler systems of cups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic
open _root_.Matrix Matrix

variable {D L ℓ t : ℕ} [Tall D] [Tall L] {E : EC ℚ}

abbrev image (φ : PoseD D E) (M : Label D) (z : ℂ) : E.pt here :=
  φ.f.hom.app here (rootPt here M z)

structure Eigen (φ : PoseD D E) (ℓ : ℕ) (a : ℤ) : Prop where
  scalar (M N : Label D) (u : ZMod D) (e : N.val = u • M.val)
    (z : ℂ) (hz : 0 < z.im) : image φ N z = image φ M z
  law (M : Label D) (z : ℂ) (hz : 0 < z.im)
    (A : ℕ → Label D) (B : Label D)
    (ha : ∀ i, (A i).val = !![(ℓ : ZMod D), i; 0, 1])
    (hb : B.val = !![1, 0; 0, (ℓ : ZMod D)]) :
    (∑ i ∈ Finset.range ℓ, image φ (M * A i) ((z-i)/ℓ)) +
      image φ (M * B) (ℓ*z) = a • image φ M z

/-- Number of lifts of a fixed marking. -/
def sheet (d : D ∣ L) : ℕ := Nat.card (redLabel d).ker

def factor (ℓ D : ℕ) (a : ℤ) {R : Type*} [CommRing R] (T : R) : R :=
  if ℓ ∣ D then 1 else 1 - a * T + ℓ * T ^ 2

omit [Tall D] in
lemma sheet_pos (d : D ∣ L) : 0 < sheet d := Nat.card_pos

def squash {R : Type*} [AddCommMonoid R] (r s : ℕ) (x : Row R) : Row R :=
  ![r • x 0, s • x 1]

/-- Coordinates at a point, for a single correspondence. -/
structure Tuning (d : D ∣ L) (ℓ i : ℕ) (F : vine L t ⟶ vine D t)
    (clump : Tile D → Finset (Tile L)) (x : (vine L t).pt here) where
  a : ℕ
  b : ℕ
  r : ℕ
  s : ℕ
  ar : ℓ = a * r
  bs : ℓ = b * s
  M : Label L
  N : Label D
  det : (redLabel d M).val.det = ℓ^i * N.val.det
  at_x : ∃ q : Plane t, 0 < q.1.im ∧ (book L t here).ch M q = x
  map (q : Plane t) (h : 0 < q.1.im) :
    F.hom.app here ((book L t here).ch M q) =
      (book D t here).ch N (a/(b:ℂ)*q.1, b • q.2.1, a • q.2.2)
  split (P : Tile D) (y : Tor) :
    (∃ Q ∈ clump P, spot M Q = y) ↔ squash r s y = spot N P

abbrev pour (φ : PoseD D E) (t : ℕ) (R : Type) [AddCommGroup R] :=
  (φ.feedsHigh t here).pour R

/-- System of correspondences and their two common identities,
on incidence with tiles and on pushforward. -/
structure Device (d : D ∣ L) (ℓ : ℕ) (e : ℓ ∣ L) (t : ℕ)
    (φ : PoseD D E) (ψ : PoseD L E) (a : ℤ) where
  J : Type
  [finite : Fintype J]
  i : J → ℕ
  k : J → ℤ
  clump : J → Tile D → Finset (Tile L)
  hom : J → (vine L t ⟶ vine D t)
  tune (j : J) (x : (vine L t).pt here) :
    Nonempty (Tuning d ℓ (i j) (hom j) (clump j) x)
  red {j P Q} : Q ∈ clump j P → redTile d Q = P
  incidence (P Q : Tile L) (hp : redTile e P = ![1,0]) (hq : redTile e Q = ![0,1])
    {A : Type} [AddCommGroup A] (f : Tile L → Tile L → A) :
    ∑ g : (redLabel d).ker, f (display g.val P) (display g.val Q) =
      ∑ j, k j • ∑ X ∈ clump j (redTile d P), ∑ Y ∈ clump j (redTile d Q), f X Y
  wheel {R : Type} [CommRing R] (v : R) (x : (vine D t).B here R) :
    ∑ j, ((k j : R) * v ^ i j) • pour ψ t R ((hom j).B here R x) =
      ((sheet d : R) * factor ℓ D a (v * ℓ ^ t)) • pour φ t R x

attribute [instance] Device.finite
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
