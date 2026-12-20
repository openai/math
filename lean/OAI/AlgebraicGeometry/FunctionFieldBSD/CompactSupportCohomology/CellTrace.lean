module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Obs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pulling
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp

/-!
# Cellular model and traces, ℓ away from p

Target finite-level Lefschetz formula, in a form presenting compact
cohomology explicitly using two cells. Cell modules are finite exact
additive functors of coefficient systems; in particular, free when
the coefficients are locally free.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel La

variable {p : ℕ} [Fact p.Prime]

/-- Absolute geometric points fixed under the indicated power. -/
abbrev Fix (p : ℕ) [Fact p.Prime] (r : ℕ) :=
  {x : (Sp (G p)).pt (k p) // x.map ((φk p)^r).toRingHom = x}


/-- A choice of fiber coefficients at `x`, with action of geometric Frobenius. -/
structure FiberModel (A : AbSh.{1,0} (EtSite (Sp (G p)))) {r} (x : Fix p r) where
  fiber : AbSh.{1,0} (EtSite (Sp (k p)))
  i : A.Arrow fiber
  F : fiber.Arrow fiber
  base : i.base = EtSite.map x.val.hom
  pull : ∀ t, Bijective (i.app t)
  baseF : F.base = EtSite.map (Sp.map (((φk p) ^ r).toRingHom))
  comp : F.comp i = i

/-- Similarly, a geometric base change with compact boundary coefficients. -/
structure CompactModel (A : AbSh.{1,0} (EtSite (Sp (G p))))
    (B : CoeffG p) (F : B.Arrow B) (i : A.Arrow B.U) : Prop where
  base : i.base = EtSite.map (Sp.map (cG p))
  pull : ∀ t, Bijective (i.app t)
  baseF : F.U.base = EtSite.map (Sp.map (φG p).toRingHom)
  comp : F.U.comp i = i
  pulling : B.Pulling (fun v => EtSite.map (Sp.map (ιg v)))
  baseL (v : Bool) : (F.L v).base = EtSite.map (Sp.map (φL p).toRingHom)

def Obs.iter {S : Site} (D : Obs S) (r : ℕ) (A : AbSh S) : D.obj A →+ D.obj A :=
  let f : AddMonoid.End (D.obj A) := D.phi A
  f ^ r


/-- Two exact functors and a natural transformation. -/
structure Cells (p ℓ : ℕ) [Fact p.Prime] where
  C1 : Obs.{1} (EtSite (Sp (G p)))
  C2 : Obs.{1} (EtSite (Sp (G p)))
  good1 (k : ℕ) : C1.Good (ℓ^k)
  good2 (k : ℕ) : C2.Good (ℓ^k)
  free1 (k : ℕ) {A} : LocalFree (ℓ^k) A → ZFree (ℓ^k) (C1.obj A)
  free2 (k : ℕ) {A} : LocalFree (ℓ^k) A → ZFree (ℓ^k) (C2.obj A)
  d (A) : C1.obj A →+ C2.obj A
  nat {A B : AbSh (EtSite (Sp (G p)))} (f : A.Hom B) (x) : d B (C1.map f x) = C2.map f (d A x)
  d_phi (A) (x) : d A (C1.phi A x) = C2.phi A (d A x)
  present (k : ℕ) {A B F i} : LisseMod (ℓ^k) A → CompactModel A B F i →
    ∃ (e : B.C.H 1 →+ C1.obj A) (q : C2.obj A →+ B.C.H 2),
      Injective e ∧ Exact e (d A) ∧ Exact (d A) q ∧ Function.Surjective q ∧
      (∀ x, e (F.C.H 1 x) = C1.phi A (e x)) ∧ (∀ x, q (C2.phi A x) = F.C.H 2 (q x))

  vanish (k : ℕ) {A} {B : CoeffG p} {F i} : LisseMod (ℓ^k) A → CompactModel A B F i →
    ∀ j, j ≠ 1 → j ≠ 2 → Subsingleton (B.C.H j)
  finite (k : ℕ) {A} {B : CoeffG p} {F i} : LisseMod (ℓ^k) A → CompactModel A B F i →
    ∀ j, Finite (B.C.H j)
  fixed_finite (r : ℕ) : 0 < r → Finite (Fix p r)
  trace (k : ℕ) {A} (h : LocalFree (ℓ^k) A)
      (r : ℕ) (hr : 0 < r) (M : ∀ x : Fix p r, FiberModel A x) :
    ∑ᶠ x : Fix p r, ztr (ℓ^k) ((M x).F.H 0) =
      -ztr (ℓ^k) (C1.iter r A) + ztr (ℓ^k) (C2.iter r A)


class CellTheory : Prop where
  cells {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) : Nonempty (Cells p ℓ)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
