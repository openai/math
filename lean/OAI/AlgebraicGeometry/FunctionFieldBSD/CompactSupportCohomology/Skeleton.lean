module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.CellTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Sea

/-!
# Skeleton for the trace step
-/
@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open La Sel Sea

/-- Geometric cells equipped with an exact row presenting compact cohomology. -/
structure Skeleton (p ℓ : ℕ) [Fact p.Prime] where
  C1 : Obs.{1} (EtSite (Sp (G p)))
  C2 : Obs.{1} (EtSite (Sp (G p)))
  good1 (k : ℕ) : C1.Good (ℓ^k)
  good2 (k : ℕ) : C2.Good (ℓ^k)
  d (A) : C1.obj A →+ C2.obj A
  nat {A B : SystemCoeff p} (f : A.Hom B) (x) : d B (C1.map f x) = C2.map f (d A x)
  d_phi (A) (x) : d A (C1.phi A x) = C2.phi A (d A x)
  e (A : SystemCoeff p) : (sea A).C.H 1 →+ C1.obj A
  q (A : SystemCoeff p) : C2.obj A →+ (sea A).C.H 2
  row (k : ℕ) {A} : LisseMod (ℓ^k) A →
    Injective (e A) ∧ Exact (e A) (d A) ∧ Exact (d A) (q A) ∧ Function.Surjective (q A)
  e_nat {A B : SystemCoeff p} (f : A.Hom B) (x) :
    e B ((Sea.map f).C.H 1 x) = C1.map f (e A x)
  q_nat {A B : SystemCoeff p} (f : A.Hom B) (x) :
    q B (C2.map f x) = (Sea.map f).C.H 2 (q A x)
  e_iter (A) (r : ℕ) (x) :
    e A ((act (φk p ^ r) A).C.H 1 x) = C1.iter r A (e A x)
  q_iter (A) (r : ℕ) (x) :
    q A (C2.iter r A x) = (act (φk p ^ r) A).C.H 2 (q A x)

class SkeletonTrace : Prop where
  fixed_finite {p} [Fact p.Prime] (r : ℕ) : 0 < r → Finite (Fix p r)
  trace {p ℓ} [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p)
      (s : Skeleton p ℓ)
      (k : ℕ) {A} (h : LocalFree (ℓ^k) A)
      (r : ℕ) (hr : 0 < r) (M : ∀ x : Fix p r, FiberModel A x) :
    ∑ᶠ x : Fix p r, ztr (ℓ^k) ((M x).F.H 0) =
      -ztr (ℓ^k) (s.C1.iter r A) + ztr (ℓ^k) (s.C2.iter r A)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
