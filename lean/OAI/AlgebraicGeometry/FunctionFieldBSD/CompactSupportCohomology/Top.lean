module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pulling
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Lisse
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive

/-!
# Top compact étale cohomology and Kummer coefficients (interfaces)

Only primes different from the characteristic are considered here.

`Tame`: Kummer behavior, abstracted as a condition on an algebraic group.
All stalk claims below concern actual points of strict henselizations via `AGp.et`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open La Sel

variable {p : ℕ} [Fact p.Prime]

structure Tame (A : AGp (Sp (G p))) (n : ℕ) : Prop where
  /-- Multiplication is surjective on étale stalks. -/
  surjective {X : Scheme} (s : X ⟶ Sp (G p)) (x : X.GeomPt) :
    Function.Surjective ((n • AbSh.Hom.id (A.et s)).app x)
  /-- Finite local system of torsion points. -/
  lisse : (n • AbSh.Hom.id A.pocket.U).kernel.Lisse
  /-- Pullback identifies the torsion, for any base change. -/
  bijOn {X Y : Scheme} {s : X ⟶ Sp (G p)} {t : Y ⟶ Sp (G p)}
      (f : Y ⟶ X) (h : f ≫ s = t) (y : Y.GeomPt) :
    Set.BijOn ((A.etPull f h).app y) {a | n • a = 0} {a | n • a = 0}

class TameTheory : Prop where
  abVar {p n : ℕ} [Fact p.Prime] {A : AGp (Sp (G p))} :
    A.AbVar → p.Coprime n → Tame A n
  gm {p n : ℕ} [Fact p.Prime] :
    p.Coprime n → Tame (AGp.GmGroup (G p)) n


abbrev Pulls (F : Coeff p) : Prop :=
  F.Pulling (fun v => EtSite.map (Sp.map (ι v)))

abbrev unity (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :=
  (ℓ • AbSh.Hom.id (AGp.GmGroup (G p)).pocket.U).kernel

structure Top (p : ℕ) [Fact p.Prime] (ℓ : ℕ) : Prop where
  /-- Geometric affine vanishing. -/
  vanish_two :
    Subsingleton ((ℓ • AbSh.Hom.id (AGp.GmGroup (G p)).pocketG.U).kernel.H 2)
  /-- Arithmetic cohomological dimension bound with compact supports. -/
  vanish {F : Coeff p} (pulls : Pulls F) (h : F.U.Lisse)
      (killed : ℓ • AbSh.Hom.id F.U = 0) {i : ℤ} (hi : 3 < i) :
    Subsingleton (F.C.H i)
  finite {F : Coeff p} (pulls : Pulls F) (h : F.U.Lisse)
      (killed : ℓ • AbSh.Hom.id F.U = 0) (i : ℤ) :
    Finite (F.C.H i)
  card {M : Coeff p} (pulls : Pulls M) (hm : M.U = unity p ℓ) :
    Nat.card (M.C.H 3) = ℓ
  /-- Top compact cohomology is dual to maps into the roots-of-unity sheaf. -/
  perfect {F M : Coeff p} (pulls : Pulls F) (h : F.U.Lisse)
      (killed : ℓ • AbSh.Hom.id F.U = 0)
      (pullsM : Pulls M) (hm : M.U = unity p ℓ) :
    Function.Bijective (fun f : F.Hom M => f.C.H 3)

class TopTheory : Prop where
  top {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hne : ℓ ≠ p) : Top p ℓ

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
