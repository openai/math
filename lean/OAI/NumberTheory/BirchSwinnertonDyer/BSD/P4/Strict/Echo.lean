module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Exit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Spatter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Springlet.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common _root_.CategoryTheory CategoryTheory Function

namespace Strict
open Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Probe SharedCat Parity
open Landing Local Splice Exit
open Reflex Soundings Basin

local notation:max "Q" p:max => Frac.obj (some (p : ℕ))
local notation:max "♭" p:max => CategoryTheory.Functor.map (Frac.functor (some (p : ℕ)))

variable {ι : Type} [Finite ι]

section
variable {P : Probe} {p : Nat.Primes} {J : Type} [Finite J] {v : J}
  {A : Lines J P.RAb} {R : CochainComplex P.RAb ℤ}
  {U : ∀ i, Slot p ((A.L v).complex.X i)} {c t : ℝ}
  {W L : P.RAb}

structure Survey (n : ℕ) (δ : ι → (W ⟶ (A.plumb.L v).homology 1))
    (s : Press A v) (d : Seal (A.L v).complex U R c t)
    (u : ι → (W ⟶ L)) (f : Q p L ⟶ Q p ((F d).homology 1)) : Prop where
  coverage : s.Coverage
  light : s.Light
  covers : d.Covers (loc s)
  low (i) : i ≤ 0 → IsZero ((K s d).homology i)
  tf : Adic.TF p ((K s d).homology 1)
  iso : IsIso (biproduct.desc u)
  sharp : Sharp p u (F d) f
  pitch (i) : p.val ^ n • (♭ p (u i) ≫ f ≫ ♭ p (homologyMap (restrict d) 1)) = ♭ p (δ i)
  braced : ∀ i, Braced p ((F d).homology i)
  promote : (∀ i, Parity.Moored p ((K s d).homology i)) →
    (∀ᶠ i in Filter.cofinite, IsZero (Q p ((K s d).homology i))) →
    Grade p ((K s d).homology ·)

end

structure Iceberg (Y : Primary) (p : Nat.Primes)
    (b : Module.Basis ι ℚ_[p] (Y.tangent p)) where
  n : ℕ
  sp (i : ι) : Springlet (Y.obj.localRep p)
  weights (i) : (sp i).E.DRWeights 0 Y.height
  ray (i) : ∃ v : Y.dR p, (sp i).Rays (p.val ^ n • v) ∧ Y.tan p v = b i
  exp (i) : (Y.obj.localRep p).zInc.H1 (CRep.H1.mk (sp i).z) =
    p.val ^ n • Y.obj.bub p (b i)

variable (B : Basin) {Ω : Finset Nat.Primes} (x : Guarded Ω)
  {p : Nat.Primes} (hp : p ∈ Ω)
  {Y : Primary} (y : Entry Ω Y)

local notation "P" => B.R.sat
local notation "A" => zone (B.enter x y) p
local notation "v" => (Subtype.mk p hp : Ω)
local notation "T" => Torch B.toContext p
local notation "C" => Plumb.L (Lines.plumb A) v

structure SoundDepth (b : Module.Basis ι ℚ_[p] (Y.tangent p))
    (s : Press A v)
    {U : ∀ i, Slot p (((A).L v).complex.X i)} {R : CochainComplex (P).RAb ℤ} {c t : ℝ}
    (d : Seal ((A).L v).complex U R c t)
    {L : (P).RAb} (u : ι → (T ⟶ L)) (f : Q p L ⟶ Q p ((F d).homology 1)) : Prop where
  gradeK : Grade p ((K s d).homology ·)
  gradeF : Grade p ((F d).homology ·)
  based : Based ((F d).homology ·) f
  frost : Y.obj.Frost p ↔ IsZero (Q p ((K s d).homology 2))
  relates {κ : Type} [Fintype κ] (m : κ → Marking Y) (e : ∀ j, Entry Ω (m j).E)
    (k : κ → (Q p T ⟶ Q p ((K s d).homology 1)))
    (tied : ∀ j, Tied s d (B.archLift x hp y (m j) (e j)) (k j))
    (α : ℤ_[p] →+* End T) (a : κ → ℤ_[p]) :
    (∑ j, ♭ p (α (a j)) ≫ k j) = 0 ↔ ∑ j, (a j : ℚ_[p]) • (m j).z p = 0
  square (m : ι → Marking Y) (e : ∀ j, Entry Ω (m j).E)
    (k : Q p L ⟶ Q p ((K s d).homology 1))
    (tied : ∀ j, Tied s d (B.archLift x hp y (m j) (e j)) (♭ p (u j) ≫ k)) :
    (Solo p (K s d) k ↔ Y.obj.Frost p ∧ LinearIndependent ℚ_[p] (fun j => (m j).z p)) ∧
    (Solo p (K s d) k →
      Based ((K s d).homology ·) k ∧
      nu ((K s d).homology ·) k - nu ((F d).homology ·) f =
        -(Y.obj.thawIx Ω p (fun j => (m j).z p) b : ℝ) * Real.log p)

variable {b : Module.Basis ι ℚ_[p] (Y.tangent p)}

def Sprays (ice : Iceberg Y p b) (δ : ι → (T ⟶ (C).homology 1)) : Prop :=
  ∀ i, ∃ w, Sprinkled B Y (ice.sp i) w ∧
    ∀ (N : ℕ) z, (C).IsRep (𝟭 _) 1 (N • w + z ≫ (C).d 0 1) (N • δ i)

def Promise (ice : Iceberg Y p b) (δ : ι → (T ⟶ (C).homology 1)) : Prop :=
  ∀ (s : Press A v)
    {U : ∀ i, Slot p (((A).L v).complex.X i)} {R : CochainComplex (P).RAb ℤ} {c t : ℝ}
    (d : Seal ((A).L v).complex U R c t)
    {L : (P).RAb} (u : ι → (T ⟶ L)) (f : Q p L ⟶ Q p ((F d).homology 1)),
    Survey ice.n δ s d u f → SoundDepth B x hp y b s d u f

end Strict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
