module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
public import OAI.NumberTheory.Langlands.AF.Scales

/-! # Ray challenge criterion

For a positive package to lift through Studio it will suffice to sample its kernels against one chosen ray and accept their liability. This file sets up the bookkeeping: award requires `Sky.Relates` per mask cash, against any compatible dial sampling the seeds. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache Flight

variable {ι : Type} (U : Studio ι) {L : Lab ι} {c : Seal.Mode}
variable {M : Type}

open scoped Ac

abbrev Tick := Unit → ℚ

/-- A ray of tester labels in 1D. -/
def Rays (L : Lab ι) (ρ : Tick → U.test.Packet) : Prop :=
  (∀ x, U.test.rank (ρ x) = 1) ∧
  ∃ dir, L.Pos (Lab.qr dir) ∧
    ∀ x, U.test.label (ρ x) = U.test.label (ρ 0) + x () • dir

variable {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]

/-- Compatibility of sky samples with the ray. -/
structure Dial (L : Lab ι) (c : Seal.Mode) (ρ : Tick → U.test.Packet)
    (s : Sky Unit D E) (F : ((U.stage L).sec c).C.triCat ⥤ D) where
  path : s.Path F
  z : AF U.heart.C E
  scales : z.Scales 1
  iso (x v) : U.roll.live v (ρ x) →
    IsoA (s.val x (F.obj (((U.stage L).gen c).obj v))) (z (U.roll.obj v (ρ x)))
  natural {v w} (e : U.seed.edge v w) (x h k) :
    s.map x (F.map (((U.stage L).gen c).map e)) ≫ₐ (iso x w k).hom =
      (iso x v h).hom ≫ₐ z.map (U.roll.stroke e (ρ x))
  lit (a v) : (∀ x, a ≤ x → U.roll.live v (ρ x)) →
    s.Lit a (F.obj (((U.stage L).gen c).obj v))

namespace Pod

variable {U} {v : U.seed.Obj} (P : Pod U M v)
  {X : ((U.stage L).sec c).C.Obj} (a : X ⟶ ((U.stage L).gen c).obj v)
  {ρ : Tick → U.test.Packet} {s : Sky Unit D E} {F : ((U.stage L).sec c).C.triCat ⥤ D}

/-- A cash at a positive sample. -/
def Samples (d : Dial U L c ρ s F) (m : M) {T} (q : F.obj X ⟶ T) (x : Tick) : Prop :=
  ∃ (_ : P.ok (ρ x)) (h : U.roll.live v (ρ x))
    (i : IsoA (s.val x (F.obj X)) (d.z (P.row (ρ x)).src))
    (j : IsoA (s.val x T) (d.z (P.row (ρ x)).tgt)),
    i.hom ≫ₐ d.z.map (P.pin (ρ x)) = s.map x (F.map a) ≫ₐ (d.iso x v h).hom ∧
    i.hom ≫ₐ d.z.map ((P.row (ρ x)).cash m) = s.map x q ≫ₐ j.hom

def Challenge (ρ : Tick → U.test.Packet) (m : M) : Prop :=
  ∀ {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E] {s : Sky Unit D E} {F}
    (d : Dial U L c ρ s F) {T} (q : F.obj X ⟶ T),
    s.Lit 0 (F.obj X) → s.Lit 0 T → (∀ x, 0 ≤ x → P.Samples a d m q x) →
      s.Relates F q (P.μ (ρ 0) m)

def Funded [GeneralizedBooleanAlgebra M] (Ω : M) : Prop :=
  ∃ ρ, Rays U L ρ ∧ (∃ b, Sky.Left b ∧ ∀ x, b ≤ x → P.ok (ρ x)) ∧
    ∀ m, m ≤ Ω → P.Challenge a ρ m

end Pod

def PodLaw : Prop :=
  ∀ {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {b : ℕ}
    [LengthComplete U.heart.C] {M : Type} [GeneralizedBooleanAlgebra M] {v : U.seed.Obj} {P : Pod U M v} {Ω : M}
    {X : ((U.stage L).sec c).C.Obj} {a : X ⟶ ((U.stage L).gen c).obj v},
    U.Valid L b → c.up → P.Ready Ω → P.Based a → P.Funded a Ω → P.Issuable a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
