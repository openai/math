module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

open Abelian CategoryTheory

variable {K : Type} [Field K] (A : Points K)
  (F : Type) [Field F] [Algebra K F]

abbrev Chars (F K : Type) [Field K] [Field F] [Algebra K F] :=
  Char Gal(F/K)

/-- A copy of the twist of A by χ, with twisting isomorphism. -/
structure Twist (χ : Chars F K) where
  B : Points K
  av : B.IsAV
  φ : B.over F ≅ A.over F
  gal (g : Gal(F/K)) : φ.hom.gal g = (χ g : ℤ) • φ.hom

variable {A F}

def Twist.embed {χ : Chars F K} (T : Twist A F χ) :
    T.B.rational →+ A.pts F :=
  T.φ.hom.onBase.comp (T.B.map (algebraMap _ _) rfl)

variable {L M : Type} [AddCommGroup L] [AddCommGroup M]

abbrev ModTorsion (M : Type) [AddCommGroup M] :=
  M ⧸ (Submodule.torsion ℤ M).toAddSubgroup

def project : M →+ ModTorsion M :=
  QuotientAddGroup.mk' _

def ModTorsion.map (f : L →+ M) : ModTorsion L →+ ModTorsion M :=
  QuotientAddGroup.map _ _ f fun x h => by
    obtain ⟨⟨n, hn⟩, h⟩ := (Submodule.mem_torsion_iff (R := ℤ) x).mp h
    refine (Submodule.mem_torsion_iff _).mpr ⟨⟨n, hn⟩, ?_⟩
    exact (map_zsmul f n x).symm.trans ((congrArg f h).trans (map_zero _))

variable (A F)

/-- The Mordell–Weil lattice. -/
abbrev MW := ModTorsion A.rational

def conjugate (g : Gal(F/K)) : A.pts F →+ A.pts F :=
  A.map g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap

def orbit (g : Gal(F/K)) : MW (A.over F) →+ MW (A.over F) :=
  ModTorsion.map (conjugate A F g)

def TwoClean (M : Type) [AddCommGroup M] : Prop :=
  ∀ x : M, (2 : ℕ) • x = 0 → x = 0

variable [NumberField K] [NumberField F]

open NumberField

/-- Splitting and ramification hypotheses.
At a non-split place, require finite oddly residual good reduction;
if ramified, also require no rational local 2-torsion. -/
structure Doors (C : Completions K) : Prop where
  arch (v : InfinitePlace K) : Nonempty (F →ₐ[K] (C.atPlace (.inr v)).F)
  finite (v : FinitePrime K) :
    Nonempty (F →ₐ[K] (C.finite v).F) ∨
    (A.Good v ∧ (C.finite v).p.val ≠ 2 ∧
      (TwoClean (A.pts (C.finite v).F) ∨
        ∀ w : FinitePrime F, w.asIdeal.LiesOver v.asIdeal →
          w.asIdeal.ramificationIdx (𝓞 K) = 1))

def Multiquadratic (K F : Type) [Field K] [Field F] [Algebra K F] : Prop :=
  IsGalois K F ∧ ∀ g : Gal(F/K), g ^ 2 = 1

abbrev SelTwo (C : Completions K) := Sel A C (A.ntors 2)

/-- Kummer identification and 2-primary vanishing. -/
structure Clear : Prop where
  points : TwoClean A.rational
  sha (C : Completions K) : TwoClean (Sel A C ⊤)
  kummer (C : Completions K) :
    ∃ k : MW A →+ SelTwo A C, Function.Surjective k ∧
      (∀ x, k x = 0 ↔ ∃ y, (2 : ℕ) • y = x) ∧
      ∀ x : A.rational, ∃ y : A.geom,
        (2 : ℕ) • y = A.map (algebraMap _ _) rfl x ∧
        ∃ h hm, k (project x) = Sel.cl (A.ntors 2) (fun σ => A.act σ y - y) h hm

structure Regular : Prop where
  rank : (A.over F).rank = Module.finrank K F
  clear : Clear (A.over F)
  twist (χ : Chars F K) : Nonempty (Twist A F χ)
  twists {χ : Chars F K} (T : Twist A F χ) :
    T.B.rank = 1 ∧ Clear T.B ∧
    Function.Injective (ModTorsion.map T.embed) ∧
    (ModTorsion.map T.embed).range = eigen (orbit A F) χ
  lattice : Lattice (orbit A F)
  test (l : A.pts F →+ ℤ_[2]) (x : A.rational) :
    IsUnit (l (A.map (algebraMap _ _) rfl x)) →
      ∃ L, L.comp project = l ∧ Test (orbit A F) L

/-- A symmetric ample bundle inducing a polarization. -/
structure Theta where
  dual : Points K
  av : dual.IsAV
  P : BiLine A dual
  universal : P.IsDuality
  line : Line A
  symmetric : line.Symmetric
  ample : line.Ample
  f : A ⟶ dual
  relation : P.Induced f line

def Theta.degree {A : Points K} (p : Theta A) : ℕ :=
  Nat.card (p.f.app (algebraMap K (AlgebraicClosure K))).ker

def Criterion : Prop :=
  ∀ {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F],
    Multiquadratic K F →
    ∀ (A : Points K), A.IsAV →
    ∀ p : Theta A, Odd p.degree →
    TwoClean A.rational →
    ∀ C : Completions K, Nat.card (SelTwo A C) = 2 → Doors A F C →
      Regular A F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
