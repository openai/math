module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiHeight


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

open Abelian CategoryTheory NumberField

/-! ## Before invoking Sha finiteness -/

variable (J : Points ℚ) (e : Abel J)

def seed : J.rational :=
  e.app _ (Cpt.seed ℚ)

/-- Continuity on local points, tested on affine probes as for `LocalLog`. -/
def ContinuousDyadic (l : J.pts ℚ_[2] →+ ℤ_[2]) : Prop :=
  ∀ {S : Type} [CommRing S] (f : ℚ →+* S) (x : J.pt f)
    {Z : Type} [TopologicalSpace Z] (i : Z → S →+* ℚ_[2])
    (h : ∀ z, (i z).comp f = algebraMap ℚ ℚ_[2]),
  (∀ a, Continuous fun z => i z a) →
    Continuous fun z => l (J.map (i z) (h z) x)

section
open Polynomial

variable {F : Type} [Field F]

/-- A + tB. -/
def cut (t : F) : F[X] :=
  (25 * X ^ 2 - 652 * X + 51) + C t * (29 * X ^ 2 - 118 * X - 15)

def parabola (F : Type) [Field F] : F[X] :=
  C ((92 : F)⁻¹) * (249 * X ^ 2 - 37 * X) - 1

variable [NumberField F]

/-- R is the point cut out by the parabola for `t = √41`. -/
def CutPoint (t : F) (R : J.pts F) : Prop :=
  let i := algebraMap F (AlgebraicClosure F)
  J.map (f := algebraMap ℚ F) i rfl R =
    e.mum _ (cut (i t)) (parabola _)

def Demo (t : F) : Prop :=
  Regular J F ∧ (E (orbit J F)).index = 2 ∧
  ∃ (τ : Gal(F/ℚ)) (R : J.pts F), τ t = -t ∧
    CutPoint J e t R ∧
    R + conjugate J F τ R = J.map (algebraMap ℚ F) rfl (seed J e) ∧
    project R ∉ E (orbit J F) ∧
    NormalAt (orbit J F) 2 (project R) ∧
    Function.Bijective (fun a : Gal(F/ℚ) → ℤ => ∑ g, a g • conjugate J F g R)

end

local notation "L" => AlgebraicClosure ℚ

structure First : Prop where
  story : Story
  av : J.IsAV
  dim : Nonempty (J.LieBasis 2)
  jac : e.IsJac
  endos (u : J.over L ⟶ J.over L) :
    ∃! n : ℤ, u = n • 𝟙 _
  simple (X : Points L) (f : X ⟶ J.over L) :
    X.IsAV → f ≠ 0 → Function.Surjective (f.app (.id _))
  sel (C : Completions ℚ) : Nat.card (SelTwo J C) = 2
  dyad :
    ∃ l, ContinuousDyadic J l ∧
      l (J.map (algebraMap ℚ ℚ_[2]) rfl (seed J e)) = 1
  points {F : Type} [Field F] [NumberField F] :
    InTower F → IsAddTorsionFree (J.pts F) ∧ Nonempty (F →ₐ[ℚ] ℚ_[2])
  demo {F : Type} [Field F] [NumberField F] :
    InTower F → Module.finrank ℚ F = 2 → ∀ t : F, t ^ 2 = 41 → Demo J e t

/-- The tower, surface and first quadratic example. -/
def Prior : Prop :=
  ∃ J e, First J e

/-! ## Relative comparison -/

section
variable {K : Type} [Field K] [NumberField K] (A : Points K)

/-- Leading Taylor coefficient at 1. See `Clean.coefficient`. -/
def coeff : ℝ :=
  Classical.epsilon fun c => A.euler.HasLeading A.rank c

def ell : ℝ := coeff A / A.shaOrder

def Exact : Prop :=
  coeff A = A.period * A.regulator * A.shaOrder

structure Clean : Prop where
  av : A.IsAV
  stable : Stable A
  footing : Footing A
  coefficient (r c) : A.euler.HasLeading r c ↔ r = A.rank ∧ c = coeff A
  sha (C : Completions K) : Nat.card (Sel A C ⊤) = A.shaOrder
  square : ∃ s : ℕ, Odd s ∧ A.shaOrder = s ^ 2
  tamagawa (v : FinitePrime K) : A.tamagawa v = 1
  torsion : IsAddTorsionFree A.rational
  dual : A.dualTorsion = 1
  positive : 0 < A.period ∧ 0 < A.regulator ∧ 0 < coeff A

variable {A}

/-- Principal polarization. We ask for induction by a symmetric ample line. -/
def Principal (P : BiLine A A) : Prop :=
  P.IsDuality ∧ ∃ line : Line A, line.Symmetric ∧ line.Ample ∧ P.Induced (𝟙 _) line

def Generates (x : A.rational) : Prop :=
  AddSubgroup.zmultiples x = ⊤

structure Stripe (P : BiLine A A) : Prop extends Clean A where
  principal : Principal P
  rank : A.rank = 1
  generator : ∃ x : A.rational, Generates x
  height (x : A.rational) : Generates x → P.height x x = A.regulator

end

variable (P : BiLine J J)
variable (F : Type) [Field F] [NumberField F]

abbrev Twists := ∀ χ, Twist J F χ

variable {F} in
/-- dχ, with 1 for trivial χ. -/
def disc (χ : Chars F ℚ) : ℤ :=
  NumberField.discr (IntermediateField.fixedField χ.ker)

/-- Action of g: canonical identification of the pullback of J/F with itself. -/
def turn (g : Gal(F/ℚ)) :
    (J.over F).bc g.toAlgHom.toRingHom ⟶ J.over F :=
  show J.bc (g.toAlgHom.toRingHom.comp (algebraMap ℚ F)) ⟶ J.over F from
    eqToHom (congrArg J.bc g.toAlgHom.comp_algebraMap)

open Classical in
/-- Split Sha via restriction from each twist. `rotate` gives Galois action. -/
def Splitting (T : Twists J F) (C : Completions ℚ) (D : Completions F) : Prop :=
  ∃ (s : (∀ χ, Sel (T χ).B C ⊤) ≃+ Sel (J.over F) D ⊤),
    (∀ χ, Sel.Maps (algebraMap ℚ F) (T χ).φ.hom (fun x => s (Pi.single χ x))) ∧
    ∀ g : Gal(F/ℚ),
      ∃ rotate : Sel (J.over F) D ⊤ →+ Sel (J.over F) D ⊤,
        Sel.Maps g.toAlgHom.toRingHom (turn J F g) rotate ∧
        ∀ χ x, rotate (s (Pi.single χ x)) = (χ g : ℤ) • s (Pi.single χ x)

structure Layer : Prop extends Regular J F where
  clean : Clean (J.over F)
  splitting (T : Twists J F) (C D) : Splitting J F T C D

  principal : Principal (P.bc (algebraMap ℚ F))
  stripe {χ} (t : Twist J F χ) :
    ∃ W : BiLine t.B t.B, Stripe W ∧
      Nonempty ((W.bc (algebraMap ℚ F)).Morphism (P.bc (algebraMap ℚ F)) t.φ.hom t.φ.hom)
  orthogonal (T : Twists J F) {χ ψ} :
    χ ≠ ψ → ∀ x y, (P.bc (algebraMap ℚ F)).height ((T χ).embed x) ((T ψ).embed y) = 0
  diagonal {χ} (t : Twist J F χ) (x : t.B.rational) :
    Generates x →
    (P.bc (algebraMap ℚ F)).height (t.embed x) (t.embed x) =
      Module.finrank ℚ F * t.B.regulator

  period : (J.over F).period = J.period ^ Module.finrank ℚ F / discr F
  twist_period {χ} (t : Twist J F χ) : t.B.period = J.period / disc χ
  regulator (T : Twists J F) : (J.over F).regulator = ∏ χ, (T χ).B.regulator
  trivial (t : Twist J F 1) : t.B.regulator = J.regulator

  product (T : Twists J F) : coeff (J.over F) = ∏ χ, coeff (T χ).B
  ratio (T : Twists J F) :
    ell (J.over F) / ell J ^ Module.finrank ℚ F =
      (∏ χ, (T χ).B.regulator) / (discr F * J.regulator ^ Module.finrank ℚ F)
  ratio_twist {χ} (t : Twist J F χ) :
    ell t.B / ell J = t.B.regulator / (disc χ * J.regulator)
  shaOrder (T : Twists J F) : (J.over F).shaOrder = ∏ χ, (T χ).B.shaOrder

  transfer : Exact J → ∀ T : Twists J F,
    coeff (J.over F) = (J.period ^ Module.finrank ℚ F / discr F) *
      (∏ χ, ((T χ).B.regulator * (T χ).B.shaOrder)) ∧
    ∀ χ, coeff (T χ).B = (J.period / disc χ) * (T χ).B.regulator * (T χ).B.shaOrder

structure Numbers : Prop where
  h1 : J.regulator ∈ Set.Icc 0.5484 0.5490
  h41 {χ : Chars F ℚ} : χ ≠ 1 → ∀ t : Twist J F χ,
    t.B.regulator ∈ Set.Icc 25.1772 25.1778
  regulator : (J.over F).regulator ∈ Set.Icc 13.8080 13.8218
  ratio : ell (J.over F) / ell J ^ 2 ∈ Set.Icc 1.1186 1.1198
  absolute : Exact J → ell (J.over F) ∈ Set.Icc 28.3698 28.3981

structure Results : Prop extends First J e where
  base : Stripe P
  layer {F : Type} [Field F] [NumberField F] : InTower F → Layer J P F
  omega : J.period ∈ Set.Ioo 9.178133360515 9.178133360516
  numbers {F : Type} [Field F] [NumberField F] :
    InTower F → Module.finrank ℚ F = 2 → ∀ t : F, t ^ 2 = 41 → Numbers J F

def Relative : Prop :=
  ∃ J e P, Results J e P

def Leading : Prop :=
  ∃ J e P, Results J e P ∧ Exact J

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
