module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Recovery


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open Abelian CategoryTheory

/-! ## Full faithfulness -/

section

variable {K : Base} [NumberField K] (M : Type) [Field M] [NumberField M] [Algebra K M]
  (A B : Points K)

/-- The map from input to output Hom is prescribed on points of each algebra:
a Z point over S is in particular an A point over M ⊗ (K ⊗ S); apply f. -/
def FullFaithfulPair : Prop :=
  ∃ e : (A ⟶ B) ≃+ (output M A .kernel ⟶ output M B .kernel),
    ∀ f (S : Type) [CommRing S] (i : ℚ →+* S) x,
      ((e f).app i x).val = f.app _ x.val

end

/-- Fixed-tower Hom result (+ marking for any finite list). -/
structure FullFaithfulness : Prop where
  hom (m : Mark) (K : Base) [NumberField K]
      (M : Type) [Field M] [NumberField M] [Algebra K M]
      (j : M →ₐ[K] Ω) (A B : Points K) :
    GoodBase m K → Cubic m j →
    A.IsAV → B.IsAV → GoodAt m A → GoodAt m B →
    FullFaithfulPair M A B
  marking (K : Base) [NumberField K] (inputs : List (Points K)) :
    (∀ A ∈ inputs, A.IsAV) → ∃ m, GoodBase m K ∧ Split m K ∧ ∀ A ∈ inputs, GoodAt m A

/-! ## Unrestricted competitors -/
section

variable (m : Mark) (K : Base) (M : Type) [Field M] [Algebra K M]

def play : K.fixingSubgroup →* Equiv.Perm (M →ₐ[K] Ω) where
  toFun g := AlgEquiv.arrowCongr (AlgEquiv.refl) (K.fixingSubgroupEquiv g)
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- Extension with full symmetric group, marked inertia transposition and
otherwise unramified above p. Used with `GoodBase`. -/
structure SymmetricExtension : Prop where
  three : 3 ≤ Module.finrank K M
  full : Function.Surjective (play K M)
  swap : ∃ τ : K.fixingSubgroup, m.I τ ∧ (play K M τ).IsSwap ∧
    ∀ σ : K.fixingSubgroup, m.I σ → play K M σ = 1 ∨ play K M σ = play K M τ
  quiet (g τ : G) : g ∉ K.fixingSubgroup → m.I τ →
    ∀ j : M →ₐ[K] Ω, g⁻¹ * τ * g ∈ (image j).fixingSubgroup

def Mark.J : Subgroup G := Subgroup.normalClosure {τ | m.I τ}

/-- Largest subfield unramified over p. -/
def Mark.unramified (T : Base) : Base := T ⊓ IntermediateField.fixedField m.J

variable {K M}

abbrev inclusionAlg {F T : Base} (h : F ≤ T) : Algebra F T :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

def degree {F T : Base} (h : F ≤ T) : ℕ := letI := inclusionAlg h; Module.finrank F T

def into {L F : Base} (i : L →ₐ[ℚ] Ω) (h : i.fieldRange ≤ F) : L →ₐ[ℚ] F :=
  i.codRestrict F.toSubalgebra (fun x => h ⟨x, rfl⟩)

variable {L : Base} {N : Type} [Field N] [NumberField N] [Algebra L N]

variable (L) in
def baseLeg (d : N →ₐ[ℚ] Ω) : L →ₐ[ℚ] Ω := d.comp (IsScalarTower.toAlgHom ℚ L N)

variable (j : M →ₐ[K] Ω) (A : Points K) (B : Points L)
  (d : N →ₐ[ℚ] Ω)

local notation "T" => d.fieldRange
local notation "F" => m.unramified T
local notation "L'" => AlgHom.fieldRange (baseLeg L d)

variable (L) in
/-- Conclusion fields, after conjugating the competing data via d. -/
structure Diagram : Prop where
  left : K ≤ F
  right : L' ≤ F
  field : T = F ⊔ image j
  size : degree (show F ≤ T from inf_le_left) = Module.finrank K M

/-- Compare A to the restriction from F of the base-change of B. -/
def Compares (R : Points K → Points K → Prop) : Prop :=
  ∃ D : Diagram m L j d,
    letI := inclusionAlg D.left
    R A ((B.bc (into (baseLeg L d) D.right).toRingHom).res K)

structure Grades : Prop where
  dvd : Module.finrank K M ∣ Module.finrank L N
  base : Module.finrank K M = Module.finrank L N → F = L'
  same : Module.finrank K M = Module.finrank L N → A.dim ≤ B.dim →
    K = L' ∧ image j = T

variable (N) [NumberField K] [NumberField L] [NumberField M]

structure Recognizes : Prop where
  zeta :
    (∀ s : ℂ, 3/2 < s.re → (A.over M).euler.L s = (B.over N).euler.L s) ↔
    ∃ d : N →ₐ[ℚ] Ω, Compares m j A B d Points.Isogenous
  iso :
    Isomorphic (output M A .full) (output N B .full) ↔
    ∃ d : N →ₐ[ℚ] Ω, Compares m j A B d Isomorphic
  moreover (d : N →ₐ[ℚ] Ω) :
    (Compares m j A B d Points.Isogenous ∨ Compares m j A B d Isomorphic) →
      GoodAt m B ∧ Grades m j A B d

end

structure Recognition : Prop where
  recognition (m : Mark)
      (K : Base) [NumberField K]
      (M : Type) [Field M] [NumberField M] [Algebra K M]
      (j : M →ₐ[K] Ω) (A : Points K)
      (L : Base) [NumberField L]
      (N : Type) [Field N] [NumberField N] [Algebra L N]
      (B : Points L) :
    GoodBase m K → SymmetricExtension m K M → A.IsAV → 0 < A.dim → GoodAt m A →
    B.IsAV → 0 < B.dim → A.dim < Module.finrank L N →
      Recognizes m N j A B
  extension (m : Mark) (K : Base) [NumberField K] (n : ℕ) : GoodBase m K → 3 ≤ n →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
      Module.finrank K M = n ∧ SymmetricExtension m K M
  cubic (m : Mark) (K : Base) [NumberField K]
      (M : Type) [Field M] [NumberField M] [Algebra K M] (j : M →ₐ[K] Ω) :
    GoodBase m K → Cubic m j → SymmetricExtension m K M

def TorsionRecognition : Prop :=
  ∀ (m : Mark)
      (K : Base) [NumberField K]
      (M : Type) [Field M] [NumberField M] [Algebra K M]
      (j : M →ₐ[K] Ω) (A : Points K)
      (L : Base) [NumberField L]
      (N : Type) [Field N] [NumberField N] [Algebra L N]
      (B : Points L) (q : Nat.Primes),
    GoodBase m K → SymmetricExtension m K M → A.IsAV → 0 < A.dim → GoodAt m A →
    B.IsAV → 0 < B.dim → q ≠ m.p →
    A.dim < Module.finrank L N → (q.val = 2 → 2 * A.dim < Module.finrank L N) →
    (SameTorsion q.val (output M A .full) (output N B .full) ↔
      ∃ d : N →ₐ[ℚ] Ω, Compares m j A B d (SameTorsion q.val))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
