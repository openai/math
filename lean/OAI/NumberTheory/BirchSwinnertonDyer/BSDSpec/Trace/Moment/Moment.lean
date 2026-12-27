module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.HaarProb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
import Mathlib.FieldTheory.Galois.Infinite


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian Sonar Sums
open CategoryTheory Filter MeasureTheory

/-- Normalized Haar average. -/
def mean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (f : G → ℂ) : ℂ :=
  letI := borel G
  letI : BorelSpace G := ⟨rfl⟩
  ∫ g, f g ∂(haarProb G)

def cost (K : Type) [Field K] [NumberField K] (d m : ℕ) : ℝ :=
  (Module.finrank ℚ K : ℝ)^2 * (2 * (d : ℝ))^4 * m

variable {K : Type} [Field K] [NumberField K]

abbrev DaggerOp (A : Points K) := Module.End ℂ (A.GeomHom A)

/-! ## The table -/

inductive Row
  | tensor
  | sym
  | alt
  | diff

def combine (r : Row) (t tt s : ℂ) : ℂ :=
  match r with
  | .tensor => t
  | .sym => (tt+s)/2
  | .alt => (tt-s)/2
  | .diff => s

def mixed (A B : Points K) (v : FinitePrime K) : ℂ :=
  tones A.euler v 1 * tones B.euler v 1 / q v

def twice (A : Points K) (v : FinitePrime K) : ℂ :=
  tones A.euler v 2 / q v

def term (r : Row) (A B : Points K) (v : FinitePrime K) : ℂ :=
  combine r (mixed A B v) (mixed A A v) (twice A v)

def chi (A B : Points K) (g : Galois K) : ℂ :=
  LinearMap.trace ℂ _ (A.galC B g)

/-- Difference of characters (+ eigenspace minus − eigenspace). -/
def schar (A : Points K) (δ : DaggerOp A) (g : Galois K) : ℂ :=
  LinearMap.trace ℂ _ (δ * A.galC A g)

def character (r : Row) (A B : Points K) (δ : DaggerOp A) (g : Galois K) : ℂ :=
  combine r (chi A B g) (chi A A g) (-schar A δ g)

/-- Whole-group mean. -/
def target (r : Row) (A B : Points K) : ℂ :=
  combine r (A.homDim B) (A.homDim A) (-(A.tau : ℂ))

/-! ## Statements -/

/-- Squared distance for the Hom pairing. -/
def distSq (A B : Points K) : ℤ :=
  (A.homDim A : ℤ) + B.homDim B - 2 * A.homDim B

def Fixes3 (A : Points K) (g : Galois K) : Prop :=
  ∀ x : A.geom, (3 : ℕ) • x = 0 → A.act g x = x

def Central {G : Type} [Group G] (b : G → ℂ) : Prop :=
  ∀ x g, b (x * g * x⁻¹) = b g

local notation "Ω" => AlgebraicClosure K

theorem compactFix (L : IntermediateField K Ω) : CompactSpace L.fixingSubgroup :=
  isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed L).isCompact

structure Law (F : Frame K) (A B : Points K) : Prop where
  counted : A.Counted
  /-- Finitely many ramified exclusions in using any class moment. -/
  inertia (H : Subgroup (Galois K)) (h : IsOpen (H : Set (Galois K))) :
    ∀ᶠ v in cofinite, F.inertia v ≤ H
  proj_one (D) : IsProj A 1 D ↔ D = A.euler

  -- Geometric interpretation
  free : Module.Free ℤ (A ⟶ B) ∧ Module.Finite ℤ (A ⟶ B)
  free_geom : Module.Free ℤ (A.HomOver B Ω) ∧ Module.Finite ℤ (A.HomOver B Ω)
  action : A.galC B 1 = 1 ∧ ∀ g h, A.galC B (g*h) = A.galC B g * A.galC B h
  lc : IsLocallyConstant (A.galC B)
  chi_one : chi A B 1 = (A.over Ω).homDim (B.over Ω)
  chi_mean : mean (chi A B) = A.homDim B
  rank (L : IntermediateField K Ω) :
    letI := compactFix L
    mean (fun g : L.fixingSubgroup => chi A B g) = (A.over L).homDim (B.over L)
  symmetric : A.homDim B = B.homDim A
  nonneg : 0 ≤ distSq A B
  isogeny : distSq A B = 0 ↔ A.Isogenous B

  -- Which field is needed for all homomorphisms?
  trivial (g) : chi A B g = chi A B 1 ↔ A.galC B g = 1
  field (L : IntermediateField K Ω) :
    Function.Surjective (fun f : A.HomOver B L => f.mapOver L.val) ↔
      ∀ g ∈ L.fixingSubgroup, chi A B g = chi A B 1
  quotient3 :
    ∃ (D : Type) (_ : Group D) (_ : Fintype D) (π : Galois K →* D),
    Function.Surjective π ∧ IsOpen (π.ker : Set (Galois K)) ∧
    ∀ g, π g = 1 ↔ Fixes3 A g ∧ Fixes3 B g
  three (g) : Fixes3 A g → Fixes3 B g → A.galC B g = 1

  -- Dagger and independence
  rosati {T : Points K} (P : BiLine A T) (u : A ⟶ T) :
    T.IsAV → P.IsDuality → P.IsPolarization u →
      let i := algebraMap K Ω
      Points.Hom.IsIsogeny u ∧
        (∃! d, P.IsRosati u d) ∧
        (∃! δ, (P.bc i).IsRosati (u.bc i) δ) ∧
        ∀ δ d, (P.bc i).IsRosati (u.bc i) δ → P.IsRosati u d → A.Descends δ d
  dagger : ∃ δ, A.IsDagger δ
  dagger_action (δ) : A.IsDagger δ →
    δ^2 = 1 ∧ ∀ g, Commute δ (A.galC A g)
  descends (δ) : A.IsDagger δ → ∃! d, A.Descends δ d
  trace (δ d) : A.IsDagger δ → A.Descends δ d →
    LinearMap.trace ℂ _ d = (A.tau : ℂ)
  schar_mean (δ) : A.IsDagger δ → mean (schar A δ) = A.tau
  schar_eq (δ δ') : A.IsDagger δ → A.IsDagger δ' → schar A δ = schar A δ'

  -- Table
  target_int (r) : ∃ n : ℤ, target r A B = n
  character_mean (δ) (hδ : A.IsDagger δ) (r) :
    mean (character r A B δ) = target r A B
  character_central (δ) (hδ : A.IsDagger δ) (r) : Central (character r A B δ)
  character_int (δ) (hδ : A.IsDagger δ) (r g) : ∃ n : ℤ, character r A B δ g = n

  /-- Prime moments with rates, allowing finite changes. -/
  rate (δ) (hδ : A.IsDagger δ) (r : Row)
      (d : ℕ) (hd : 0 < d) (ha : A.dim ≤ d) (hb : B.dim ≤ d)
      {D : Type} [Group D] [Fintype D] (π : Galois K →* D)
      (hs : Function.Surjective π) (ho : IsOpen (π.ker : Set (Galois K)))
      (b : D → ℂ) (hc : Central b)
      (c : F.V → ℂ)
      (he : ∀ᶠ v in cofinite,
        c v = b (π (F.frob v)) * term r A B (F.index v)) :
    Rate (aggregate F.q c) 0 0
      (mean (fun g => b (π g) * character r A B δ g))
      (cost K d (Fintype.card D))

def Goal (F : Framing) : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (A B : Points K),
    A.IsAV → B.IsAV → Law (F K) A B) ∧
  (∀ A : Points ℚ, A.IsAV → A.dim = 1 → A.homDim A = 1 ∧ A.tau = 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
