module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PullbackLattice
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientLattice
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogSymBounds

/-!
# Bounds for the lattice after pullback
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial GrowthBounds

section
variable {A R : Type} [CommRing A] [HeightBound A] [CommRing R] [HeightBound R]

lemma poly_cheap (f : A →+* R) (h : Cheap f) : Cheap (mapRingHom f) := by
  apply Cheap.intro
  start_ticket
  intro r p k
  change WithinBound _ (p.map f) _
  have s := support_map_subset f p
  apply WithinBound.ofFinsupp
  apply WithinBound.amIntro
  · exact k.toFinsupp.amCard.smaller (Finset.card_le_card s)
  · intro i hi
    exact k.toFinsupp.amExp i (s hi)
  · intro i
    change WithinBound _ ((p.map f).coeff i) _
    rw [coeff_map]
    exact h.run (k.toFinsupp.amCoeff i)

lemma gl_price (f : A →+* R) (h : Cheap f)
    {n : Type} [Fintype n] [DecidableEq n] {M : GL n A} {r t} (k : WithinBound r M t) :
    WithinBound r (GeneralLinearGroup.map f M) (h.bill.chain t) :=
  ⟨fun i j => h.run (k.val.entry i j),fun i j => h.run (k.unitInv.val.entry i j)⟩

end

open Polynomial Plain

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : Plain E ι} {R : Plain E κ}

open LogLattice Groups

variable {f : Hom R.H P.H} {i : ι → κ} {n : ℕ → FI}

lemma dry_iff {K : ∀ m, SplitBundle P.A ι (n m)} :
    LatticeBounds n K ↔ BoundExists (fun t => ∀ m, WithinBound ⟨m,.two⟩ (K m) t) := .rfl

lemma CoordinateMap.dry (a : CoordinateMap f i) {K : ∀ m, SplitBundle P.A ι (n m)} (h : LatticeBounds n K) :
    LatticeBounds n (fun m => a.rack (K m)) := by
  have c : Cheap (mapRingHom f.ψ) := poly_cheap _ (farm_sale _)
  rw [dry_iff] at h ⊢
  start_ticket
  intro m
  have k := h.pay m
  apply WithinBound.rack
  · exact k.rackδ
  · exact gl_price _ c k.rackS
  · exact gl_price _ c k.rackT
  · apply WithinBound.pi
    intro d
    apply WithinBound.mat
    intro x y
    apply WithinBound.split (d ∈ Set.range (Option.map i))
    · rintro ⟨j,rfl⟩
      rw [a.num_on]
      exact c.run ((k.rackNum.ap j).entry x y)
    · intro e
      rw [a.num_off _ e,Matrix.zero_apply]
      exact .fixed
  · exact gl_price _ c k.rackQ
