module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Single
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Bulk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI

/-!
# Multisite schedule theorem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Tensor

variable {S F B : Type} [Field F] {s : Assay F B} {p : B → ℕ+}

/-- Stamp of successful multisite calibration with a designated legacy tape site. -/
structure Stamp (l : Layout S p) (u : RawX F S) (b₀ : S)
    {G : Sheet F} (H : G.Sym s p)
    {A : B → Row s.C} (x : ∀ b, s.Page p (A b)) : Prop where
  bulk : Bulk l u H
  touch (b) : Touch l u H (x b)
  single (b) (h : l.book b = .single b₀) :
    H.val (x b) = G.vol (x b)
  dominates (b) (h : l.book b = .single b₀) :
    ∀ {A} (y : s.Page p A) (n : ℕ), A.grade = (s.bath b).grade ^ n → G.vol y ≤ H.val y

/-- A single-site sheet, compatible with the multisite raw price collapsed there. -/
structure Legacy (G : Sheet F) (U : Ultrafilter ℕ+) (u : RawX F S) (b₀ : S) : Prop where
  filter : G.U = U
  trivial : G.Trivial
  raw (K) : G.raw K = u.single b₀

/-- Existence promises (proved in `MultiClosure`). -/
class MultiScheduleAPI : Prop where
  plane :
    ∀ {S : Type} [PseudoMetricSpace S] {r : Runway S}
      {F : Type} [Field F] {g : Price S F},
      g.MetricLaw .trivial →
    ∀ e : ℂ → S, Isometry e → (∀ J : ℝ, e J = r.far J) →
      (g.along e).MetricLaw .trivial ∧
      Raw.ofPrice (g.along e) = (r.ofPrice g).single (e Complex.I)
  sheet :
    ∀ {S : Type} [PseudoMetricSpace S] {r : Runway S}
      {F : Type} [Field F] {g : Price S F} (U : Ultrafilter ℕ+) {b₀ : S},
      Isometry r.far → g.MetricLaw .trivial →
      dist r.center b₀ = 1 →
      ∃ G, Legacy G U (r.ofPrice g) b₀
  deck :
    ∀ {S : Type} [PseudoMetricSpace S] {r : Runway S}
      {F : Type} [Field F] [NumberField F]
      {g : Price S F} {U : Ultrafilter ℕ+} (v : FinPlace F)
      {b₀ : S} {G : Sheet F} {pool : Set S} {k : ℝ},
      Isometry r.far → g.MetricLaw .trivial → g.HasLaws .finite →
      U.toFilter ≤ atTop → dist r.center b₀ = 1 →
      Legacy G U (r.ofPrice g) b₀ → r.Cover pool k →
    ∀ {B : Type} {s : Assay F B} {p : B → ℕ+} {l : Layout S p},
      l.On pool →
    ∀ {A : B → Row s.C} (x : ∀ b, s.Page p (A b)),
      (∀ b, (A b).Same (s.bath b)) →
      (∀ b, (x b).Small) →
      ∃ (H : G.Sym s p) (D : Deck s p U v),
        D.panel (.geo 0) = ⟨G,H⟩ ∧ Stamp l (r.ofPrice g) b₀ H x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
