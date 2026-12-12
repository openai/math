module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.BettiDerivatives
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Filtration
import OAI.NumberTheory.Transcendence.Curves.Patching

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Families of filtered sections
-/
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

abbrev wet (p : B.H.Pt) : Col n B.A →+* Col n ℂ := carry (lmap p.toRingHom)

def FilteredFamily (j : ℤ) (x f : Col n B.A) : Prop :=
  ∀ p : B.H.Pt, (L.page p).At j (wet p x) (wet p f)

lemma wet_D (p : B.H.Pt) (x) : wet p (L.laurentComplex.D x) = (L.page p).D (wet p x) := by
  rw [wet,LaurentComplex.carry_D,map_laurentComplex]

lemma wet_g (p : B.H.Pt) (x : Col n B.A) : wet p (L.laurentComplex.g • x) = (L.page p).g • wet p x := by
  rw [wet,carry_smul,← map_laurentComplex]; rfl

omit [Fintype n] [DecidableEq n] in
lemma caps_wet {x : Col n B.A} {d a}
    (h : ∀ p : B.H.Pt, Caps d (wet p x) a) : Caps d x a := by
  intro i k e
  refine Sol.eq_of_forall (algebraMap E ℂ) fun p => ?_
  change p.toRingHom _ = p.toRingHom 0
  rw [map_zero]
  exact h p i k e

lemma FilteredFamily.plus {L} {j x f} (F : (L : Line G n).FilteredFamily j x f) : Plus x :=
  caps_wet fun p => (F p).plus

lemma FilteredFamily.tail {L} {j x f} (F : (L : Line G n).FilteredFamily j x f) :
    Wt L.laurentComplex.δ (x - L.laurentComplex.D f) G.d :=
  caps_wet fun p => by rw [map_sub,wet_D]; exact (F p).minus

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

def ribbon (_ : L.Setup M) (b : B.U.Mark) (j : ℤ) (x) :=
  wet (place B b) x ∈ (L.page (place B b)).step j

lemma ribbon_surf {b j x} :
    h.ribbon b j x ↔ ∀ u, h.surf u x ∈ L.V.flag ((h.lens b).see u) j :=
  L.note_step (h.lens _)

lemma ribbon_air {b j x} :
    h.ribbon b j x ↔ ∀ u, h.air u x ∈ L.V.flag ((h.lens b).see u) j :=
  L.bell_step (h.lens _)

lemma ribbon_mul {b j x} (m : h.ribbon b j x) (s : LP B.A) :
    h.ribbon b j (s • x) := by
  rw [ribbon, wet, carry_smul]; exact Submodule.smul_mem _ _ m

open _root_.Topology Filter

variable {y : ℂ → B.U.Mark} {t : ℂ} {i : Option ι} (g : FourierGates B y t i)
include g

lemma weightedSectionDerivative_ribbon {j x} (m : ∀ b, h.ribbon b j x) :
    h.ribbon (y t) (j-1) (L.weightedSectionDerivative i x) := by
  rw [ribbon_surf]
  intro u
  obtain ⟨σ,s,e⟩ := h.sheet g.toGlass u
  rw [← e]
  exact transverse h.coeff (s.glow g).toGlass (s.δ_air g x) (.of_forall fun _ =>
    h.ribbon_air.mp (m _) _)

lemma wind_ribbon {j x} (m : ∀ b, h.ribbon b j x) :
    h.ribbon (y t) (j-1) (L.wind i x) := by
  rw [ribbon_surf]
  intro u
  obtain ⟨σ,s,e⟩ := h.sheet g.toGlass u
  rw [surf_wind,← e]
  exact Submodule.add_mem _
    (transverse h.coeff (s.glow g).toGlass (s.δ_surf g x) (.of_forall fun _ =>
      h.ribbon_surf.mp (m _) _))
    (transverse h.coeff ((h.lens _).branch_glow s.vertical).toGlass
      (h.vert_surf s.vertical _) (.of_forall fun _ =>
        h.ribbon_surf.mp (h.ribbon_mul (m _) _) _))
