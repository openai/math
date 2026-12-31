module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Slice

/-!
# The pair gauge and cost-slice inclusion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio ED Pad
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K)))
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] (w : Widths)

variable (U : Coef) (d : ℕ →₀ Pole K)

lemma includeCadre_reflect {S : Submodule E.R ((B.cadre E w).M U)} {x}
    (h : B.includeCadre E w U x ∈ S.map (B.includeCadre E w U)) : x ∈ S := by
  obtain ⟨y, hy, e⟩ := h
  rwa [← B.includeCadre_injective E w U e]

lemma bench_X :
    ((B.cadre E w).X U d).map (B.includeCadre E w U) = B.slot E U (bench d) :=
  B.includeCadre_image ..

def includeX : (B.cadre E w).X U d →ₗ[E.R] B.slot E U (bench d) :=
  (B.includeCadre E w U).restrict fun _ h => h

lemma includeX_bijective : Function.Bijective (B.includeX E w U d) := by
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    exact Subtype.ext (B.includeCadre_injective E w U e)
  rintro ⟨x, hx⟩
  rw [← B.bench_X E w] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, rfl⟩

variable {B E w U d}

lemma mem_X_pulse (h : B.Closed) {x} :
    x ∈ (B.cadre E w).X U d ↔ B.includeCadre E w U x ∈ B.pulse U (bench d) :=
  B.mem_slot h

variable {M : ℕ} [NeZero M]
variable [Algebra K0 R] [Quartic] [Package]

lemma mem_dye {x} {r : ℝ} :
    x ∈ (B.dye E w).low M d r ↔
      B.Gauge (bench d) r (B.includeCadre E w (Coef.pair M) x) := Iff.rfl

lemma force_dye {x} {c r : ℝ}
    (h : E.Force c (fun g => B.Gauge (bench d) r (g • B.includeCadre E w (Coef.pair M) x))) :
    (B.cadre E w).E.Force c (fun g => g • x ∈ (B.dye E w).low M d r) := by
  refine h.imp fun g hg => ?_
  rw [mem_dye, E.equivar_linearMap]
  exact hg

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
