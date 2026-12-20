module

public import OAI.NumberTheory.BSD.C08.Core.Defs
public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {G : PhaseGroup}

namespace Kernel

variable (T : Kernel A G) (R : Rot V G) (w : ℝ) (B : A.Bundle) (X : B.Cut)

def Passes (U : (T.tape w ⊗ᵦ B).Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ (z : Z G) (P : Profile G), P.Thin z r →
    gap U ((T.K w P).cross (R.tr B X z)) ≤ T.rho * P.mass * ε

def Γ : (T.tape w ⊗ᵦ B).Cut :=
  sSup {U | T.Passes R w B X U}

variable {T R w B X} {U U' : (T.tape w ⊗ᵦ B).Cut}

theorem Passes.le_Γ (h : T.Passes R w B X U) : U ≤ T.Γ R w B X :=
  le_sSup (s := {Y | T.Passes R w B X Y}) h

theorem Γ_le (h : ∀ U', T.Passes R w B X U' → U' ≤ U) : T.Γ R w B X ≤ U :=
  sSup_le h

theorem Passes.of_le (h : T.Passes R w B X U) (hle : U' ≤ U) : T.Passes R w B X U' := by
  intro ε hε
  obtain ⟨r, hr, H⟩ := h ε hε
  exact ⟨r, hr, fun z P hP => (gap_mono_left hle _).trans (H z P hP)⟩

theorem Good.passes_bot (hT : T.Good R) : T.Passes R w B X ⊥ := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun z P _ => ?_⟩
  rw [gap_of_le bot_le]
  exact mul_nonneg (mul_nonneg hT.rho_pos.le P.mass_nonneg) hε.le

end Kernel

namespace Kernel

/-- Results about Γ with the coefficient cut X. -/
structure SectionFacts (R : Rot V G) (B : A.Bundle) (X : B.Cut) : Prop where
  uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (T : Kernel A G), T.Good R → ∀ (w : ℝ) (z : Z G) (P : Profile G),
      P.Thin z r → gap (T.Γ R w B X) ((T.K w P).cross (R.tr B X z)) ≤ T.rho * P.mass * ε
  clear {T : Kernel A G} (hT : T.Good R) (w) : (T.tape w ⊗ᵦ B).Clear (T.Γ R w B X)
  len {T : Kernel A G} (hT : T.Good R) (w) :
    len (T.Γ R w B X) = T.rho * B.D.callOn X (-w)
  mask {T : Kernel A G} (hT : T.Good R) (w P) :
    HeckeWeil.AR.len (T.Γ R w B X ⊓ (T.K w P ⊗ₛ ⊤)) = T.rho * B.D.callOn X (-(w - P.mass))
  scale [R.Rich] (z t) : B.D.callOn (R.tr B X z) (z.freq * t) = z.freq * B.D.callOn X t

end Kernel

class GammaTheory : Prop where
  sections {A : AC} [A.Tensor] [A.Tilted] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {G : PhaseGroup} {R : Rot V G} {B : A.Bundle} {X : B.Cut} :
    R.Core B X → Kernel.SectionFacts R B X

variable [A.Tilted] [GammaTheory] {T : Kernel A G} {R : Rot V G} {B : A.Bundle} {X : B.Cut}

theorem Rot.Core.uniform_Γ (hX : R.Core B X) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (T : Kernel A G), T.Good R → ∀ (w : ℝ) (z : Z G) (P : Profile G),
      P.Thin z r → gap (T.Γ R w B X) ((T.K w P).cross (R.tr B X z)) ≤ T.rho * P.mass * ε :=
  (GammaTheory.sections hX).uniform ε hε

namespace Kernel.Good

variable (hT : T.Good R)
include hT

theorem passes_Γ (w) (hX : R.Core B X) : T.Passes R w B X (T.Γ R w B X) := by
  intro ε hε
  obtain ⟨r, hr, h⟩ := hX.uniform_Γ ε hε
  exact ⟨r, hr, h T hT w⟩

theorem passes_iff_le {w} (hX : R.Core B X) {U} :
    T.Passes R w B X U ↔ U ≤ T.Γ R w B X :=
  ⟨Passes.le_Γ, (hT.passes_Γ w hX).of_le⟩

theorem clear_Γ (w) (hX : R.Core B X) : (T.tape w ⊗ᵦ B).Clear (T.Γ R w B X) :=
  (GammaTheory.sections hX).clear hT w

theorem len_Γ (w) (hX : R.Core B X) :
    len (T.Γ R w B X) = T.rho * B.D.callOn X (-w) :=
  (GammaTheory.sections hX).len hT w

theorem len_mask_Γ (w) (hX : R.Core B X) (P) :
    len (T.Γ R w B X ⊓ (T.K w P ⊗ₛ ⊤)) = T.rho * B.D.callOn X (-(w - P.mass)) :=
  (GammaTheory.sections hX).mask hT w P

end Kernel.Good

theorem Rot.Core.callOn_tr [R.Rich] (hX : R.Core B X) (z t) :
    B.D.callOn (R.tr B X z) (z.freq * t) = z.freq * B.D.callOn X t :=
  (GammaTheory.sections hX).scale z t

end OAI.NumberTheory.BSD
