module

public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Basic properties of the full family
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

theorem Param.Unitary.fullFamily {E : Param (ZF K ι)} (h : E.Unitary) :
    E.fullFamily.Unitary :=
  ⟨fun _ => h.comp _, fun _ => h.comp _⟩

variable [FullLocalBasic K]

variable (K ι) in
theorem q_stdW (v : FinPlace F) : WeilDegree.q (stdW K ι v) = v.q :=
  (Prolong.std _ _ _).q_eq

variable (E : Param (ZF K ι))

theorem Param.fullFamily_unramified (v : FinPlace F) :
    (E.fullFamily.finite v).Unramified ↔ E.GoodAt v :=
  E.unramified_locFin _

theorem Param.fullFamily_almostUnramified [PrimeDistribution K] :
    E.fullFamily.AlmostUnramified :=
  E.eventually_goodAt.mono fun v => (E.fullFamily_unramified v).mpr
