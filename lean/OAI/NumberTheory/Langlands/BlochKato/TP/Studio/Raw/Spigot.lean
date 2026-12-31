module

public import OAI.NumberTheory.Langlands.BlochKato.TP.IPCLit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stroke
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze

/-!
# Lifting inter-row maps to raw stages
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
open Scale DC
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable (U V : Raw P b T)

abbrev Nib := ∀ n, U.M n →ₗ[(E n).R] V.M n

variable (I : ℕ → Type)

abbrev jib (v : U.Nib V) : U.ambient I →ₗ[T.target.R] V.ambient I :=
  T.flock (fun n _ => v n)

def spigot (v : U.Nib V) : (U.F I).A ⟶d (V.F I).A :=
  Lens.map (U.jib V I v)

abbrev etaRow : U.ambient I →ₗ[T.target.R] (U.F I).A :=
  Lens.eta ..

variable {U V I}

theorem eta_inj : Function.Injective (U.etaRow I) :=
  Lens.eta_inj ..

theorem eta_W (ok : U.OK) {d : HD I K} (h : (P.hbar I b).High d) :
    (U.F I).W d = (U.w d).map (U.etaRow I) :=
  ((ok.cast I).w_high d h).symm

theorem spigot_eta (v : U.Nib V) (x) :
    (U.spigot V I v).f (U.etaRow I x) = V.etaRow I (U.jib V I v x) :=
  Lens.map_eta _ _

variable (I)

theorem spigot_stroke {v : U.Nib V} {m : U.Pen} {m' : V.Pen}
    (h : ∀ n, (v n).comp (m n) = (m' n).comp (v n)) (x) :
    (U.spigot V I v).f ((U.strokeRaw I m).f x) =
      (V.strokeRaw I m').f ((U.spigot V I v).f x) := by
  have k : (U.spigot V I v).comp (U.strokeRaw I m) =
      (V.strokeRaw I m').comp (U.spigot V I v) := by
    simp only [spigot, jib, strokeRaw, strokeLane, ← Lens.map_comp,
      ← Point.Transfer.flock_comp, h]
  exact congrArg (fun r => r.f x) k

namespace Pierces
variable {v : U.Nib V} {m : ℕ → ℕ} (h : U.Pierces V v m)
include h

theorem goes : (U.F I).Goes (V.F I) (U.spigot V I v) :=
  Bar.goes_paint _ _ fun _ hd => Submodule.map_le_iff_le_comap.mp (h.map hd.1).le

variable {I}
theorem epi_W (u : U.OK) (u' : V.OK) {d : HD I K} (hd : (P.hbar I b).High d) :
    (V.F I).W d ≤ ((U.F I).W d).map (U.spigot V I v).f := by
  rw [eta_W u' hd, eta_W u hd, ← h.map hd.1]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, spigot_eta v x⟩

end Pierces

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
