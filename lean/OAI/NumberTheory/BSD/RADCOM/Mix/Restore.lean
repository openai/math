module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Action
public import OAI.NumberTheory.BSD.RADCOM.Mix.Back
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs

/-!
# Free restoration

After a positive-semidefinite decrease, add back an auxiliary
rank-one square of zero energy. Integral family of shortening
maps preserving all relevant shortening kernels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- A jointly monic family of shortenings. Integral on bundles,
and carrying each kernel into that of the same test at the target. -/
structure Reaches (b : Frame a) (Q P : HMat ℕ) (s : Finset W.G.Back.Arr) : Prop where
  typed {f} : f ∈ s → f :ₒ M.H b Q ⟶ M.H b P
  integral {f} : f ∈ s → W.Integral (M.obj b P) (M.obj b Q) f.front
  map_ker {f d m} : f ∈ s → b.Fits Q d → b.Fits P d → Adm d m →
    f.map (M.short b Q d m).ker ≤ (M.short b P d m).ker
  joint {U} : U ≤ (M.H b Q).full → (∀ f ∈ s, U ≤ f.ker) → U = ⊥

/-- Restoration law. -/
class Restores : Prop where
  reaches {b : Frame a} {Q P D : HMat ℕ} :
    b.OK Q → b.OK P → D.Step → D.On b.aux → ⟪D, b.gram⟫ = 0 →
    P - D ≤ Q → ∃ s, M.Reaches b Q P s

lemma reaches [M.Restores] {b : Frame a} {Q P D : HMat ℕ} :
    b.OK Q → b.OK P → D.Step → D.On b.aux → ⟪D, b.gram⟫ = 0 →
    P - D ≤ Q → ∃ s, M.Reaches b Q P s :=
  Restores.reaches (M := M)

class RestorationThm : Prop where
  restores {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Here]
    (M : Mix T W a) [M.Laws] [M.Action] [M.Energy] :
    Nonempty (W.Linear ℂ) → M.Restores

end OAI.NumberTheory.BSD.RADCOM.Mix
