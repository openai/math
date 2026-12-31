module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fold
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Scalar

/-!
# Integer diagonal row operations

For unrestricted integer multipliers, no size assumption.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
open Filter Scale
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

variable (U V : Raw P b T) (I : ℕ → Type)

/-- Multiply the rows of a lane by arbitrary integers. -/
def diagLane : Zrows I →+* Module.End T.target.R (U.ambient I) where
  toFun z := T.flock (fun n i => z n i • LinearMap.id)
  map_one' := by simp only [Pi.one_apply, one_smul, T.flock_id]; rfl
  map_zero' := by simp only [Pi.zero_apply, zero_smul, T.flock_zero]
  map_add' x y := by simp only [Pi.add_apply, add_smul, T.flock_add]
  map_mul' x y := by
    rw [Module.End.mul_eq_comp, ← T.flock_comp]
    apply congrArg
    funext n i
    ext m
    exact mul_smul (x n i) (y n i) m

variable {I}

theorem rep_diagLane (z : Zrows I) (x : U.ambient I) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (U.diagLane I z x) ω i = z _ i • T.rep x ω i :=
  T.rep_flock ..

theorem diagLane_w (z : Zrows I) (d : HD I K) :
    U.w d ≤ (U.w d).comap (U.diagLane I z) := by
  intro x hx
  apply U.mem_w.mpr
  filter_upwards [U.rep_diagLane z x, U.mem_w.mp hx] with ω eq hw i
  rw [eq]
  exact zsmul_mem (hw i) _

theorem diagLane_flock (z : Zrows I) (f : ∀ n, I n → U.M n →ₗ[(E n).R] V.M n) :
    (V.diagLane I z).comp (T.flock f) = (T.flock f).comp (U.diagLane I z) := by
  dsimp only [diagLane, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← T.flock_comp, ← T.flock_comp]
  apply congrArg
  funext n i
  ext x
  exact (map_zsmul (f n i) _ x).symm

variable (I)

/-- The action by arbitrary integer rows on the raw fabric. -/
def diag : Zrows I →+* (U.F I).A.End :=
  (Envelope.lensRing _ _).comp (U.diagLane I)

theorem diag_eq (z : Zrows I) : U.diag I z = Lens.map (U.diagLane I z) := rfl

theorem diag_goes (z) : (U.F I).Goes (U.F I) (U.diag I z) :=
  Bar.goes_paint _ _ (fun d _ => U.diagLane_w z d)

theorem diagLane_ae {z z' : Zrows I} (e : ∀ᶠ n in uf.f, z n = z' n) :
    U.diagLane I z = U.diagLane I z' :=
  T.flock_congr (e.mono fun n h i => by rw [h])

theorem diag_ae {z z' : Zrows I} (e : ∀ᶠ n in uf.f, z n = z' n) :
    U.diag I z = U.diag I z' :=
  congrArg Lens.map (U.diagLane_ae I e)

theorem diagLane_uniform (a : HZ) :
    U.diagLane I (fun n _ => a.rep n) = U.number I a := by
  ext x
  apply T.flock_eq
  exact (Grid.System.rep_hz (A := U.system) a x).mono fun ω h i => (h i).symm

theorem diag_uniform (a : HZ) :
    U.diag I (fun n _ => a.rep n) = U.spindle I a :=
  congrArg Lens.map (U.diagLane_uniform I a)

theorem flock_number (m : ℕ → ℤ) :
    T.flock (fun n _ => m n • LinearMap.id) = U.number I (uf.cls m) := by
  rw [← U.diagLane_uniform]
  exact U.diagLane_ae I (z := fun n _ => m n)
    ((UFrame.Germ.rep_cls m).mono fun _ e => funext fun _ => e.symm)

open DC in
theorem diag_flock (z : Zrows I) (f : ∀ n, I n → U.M n →ₗ[(E n).R] V.M n) :
    (V.diag I z).comp (Lens.map (T.flock f)) =
      (Lens.map (T.flock f)).comp (U.diag I z) := by
  rw [diag_eq, diag_eq, ← Lens.map_comp, ← Lens.map_comp, U.diagLane_flock V]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
