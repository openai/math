module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spot.Price
public import OAI.NumberTheory.Langlands.BlochKato.TP.IPCSquare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Diag
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw

/-!
# Mixing compatibility for Aura
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Scale DC Filter
open scoped ENNReal

variable {E : ℕ → Point} {w : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {T : Point.Transfer E uf.ultra w κ} (I : Batch)

namespace Point.Transfer
variable (T)
variable (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module (E n).R (M n)]

variable {M}
variable {N : ℕ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module (E n).R (N n)]

theorem mix_natural (f : I.Mix) (v : ∀ n, M n →ₗ[(E n).R] N n) :
    (T.flock (fun n _ => v n)).comp (T.mix I M f) =
      (T.mix I N f).comp (T.flock (fun n _ => v n)) :=
  LinearMap.ext fun x => (T.mix_flock I M N v f x).symm

theorem mix_fixed_first (x) : T.mix I M I.e x = x ↔
    ∀ᶠ ω in T.env, ∀ i ≠ I.first _, T.rep x ω i = 0 := by
  constructor
  · intro e
    filter_upwards [T.rep_mix I M I.e x] with ω h i hi
    rw [e] at h; rw [h i]
    simp [Matrix.diagonal_apply, hi]
  · intro h
    apply T.ext
    filter_upwards [h, T.rep_mix I M I.e x] with ω hz h
    funext i; rw [h]
    rcases eq_or_ne i (I.first _) with rfl|ne
    · simp [Matrix.diagonal_apply, ite_smul]
    · simp [Matrix.diagonal_apply, ne, hz i ne]

end Point.Transfer

namespace Studio.Raw
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {P : Packets K} {b : ℕ → ℝ}
variable {U V : Raw P b T}


theorem spin_mix (ok : U.OK) (f : I.Mix) :
    (U.spin I ok).mix f = Lens.map (T.mix I U.M f) := rfl

variable (U) in
theorem pool_spin_mix (f : I.Mix) :
    ((U.poolSpin I).mix f).f =
      T.mix I (fun n => (U.base n).A) f := rfl

variable (u : U.OK)

theorem spin_eta (f : I.Mix) (x) :
    ((U.spin I u).mix f).f (U.etaRow I x) =
      U.etaRow I (T.mix I U.M f x) := by
  rw [spin_mix]; exact Lens.map_eta _ _

theorem spin_pin {d e} (h : Spot P b I.first d e) :
    (U.spin I u).Pin d e where
  le := h.le
  mem x := by
    rw [eta_W u h.lower, eta_W u h.high]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy, hz⟩ := (h.mem_w u _).mp hy
      exact ⟨⟨y, hy, rfl⟩, by rw [spin_eta, (T.mix_fixed_first I y).mpr hz]⟩
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      rw [spin_eta] at hz
      exact ⟨y, (h.mem_w u _).mpr ⟨hy, (T.mix_fixed_first I y).mp (eta_inj hz)⟩, rfl⟩

theorem spin_diag (z : Zrows I) (hz : Batch.QEntries z) :
    U.diag I z = (U.spin I u).mix (I.diag z hz) := by
  rw [diag_eq, spin_mix]
  congr 1
  ext x
  apply T.ext
  filter_upwards [U.rep_diagLane z x, T.rep_mix I U.M (I.diag z hz) x]
    with ω h h'
  funext i
  rw [h, h']
  simp [Matrix.diagonal_apply, ite_smul]

theorem spin_spigot (v : V.OK) (f : I.Mix) (a : U.Nib V) (x) :
    (U.spigot V I a).f (((U.spin I u).mix f).f x) =
      ((V.spin I v).mix f).f ((U.spigot V I a).f x) := by
  have h : (U.spigot V I a).comp ((U.spin I u).mix f) =
      ((V.spin I v).mix f).comp (U.spigot V I a) := by
    simp only [spin_mix, spigot, jib, ← Lens.map_comp, T.mix_natural]
  exact congrArg (fun r => r.f x) h

theorem spin_stroke (f : I.Mix) (m : U.Pen) (x) :
    (U.strokeRaw I m).f (((U.spin I u).mix f).f x) =
      ((U.spin I u).mix f).f ((U.strokeRaw I m).f x) :=
  spin_spigot I u u f m x

variable (U) in
theorem pool_spin_stroke (f : I.Mix) (m : U.Pen) (x) :
    (U.strokePool I m).f (((U.poolSpin I).mix f).f x) =
      ((U.poolSpin I).mix f).f ((U.strokePool I m).f x) := by
  rw [pool_spin_mix]
  exact congrArg (fun r => r x)
    (T.mix_natural I f (fun n => (U.strokeBase m n).f))

theorem spin_spindle (f : I.Mix) (z : HZ) (x) :
    ((U.spin I u).mix f).f ((U.spindle I z).f x) =
      (U.spindle I z).f (((U.spin I u).mix f).f x) := by
  have k : U.spigot U I (fun n => z.rep n • LinearMap.id) = U.spindle I z := by
    rw [spigot, jib, U.flock_number, z.cls_rep]
    rfl
  rw [← k, spin_spigot]

end Studio.Raw
end OAI.NumberTheory.Langlands.BlochKato.TP
end
