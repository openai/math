module

public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew

/-!
# Spectrum at every level including full

API for fc:main:harmonic. For the Lie-level version formulated without
a tower (also for uncompleted horizontal arithmetic), and the exact
Hilbert–Schmidt energy identity, see MotionSpectrum.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED TopologicalSpace

variable [Division] {B : Base} [B.R.NeutralTensor]

/-- Conclusions including wave multiplicities, invariants, separability
and quaternionic symmetry. -/
structure Tower.HeightSpectrum (T : Tower B) : Prop extends T.CoherentHeight where
  realizes (L : T.Level) : Wave.Realizes L.heightRep
  separable (L : T.Level) : SeparableSpace L.height
  fixed (L : T.Level) (v : T.height) :
    v.val ∈ L.height ↔ ∀ k ∈ L.kernel, T.heightRep.ρ (1, k) v = v
  quaternion (L : T.Level) : ∃ Q : QuatStr L.height,
    B.heightScalar.skew.Fits L.height.subtypeₗᵢ Q ∧
    ∀ z x, Q.J (L.heightRep.ρ z x) = L.heightRep.ρ z (Q.J x)

/-- Every valid tower satisfies the spectral conclusions. -/
class HaveHeightSpectrum : Prop where
  spectrum {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.HeightSpectrum

namespace Tower

/-- Fixed-vector criterion at two levels. -/
theorem HeightSpectrum.mem_iff {T : Tower B} (hs : T.HeightSpectrum)
    {L M : T.Level} (h : L ≤ M) (v : M.height) :
    v.val ∈ L.height ↔ ∀ k, Level.projOfLE h k = 1 → M.heightRep.ρ (1, k) v = v := by
  let w : T.height := ⟨v.val, hs.mono M.le_full v.property⟩
  have hv (k : T.K) :
      T.heightRep.ρ (1, k) w = w ↔ M.heightRep.ρ (1, M.proj k) v = v := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    have e : (T.heightRep.ρ (1, k) w).val = (M.heightRep.ρ (1, M.proj k) v).val :=
      hs.intertwine M.le_full (1, k) v w rfl
    rw [e]
  rw [show v.val = w.val from rfl, hs.fixed]
  constructor
  · intro hv' k hk
    obtain ⟨k, rfl⟩ := M.proj_surjective k
    rw [Level.projOfLE_proj, L.proj_eq_one] at hk
    exact (hv k).mp (hv' k hk)
  · intro hv' k hk
    rw [hv]
    exact hv' _ (by rwa [Level.projOfLE_proj, L.proj_eq_one])

variable [HaveHeightSpectrum] [B.Valid] (T : Tower B) [T.Valid]

theorem heightSpectrum : T.HeightSpectrum := HaveHeightSpectrum.spectrum T

/-- Multiplicities realize the wave frequencies. -/
instance {T : Tower B} [T.Valid] (L : T.Level) :
    Wave.Realizes L.heightRep :=
  T.heightSpectrum.realizes L

theorem quaternion : ∃ Q : QuatStr T.height,
    B.heightScalar.skew.Fits T.height.subtypeₗᵢ Q ∧
    ∀ z x, Q.J (T.heightRep.ρ z x) = T.heightRep.ρ z (Q.J x) :=
  T.heightSpectrum.quaternion .full

instance : Wave.Realizes T.heightRep :=
  T.heightSpectrum.realizes .full

instance {T : Tower B} [T.Valid] (q : LieQuotient T.K) :
    Wave.Realizes ((T.motion q).heightRep B.heightScalar true) :=
  T.heightSpectrum.realizes (.lie q)

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
