module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Court
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.View
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Lens

/-!
# The baseline X solutions at our trial axes

Also how to post solutions as cargo. This uses batching by a finite
amplifier.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb

open Studio CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {A : Aura K} {h : A.Sound R}
  {l : LieQuotient K} {S : Finset (Place ℚ)}
  (f : Orb h l S) (a : Axes A.b)
  {J : Type} [Fintype J] (v : Rotor K p J)

abbrev spin : (A.salt f.I).X.Spin := (h.sky f.I).spin

/-- Baseline raw solutions. -/
abbrev Folio := REC.Volume S 0.06 a.J (f.fleet.roll v) f.spin 0

/-- Baseline observer. -/
abbrev eye (x : ℕ) : Gaze A.Z (f.Folio a v) := REC.gaze x

/-- Joint observation by our two observers (allow coincidence). -/
abbrev gaze : Gaze A.Z (f.Folio a v) :=
  (f.eye a v a.x).duo (f.eye a v a.y)

open Scale

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable {I : Batch} {E : Point} {F : Fabric E.R (HD I K)}

theorem amplify
    (M : Roll F J) (s : F.Spin) (B : Set ℕ)
    (Δ : Type) [Fintype Δ] [DecidableEq Δ] :
    ∃ p : (Δ → REC.Volume S 0.06 B M s 0) →ₗ[E.R] Arc.Ship F (J × Δ) S,
      (∀ u, Stream.Surface S (· ∈ B) (M.right Δ) s (p u)) ∧
      (∀ x d, ((REC.gaze (M := M) (spin := s) x).batch Δ).ker d = ((Arc.read x d).comp p).ker) := by
  let p : (Δ → REC.Volume S 0.06 B M s 0) →ₗ[E.R] Arc.Ship F (J × Δ) S :=
    LinearMap.pi fun y ↦ LinearMap.pi fun i ↦
      LinearMap.proj i.1 ∘ₗ LinearMap.proj y ∘ₗ REC.post ∘ₗ LinearMap.proj i.2
  refine ⟨p, fun u ↦ Stream.Surface.pile _ (fun i ↦ REC.surface_post (u i) fun _ ↦ id), ?_⟩
  intro x d
  ext u
  rw [Gaze.batch_mem, LinearMap.mem_ker]
  change (∀ i, REC.view x d (u i) = 0) ↔ _
  exact ⟨fun hu ↦ funext (fun ji ↦ congrFun (hu ji.2) ji.1),
    fun hu i ↦ funext (fun j ↦ congrFun hu (j, i))⟩

/-- To support a joint claim it suffices to see marker wires through
the first eye. -/
theorem glint {L : Type} [AddCommGroup L] [Module E.R L]
    {M : Roll F J} {s : F.Spin} {B : Set ℕ} (x y : ℕ)
    (g : L →ₗ[E.R] REC.Volume S 0.06 B M s 0)
    {r : ℕ} (len : E.length L = r)
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 ≤ b ∧
      r ≤ E.length (REC.view x b ∘ₗ g).range + ENNReal.ofReal ε) :
    Gaze.Claim (X := REC.Volume S 0.06 B M s 0)
      ((REC.gaze x).duo (REC.gaze y)) L r := by
  apply (Gaze.duo_left _ _).claim
  refine ⟨⟨g, Gaze.wire_of _ _ ?_⟩, len.ge⟩
  intro ε he
  obtain ⟨b, hb, bound⟩ := h ε he
  use ⟨b, hb⟩
  erw [len, Gaze.pull_cost_eq_length_range _ (REC.gaze_ker ..)]
  rwa [ENNReal.ofReal_coe_nnreal] at bound

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb
