module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.ReadOn
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Offset

/-!
# Reconstruction conclusions

Our target in place of TP/EXACT.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [Fintype J] {η : ℝ} {A : Set ℕ} {M : Roll F J} {spin : F.Spin}

namespace Recovers

variable (r : Recovers S η M spin d) {x : ℕ}

/-- Observation at a reserved axis, recovered canonically from any two (or more)
axes of data. Intertwines restriction; computed directly by reading if active. -/
def observe (ha : A.Nontrivial) (x : ℕ) : Crown.Gaze E (Volume S η A M spin d) :=
  (gaze x).pull (r.extend ha).toLinearMap

lemma observe_ker (ha : A.Nontrivial) (x δ) :
    (r.observe ha x).ker δ = (r.recover ha x δ).ker := rfl

private lemma gaze_ext {X : Type} [AddCommGroup X] [Module E.R X] {g g' : Crown.Gaze E X}
    (h : ∀ δ, g.ker δ = g'.ker δ) : g = g' := by
  cases g; cases g'; exact Crown.Gaze.mk.injEq .. |>.mpr (funext h)

lemma observe_here (ha : A.Nontrivial) (hx : x ∈ A) :
    r.observe ha x = gaze x :=
  gaze_ext (by intro δ; rw [observe_ker, r.recover_here ha hx, gaze_ker])

lemma observe_readOn (ha : A.Nontrivial) {B : Set ℕ} (hb : B.Nontrivial)
    (h : B ⊆ A) (x) :
    (r.observe hb x).pull (readOn h) = r.observe ha x := by
  apply gaze_ext
  intro δ
  apply Submodule.ext
  intro u
  change r.recover hb _ _ _ = 0 ↔ r.recover ha _ _ _ = 0
  rw [r.recover_readOn ha hb]

end Recovers

structure Book (E : Point) (b : ℕ → ℝ) {F : Fabric E.R (HD I K)}
    (S : Finset (Place ℚ)) (M : Roll F J) (spin : F.Spin) : Prop where
  positive (i) : 0 < b i
  eta (A : Set ℕ) (v : Poles K) {η : ℝ} : 0 < η → volume S η A M spin (offset I v) =
    volume S 0.06 A M spin (offset I v)
  recovers {v : Poles K} (hv : Warm b v) {η : ℝ} (hη : 0 < η) :
    Recovers S η M spin (offset I v)
  raw {v : Poles K} (hv : Warm b v) {η : ℝ} (hη : 0 < η)
      {A B : Set ℕ} (ha : A.Nontrivial) (hb : B.Nontrivial) :
    E.length (Volume S η A M spin (offset I v)) =
      E.length (Volume S 0.06 B M spin 0) * ratio b v
  observe {v : Poles K} (hv : Warm b v) {η : ℝ} (hη : 0 < η)
      {A B : Set ℕ} (ha : A.Nontrivial) (hb : B.Nontrivial)
      {x} (hx : x ∈ B) (reserved : v x = 0) :
    ((recovers hv hη).observe ha x).mass =
      (gaze x : Crown.Gaze E (Volume S 0.06 B M spin 0)).mass * ratio b v

variable {b : ℕ → ℝ}

lemma Book.base (h : Book E b S M spin) :
    Recovers S 0.06 M spin 0 := by
  simpa using h.recovers (warm_zero h.positive) (show 0 < 0.06 by norm_num)

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
