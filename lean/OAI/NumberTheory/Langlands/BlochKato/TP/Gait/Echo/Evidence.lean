module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Reception

/-!
# Reception witnesses on slips
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Filter Scale

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {I : ℕ → Type} {J : Type} [Fintype J]
variable (r : Radar K J) (T : Track K I) (i : J) {A : Aura K}

def Hits (j : J) (b : Slip A T.br) (c : Slip A T.vr) : Prop :=
  ∀ᶠ ω in A.T.env, let n := A.T.idx ω
    ∀ k, Hit r A.D (dark n) T.x T.y (T.p n) (T.e n k) (T.vr n k).1 i j
      (showing b ω k) (showing c ω k)

structure Evidence
    (a : Slip A T.ar) (b : J → Slip A T.br) (ε : Slip A T.vr)
    (c : J → Slip A T.vr) (u : Slip A T.gr) (w : Slip A T.wr) : Prop where
  hits (j) : Hits r T i j (b j) (c j)
  seam : ∀ᶠ ω in A.T.env, let n := A.T.idx ω
    ∀ k, factor (T.p n) • showing a ω k - (∑ j, showing (c j) ω k) -
      showing u ω k - showing w ω k - showing ε ω k ∈
      kernel A.D (dark n) T.x T.y (T.e n k).Grip (T.vr n k).1

variable {r T i}

lemma Evidence.reception {a : Slip A T.ar} {b ε c u w}
    (h : Evidence r T i a b ε c u w) : Reception r T i a b ε := by
  filter_upwards [eventually_all.mpr h.hits, h.seam] with ω hits seam n k
  exact ⟨fun j => showing (c j) ω k, showing u ω k, showing w ω k,
    fun j => hits j k, (A.T.rep u ω k).property, (A.T.rep w ω k).property, seam k⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
