module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Evidence
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Tuple
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.BlipOps

/-!
# Existential reflection of reception witnesses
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

private abbrev Ask (A : Aura K) (J : Type) (n : ℕ) :=
  A.etch T.ar n × (J → A.etch T.br n) × A.etch T.vr n

private abbrev Tell (A : Aura K) (J : Type) (n : ℕ) :=
  (J → A.etch T.vr n) × A.etch T.gr n × A.etch T.wr n

private def Link (n : ℕ) : Set (Ask T A J n × Tell T A J n) :=
  {p | ∀ k, Ping r A.D (dark n) T.x T.y (T.p n) (T.e n k)
    (T.gr n k).1 (T.wr n k).1 (T.vr n k).1 i
    (p.1.1 k).val (fun j => (p.1.2.1 j k).val) (p.1.2.2 k).val
    (fun j => (p.2.1 j k).val) (p.2.2.1 k).val (p.2.2.2 k).val}

private lemma stable (n : ℕ) :
    A.D.E.Stable (Link (A := A) r T i n) :=
  fun m _ h k => (h k).act m

variable {r T i}

private lemma batch {n} (x : Ask T A J n)
    (h : ∀ k, Blip r A.D (dark n) T.x T.y (T.p n) (T.e n k)
      (T.gr n k).1 (T.wr n k).1 (T.vr n k).1 i
      (x.1 k).val (fun j => (x.2.1 j k).val) (x.2.2 k).val) :
    ∃ y, (x, y) ∈ Link r T i n := by
  choose c u w ping using h
  exact ⟨(fun j k => ⟨c k j, ((ping k).hits j).section_⟩,
      fun k => ⟨u k, (ping k).whole⟩, fun k => ⟨w k, (ping k).far⟩),
    fun k => ping k⟩

/-- Bundle the finite input tuple, solve against the output tuple on each
whole batch, then unbundle. -/
lemma Reception.evidence {a : Slip A T.ar} {b ε} (h : Reception r T i a b ε) :
    ∃ c u w, Evidence r T i a b ε c u w := by
  obtain ⟨bs, rep⟩ := collect A.T b
  let x : A.T.Obj (Ask T A J) := A.T.pair a (A.T.pair bs ε)
  have input : ∀ᶠ ω in A.T.env,
      A.T.rep x ω = (A.T.rep a ω, fun j => A.T.rep (b j) ω, A.T.rep ε ω) := by
    filter_upwards [A.T.rep_pair a (A.T.pair bs ε), A.T.rep_pair bs ε, rep]
      with ω fst snd pack
    exact fst.trans (by rw [snd, pack])
  obtain ⟨y, out⟩ := A.T.solve (Link r T i)
    (Eventually.of_forall (stable r T i)) x (by
      filter_upwards [input, h] with ω eq blip
      rw [eq]
      exact batch _ blip)
  let payload := A.T.split y
  let both := A.T.split payload.2
  obtain ⟨c, rep⟩ := scatter A.T payload.1
  have link : ∀ᶠ ω in A.T.env,
      ((A.T.rep a ω, fun j => A.T.rep (b j) ω, A.T.rep ε ω),
        (fun j => A.T.rep (c j) ω, A.T.rep both.1 ω, A.T.rep both.2 ω))
        ∈ Link r T i (A := A) (A.T.idx ω) := by
    filter_upwards [input, out, A.T.rep_split y, A.T.rep_split payload.2, rep]
      with ω ask tell fst snd pack
    rw [← ask, ← pack]
    rw [show (A.T.rep both.1 ω, A.T.rep both.2 ω) = _ from snd]
    rw [show (A.T.rep payload.1 ω, A.T.rep payload.2 ω) = _ from fst]
    exact tell
  exact ⟨c, both.1, both.2,
    fun j => link.mono (fun _ p k => (p k).hits j), link.mono (fun _ p k => (p k).seam)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
