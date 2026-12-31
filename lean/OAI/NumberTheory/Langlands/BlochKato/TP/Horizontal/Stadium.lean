module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Edition
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Imprint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp

/-!
# A sequence of lamp settings
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Y ED

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {I : Batch}
    {A : Aura K} {R : Rates K} (h : A.StageLights R) (q : QBatch I)

variable {d : Type} [Fintype d]

/-- Lamp data shared across levels. -/
structure Stadium (A : Aura K) (R : Rates K) (d : Type) [Fintype d] where
  lamp : A.Lamp
  χ : Chime K d
  z : ℕ

abbrev actor (A : Aura K) (n : ℕ) : Type := A.D.scalar (mg n)

def Stadium.setting (s : Stadium A R d) (n : ℕ) : Setting K d A.E (actor A n) (A.face n) where
  χ := s.χ
  R := R
  b := A.b
  z := s.z
  m := mg n
  boxes := A.D.X (dark n)
  sm := s.lamp.thin (mg n)
  lo := A.dye.low (mg n)

namespace Edition

open Floorplan
variable {s : Stadium A R d}
    (B : Edition s.setting I J)

/-- Signal of a stadium edition. -/
def ray (x : A.T.Obj (PacketsOf I (actor A))) (v : Place ℚ) (j : Option J) : A.Tracing I :=
  fun ω i => (B.folio.row (A.T.idx ω) i).source v j (A.T.rep x ω i)

variable {B}

/-- The edition and its cap give a raw imprint.
Each of Grand, Lesser and StrandBox matches the corresponding Aura.etch
by definitional equality; likewise the docket kernel and the stand test. -/
theorem Passes.imprint (ok : B.Passes)
    {x : A.T.Obj (PacketsOf I (actor A))} {r} (f : B.Funds r x) :
    Imprint h q B.scan ok.safe B.cap (B.ray x) := by
  obtain ⟨g,hg⟩ := ok.covers f
  have tg := h.traces_symm q (ok.safe.hall A) g
  refine ⟨(h.readEtch q (ok.safe.hall A)).symm g, fun v hv => ?_⟩
  obtain ⟨w,paid,y,hy⟩ := ok.slot hg hv
  have w' := ok.safe.wingtip A v
  have sy := ok.safe.stand A v
  refine ⟨(h.readEtch q w').symm w, fun j => (h.readEtch q sy).symm (y j), ?_, ?_⟩
  · intro j
    unfold Follows seen
    erw [LinearEquiv.apply_symm_apply]
    exact hy j
  intro h₁ h₂
  have t := ((h.traces_symm q sy (y none)).sub
    (Aura.StageLights.Traces.sum Finset.univ fun j => h.traces_symm q sy (y (some j)))).sub
      ((tg.rise sy h₁).add ((h.traces_symm q w' w).rise sy h₂))
  filter_upwards [t, paid.blends hy, A.T.eventually_iff.mp ok.legible] with ω e blend good i a
  rw [seen,e]
  exact (good i).prints.thin (blend i) a

end Edition

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
