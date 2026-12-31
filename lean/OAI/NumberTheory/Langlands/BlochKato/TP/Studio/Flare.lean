module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedStage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedSource

/-!
# The rectangle-to-stage comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open RR Lens

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K}

namespace Fixed.Decorated

variable {S : Fixed K} (h : S.Decorated R)
include h

lemma source (U) : (S.P.bar S.b).Source (S.X U) :=
  (h.signed U).source fun i => (S.pos i).le

lemma sat (U) {d} (hd : S.P.Null d) :
    (S.P.bar S.b).sat (S.X U) d = S.X U d :=
  (h.signed U).sat (fun i => (S.pos i).le) hd

lemma reveals (U) : (S.stage.F U).Reveals (baseScore K)
    ((S.P.bar S.b).sat (S.X U)) (T S.E.R (S.M U)).id :=
  (S.P.dye_paint _ _).reveals (h.source U).toSeed

lemma W (U) {d} (hd : S.P.Null d) :
    (S.stage.F U).W d = (S.X U d).map (eta _ _) := by
  rw [(h.reveals U).W, h.sat U hd]
  rfl

lemma draws (U) {I : Type*} {d : I → Paint K} (hd : ∀ i, S.P.Null (d i)) :
    DrawsIso (fun i => S.X U (d i)) (fun i => (S.stage.F U).W (d i)) (eta _ _) where
  draws := .of_lin fun i x hx => (h.W U (hd i)).ge ⟨x,hx,rfl⟩
  inj _ := (eta_inj ..).injOn
  surj i := fun _ hy => (h.W U (hd i)).le hy

end Fixed.Decorated

lemma Cadre.Binding.Fixture.draws {D : Cadre K} {P : Packets K} {L : D.Binding P}
    (h : L.Fixture R) (U) :
    DrawsIso (D.X U) (fun d => (L.fixed.stage.F U).W (Studio.rect d)) (eta D.E.R _ ∘ L.ink U) :=
  (h.decorated.draws U P.null_rect).comp (h.jacket U).iso

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
