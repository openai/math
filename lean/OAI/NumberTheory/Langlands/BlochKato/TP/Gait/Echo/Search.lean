module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Range
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Evidence
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Hit
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.BlipOps

/-!
# Hit search: from ordinary existence to transferred witness
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale _root_.Filter

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {I : ℕ → Type} {J : Type}

variable {A : Aura K} {r : Radar K J} [r.R.Valid]

private lemma reach (h : A.Shines r.R) {x y p e b v} (t : Range A r x y p e b v)
    (U : Coef) (z : A.D.X U b.1) (i j : J) :
    ∃ c, Hit r A.D U x y p e v.1 i j z.val c := by
  have vw (k) : (A.P.bed A.b).w v k = A.D.b k + Pole.width (v.1 k) := by
    have rv : (rect v.1 : Paint K) = v := Prod.ext rfl t.rect.symm
    conv => lhs; rw [← rv, Bed.w_rect]
    rfl
  exact hit_exists (h.fixture.equipped.rect U) t.ne t.read t.pay
    ((vw x) ▸ t.hx) ((vw y) ▸ t.hy) z.property i j

lemma hits (shine : A.Shines r.R) {T : Track K I}
    (ok : T.OK r A) (hear : Heard r T.toDial)
    (z : Slip A T.br) (i j : J) :
    ∃ c, Hits r T i j z c := by
  let link n : Set (A.etch T.br n × A.etch T.vr n) := {p | ∀ k,
    Hit r A.D (dark n) T.x T.y (T.p n) (T.e n k) (T.vr n k).1 i j
      (p.1 k).val (p.2 k).val}
  refine A.T.solve link (Eventually.of_forall fun _ m _ h k => (h k).act m) z ?_
  filter_upwards [A.T.eventually (ok.range hear)] with ω h
  choose y hit using fun k => reach shine (h k) _ (A.T.rep z ω k) i j
  exact ⟨fun k => ⟨y k, (hit k).section_⟩, hit⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
