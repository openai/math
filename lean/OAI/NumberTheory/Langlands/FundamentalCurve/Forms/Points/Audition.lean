module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.Canter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Cambio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Audition

/-! Conjugating Auditions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)


open Sites Standard Via
open Shape Songbook Canvas

variable {ι ν : Type} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {C : Canvas k} {i j : Timed}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : C.Scorebook) (L : C.Card) (p : C.G.Z → H →L[ℂ] H)

abbrev audition := letI := P; Audition U L p
abbrev scores (ρ : C.Co i ι) := letI := P; Sections U L ρ
abbrev reverb {f : i ⟶ j} {ρ : C.Co j ι} {σ} (h : Echoes f ρ σ) :=
  letI := P; Canvas.reverb U L h

theorem reverb_app {f : i ⟶ j} {ρ : C.Co j ι} {σ} (h : Echoes f ρ σ) (x X) :
    (P.reverb U L h x).app X = P.warp (mapping U f X)
      (labMat L.label ρ (C.span.shift f X)) (x.app ((C.span.map f).obj X)) := by
  let := P
  exact Songbook.look_play (f := f) (L := L.label) h x X

namespace Passage
variable {P Q} (e : P.Passage Q)

theorem echoes_mirror {f : i ⟶ j} {ρ : C.Co j ι} {σ} (h : Echoes f ρ σ) :
    Echoes f ρ.mirror σ.mirror :=
  fun g => congrArg FrameRep.mirrorGL (h g)

def retake (ρ : C.Co i ι) :
    P.scores U L ρ ≃ₗ⋆[ℂ] Q.scores U L (i := i) ρ.mirror :=
  LinearEquiv.ofBijective _ (e.canter_bijective _ _ ρ.mirrors_mirror)

theorem retake_app (ρ : C.Co i ι) (x X) :
    (e.retake U L ρ x).app X = e.chorus (x.app X) := rfl

theorem via_retake {ρ : C.Co i ι} {σ : C.Co i ν} {m} (h : ρ.Intertwines σ m) (x) :
    e.retake U L σ (P.via h x) = Q.via h.mirror (e.retake U L ρ x) :=
  e.canter_via h x

theorem reverb_retake {f : i ⟶ j} {ρ : C.Co j ι} {σ} (h : Echoes f ρ σ) (x) :
    e.retake U L σ (P.reverb U L h x) =
      Q.reverb U L (echoes_mirror h) (e.retake U L ρ x) :=
  Γₘ.ext fun X => by
    rw [e.retake_app, P.reverb_app, Q.reverb_app, e.retake_app]
    exact (e.warp_chorus _ (fun _ _ _ => rfl) _).symm

variable {U L p} (a : Q.audition U L p)
    (J : H ≃ₗᵢ⋆[ℂ] H)

def echoForms (comm : ∀ g x, J (p g x) = p g (J x)) (ρ : C.Co i ι) :
    P.scores U L ρ ≃ₗ[ℂ] Tones p ρ :=
  (e.retake U L ρ).trans <| (a.forms (i := i) ρ.mirror).trans
    (retie J (fun g => p (1,g)) (fun g => (ρ (C.pi i.obj g)).val) (fun _ => comm _))

variable (comm : ∀ g x, J (p g x) = p g (J x))

theorem echoForms_val (ρ : C.Co i ι) (x) :
    (e.echoForms a J comm ρ x).val =
      cambio J (a.forms (i := i) ρ.mirror (e.retake U L ρ x)).val := rfl

open Filter Topology

theorem echo_small (ρ : C.Co i ι) (x) :
    P.vSmall x ↔ Tendsto (fun n => (e.echoForms a J comm ρ (x n)).val) atTop (𝓝 0) := by
  have e1 : Q.vSmall (fun n => e.retake U L ρ (x n)) ↔ P.vSmall x :=
    e.canter_small ρ.mirrors_mirror x
  let := Q
  refine e1.symm.trans ((a.small _).trans ?_)
  simp_rw [echoForms_val]
  refine (cambio (ι := ι) J).isometry.isEmbedding.tendsto_nhds_iff.trans ?_
  rw [map_zero]
  rfl

theorem echo_via {ρ : C.Co i ι} {σ : C.Co i ν} {m} (h : ρ.Intertwines σ m) (x) :
    (e.echoForms a J comm σ (P.via h x)).val = mix m (e.echoForms a J comm ρ x).val := by
  let := Q
  rw [echoForms_val, echoForms_val, e.via_retake, via, a.via_rule, cambio_mix]

theorem echo_pull {ρ : C.Co j ι} {σ} (f : i ⟶ j) (h : Echoes f ρ σ) (x) :
    (e.echoForms a J comm σ (P.reverb U L h x)).val =
      lines (p (f.tag,1)) (e.echoForms a J comm ρ x).val := by
  let := Q
  rw [echoForms_val, echoForms_val, e.reverb_retake, reverb, a.pull_rule]
  exact cambio_lines J _ (comm _) _

/-- Change of Gaussian orientation for the whole span comparison.
`e` goes from target Points P to source Points Q; input `a` Audition for Q.
-/
def reaudition (e : P.Passage Q) (a : Q.audition U L p)
    (J : H ≃ₗᵢ⋆[ℂ] H) (comm : ∀ g x, J (p g x) = p g (J x)) :
    P.audition U L p :=
  letI := P
  { forms := e.echoForms a J comm
    small := e.echo_small a J comm _
    via_rule := e.echo_via a J comm
    pull_rule := e.echo_pull a J comm }

end Passage
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
