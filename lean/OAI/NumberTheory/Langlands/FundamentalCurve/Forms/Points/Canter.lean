module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FrameRep.Mirror
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points.Chorus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lines

/-! Conjugating standard harmonic sections. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
open CategoryTheory

variable {k : Type} [Field k]
variable (P Q : Points k)

open Sites Standard Via
open scoped ComplexConjugate

variable {ι ν : Type} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {G : Type} [Group G] [TopologicalSpace G] {D : Display k} (U : Deco.Family D) (L : TransLaw D G)
abbrev voices (ρ : FrameRep G ι) := letI := P; Voices U L ρ

namespace Passage
variable {P Q} (e : P.Passage Q)

def canter {ρ σ : FrameRep G ι} (h : ρ.Mirrors σ) :
    P.voices U L ρ →ₗ⋆[ℂ] Q.voices U L σ where
  toFun x := Γₘ.mk (fun X => e.chorus (x.app X)) (fun f =>
    (e.warp_chorus (U.hom f) (a := dropGL ((L.push ρ).trans f))
      (b := dropGL ((L.push σ).trans f)) (fun _ => h _) _).trans
        (congrArg _ (x.natural f)))
  map_add' _ _ := Γₘ.ext fun _ => PiLp.ext fun _ => map_add ..
  map_smul' _ _ := Γₘ.ext fun _ => PiLp.ext fun _ => e.hymn_smul ..

theorem canter_canter {ρ σ : FrameRep G ι} (h : ρ.Mirrors σ) (x) :
    e.symm.canter U L h.symm (e.canter U L h x) = x :=
  Γₘ.ext fun _ => PiLp.ext fun _ => e.hymn_hymn _

theorem canter_bijective {ρ σ : FrameRep G ι} (h : ρ.Mirrors σ) :
    Function.Bijective (e.canter U L h) :=
  ⟨(Function.LeftInverse.injective (e.canter_canter U L h)),
    fun x => ⟨_,e.symm.canter_canter U L h.symm x⟩⟩

end Passage

variable {U L}

abbrev via {ρ : FrameRep G ι} {σ : FrameRep G ν} {m} (h : ρ.Intertwines σ m)
    (x : P.voices U L ρ) : P.voices U L σ := letI := P; Standard.via h x

abbrev vSmall {ρ : FrameRep G ι} (x : ℕ → P.voices U L ρ) : Prop :=
  letI := P; Lines.Small x

namespace Passage
variable {P Q} (e : P.Passage Q)

theorem canter_small {ρ σ : FrameRep G ι} (h : ρ.Mirrors σ) (x) :
    Q.vSmall (fun n => e.canter U L h (x n)) ↔ P.vSmall x :=
  forall_congr' fun _ => forall_congr' fun _ => e.small_iff _

theorem canter_via {ρ : FrameRep G ι} {σ : FrameRep G ν} {m} (h : ρ.Intertwines σ m)
    (x : P.voices U L ρ) :
    e.canter U L σ.mirrors_mirror (P.via h x) =
      Q.via h.mirror (e.canter U L ρ.mirrors_mirror x) :=
  Γₘ.ext fun X => (e.warp_chorus (Deco.hom_id (U.dec X)) (a := .const _ m)
    (b := .const _ (m.map (starRingEnd ℂ))) (fun _ _ _ => rfl) (x.app X)).symm

end Passage
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Points
