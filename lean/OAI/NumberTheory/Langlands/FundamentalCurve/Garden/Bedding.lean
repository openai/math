module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Clippings
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.ED.Mirage.Vision
public import OAI.NumberTheory.Langlands.FundamentalCurve.Raise.RaisePad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict
import OAI.NumberTheory.Langlands.TwistPrice

/-! # Seed after lining has a booked landing -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {I : Type} {U : UFrame I} {S : Arith}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G}
variable {X : Raise I m false d}
variable {p : Passage U (fun _ => R) S} {s' : Scalar S}

lemma lands_twist [RelAPI] (floor : DanceDeck m false)
    {A : Diagram d S.B} (h : Lands p (X.moved (fun _ => 1)) A) :
    Lands p X.twist A := by
  have v := (Mirage.iso (U := U) X.X
    (fun _ => floor.translate.one.some.toIso)).post _
    tendsto_const_nhds (fun i => m.D.twist_affine false X.v (X.c i))
  simp only [RelDiagram.post_post] at v
  change Mirage U _ (fun i => (X.X i).post ((Map.id _).toAddMap.seq _)) at v
  simp only [AddMap.id_seq] at v
  let := floor.ambient
  apply v.lands
  unfold Raise.moved at h
  simpa only [PrimeMotion.moved,WireSys.SubRightAct.moved,
    TimeGroup.scale_one,one_mul] using h

abbrev bed (X : Raise I m false d) (J : Padding I m false) := (clipped X).lined J

/-- Bridge usable in the booking argument. In addition to landing, we record
pencil property on real widths via a parent. -/
structure Hatchery (X : Raise I m false d) (J : Padding I m false)
    (p : Passage U (fun _ => R) S) (s' : Scalar S) (C : Diagram d S.B) : Prop where
  zero : (bed X J).r 0 = 0
  lands : Lands p (bed X J).twist C
  firm W : Bundle.Firm (R := S) (C W) ((bed X J).r W)
  parent : ∃ A, s'.Horizontal A ∧ C.IsoOn A realWidths

variable {J : Padding I m false}

lemma bed_score (W) : (bed X J).r W = X.r (clip W) := rfl

variable [S.Compatible] [LiftRules p] [DeviationAPI]

lemma Seed.hatchery [RelAPI] (hs : s'.Valid) (floor : DanceDeck m false)
    (h : Seed X p s') (j : J.Valid p X.v) :
    ∃ C, Hatchery X J p s' C := by
  obtain ⟨A,a⟩ := h.unit
  obtain ⟨B,bp,hb,bf⟩ := Raise.line_twist (D := clipped X)
    j (lands_twist floor a.clip_lands) a.clip_firm
  simp only [TimeGroup.scale_one,one_mul] at bf
  exact ⟨_,by rw [bed_score,clip_eq real_zero,h.zero],hb,bf,_,
    a.horizontal.spect hs bp,(copy_iso A).post _⟩

variable [Division.Laws] [PencilExtension.{0}]

lemma Blooms.move {z t A} (a : Blooms X p s' z t A)
    (hz : Filter.Tendsto z U.f (nhds t))
    (hs : s'.Valid) (j : J.Valid p X.v) :
    ∃ C D, Lands p ((bed X J).moved z) C ∧
      (∀ W, Bundle.Firm (R := S) (C W) (t.scale * (bed X J).r W)) ∧
      s'.Horizontal D ∧ C.IsoOn D realWidths ∧ ∀ x, s'.vec D x = s'.vec A x := by
  obtain ⟨B,bp,hb,bf⟩ := Raise.line_moved (D := clipped X) j hz a.clip_lands a.clip_firm
  exact ⟨_,_,hb,bf,a.horizontal.spect hs bp,(copy_iso A).post _,a.horizontal.vec_spect hs bp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
