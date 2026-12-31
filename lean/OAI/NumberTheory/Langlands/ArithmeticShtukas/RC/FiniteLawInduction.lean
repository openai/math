module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.RelativeStep
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalAPI.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Rotate
import OAI.NumberTheory.Langlands.LawReverse

/-! Induction deriving finite placement from relative RC. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve Law

variable [Serre.Available.{0}] [HasWireExtensions.{0}] [PortCriterion]
    {D : Base} [D.R.NeutralTensor] {T : Tower D} [Seats T]
    {m : T.unary.Model} {L : Type} {U : UFrame L}

private theorem empty {J : Type} [Finite J] [IsEmpty J] {k : (T.prod J).Model}
    (s : WireSquare k.wire (m.diagonal U)) (base : (m.diagonal U).External) :
    s.emb.External := by
  refine WireSquare.external_base k.dense (Seats.slot k).scales ?_ s base
  intro X q
  obtain ⟨p,rfl⟩ := Seats.tight k q
  exact ⟨p, WireSquare.base_cut ..⟩

variable [HasWireRealizations.{0}] [CaptureAPI] [RankGenerationAPI] [PortExtension] [Calc]
    [T.product.Valid]


theorem Room.induct (r : Room m U) (base : (m.diagonal U).External)
    {J : Type} [Finite J] {k : (T.prod J).Model} {z : L → J → T.Z}
    (h : T.Escapes z U.f)
    {s : WireSquare k.wire (m.diagonal U)} (hp : Places k m z s) :
    s.emb.External := by
  induction n : Nat.card J using Nat.strong_induction_on generalizing J with
  | h g ih =>
    cases isEmpty_or_nonempty J with
    | inl _ => exact empty s base
    | inr _ =>
      obtain ⟨o,hz⟩ := exists_last h
      obtain ⟨v,hv⟩ := hp.centered o
      let f : {j // j ≠ o} ↪ J := ⟨_,Subtype.val_injective⟩
      have cover : ∀ j, j = o ∨ j ∈ Set.range f :=
        fun j => or_iff_not_imp_left.mpr fun ne => ⟨⟨j,ne⟩,rfl⟩
      obtain ⟨i⟩ : Nonempty (T.prod {j // j ≠ o}).Model := inferInstance
      refine (r.step i f cover (center_self o) (fun j => hz _ j.prop) ?_ hv).of_seq v.scales
      intro a ha
      have l : Nat.card {j // j ≠ o} < g := by
        rw [← n]
        exact Finite.card_subtype_lt (x := o) (not_not.mpr rfl)
      exact ih _ l (fun u v ne => center_escapes o h _ _ (f.injective.ne ne)) ha rfl

variable [D.Valid] [T.Valid] [RelativeAPI] [HorizontalAPI]

theorem placement
    (diag : ∀ {I : Type} (V : UFrame I), (V.rankedDiagT m.cat).External)
    {J : Type} [Finite J] {k : (T.prod J).Model} {z : L → J → T.Z}
    (h : T.Escapes z U.f)
    {s : WireSquare k.wire (m.diagonal U)} (hp : Places k m z s) :
    s.emb.External := by
  let f := U.prodFst UFrame.omega
  obtain ⟨r⟩ := RelativeAPI.exists_room m (U.prod UFrame.omega)
  have h' : T.Escapes (z ∘ f) (U.prod UFrame.omega).f :=
    fun i j ne => (h i j ne).comp f.tendsto
  exact (r.induct ((HorizontalAPI.external m).seq (diag _)) h' (hp.reframe f)).of_seq
    (m.reindexSquare f).scales

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
