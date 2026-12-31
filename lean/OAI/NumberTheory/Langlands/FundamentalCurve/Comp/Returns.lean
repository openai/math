module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameReturn.FrameReturn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface

/-! Two halves of toric return. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Toric OC

class FrameBack : Prop where
  ret {B : Base} [B.Valid] [B.R.Coherent] {scale} (r : Realization scale B)
    {G : Type} [Fintype G] [Nonempty G] {L : ℝ} {Y : Yard B L} {s : Shirt Y G} :
    s.Valid → Pulse s.split s.g → ReturnI (axes r) s.ray s.split

class FrameCompare : Prop where
  cmp {B : Base} [B.Valid] [B.R.Coherent] {H : Axes B.R} {D : BrPkt H} :
    (∀ w, 0 ≤ w → (H w).Law) → (∀ w, HB.Local B (H w)) → BrLaw (B := B) H D →
    ∀ {G : Type} [Fintype G] [Nonempty G] {L : ℝ} {Y : Yard B L} {s : Shirt Y G},
    s.Valid → Pulse s.split s.g → ReturnII H D s.ray s.split

@[expose] def WithPassive : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.Coherent] {scale} (r : Realization scale B)
    {G : Type} [Fintype G] [Nonempty G] {L : ℝ} {Y : Yard B L} {s : Shirt Y G},
    s.Valid → Pulse s.split s.g →
    ∀ {P : B.R.Bundle}, P.Neutral → P.rank = 1 →
    ReturnI ((axes r).pad P) s.ray s.split ∧
    ReturnII ((axes r).pad P) ((brackets r).pad P) s.ray s.split

variable [AxesAPI] [FrameBack] [FrameCompare]

theorem returns : FrameReturn where
  returns {_} _ _ {_} r {_} _ _ {_ _ _} v p := ⟨FrameBack.ret r v p, FrameCompare.cmp
    (fun _ => AxesAPI.law r) (AxesAPI.local_law r) (AxesAPI.bracket r) v p⟩

theorem withPassive [PassiveAPI] : WithPassive := by
  intro B _ _ scale r G _ _ L Y s v p P n u
  have h := PassiveAPI.pad n u
  exact ⟨h.ret (fun _ => AxesAPI.law r) v.ray (FrameBack.ret r v p),
    FrameCompare.cmp (fun _ a => h.law (AxesAPI.law r a)) (fun _ => h.local_law (AxesAPI.local_law r _))
      (h.bracket (AxesAPI.bracket r)) v p⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
