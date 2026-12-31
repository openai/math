module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Marked
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Rewindow

/-!
# Scale ball on sections

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [PartialOrder T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

/-- The cohomological condition for section windows. -/
structure Lit (a : Dust F) (t : T) : Prop extends a.OK where
  van : ((F.piece (a.b 1)).w t).cx.Van 1

namespace Lit

variable (h : a.Lit t)

lemma drift_van : ((h.toOK.weft_drift t).dot 1).cx.Van 1 := by
  have i := (Hom.quasi_of_bijective _ (h.toOK.wtranspose_bijective 1 t) 1).1
  exact ⟨fun _ _ => i (h.van.elim _ _)⟩

lemma pure : (h.toOK.weft t).Pure ((F.w t).cx.cycles 0) :=
  (h.toOK.weft_drift _).pure_cycles h.drift_van

/-- Light on the stalk of sections. Membership defeq ambient ball. -/
def light : Ball R (F.W t) :=
  ((h.toOK.weft t).sub _ h.pure).pull (F.Wcycles _)

lemma pigment_cycle :
    (h.toOK.wWin t).pigment ((F.w t).cx.cycles 0) =
      (a.X.w t).cx.cycles 0 :=
  (h.toOK.wWin_walk _).pigment_cycles h.drift_van

def lightWin : Window h.light (a.X.W t) :=
  ((h.toOK.wWin _).sub h.pure h.pigment_cycle).change
    (Ball.change_pull _ (F.Wcycles _)) (a.X.Wcycles _)

lemma light_hz (d v) :
    (h.light.hz d v).val = a.hz d v.val := rfl

lemma light_mem {r v} : v ∈ h.light.b r ↔ v.val ∈ (a.b r).space := Iff.rfl

lemma light_π (v) : (a.X.Wcycles _ (h.lightWin.π v)).val =
    (h.toOK.wWin _).π ⟨(F.Wcycles _ v.val).val,v.2⟩ := rfl

lemma light_rep {d v x} (hd : Den d) :
    h.lightWin.Rep d v x ↔
      (h.toOK.wWin _).Rep d (F.Wcycles _ v).val (a.X.Wcycles _ x).val :=
  (((h.toOK.wWin _).sub h.pure h.pigment_cycle).change_rep
    (Ball.change_pull _ (F.Wcycles _)) (a.X.Wcycles _)).trans
      (Window.sub_rep _ _ hd)

end Lit

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
