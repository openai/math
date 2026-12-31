module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Weft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Drift

/-!
# The stalk window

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

namespace OK

variable (h : a.OK)

lemma weft_drift (t : T) : (h.weft t).Drift (F.w t).cx where
  d_mem {r} _ hv := (a.b r).d_mem hv
  p_mem i {r} _ hv := (a.b r).p_mem i hv
  d_hz s v := Subtype.ext ((a.act s).d_f v.val)
  p_hz i s v := Subtype.ext ((a.act s).p_f i v.val)


/-- Lower and upper nests as subtypes, with the two proofs transposed. -/
def wtranspose (r) (t : T) :
    ((h.weft_drift t).dot r).cx ⟶d ((F.piece (a.b r)).w t).cx where
  f := {
    toFun v := ⟨⟨v.val.val,v.2⟩,v.val.2⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  d_f _ := rfl
  p_f _ _ := rfl

lemma wtranspose_bijective (r t) : Bijective (h.wtranspose r t).f := by
  constructor
  · intro v w he
    exact Subtype.ext (Subtype.ext (congrArg (fun x => x.val.val) he))
  · exact fun v => ⟨⟨⟨v.val.val,v.2⟩,v.val.2⟩,rfl⟩

def wTip (t) : ((h.weft_drift t).dot topCut).cx ⟶d (a.X.w t).cx :=
  ((F.biteCut _ _).atW _).comp (h.wtranspose _ _)

/-- Stalk window. -/
def wWin (t) : Window (h.weft t) (a.X.w t).cx where
  π := (h.wTip t).f
  surj := (F.biteCut_surj _ _ t).comp (h.wtranspose_bijective topCut t).2
  eq_zero v := Subtype.ext_iff.trans ((a.b 1).cut_zero _ ⟨v.val.val, v.2⟩)

lemma wWin_walk (t) : (h.wWin t).Walk (F.w t).cx (a.X.w t).cx where
  drift := h.weft_drift t
  d_π := (h.wTip t).d_f
  p_π := (h.wTip t).p_f

lemma wWin_π (v : (h.weft t).b topCut) :
    ((h.wWin t).π v).val = ((a.b 1).cut (a.b topCut)).f ⟨v.val.val, v.2⟩ := rfl

lemma wWin_mono {u : T} {d v x} (hv : (h.wWin t).Rep d v x)
    (m : F.w t ≤ F.w u) (n : a.X.w t ≤ a.X.w u) :
    (h.wWin u).Rep d ⟨_,m v.2⟩ ⟨_,n x.2⟩ := by
  obtain ⟨y,rfl,k⟩ := hv
  exact ⟨⟨⟨_,m y.val.2⟩,y.2⟩,rfl,k⟩

end OK

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
