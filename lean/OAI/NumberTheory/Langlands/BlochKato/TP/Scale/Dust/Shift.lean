module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Fade
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Bridge

/-!
# Fog realization of representation

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust


variable {d : HZ}

namespace OK

omit [AddCommGroup T] [IsOrderedAddMonoid T]

variable (h : a.OK)

include h

lemma shroud (hd : Den d) : a.b d.intReal ≤ a.b (d.intReal * topCut) := by
  intro x hx
  exact h.ruler.ball.shifted_le hd (x := ⟨x,h.b_le _ hx⟩) hx

lemma shift_kernel (hd : Den d) {x} (hx : x ∈ a.parent.space) :
    (a.act d).f x ∈ (a.b d.intReal).space ↔ x ∈ (a.b 1).space :=
  h.ruler.ball.hz_min_iff hd (v := ⟨x,hx⟩)

/-- The realization of X at denominator d. -/
def shift (hd : Den d) : a.X.A ⟶d (a.fog d.intReal).A :=
  (a.act d).interval _ _ _ _
    (fun _ hx => (h.shift_kernel hd (h.b_le _ hx)).mpr hx)
    (fun _ hx => h.ruler.hz_mem d (h.b_le _ hx))

lemma shift_inj (hd : Den d) : Injective (h.shift hd).f := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := Sub.cut_surj _ _ x
  intro e
  have hx := h.b_le _ x.2
  apply (Sub.cut_zero ..).mpr
  apply (h.shift_kernel hd hx).mp
  exact (Sub.cut_zero _ a.parent ⟨_,h.ruler.hz_mem d hx⟩).mp e

lemma shift_goes (hd : Den d) : a.X.Goes (a.fog d.intReal) (h.shift hd) := by
  rintro t _ ⟨x,hx,rfl⟩
  exact ⟨⟨_,h.ruler.hz_mem d (h.b_le _ x.2)⟩, h.goes d t hx,rfl⟩

lemma shift_wπ (hd : Den d) (y) :
    ((h.shift_goes hd).atW t).f ((h.wWin t).π y) =
      (h.wFade d.intReal t).f ((h.weft t).hz d y) := rfl

lemma shift_w (hd : Den d) (v x) :
    (h.wWin t).Rep d v x ↔
      (h.wFade d.intReal t).f v = ((h.shift_goes hd).atW t).f x := by
  constructor
  · rintro ⟨y,rfl,hy⟩
    rw [h.shift_wπ, ← sub_eq_zero, ← map_sub, h.wFade_zero]
    exact hy
  · obtain ⟨y,rfl⟩ := (h.wWin t).surj x
    rw [h.shift_wπ, ← sub_eq_zero, ← map_sub, h.wFade_zero]
    exact fun hy => ⟨y,rfl,hy⟩

lemma shift_vertical (hd : Den d) :
    a.X.Vertical (a.fog d.intReal) (a.fog (d.intReal * topCut))
      (h.shift hd) (Sub.push (h.shroud hd) le_rfl) where
  left := h.shift_goes hd
  right := F.bitePush _ _
  ses t := {
    inj := fun _ _ e => Subtype.ext (h.shift_inj hd (Subtype.ext_iff.mp e))
    surj := by
      intro x
      obtain ⟨v,rfl⟩ := h.wFade_surj _ _ x
      exact ⟨(h.wFade _ _).f v,rfl⟩
    ex := by
      intro y
      obtain ⟨v,rfl⟩ := h.wFade_surj _ _ y
      change (h.wFade (d.intReal * topCut) _).f v = 0 ↔ _
      rw [h.wFade_zero]
      constructor
      · intro hv
        obtain ⟨x,hx⟩ := (h.wWin t).rep_of_mem hd hv
        exact ⟨x,((h.shift_w hd ..).mp hx).symm⟩
      · rintro ⟨x,e⟩
        exact ((h.shift_w hd ..).mpr e.symm).mem hd
  }

end OK

namespace Good

variable (g : a.Good K)

lemma shift_win (hd : Den d) (v x) :
    (g.win t).Rep d v x ↔
      ((g.toOK.fade d.intReal K).diag t).f v = ((g.toOK.shift_goes hd).map K t).f x := by
  have fwd (u) (r : (g.win t).Rep d u x) :
      ((g.toOK.fade d.intReal K).diag t).f u = ((g.toOK.shift_goes hd).map K t).f x := by
    obtain ⟨x,rfl⟩ := a.X.rf_surj _ _ x
    obtain ⟨u,rfl,r'⟩ := g.win_lift hd r
    rw [OK.fade_rf, Fabric.Goes.map_rf, (g.toOK.shift_w hd ..).mp r']
  refine ⟨fwd v,fun e => ?_⟩
  obtain ⟨u,r⟩ := (g.win t).exists_rep d x
  apply r.change
  rw [← OK.fade_zero, map_sub, fwd u r, e, sub_self]

lemma shift_mono (hd : Den d) (t i)
    (hv : ((a.fog (d.intReal * topCut)).slot K t).Van (i-1)) :
    Injective (((g.toOK.shift_goes hd).map K t).H i) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨y,rfl⟩ := (((g.toOK.shift_vertical hd).short (g.fog_reg _) t).exact_δ_H
    (i-1) i (sub_add_cancel ..) x).mp e
  rw [hv.elim y 0, map_zero]

end Good

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
