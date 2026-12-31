module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Seeds

/-!
# Windows on good slots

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

lemma OK.good_empty (h : a.OK) : a.Good ∅ :=
  ⟨h, by intro p q hp hq hl c hc; exact False.elim hc⟩

namespace Good

variable (g : a.Good K)

include g

lemma subset {L} (s : L ⊆ K) : a.Good L :=
  ⟨g.toOK, fun hp hq hl => (g.reg hp hq hl).subset s⟩

lemma piece_den {p} (hp : a.elig p) (t) :
    (F.piece p).den K t = (F.den K t).inside p :=
  F.piece_den (g.le hp) g.cover (g.reg hp g.root (g.le hp)) t

lemma piece_inj {p} (hp : a.elig p) (t) :
    Injective ((F.pieceIncl p).map K t).f :=
  F.pieceIncl_inj (g.le hp) g.cover (g.reg hp g.root (g.le hp)) t

lemma den_pigment (t) :
    (g.toOK.wWin t).pigment ((F.den K t).inside (F.w t)).space =
      ((a.X.den K t).inside (a.X.w t)).space := by
  have de : a.X.den K t = ((F.den K t).inside (a.b topCut)).map
      ((a.b 1).cut (a.b topCut)) := by
    have de := ((F.biteCut (a.b 1) (a.b topCut)).den_map (F.biteCut_surj _ _) K t).symm
    rw [g.piece_den (g.cloud _)] at de
    exact de
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    rw [de]
    exact ⟨⟨y.val.val,y.2⟩,hy,rfl⟩
  · rw [de]
    rintro x ⟨v,hv,f⟩
    exact ⟨⟨⟨_,F.den_le_w _ _ hv⟩,v.2⟩,hv,Subtype.ext f⟩

/-- Window at a good slot. -/
def win (t : T) : Window (g.toOK.ball K t) (a.X.slot K t) :=
  (g.toOK.wWin t).mod (g.toOK.den_pure _ _) (g.den_pigment _)

lemma win_walk (t) : (g.win t).Walk (F.slot K t) (a.X.slot K t) :=
  (g.toOK.wWin_walk t).mod _ _ _ _

lemma win_π_rf (v : (g.toOK.weft t).b topCut) :
    (g.win t).π ⟨(F.rf K t).f v.val, g.toOK.rf_mem_ball v.2⟩ =
      (a.X.rf K t).f ((g.toOK.wWin t).π v) :=
  (g.toOK.wWin t).mod_π _ (g.den_pigment t) v

lemma win_rf {d v x} (h : (g.toOK.wWin t).Rep d v x) :
    (g.win t).Rep d ((F.rf K t).f v) ((a.X.rf K t).f x) :=
  h.mod_mk _ (g.den_pigment _)

lemma win_lift {d v x} (hd : Den d) (h : (g.win t).Rep d v ((a.X.rf K t).f x)) :
    ∃ w, (F.rf K t).f w = v ∧ (g.toOK.wWin t).Rep d w x :=
  Window.Rep.mod_lift _ (g.den_pigment _) hd h

lemma win_to {d v x L u} (hd : Den d) (h : (g.win t).Rep d v x)
    (g' : a.Good L) (m : F.To K t L u) (n : a.X.To K t L u) :
    (g'.win u).Rep d (m.map.f v) (n.map.f x) := by
  obtain ⟨x,rfl⟩ := a.X.rf_surj _ _ x
  obtain ⟨w,rfl,k⟩ := g.win_lift hd h
  exact g'.win_rf (g.toOK.wWin_mono k m.w n.w)

lemma win_up {d v x u} (hd : Den d) (h : (g.win t).Rep d v x) (m : t ≤ u) :
    (g.win u).Rep d ((F.up K m).f v) ((a.X.up K m).f x) :=
  g.win_to hd h g (F.to_up K m) (a.X.to_up K m)

end Good

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
