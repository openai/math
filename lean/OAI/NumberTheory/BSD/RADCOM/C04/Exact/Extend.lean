module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Generic
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Extend
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Reflection

/-!
# Recognizing arrows of the restriction category
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Filter Sheet

variable (W : Coh) [W.Here] {P : GoodSet} [W.RRegular P]
    {X Y : (W.R P).Ob}

theorem extR {f g : (W.R P).Arr} {i : SlotV} (hi : 0 < i.scale)
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y)
    (eq : (W.vertex P i).arr f = (W.vertex P i).arr g) :
    f = g := by
  have := W.reflects_vertex P hi
  exact ((W.vertex P i).arr_inj (hf.par hg) (by wt) (by wt)).mp eq

theorem map_evalKer {f : (W.R P).Arr} (hf : f :ₒ X ⟶ Y) (B : Box) (w : ℝ) :
    ((W.gv P (.tape w)).arr f).map ((W.rf X).evalKer B w) ≤ (W.rf Y).evalKer B w :=
  ((W.rack P).isHom_raw_of_on hf).map_evalKer (W.isRF X).valid (W.isRF Y).valid B w

theorem extendR {t : ℝ → W.C.Arr} (ht : (W.rf X).tape.IsHom (W.rf Y).tape t)
    (ker : ∀ B, ∀ᶠ w in atTop,
      (W.η.arr (t w)).map ((W.rf X).evalKer B w) ≤ (W.rf Y).evalKer B w) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ ∀ w, (W.vertex P (.tape w)).arr f = t w := by
  obtain ⟨_,m,e⟩ := (W.isRF X).extend (W.isRF Y).toSharpRF ht ker
  obtain ⟨f,hf,rfl⟩ := (W.rack P).exists_arr m
  exact ⟨f,hf,e⟩

theorem genericExtendR {m : SlotV → W.G.Arr}
    (h : (W.η.table (W.rf X)).IsHom (W.η.table (W.rf Y)) m)
    (hint : ∀ w, W.Integral ((W.rf X).T w) ((W.rf Y).T w) (m (.tape w))) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ ∀ i, (W.gv P i).arr f = m i := by
  have ok := (W.isRF X).integral (W.isRF Y).toSharpRF h hint
  obtain ⟨f,hf,e⟩ := (W.rack P).exists_arr
    (h.integral_lift (W.isRF X).valid (W.isRF Y).valid ok)
  exact ⟨f,hf,fun i ↦ (congrArg W.η.arr (congrFun e i)).trans (ok i).eta_lift⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
