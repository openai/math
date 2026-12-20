module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Local
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Transport of isomorphisms across a square
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {C D : Sheet}

/-- A commuting square with horizontal arrows f,g. -/
structure TransportSq (f g i j : C.Arr) : Prop where
  left : i :ₒ f.src ⟶ g.src
  right : j :ₒ f.tgt ⟶ g.tgt
  sq : j ⊚ f = g ⊚ i

namespace TransportSq
variable {f g i j : C.Arr}

lemma of_on {X Y Z W} (hf : f :ₒ X ⟶ Y) (hg : g :ₒ Z ⟶ W)
    (hi : i :ₒ X ⟶ Z) (hj : j :ₒ Y ⟶ W) (e : j ⊚ f = g ⊚ i) :
    TransportSq f g i j := ⟨by wt, by wt, e⟩

lemma map (φ : C.Map D) [φ.Total] (h : TransportSq f g i j) :
    TransportSq (φ.arr f) (φ.arr g) (φ.arr i) (φ.arr j) := by
  have := h.left
  have := h.right
  exact ⟨by wt, by wt, by rwₒ [← φ.arr_compT, h.sq, φ.arr_compT]⟩

lemma mono (h : TransportSq f g i j) (m : g.Mono) (n : i.Mono) : f.Mono := by
  have e := m.comp n h.left.tgt
  rw [← h.sq] at e
  exact e.of_comp

lemma epi (h : TransportSq f g i j) (m : f.Epi) (n : j.Epi) : g.Epi := by
  have e := n.comp m h.right.src.symm
  rw [h.sq] at e
  exact e.of_comp

lemma len [C.Length] (h : TransportSq f g i j) (m : f.Epi) (n : g.Mono) :
    len i = len j := by
  rw [← m.len_comp h.right.src.symm, h.sq, n.len_comp h.left.tgt]

end TransportSq

variable {W : Coh} {f g i j : W.C.Arr}

structure RankTest (f : W.C.Arr) : Prop where
  src : W.Bundle f.src
  tgt : W.Bundle f.tgt
  eq : W.r f.src = W.r f.tgt

lemma RankTest.mk_on {X Y} (hf : f :ₒ X ⟶ Y) (hx : W.Bundle X)
    (hy : W.Bundle Y) (e : W.r X = W.r Y) : RankTest f :=
  ⟨hf.src.symm ▸ hx, hf.tgt.symm ▸ hy, by rw [hf.src, hf.tgt, e]⟩

lemma RankTest.generic (h : RankTest f) :
    (W.η.arr f).src.rk = (W.η.arr f).tgt.rk := by
  rw [Map.src_arr, Map.tgt_arr]
  exact h.eq

lemma TransportSq.generic_top (h : TransportSq f g i j) (t : RankTest f) (m : i.Mono)
    (k : (W.η.arr g).Iso) : (W.η.arr f).Iso :=
  ((h.map W.η).mono k.1 (W.η.mono_arrT m)).iso_of_le t.generic.ge

lemma TransportSq.generic_bottom (h : TransportSq f g i j) (t : RankTest g) (m : j.Epi)
    (k : (W.η.arr f).Iso) : (W.η.arr g).Iso :=
  ((h.map W.η).epi k.2 (W.η.epi_arrT m)).iso_of_le t.generic.le

variable [W.Strict] {v : W.Place}

lemma TransportSq.red (h : TransportSq f g i j) (v : W.Place) (d) :
    TransportSq (v.redArr d f) (v.redArr d g) (v.redArr d i) (v.redArr d j) := by
  have := h.left
  have := h.right
  exact ⟨by wt, by wt, by rwₒ [← v.redArr_comp, h.sq, v.redArr_comp]⟩

lemma TransportSq.local_top (h : TransportSq f g i j) (t : RankTest f)
    (m : ∀ d, (v.redArr d i).Mono)
    (k : v.LocalIso g) : v.LocalIso f := by
  intro d hd
  have t₁ := v.tor_red hd f.src
  have t₂ := v.tor_red hd f.tgt
  have n := (h.red v d).mono (k d hd).1 (m d)
  have on := v.redArr_on d f.on_self
  exact W.iso_of_mono on n
    (W.eta_iso_of_mono on n ((Eq.trans t₂ (Eq.symm t₁)).le)).2
    (by rw [v.d_red hd t.src, v.d_red hd t.tgt, t.eq])

lemma TransportSq.local_bottom (h : TransportSq f g i j) (t : RankTest g)
    (m : j.Epi) (k : v.LocalIso f) : v.LocalIso g := by
  have ep : v.LocalEpi g :=
    fun d hd => (h.red v d).epi (k d hd).2 ((Coh.Place.LocalEpi.of_epi v m) d hd)
  exact ep.localIso g.on_self t.src t.tgt t.eq.le
end OAI.NumberTheory.BSD.RADCOM.Sheet
