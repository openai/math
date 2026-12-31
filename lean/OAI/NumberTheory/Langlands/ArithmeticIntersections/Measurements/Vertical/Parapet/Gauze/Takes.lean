module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Factor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Relay

/-!
Coarse readings of projected elements are well-defined.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']


open Assembly Model _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls}
variable {z ℓ q : Plane} {c b d R : ℝ}
variable {C E : Cell Plane}

def Takes (M : Model D.rawData) (a : Apt N) (w : World D) (X : Raw p Ls) (z : Plane)
    (C : Cell Plane) (b : ℝ) : Prop :=
  ∃ v, w.Free v ∧ ∃ Y, Cut M a v C X Y ∧ Coarse v (a.site z) Y b

variable [Engine] [Nontrivial N] [Good M]

omit [Nontrivial N] in
private lemma renamed (e : Perms Ω) (h : w.Compact X) :
    (w.rename e).Compact (Raw.rename e X) := by
  have j := (renameSend e).relay w
  obtain ⟨_,_,_,_,l,r⟩ := h
  exact ⟨_,_,_,_,fun _ k => j.val (l _ k),fun _ k => j.val (r _ k)⟩

private lemma cut_rename (e : Perms Ω) (k : Cut M a w C X Y) :
    Cut M a (w.rename e) C (Raw.rename e X) (Raw.rename e Y) :=
  ⟨renamed _ k.hx,renamed _ k.hy,
    ((renameSend _).projects M (k.hx.live _) (k.hy.live _) k.eq.symm).symm⟩

variable [Bose.SlabAPI]

lemma Takes.redeem (h : Takes M a w X z C b) (hx : w.Compact X) (hv : w ≤ v)
    (k : Cut M a v C X Y) : Coarse v (a.site z) Y b := by
  obtain ⟨u,hu,Z,j,h⟩ := h
  obtain ⟨e,t,fix,sub,ht⟩ := hu.replay hv
  have y := k.extend ht.le
  have p := (cut_rename e j).extend sub
  refine Coarse.of_free ?_ ht (k.hy.live 0).here.isOpen
  exact ((h.rename e).extend sub).transport (M := M) p.hy y.hy (by
    rw [p.eq,y.eq,val_congr (p.hx.live _) (fix.raw (hx.live 0).here.isOpen)])

lemma takes_iff (hx : w.Compact X) (hv : w.Free v) (k : Cut M a v C X Y) :
    Takes M a w X z C b ↔ Coarse v (a.site z) Y b :=
  ⟨fun h => h.redeem hx hv.le k,fun h => ⟨_,hv,_,k,h⟩⟩

lemma Takes.mono_cut (h : Takes M a w X z C b) (e : E ≤ C) (band : E.CompactVert) :
    Takes M a w X z E b := by
  obtain ⟨v,hv,_,j,h⟩ := h
  obtain ⟨_,hu,_,k⟩ := Cut.choice M a j.hy band
  exact ⟨_,hv.trans hu,_,(j.extend hu.le).trans k e,(h.extend hu.le).cut k⟩

lemma coarse_factor (hx : w.Compact X) (hc : C.IsCentral) (band : C.CompactVert) :
    Coarse w (a.site z) X b ↔ Clear M a w X z b ∧ Takes M a w X z C b := by
  obtain ⟨v,hv,_,k⟩ := Cut.choice M a hx band
  rw [takes_iff hx hv k]
  exact ⟨fun h => ⟨h.clear hx,(h.extend hv.le).cut k⟩,fun ⟨g,h⟩ =>
    ((k.factor hc).mpr ⟨g.extend hx hv.le,h⟩).of_free hv (hx.live 0).here.isOpen⟩

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
