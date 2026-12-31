module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Discrepancy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.LightCast

/-!
# Raw section realizing an edge discrepancy after shift
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Scale

variable {D R : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {cuts : Set D} {a b fee v : D} {J : Type} [Fintype J]
  {L : Dust F}

lemma up_cast (le : a ≤ v) (s : F.W a) :
    (F.up cuts le).f (F.castZ cuts a s).val = (F.castZ cuts v (F.Wup le s)).val := by
  rw [F.castZ_val, F.up_rf, F.castZ_val]; rfl

def error (lit : L.Lit a) (le : a ≤ v) (e : HZ) (A : F.W a) (C : J → F.W v) : F.W v :=
  F.Wup le (lit.light.hz e A) - ∑ j, C j

variable (lit : L.Lit a) (room : L.Lit v) (g : L.Good cuts)
  {moves : J → L.X.Op L.X cuts fee} {hb : b + fee ≤ v}
  {A : F.W a} {C : J → F.W v} {s : L.X.W a} {t : J → L.X.W b}
  {e d : HZ}

include room

lemma error_fade (ha : a ≤ v) (hd : Den d) (he : Den e)
    (hs : lit.lightWin.Rep d A s)
    (ht : ∀ j, (g.win v).Rep (e*d) (F.castZ cuts v (C j)).val
      (((moves j).map hb).f (L.X.castZ cuts b (t j)).val)) :
    ((g.toOK.fade (e*d).intReal cuts).diag v).f (F.castZ cuts v (error lit ha e A C)).val =
    ((g.toOK.shift_goes (he.mul hd)).map cuts v).f (discrepancy moves ha hb s t) := by
  have hs' := room.cast (he.mul hd) (lit.up (he.mul hd) (hs.mul_left he hd) room ha) g
  rw [g.shift_win (he.mul hd)] at hs'
  unfold discrepancy error
  rw [up_cast, map_sub, map_sum]
  simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, map_sub, map_sum]
  rw [hs']
  congr 1
  exact Finset.sum_congr rfl fun j _ => (g.shift_win (he.mul hd) _ _).mp (ht j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
