module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Windows
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway

/-!
# Passing representatives through a section
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Studio

namespace Dust.Lit

variable {R T : Type} [Ring R] [PartialOrder T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t u : T}
  (l : a.Lit t) {d : HZ} {v : F.W t} {x : a.X.W t}

lemma up (hd : Den d) (h : l.lightWin.Rep d v x)
    (l' : a.Lit u) (le : t ≤ u) :
    l'.lightWin.Rep d (F.Wup le v) (a.X.Wup le x) :=
  (l'.light_rep hd).mpr (l.toOK.wWin_mono ((l.light_rep hd).mp h) (F.mono le) (a.X.mono le))

lemma descend (hd : Den d) (l' : a.Lit u) (le : t ≤ u)
    {z} (h : l'.lightWin.Rep d (F.Wup le v) z) :
    ∃ y, l.lightWin.Rep d v y ∧ a.X.Wup le y = z := by
  obtain ⟨y,k⟩ := l.lightWin.rep_of_mem (v := v) hd (l.light_mem.mpr (l'.light_mem.mp (h.mem hd)))
  exact ⟨y,k,(l.up hd k l' le).unique h hd⟩

lemma up_iff (hd : Den d) (l' : a.Lit u) (le : t ≤ u) :
    l'.lightWin.Rep d (F.Wup le v) (a.X.Wup le x) ↔ l.lightWin.Rep d v x := by
  refine ⟨fun h => ?_,fun h => l.up hd h l' le⟩
  obtain ⟨y,k,e⟩ := l.descend hd l' le h
  have p := congrArg Subtype.val e
  exact (show y = x from Subtype.ext p) ▸ k

variable [AddCommGroup T] [IsOrderedAddMonoid T]

lemma cast (hd : Den d) (h : l.lightWin.Rep d v x) (g : a.Good K) :
    (g.win t).Rep d (F.castZ K t v).val (a.X.castZ K t x).val :=
  g.win_rf ((l.light_rep hd).mp h)

lemma cast_empty_iff (hd : Den d) (g : a.Good ∅) :
    (g.win t).Rep d (F.castZ ∅ t v).val (a.X.castZ ∅ t x).val ↔ l.lightWin.Rep d v x := by
  refine ⟨fun h => ?_,fun h => l.cast hd h g⟩
  obtain ⟨u,m,k⟩ := g.win_lift (x := (a.X.Wcycles t x).val) hd h
  have : u = (F.Wcycles t v).val := (F.rf_empty_bij t).1 m
  exact (l.light_rep hd).mpr (this ▸ k)

lemma cast_zero (hd : Den d) (h : l.lightWin.Rep d v x) (g : a.Good K)
    (hz : v.val ∈ (F.den K t).space) : a.X.castZ K t x = 0 := by
  have p := l.cast hd h g
  rw [F.castZ_val,(F.rf_zero ..).mpr hz] at p
  exact Subtype.ext (p.unique ((g.win t).rep_zero _) hd)

end Dust.Lit
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
