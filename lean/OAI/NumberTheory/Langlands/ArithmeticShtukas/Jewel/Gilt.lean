module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Hoist
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-! # Travelling with a gilded cover -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel Diagonal

section price
variable {C D : TriCat.{0}} {c : Price C} {d : Price D}
  {u : C → ℝ} {v : D → ℝ} {F : C ⥤ D} {X : C} {Y : D}

theorem display (p : Pass c u d v F) : c.Display d F :=
  ⟨p.exact, p.charge, p.high, p.low⟩

theorem gilt (p : Pass c u d v F) (e : F.obj X ≅ Y) (a b : ℝ) :
    c.Icc a b X ↔ d.Icc a b Y := by
  rw [Cuts.Icc, Cuts.Icc, ← (display p).ge_iff, ← (display p).low_iff]
  exact and_congr ⟨fun h _ t => d.high_iso (h t) e, fun h _ t => d.high_iso (h t) e.symm⟩
    ⟨fun h => d.low_iso h e, fun h => d.low_iso h e.symm⟩

end price

open DG in
theorem idPass {C : DGCat.{0}} [Stable C] {c : Price C.triCat} {u : C.Obj → ℝ}
    (hu : IsCharge (C := C.triCat) u) :
    Pass c u c u (DMap.h (𝟙 C)) :=
  let e := DMap.hId C
  ⟨DMap.exact (𝟙 C), fun X => c.Z_iso (e.app X),
    fun _ _ h => c.high_iso h (e.symm.app _),
    fun _ _ h => c.low_iso h (e.symm.app _),
    fun X => hu.iso (e.app X)⟩

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}


variable {n : L.Officers} {h' : Shell g L.years L.U n}
    {u : (L.pier m).Rate} {v : (L.pier n).Rate}
    {F : (L.pier m).C.Obj ⥤ (L.pier n).C.Obj}
    {p : L.years.Buttons}

theorem lacquer [TowLaw] (w : h.Polish p u) (z : h'.Polish p v) (c : h.Cameo) (d : h'.Cameo)
    (pass : Pass (L.pier m).price u (L.pier n).price v F)
    (s : Slide c.pilot d.pilot F c.view d.view) (q : Sirocco) (P : K) :
    c.Bright u q P ↔ d.Bright v q P := by
  refine and_congr ?_ (s.storm (w.tow _) (z.tow _) pass w.rate z.rate q P)
  obtain ⟨_, _, _, _, _, e⟩ := s
  exact gilt pass e.target.some _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
