module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Strung
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Isle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Shines.Orbit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.TowLaw

/-! # Credentials at a native Wax shell -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}


namespace Shell

structure Polish (h : Shell g L.years L.U m) (p : L.years.Buttons) (u : (L.pier m).Rate) :
    Prop extends h.Placed p where
  wind : (L.pier m).Wind
  shines : Rod.Shines L.U L.years g.t.fy m
  rate : IsCharge (C := (L.pier m).C.triCat) u

variable {p : L.years.Buttons} {u : (L.pier m).Rate}

theorem Polish.tow [TowLaw] (w : h.Polish p u) (c : Pilot m) : Tow c := by
  obtain ⟨i, room⟩ := w.listed.valid.layout.exists
  obtain ⟨d, age⟩ := w.listed.valid.fy
  exact TowLaw.tow c age (room.bankX.mono room.gapX_le) w.wind

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
